import AlgDB.All
/-!
# scripts/verify/AxiomScan.lean — kernel status of every AlgDB declaration

Run from a tree whose `AlgDB.All` is built (`scripts/verify/run.sh` does all of this):

    ALGDB_VERIFY_OUT=/path/scan.tsv lake env lean scripts/verify/AxiomScan.lean

Writes one TSV line per constant whose defining module is `AlgDB.*`:

    name  module  kind  class  axioms  direct_sorry  flags  concl_head  nhyps  cats  sorry_roots

* `kind`   thm | def | axiom | opaque | induct | ctor | rec | quot
* `class`  CLEAN (only propext / Classical.choice / Quot.sound reachable)
           SORRY (sorryAx reachable)
           OTHER (any other axiom reachable; listed in `axioms`)
* `direct_sorry` 1 if the constant's own type or value mentions `sorryAx`
* `flags`  comma list: unsafe, partial, implemented_by, extern, opaque, axiom, trueType
* `concl_head` head constant of the statement after stripping all leading binders
* `nhyps`  number of leading binders (explicit + implicit + inst)
* `cats`   which "stand-in" module families the transitive closure touches:
           Tests (AlgDB.Tests.*), Twin (AlgDB.Pres.Twin), Bicat (AlgDB.Bicat.*), Warmup (AlgDB.Warmup.*)
* `sorry_roots` the AlgDB declarations with a literal `sorry` that the closure reaches

Design (bounded memory, about ten seconds):
the closure is walked by this script through the type and value of every AlgDB constant
(type and value of defs, theorems, opaques; type of axioms, constructors, recursors; type and
constructors of inductives: the same rule as `Lean.CollectAxioms.collect`). The walk stops at the
AlgDB boundary: for a constant defined outside AlgDB (Lean core, Std, Mathlib, ...) it asks
`Lean.collectAxioms`, which in this toolchain answers from the axiom table stored in that
module's `.olean`. So Mathlib is trusted to the extent its oleans are; AlgDB is not trusted at all.
A self-test then compares every AlgDB constant with `Lean.collectAxioms` and fails if that reports
an axiom this scan missed.
-/
open Lean Elab Command

namespace AlgDBVerify

structure St where
  memo : Std.HashMap Name Nat := {}
  labIdx : Std.HashMap String Nat := {}
  labs : Array String := #[]

def usedOf (ci : ConstantInfo) : Array Name :=
  match ci with
  | .axiomInfo v  => v.type.getUsedConstants
  | .defnInfo v   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo _   => #[]
  | .ctorInfo v   => v.type.getUsedConstants
  | .recInfo v    => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

def labBit (l : String) : StateM St Nat := do
  let s ← get
  match s.labIdx[l]? with
  | some i => return 1 <<< i
  | none =>
    let i := s.labs.size
    set { s with labIdx := s.labIdx.insert l i, labs := s.labs.push l }
    return 1 <<< i

def catOf (mod : Name) : Option String :=
  let s := mod.toString
  if s.startsWith "AlgDB.Tests" then some "cat:Tests"
  else if s == "AlgDB.Pres.Twin" then some "cat:Twin"
  else if s.startsWith "AlgDB.Bicat" then some "cat:Bicat"
  else if s.startsWith "AlgDB.Warmup" then some "cat:Warmup"
  else none

def labsOf (s : St) (bits : Nat) (pre : String) : Array String := Id.run do
  let mut out := #[]
  for i in [0:s.labs.size] do
    if bits.testBit i && s.labs[i]!.startsWith pre then out := out.push ((s.labs[i]!.drop pre.length).toString)
  return out.qsort (· < ·)

def allowed : Array String := #["propext", "Classical.choice", "Quot.sound"]

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .inductInfo _ => "induct"

/-- Strip leading binders; return (count, head constant of the conclusion). -/
def conclHead (e : Expr) : Nat × String := Id.run do
  let mut e := e
  let mut n := 0
  while e.isForall do
    e := e.bindingBody!
    n := n + 1
  let h := match e.getAppFn with
    | .const c _ => c.toString
    | .sort _ => "Sort"
    | .bvar _ => "bvar"
    | _ => "expr"
  return (n, h)

def isUnsafeCI : ConstantInfo → Bool
  | .defnInfo v => v.safety == .unsafe
  | .opaqueInfo v => v.isUnsafe
  | .axiomInfo v => v.isUnsafe
  | .inductInfo v => v.isUnsafe
  | .ctorInfo v => v.isUnsafe
  | .recInfo v => v.isUnsafe
  | _ => false

def isPartialCI : ConstantInfo → Bool
  | .defnInfo v => v.safety == .partial
  | _ => false

end AlgDBVerify

open AlgDBVerify in
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let kenv := env.checked.get
  let some out ← IO.getEnv "ALGDB_VERIFY_OUT" | throwError "set ALGDB_VERIFY_OUT"
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun mi => env.header.moduleNames[mi.toNat]!
  let isAlg (n : Name) : Bool := (modOf n).any (·.getRoot == `AlgDB)
  let t0 ← IO.monoMsNow
  let tick (msg : String) : CommandElabM Unit := do
    let h ← IO.FS.Handle.mk (out ++ ".progress") .append
    h.putStrLn s!"+{((← IO.monoMsNow) - t0) / 1000}s {msg}"
  -- 1. all AlgDB constants and their direct dependencies
  let mut names : Array Name := #[]
  for (n, _) in kenv.constants.map₁.toList do
    if isAlg n then names := names.push n
  tick s!"{names.size} names listed"
  names := names.qsort (fun a b => a.toString < b.toString)
  tick "names sorted"
  let mut deps : Std.HashMap Name (Array Name) := {}
  let mut ext : Std.HashSet Name := {}
  for n in names do
    let some ci := kenv.find? n | throwError "constant {n} vanished"
    let d := usedOf ci
    deps := deps.insert n d
    for c in d do
      unless isAlg c do ext := ext.insert c
  tick s!"{names.size} AlgDB constants, {ext.size} outside constants referenced"
  -- 2. seed the memo with the outside world (toolchain's stored axiom table)
  let mut st : St := {}
  for c in ext.toList do
    let axs ← liftCoreM (collectAxioms c)
    let mut bits := 0
    for a in axs do
      let (b, st') := (labBit s!"ax:{a}").run st
      st := st'; bits := bits ||| b
    st := { st with memo := st.memo.insert c bits }
  tick "outside constants seeded"
  -- 3. post-order DFS inside AlgDB. Inductive types and their constructors refer to each other,
  --    so `opened` breaks cycles; the fixpoint pass below then makes the result exact on them.
  let mut own : Std.HashMap Name Nat := {}
  for n in names do
    let d := deps[n]?.getD #[]
    let mut bits := 0
    let some ci := kenv.find? n | throwError "constant {n} vanished"
    if ci matches .axiomInfo _ then
      let (b, st') := (labBit s!"ax:{n}").run st
      st := st'; bits := bits ||| b
    if d.contains ``sorryAx then
      let (b, st') := (labBit s!"sorry:{n}").run st
      st := st'; bits := bits ||| b
    if let some cat := (modOf n).bind catOf then
      let (b, st') := (labBit cat).run st
      st := st'; bits := bits ||| b
    own := own.insert n bits
  let mut memo := st.memo
  let mut opened : Std.HashSet Name := {}
  for root in names do
    let mut stack : Array (Name × Bool) := #[(root, false)]
    while !stack.isEmpty do
      let (n, expanded) := stack.back!
      stack := stack.pop
      if memo.contains n then continue
      let d := deps[n]?.getD #[]
      if !expanded then
        if opened.contains n then continue
        opened := opened.insert n
        stack := stack.push (n, true)
        for c in d do
          if !memo.contains c && !opened.contains c then stack := stack.push (c, false)
      else
        let mut bits := own[n]?.getD 0
        for c in d do
          bits := bits ||| (memo[c]?.getD 0)
        memo := memo.insert n bits
  let mut passes := 0
  let mut changed := true
  while changed do
    changed := false
    passes := passes + 1
    for n in names do
      let mut bits := memo[n]?.getD 0
      let old := bits
      for c in deps[n]?.getD #[] do
        bits := bits ||| (memo[c]?.getD 0)
      if bits != old then
        memo := memo.insert n bits
        changed := true
  st := { st with memo := memo }
  tick s!"fixpoint passes: {passes}"
  tick "closure done"
  -- 4. report
  let mut lines : Array String := #[]
  let mut nClean := 0
  let mut nSorry := 0
  let mut nOther := 0
  let mut bad := 0
  let mut more := 0
  for n in names do
    let some ci := kenv.find? n | continue
    let bits := st.memo[n]?.getD 0
    let axs := labsOf st bits "ax:"
    let extra := axs.filter (fun a => !allowed.contains a && a != "sorryAx")
    let cls := if !extra.isEmpty then "OTHER" else if axs.contains "sorryAx" then "SORRY" else "CLEAN"
    if cls == "CLEAN" then nClean := nClean + 1
    else if cls == "SORRY" then nSorry := nSorry + 1 else nOther := nOther + 1
    let direct := if (deps[n]?.getD #[]).contains ``sorryAx then "1" else "0"
    let mut flags : Array String := #[]
    if isUnsafeCI ci then flags := flags.push "unsafe"
    if isPartialCI ci then flags := flags.push "partial"
    if (Compiler.getImplementedBy? env n).isSome then flags := flags.push "implemented_by"
    if isExtern env n then flags := flags.push "extern"
    if ci matches .opaqueInfo _ then flags := flags.push "opaque"
    if ci matches .axiomInfo _ then flags := flags.push "axiom"
    let (nh, head) := conclHead ci.type
    if head == "True" then flags := flags.push "trueType"
    let cats := labsOf st bits "cat:"
    let roots := labsOf st bits "sorry:"
    lines := lines.push s!"{n}\t{(modOf n).getD .anonymous}\t{kindOf ci}\t{cls}\t{",".intercalate axs.toList}\t{direct}\t{",".intercalate flags.toList}\t{head}\t{nh}\t{",".intercalate cats.toList}\t{",".intercalate roots.toList}"
    -- self-test against the toolchain's collector, every constant
    let official := (← liftCoreM (collectAxioms n)).map toString |>.qsort (· < ·)
    if official.any (fun a => !axs.contains a) then
      bad := bad + 1
      if bad ≤ 20 then logError m!"MISMATCH {n}: mine={axs} official={official}"
    else if official != axs then
      more := more + 1
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
  logInfo m!"AxiomScan: {names.size} AlgDB constants; CLEAN={nClean} SORRY={nSorry} OTHER={nOther}; {ext.size} outside constants referenced; self-test {names.size} checked against Lean.collectAxioms, {bad} where it reports an axiom this scan missed, {more} where this scan reports more; labels: {st.labs}"
  if bad > 0 then throwError "self-test failed"
