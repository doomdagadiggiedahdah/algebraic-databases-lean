import AlgDB.Pres.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# [PRES] the typeside `Type` as a presentation (Example 4.24, Fig. 2)

Paper, Example 4.24 with Fig. 2, l.2154-2236, and Fig. 1 at l.2101-2110 (paraphrased; `ref/paper.txt`). The
multi-sorted algebraic theory Type is given by a finite presentation with base sorts, function symbols and equations,
listed in Fig. 2; Fig. 1 supplies the commutative ring axioms.

`TypeSig`, `TypeEqs` transcribe Fig. 2 literally (with Fig. 1 for "commutative ring"). Readings:
the 52 letters are `Fin 52` (`'a'..'z'` then `'A'..'Z'`); the elided letter families
`(s.'a' eq t.'b') = ¬⊤ … (s.'y' eq t.'z') = ¬⊤` range over all ordered pairs of distinct letters.

**Paper issue (reported, not adapted).** Fig. 2 is inconsistent. The fifth "totally pre-ordered
ring" axiom at `x = 1, y = 0, z = 0` reads `¬((1×0 ≤ 0×0) ∧ (0 ≤ 0)) ∨ (1 ≤ 0) = ⊤`; ring axioms give
`1×0 = 0×0 = 0`, totality and `α ∨ α = α` give `(0 ≤ 0) = ⊤`, so `(1 ≤ 0) = ⊤`, while the last
axiom says `(1 ≤ 0) = ¬⊤ = ⊥`. Hence `⊤ ≈ ⊥` (`TypeEqs_inconsistent`), and the intended model
`(ℤ, Bool, String)` is not a model (`stdInterp_not_sat`; that axiom needs `0 < z`, not `0 ≤ z`).
`stdInterp_sat_drop_cancel` records that this one axiom is the only failure.

* `Term.args0/1/2` : argument tuples for `Term.app` (generic, used by the E5.8 presentation).
* `TypeSig`, `TypeEqs`, `stdInterp`.
-/

namespace AlgDB.Syntax

open CategoryTheory

universe u

section Args

variable {S : Signature.{u}} {Γ : Ctx S}

/-- The empty argument tuple. -/
def Term.args0 : ∀ ⦃s : S.Srt⦄, Var ([] : List S.Srt) s → Term S Γ s :=
  fun _ x => nomatch x

/-- A one-element argument tuple. -/
def Term.args1 {a : S.Srt} (t : Term S Γ a) : ∀ ⦃s : S.Srt⦄, Var [a] s → Term S Γ s
  | _, .zero => t

/-- A two-element argument tuple. -/
def Term.args2 {a b : S.Srt} (t : Term S Γ a) (t' : Term S Γ b) :
    ∀ ⦃s : S.Srt⦄, Var [a, b] s → Term S Γ s
  | _, .zero => t
  | _, .succ .zero => t'

end Args

namespace TypeSide

/-- Base sorts `Int, Bool, Str`. -/
inductive TSort | int | bool | str
  deriving DecidableEq

/-- Function symbols of Fig. 2; `letter i` is the `i`-th of the 52 letters. -/
inductive TSym
  | zero | one | top | bot | eps | letter (i : Fin 52)
  | neg | not | dot | add | mul | and | eq | le | or

/-- The signature of Fig. 2. -/
def TypeSig : Signature.{0} where
  Srt := TSort
  Sym := TSym
  dom
    | .zero | .one | .top | .bot | .eps | .letter _ => []
    | .neg => [.int] | .not => [.bool]
    | .dot => [.str, .str] | .add | .mul => [.int, .int] | .and | .or => [.bool, .bool]
    | .eq => [.str, .str] | .le => [.int, .int]
  cod
    | .zero | .one | .neg | .add | .mul => .int
    | .top | .bot | .not | .and | .eq | .le | .or => .bool
    | .eps | .letter _ | .dot => .str

section Terms

variable {Γ : Ctx TypeSig}

/-- `0` -/ def c0 : Term TypeSig Γ TSort.int := Term.app (S := TypeSig) TSym.zero Term.args0
/-- `1` -/ def c1 : Term TypeSig Γ TSort.int := Term.app (S := TypeSig) TSym.one Term.args0
/-- `⊤` -/ def top : Term TypeSig Γ TSort.bool := Term.app (S := TypeSig) TSym.top Term.args0
/-- `⊥` -/ def bot : Term TypeSig Γ TSort.bool := Term.app (S := TypeSig) TSym.bot Term.args0
/-- `ε` -/ def eps : Term TypeSig Γ TSort.str := Term.app (S := TypeSig) TSym.eps Term.args0
/-- `'c'` -/ def lit (i : Fin 52) : Term TypeSig Γ TSort.str := Term.app (S := TypeSig) (TSym.letter i) Term.args0
/-- `−x` -/ def neg (x : Term TypeSig Γ TSort.int) : Term TypeSig Γ TSort.int :=
  Term.app (S := TypeSig) TSym.neg (Term.args1 x)
/-- `¬α` -/ def not (a : Term TypeSig Γ TSort.bool) : Term TypeSig Γ TSort.bool :=
  Term.app (S := TypeSig) TSym.not (Term.args1 a)
/-- `s.t` -/ def dot (s t : Term TypeSig Γ TSort.str) : Term TypeSig Γ TSort.str :=
  Term.app (S := TypeSig) TSym.dot (Term.args2 s t)
/-- `x + y` -/ def add (x y : Term TypeSig Γ TSort.int) : Term TypeSig Γ TSort.int :=
  Term.app (S := TypeSig) TSym.add (Term.args2 x y)
/-- `x × y` -/ def mul (x y : Term TypeSig Γ TSort.int) : Term TypeSig Γ TSort.int :=
  Term.app (S := TypeSig) TSym.mul (Term.args2 x y)
/-- `α ∧ β` -/ def and (a b : Term TypeSig Γ TSort.bool) : Term TypeSig Γ TSort.bool :=
  Term.app (S := TypeSig) TSym.and (Term.args2 a b)
/-- `α ∨ β` -/ def or (a b : Term TypeSig Γ TSort.bool) : Term TypeSig Γ TSort.bool :=
  Term.app (S := TypeSig) TSym.or (Term.args2 a b)
/-- `s eq t` -/ def eqS (s t : Term TypeSig Γ TSort.str) : Term TypeSig Γ TSort.bool :=
  Term.app (S := TypeSig) TSym.eq (Term.args2 s t)
/-- `x ≤ y` -/ def le (x y : Term TypeSig Γ TSort.int) : Term TypeSig Γ TSort.bool :=
  Term.app (S := TypeSig) TSym.le (Term.args2 x y)

/-- `¬(α ∧ β) ∨ γ` (i.e. `α ∧ β ⇒ γ`). -/
def imp2 (a b c : Term TypeSig Γ TSort.bool) : Term TypeSig Γ TSort.bool := or (not (and a b)) c

end Terms

/-- Variables `v₀, v₁, v₂, v₃` of a context. -/
def v0 {s : TSort} {Γ : List TSort} : Term TypeSig (s :: Γ) s := .var .zero
@[inherit_doc v0] def v1 {s t : TSort} {Γ : List TSort} : Term TypeSig (t :: s :: Γ) s :=
  .var (.succ .zero)
@[inherit_doc v0] def v2 {s t r : TSort} {Γ : List TSort} : Term TypeSig (r :: t :: s :: Γ) s :=
  .var (.succ (.succ .zero))
@[inherit_doc v0] def v3 {s t r q : TSort} {Γ : List TSort} :
    Term TypeSig (q :: r :: t :: s :: Γ) s :=
  .var (.succ (.succ (.succ .zero)))

/-- The equation `Γ ⊢ l = r : s`. -/
def eqn (Γ : Ctx TypeSig) (s : TSort) (l r : Term TypeSig Γ s) : Equation TypeSig := ⟨Γ, s, l, r⟩

open TSort

/-- Boolean algebra (Fig. 2). -/
def boolEqs : List (Equation TypeSig) :=
  [ eqn [bool] bool (or v0 bot) v0,
    eqn [bool] bool (and v0 top) v0,
    eqn [bool, bool] bool (or v0 v1) (or v1 v0),
    eqn [bool, bool] bool (and v0 v1) (and v1 v0),
    eqn [bool] bool (or v0 (not v0)) top,
    eqn [bool] bool (and v0 (not v0)) bot,
    eqn [bool, bool, bool] bool (or v0 (and v1 v2)) (and (or v0 v1) (or v0 v2)),
    eqn [bool, bool, bool] bool (and v0 (or v1 v2)) (or (and v0 v1) (and v0 v2)) ]

/-- Commutative ring (Fig. 1). -/
def ringEqs : List (Equation TypeSig) :=
  [ eqn [int, int, int] int (add (add v0 v1) v2) (add v0 (add v1 v2)),
    eqn [int] int (add v0 c0) v0,
    eqn [int, int] int (add v0 v1) (add v1 v0),
    eqn [int] int (add v0 (neg v0)) c0,
    eqn [int, int, int] int (mul (mul v0 v1) v2) (mul v0 (mul v1 v2)),
    eqn [int] int (mul v0 c1) v0,
    eqn [int, int] int (mul v0 v1) (mul v1 v0),
    eqn [int, int, int] int (mul v0 (add v1 v2)) (add (mul v0 v1) (mul v0 v2)) ]

/-- The fifth "totally pre-ordered ring" axiom (cancellation), the source of the inconsistency. -/
def cancelAx : Equation TypeSig :=
  eqn [int, int, int] bool (imp2 (le (mul v0 v2) (mul v1 v2)) (le c0 v2) (le v0 v1)) top

/-- Totally pre-ordered ring (Fig. 2). -/
def orderEqs : List (Equation TypeSig) :=
  [ eqn [int, int, int] bool (imp2 (le v0 v1) (le v1 v2) (le v0 v2)) top,
    eqn [int, int] bool (or (le v0 v1) (le v1 v0)) top,
    eqn [int, int, int, int] bool (imp2 (le v0 v1) (le v2 v3) (le (add v0 v2) (add v1 v3))) top,
    eqn [int, int, int] bool (imp2 (le v0 v1) (le c0 v2) (le (mul v0 v2) (mul v1 v2))) top,
    cancelAx,
    eqn [] bool (le c1 c0) (not top) ]

/-- Monoid (Fig. 2). -/
def monoidEqs : List (Equation TypeSig) :=
  [ eqn [str] str (dot v0 eps) v0,
    eqn [str, str, str] str (dot (dot v0 v1) v2) (dot v0 (dot v1 v2)),
    eqn [str] str (dot eps v0) v0 ]

/-- Congruence (Fig. 2). -/
def congEqs : List (Equation TypeSig) :=
  [ eqn [str] bool (eqS v0 v0) top,
    eqn [str, str] bool (eqS v0 v1) (eqS v1 v0),
    eqn [str, str, str] bool (imp2 (eqS v0 v1) (eqS v1 v2) (eqS v0 v2)) top,
    eqn [str, str, str, str] bool (imp2 (eqS v0 v1) (eqS v2 v3) (eqS (dot v0 v2) (dot v1 v3))) top ]

/-- Decidable equality, the two cancellation laws (Fig. 2). -/
def decEqs : List (Equation TypeSig) :=
  [ eqn [str, str, str] bool (eqS (dot v0 v2) (dot v1 v2)) (eqS v0 v1),
    eqn [str, str, str] bool (eqS (dot v0 v1) (dot v0 v2)) (eqS v1 v2) ]

/-- `s, t : Str ⊢ (s.'a' eq t.'b') = ¬⊤` and `('a'.s eq 'b'.t) = ¬⊤` for letters `a ≠ b`. -/
def letterEqs : Set (Equation TypeSig) :=
  {e | ∃ i j : Fin 52, i ≠ j ∧
    (e = eqn [str, str] bool (eqS (dot v0 (lit i)) (dot v1 (lit j))) (not top) ∨
     e = eqn [str, str] bool (eqS (dot (lit i) v0) (dot (lit j) v1)) (not top))}

/-- `s : Str ⊢ (s.'a' eq ε) = ¬⊤` and `('a'.s eq ε) = ¬⊤` for every letter. -/
def epsEqs : Set (Equation TypeSig) :=
  {e | ∃ i : Fin 52,
    e = eqn [str] bool (eqS (dot v0 (lit i)) eps) (not top) ∨
    e = eqn [str] bool (eqS (dot (lit i) v0) eps) (not top)}

/-- The equations `E` of Fig. 2. -/
def TypeEqs : Set (Equation TypeSig) :=
  {e | e ∈ boolEqs ++ ringEqs ++ orderEqs ++ monoidEqs ++ congEqs ++ decEqs} ∪ letterEqs ∪ epsEqs

/-- The `i`-th letter: `'a'..'z'`, then `'A'..'Z'`. -/
def letterChar (i : Fin 52) : Char :=
  if i.val < 26 then Char.ofNat ('a'.toNat + i.val) else Char.ofNat ('A'.toNat + (i.val - 26))

/-- The carriers of the intended model. -/
abbrev stdCar : TSort → Type
  | .int => ℤ
  | .bool => Bool
  | .str => String

/-- The intended model `(ℤ, Bool, String)`. -/
def stdInterp : Interp TypeSig where
  car := stdCar
  op
    | .zero, _ => (0 : ℤ)
    | .one, _ => (1 : ℤ)
    | .top, _ => true
    | .bot, _ => false
    | .eps, _ => ("" : String)
    | .letter i, _ => String.singleton (letterChar i)
    | .neg, ρ => -(ρ .zero : ℤ)
    | .not, ρ => !(ρ .zero : Bool)
    | .dot, ρ => (ρ .zero : String) ++ (ρ (.succ .zero) : String)
    | .add, ρ => (ρ .zero : ℤ) + (ρ (.succ .zero) : ℤ)
    | .mul, ρ => (ρ .zero : ℤ) * (ρ (.succ .zero) : ℤ)
    | .and, ρ => (ρ .zero : Bool) && (ρ (.succ .zero) : Bool)
    | .or, ρ => (ρ .zero : Bool) || (ρ (.succ .zero) : Bool)
    | .eq, ρ => decide ((ρ .zero : String) = (ρ (.succ .zero) : String))
    | .le, ρ => decide ((ρ .zero : ℤ) ≤ (ρ (.succ .zero) : ℤ))

/-! Helpers for the closed derivation of `⊤ = ⊥`. -/

theorem subst_or {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (a b : Term TypeSig Θ .bool) :
    (or a b).subst σ = or (a.subst σ) (b.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x with
    | zero => rfl
    | succ x => cases x

theorem subst_and {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (a b : Term TypeSig Θ .bool) :
    (and a b).subst σ = and (a.subst σ) (b.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x with
    | zero => rfl
    | succ x => cases x

theorem subst_add {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (a b : Term TypeSig Θ .int) :
    (add a b).subst σ = add (a.subst σ) (b.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x with
    | zero => rfl
    | succ x => cases x

theorem subst_mul {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (a b : Term TypeSig Θ .int) :
    (mul a b).subst σ = mul (a.subst σ) (b.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x with
    | zero => rfl
    | succ x => cases x

theorem subst_le {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (a b : Term TypeSig Θ .int) :
    (le a b).subst σ = le (a.subst σ) (b.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x with
    | zero => rfl
    | succ x => cases x

theorem subst_not {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (a : Term TypeSig Θ .bool) :
    (not a).subst σ = not (a.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x

theorem subst_neg {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (a : Term TypeSig Θ .int) :
    (neg a).subst σ = neg (a.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x

theorem subst_c0 {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) :
    (c0 : Term TypeSig Θ .int).subst σ = c0 := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x; cases x

theorem subst_c1 {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) :
    (c1 : Term TypeSig Θ .int).subst σ = c1 := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x; cases x

theorem subst_top {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) :
    (top : Term TypeSig Θ .bool).subst σ = top := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x; cases x

theorem subst_bot {Γ Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) :
    (bot : Term TypeSig Θ .bool).subst σ = bot := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x; cases x

theorem subst_v0 {Γ : Ctx TypeSig} {s0 s1 s2 : TSort} {Θ : Ctx TypeSig}
    (σ : CtxHom Θ (s0 :: s1 :: s2 :: Γ)) : (v0 : Term TypeSig (s0 :: s1 :: s2 :: Γ) s0).subst σ = σ Var.zero := rfl
theorem subst_v1 {Γ : Ctx TypeSig} {s0 s1 s2 : TSort} {Θ : Ctx TypeSig}
    (σ : CtxHom Θ (s0 :: s1 :: s2 :: Γ)) : (v1 : Term TypeSig (s0 :: s1 :: s2 :: Γ) s1).subst σ = σ (Var.succ Var.zero) := rfl
theorem subst_v2 {Γ : Ctx TypeSig} {s0 s1 s2 : TSort} {Θ : Ctx TypeSig}
    (σ : CtxHom Θ (s0 :: s1 :: s2 :: Γ)) : (v2 : Term TypeSig (s0 :: s1 :: s2 :: Γ) s2).subst σ = σ (Var.succ (Var.succ Var.zero)) := rfl

/-- One-variable closed substitution. -/
def sub1 {s : TSort} (a : Term TypeSig [] s) : CtxHom ([] : Ctx TypeSig) [s] :=
  fun _ x => match x with | .zero => a
/-- Two-variable closed substitution (`v0 ↦ a`, `v1 ↦ b`). -/
def sub2 {s t : TSort} (a : Term TypeSig [] s) (b : Term TypeSig [] t) :
    CtxHom ([] : Ctx TypeSig) [s, t] :=
  fun _ x => match x with | .zero => a | .succ .zero => b
/-- Three-variable closed substitution. -/
def sub3 {s t r : TSort} (a : Term TypeSig [] s) (b : Term TypeSig [] t) (c : Term TypeSig [] r) :
    CtxHom ([] : Ctx TypeSig) [s, t, r] :=
  fun _ x => match x with | .zero => a | .succ .zero => b | .succ (.succ .zero) => c

macro "sb" : tactic => `(tactic| (simp only [cancelAx, eqn, imp2, subst_or, subst_and, subst_add, subst_mul, subst_le, subst_not, subst_neg, subst_c0, subst_c1, subst_top, subst_bot, subst_v0, subst_v1, subst_v2, sub1, sub2, sub3]; try rfl))

/-- **Paper issue.** Fig. 2 proves `⊤ = ⊥` (cancellation axiom at `x = 1, y = 0, z = 0`). -/
theorem TypeEqs_inconsistent : Provable TypeEqs (top : Term TypeSig [] .bool) bot := by
  have inst : ∀ {e : Equation TypeSig} (_ : e ∈ TypeEqs) (σ : CtxHom [] e.ctx)
      {l r : Term TypeSig [] e.srt}, e.lhs.subst σ = l → e.rhs.subst σ = r →
      Provable TypeEqs l r := by
    intro e he σ l r hl hr
    subst hl; subst hr
    exact Provable.subst (Provable.ax e he) σ
  have tr := @Provable.trans TypeSig TypeEqs
  have sy := @Provable.symm TypeSig TypeEqs
  have rf := @Provable.refl TypeSig TypeEqs
  have c_or : ∀ {a a' b b' : Term TypeSig [] .bool}, Provable TypeEqs a a' →
      Provable TypeEqs b b' → Provable TypeEqs (or a b) (or a' b') := fun h1 h2 => by
    refine Provable.congr (S := TypeSig) TSym.or ?_
    intro _ x
    match x with
    | .zero => exact h1
    | .succ .zero => exact h2
  have c_and : ∀ {a a' b b' : Term TypeSig [] .bool}, Provable TypeEqs a a' →
      Provable TypeEqs b b' → Provable TypeEqs (and a b) (and a' b') := fun h1 h2 => by
    refine Provable.congr (S := TypeSig) TSym.and ?_
    intro _ x
    match x with
    | .zero => exact h1
    | .succ .zero => exact h2
  have c_not : ∀ {a a' : Term TypeSig [] .bool}, Provable TypeEqs a a' →
      Provable TypeEqs (not a) (not a') := fun h1 => by
    refine Provable.congr (S := TypeSig) TSym.not ?_
    intro _ x
    match x with
    | .zero => exact h1
  have c_le : ∀ {a a' b b' : Term TypeSig [] .int}, Provable TypeEqs a a' →
      Provable TypeEqs b b' → Provable TypeEqs (le a b) (le a' b') := fun h1 h2 => by
    refine Provable.congr (S := TypeSig) TSym.le ?_
    intro _ x
    match x with
    | .zero => exact h1
    | .succ .zero => exact h2
  have c_mul : ∀ {a a' b b' : Term TypeSig [] .int}, Provable TypeEqs a a' →
      Provable TypeEqs b b' → Provable TypeEqs (mul a b) (mul a' b') := fun h1 h2 => by
    refine Provable.congr (S := TypeSig) TSym.mul ?_
    intro _ x
    match x with
    | .zero => exact h1
    | .succ .zero => exact h2
  have c_add : ∀ {a a' b b' : Term TypeSig [] .int}, Provable TypeEqs a a' →
      Provable TypeEqs b b' → Provable TypeEqs (add a b) (add a' b') := fun h1 h2 => by
    refine Provable.congr (S := TypeSig) TSym.add ?_
    intro _ x
    match x with
    | .zero => exact h1
    | .succ .zero => exact h2
  -- Boolean algebra facts
  have or_bot : ∀ a : Term TypeSig [] .bool, Provable TypeEqs (or a bot) a := fun a =>
    inst (e := eqn [bool] bool (or v0 bot) v0) (by simp [TypeEqs, boolEqs]) (sub1 a) (by sb) (by sb)
  have and_top : ∀ a : Term TypeSig [] .bool, Provable TypeEqs (and a top) a := fun a =>
    inst (e := eqn [bool] bool (and v0 top) v0) (by simp [TypeEqs, boolEqs]) (sub1 a) (by sb) (by sb)
  have or_comm : ∀ a b : Term TypeSig [] .bool, Provable TypeEqs (or a b) (or b a) := fun a b =>
    inst (e := eqn [bool, bool] bool (or v0 v1) (or v1 v0)) (by simp [TypeEqs, boolEqs]) (sub2 a b) (by sb) (by sb)
  have and_comm : ∀ a b : Term TypeSig [] .bool, Provable TypeEqs (and a b) (and b a) := fun a b =>
    inst (e := eqn [bool, bool] bool (and v0 v1) (and v1 v0)) (by simp [TypeEqs, boolEqs]) (sub2 a b) (by sb) (by sb)
  have or_not : ∀ a : Term TypeSig [] .bool, Provable TypeEqs (or a (not a)) top := fun a =>
    inst (e := eqn [bool] bool (or v0 (not v0)) top) (by simp [TypeEqs, boolEqs]) (sub1 a) (by sb) (by sb)
  have and_not : ∀ a : Term TypeSig [] .bool, Provable TypeEqs (and a (not a)) bot := fun a =>
    inst (e := eqn [bool] bool (and v0 (not v0)) bot) (by simp [TypeEqs, boolEqs]) (sub1 a) (by sb) (by sb)
  have dist_or : ∀ a b c : Term TypeSig [] .bool,
      Provable TypeEqs (or a (and b c)) (and (or a b) (or a c)) := fun a b c =>
    inst (e := eqn [bool, bool, bool] bool (or v0 (and v1 v2)) (and (or v0 v1) (or v0 v2)))
      (by simp [TypeEqs, boolEqs]) (sub3 a b c) (by sb) (by sb)
  have idem_or : ∀ a : Term TypeSig [] .bool, Provable TypeEqs (or a a) a := fun a =>
    tr (sy (and_top _)) (tr (c_and (rf _) (sy (or_not a))) (tr (sy (dist_or a a (not a)))
      (tr (c_or (rf a) (and_not a)) (or_bot a))))
  have not_top : Provable TypeEqs (not top : Term TypeSig [] .bool) bot :=
    tr (sy (and_top (not top))) (tr (and_comm _ _) (and_not top))
  -- ring facts
  have add_zero : ∀ a : Term TypeSig [] .int, Provable TypeEqs (add a c0) a := fun a =>
    inst (e := eqn [int] int (add v0 c0) v0) (by simp [TypeEqs, ringEqs, orderEqs]) (sub1 a) (by sb) (by sb)
  have add_neg : ∀ a : Term TypeSig [] .int, Provable TypeEqs (add a (neg a)) c0 := fun a =>
    inst (e := eqn [int] int (add v0 (neg v0)) c0) (by simp [TypeEqs, ringEqs, orderEqs]) (sub1 a) (by sb) (by sb)
  have add_assoc : ∀ a b c : Term TypeSig [] .int,
      Provable TypeEqs (add (add a b) c) (add a (add b c)) := fun a b c =>
    inst (e := eqn [int, int, int] int (add (add v0 v1) v2) (add v0 (add v1 v2)))
      (by simp [TypeEqs, ringEqs, orderEqs]) (sub3 a b c) (by sb) (by sb)
  have mul_dist : ∀ a b c : Term TypeSig [] .int,
      Provable TypeEqs (mul a (add b c)) (add (mul a b) (mul a c)) := fun a b c =>
    inst (e := eqn [int, int, int] int (mul v0 (add v1 v2)) (add (mul v0 v1) (mul v0 v2)))
      (by simp [TypeEqs, ringEqs, orderEqs]) (sub3 a b c) (by sb) (by sb)
  have mul_zero : ∀ t : Term TypeSig [] .int, Provable TypeEqs (mul t c0) c0 := fun t => by
    have hm : Provable TypeEqs (mul t c0) (add (mul t c0) (mul t c0)) :=
      tr (c_mul (rf t) (sy (add_zero c0))) (mul_dist t c0 c0)
    exact tr (sy (add_zero _)) (tr (c_add (rf _) (sy (add_neg (mul t c0))))
      (tr (sy (add_assoc _ _ _)) (tr (c_add (sy hm) (rf _)) (add_neg _))))
  -- order facts
  have total00 : Provable TypeEqs (or (le c0 c0) (le c0 c0)) top :=
    inst (e := eqn [int, int] bool (or (le v0 v1) (le v1 v0)) top)
      (by simp [TypeEqs, orderEqs]) (sub2 c0 c0) (by sb) (by sb)
  have le00 : Provable TypeEqs (le c0 c0) top := tr (sy (idem_or _)) total00
  have ax5 : Provable TypeEqs
      (or (not (and (le (mul c1 c0) (mul c0 c0)) (le c0 c0))) (le c1 c0)) top :=
    inst (e := cancelAx) (by simp [TypeEqs, orderEqs]) (sub3 c1 c0 c0) (by sb) (by sb)
  have ax6 : Provable TypeEqs (le c1 c0) (not top) :=
    Provable.ax (eqn [] bool (le c1 c0) (not top)) (by simp [TypeEqs, orderEqs])
  have A : Provable TypeEqs (le (mul c1 c0) (mul c0 c0)) top := tr (c_le (mul_zero c1) (mul_zero c0)) le00
  have B : Provable TypeEqs (and (le (mul c1 c0) (mul c0 c0)) (le c0 c0)) top :=
    tr (c_and A le00) (and_top top)
  have C : Provable TypeEqs (not (and (le (mul c1 c0) (mul c0 c0)) (le c0 c0))) bot :=
    tr (c_not B) not_top
  have D : Provable TypeEqs (or bot (le c1 c0)) (le c1 c0) :=
    tr (or_comm _ _) (or_bot _)
  have HX : Provable TypeEqs (le c1 c0) top :=
    tr (sy D) (tr (sy (c_or C (rf _))) ax5)
  exact tr (sy HX) (tr ax6 not_top)

/-! Evaluation lemmas for the intended model. -/

section Eval
variable {Γ : Ctx TypeSig}

/-- Evaluation in `stdInterp` at sort `Int`, with the carrier exposed as `ℤ`. -/
abbrev evI (ρ : Env stdInterp.car Γ) (t : Term TypeSig Γ .int) : ℤ := Term.eval stdInterp ρ t
/-- Evaluation in `stdInterp` at sort `Bool`. -/
abbrev evB (ρ : Env stdInterp.car Γ) (t : Term TypeSig Γ .bool) : Bool := Term.eval stdInterp ρ t
/-- Evaluation in `stdInterp` at sort `Str`. -/
abbrev evS (ρ : Env stdInterp.car Γ) (t : Term TypeSig Γ .str) : String := Term.eval stdInterp ρ t

variable (ρ : Env stdInterp.car Γ)

theorem ev_or (a b : Term TypeSig Γ .bool) : evB ρ (or a b) = (evB ρ a || evB ρ b) := rfl
theorem ev_and (a b : Term TypeSig Γ .bool) : evB ρ (and a b) = (evB ρ a && evB ρ b) := rfl
theorem ev_not (a : Term TypeSig Γ .bool) : evB ρ (not a) = !(evB ρ a) := rfl
theorem ev_add (a b : Term TypeSig Γ .int) : evI ρ (add a b) = evI ρ a + evI ρ b := rfl
theorem ev_mul (a b : Term TypeSig Γ .int) : evI ρ (mul a b) = evI ρ a * evI ρ b := rfl
theorem ev_neg (a : Term TypeSig Γ .int) : evI ρ (neg a) = -(evI ρ a) := rfl
theorem ev_le (a b : Term TypeSig Γ .int) : evB ρ (le a b) = decide (evI ρ a ≤ evI ρ b) := rfl
theorem ev_eqS (a b : Term TypeSig Γ .str) : evB ρ (eqS a b) = decide (evS ρ a = evS ρ b) := rfl
theorem ev_dot (a b : Term TypeSig Γ .str) : evS ρ (dot a b) = evS ρ a ++ evS ρ b := rfl
theorem ev_c0 : evI ρ (c0 : Term TypeSig Γ .int) = 0 := rfl
theorem ev_c1 : evI ρ (c1 : Term TypeSig Γ .int) = 1 := rfl
theorem ev_top : evB ρ (top : Term TypeSig Γ .bool) = true := rfl
theorem ev_bot : evB ρ (bot : Term TypeSig Γ .bool) = false := rfl
theorem ev_eps : evS ρ (eps : Term TypeSig Γ .str) = "" := rfl
theorem ev_lit (i : Fin 52) : evS ρ (lit i : Term TypeSig Γ .str) = String.singleton (letterChar i) := rfl
theorem ev_or_t (a b : Term TypeSig Γ .bool) :
    evB ρ (or a b) = true ↔ (evB ρ a = true ∨ evB ρ b = true) := by simp [ev_or]
theorem ev_and_t (a b : Term TypeSig Γ .bool) :
    evB ρ (and a b) = true ↔ (evB ρ a = true ∧ evB ρ b = true) := by simp [ev_and]
theorem ev_not_t (a : Term TypeSig Γ .bool) :
    evB ρ (not a) = true ↔ ¬ (evB ρ a = true) := by simp [ev_not]
theorem ev_le_t (a b : Term TypeSig Γ .int) : evB ρ (le a b) = true ↔ evI ρ a ≤ evI ρ b := by
  simp [ev_le]
theorem ev_eqS_t (a b : Term TypeSig Γ .str) : evB ρ (eqS a b) = true ↔ evS ρ a = evS ρ b := by
  simp [ev_eqS]
theorem ev_top_t : evB ρ (top : Term TypeSig Γ .bool) = true ↔ True := by simp [ev_top]
end Eval

theorem sat_boolEqs : ∀ e ∈ boolEqs, ∀ ρ : Env stdInterp.car e.ctx,
    e.lhs.eval stdInterp ρ = e.rhs.eval stdInterp ρ := by
  intro e he
  simp only [boolEqs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [eqn]
    intro ρ
    change evB ρ _ = evB ρ _
    simp only [ev_or, ev_and, ev_not, ev_top, ev_bot]
    try generalize evB ρ v0 = a
    try generalize evB ρ v1 = b
    try generalize evB ρ v2 = c
    try revert c
    try revert b
    revert a
    decide

theorem sat_ringEqs : ∀ e ∈ ringEqs, ∀ ρ : Env stdInterp.car e.ctx,
    e.lhs.eval stdInterp ρ = e.rhs.eval stdInterp ρ := by
  intro e he
  simp only [ringEqs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [eqn]
    intro ρ
    change evI ρ _ = evI ρ _
    simp only [ev_add, ev_mul, ev_neg, ev_c0, ev_c1]
    try generalize evI ρ v0 = a
    try generalize evI ρ v1 = b
    try generalize evI ρ v2 = c
    ring

theorem sat_orderEqs : ∀ e ∈ orderEqs, e ≠ cancelAx → ∀ ρ : Env stdInterp.car e.ctx,
    e.lhs.eval stdInterp ρ = e.rhs.eval stdInterp ρ := by
  intro e he hne
  simp only [orderEqs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  rotate_left 4
  · exact absurd rfl hne
  all_goals
    dsimp only [eqn]
    intro ρ
    first
    | rfl
    | (change evB ρ _ = evB ρ _
       rw [Bool.eq_iff_iff]
       simp only [imp2, ev_or_t, ev_and_t, ev_not_t, ev_le_t, ev_top_t, ev_add, ev_mul, ev_c0]
       try generalize evI ρ v0 = a
       try generalize evI ρ v1 = b
       try generalize evI ρ v2 = c
       try generalize evI ρ v3 = d
       rw [iff_true]
       first
       | omega
       | (rcases em (a ≤ b ∧ 0 ≤ c) with h | h
          · exact Or.inr (mul_le_mul_of_nonneg_right h.1 h.2)
          · exact Or.inl h))

theorem sat_monoidEqs : ∀ e ∈ monoidEqs, ∀ ρ : Env stdInterp.car e.ctx,
    e.lhs.eval stdInterp ρ = e.rhs.eval stdInterp ρ := by
  intro e he
  simp only [monoidEqs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
  · dsimp only [eqn]
    intro ρ
    change evS ρ _ = evS ρ _
    simp only [ev_dot, ev_eps]
    try generalize evS ρ v0 = a
    try generalize evS ρ v1 = b
    try generalize evS ρ v2 = c
    simp [String.append_assoc]

theorem sat_congEqs : ∀ e ∈ congEqs, ∀ ρ : Env stdInterp.car e.ctx,
    e.lhs.eval stdInterp ρ = e.rhs.eval stdInterp ρ := by
  intro e he
  simp only [congEqs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
  · dsimp only [eqn]
    intro ρ
    change evB ρ _ = evB ρ _
    rw [Bool.eq_iff_iff]
    simp only [imp2, ev_or_t, ev_and_t, ev_not_t, ev_eqS_t, ev_top_t, ev_dot]
    try generalize evS ρ v0 = a
    try generalize evS ρ v1 = b
    try generalize evS ρ v2 = c
    try generalize evS ρ v3 = d
    all_goals
      first
      | exact ⟨fun h => h.symm, fun h => h.symm⟩
      | (refine iff_true_intro ?_
         first
         | (rcases em (a = b ∧ b = c) with h | h
            · exact Or.inr (h.1.trans h.2)
            · exact Or.inl h)
         | (rcases em (a = b ∧ c = d) with ⟨h1, h2⟩ | h
            · subst h1; subst h2; exact Or.inr rfl
            · exact Or.inl h))

theorem sat_decEqs : ∀ e ∈ decEqs, ∀ ρ : Env stdInterp.car e.ctx,
    e.lhs.eval stdInterp ρ = e.rhs.eval stdInterp ρ := by
  intro e he
  simp only [decEqs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
  · dsimp only [eqn]
    intro ρ
    change evB ρ _ = evB ρ _
    rw [Bool.eq_iff_iff]
    simp only [ev_eqS_t, ev_dot]
    try generalize evS ρ v0 = a
    try generalize evS ρ v1 = b
    try generalize evS ρ v2 = c
    simp

theorem letterChar_inj : ∀ i j : Fin 52, i ≠ j → letterChar i ≠ letterChar j := by
  unfold letterChar
  decide +kernel

theorem sat_letterEqs : ∀ e ∈ letterEqs, ∀ ρ : Env stdInterp.car e.ctx,
    e.lhs.eval stdInterp ρ = e.rhs.eval stdInterp ρ := by
  intro e he
  obtain ⟨i, j, hij, rfl | rfl⟩ := he <;>
  · dsimp only [eqn]
    intro ρ
    change evB ρ _ = evB ρ _
    simp only [ev_eqS, ev_dot, ev_lit, ev_not, ev_top]
    try generalize evS ρ v0 = a
    try generalize evS ρ v1 = b
    have hc := letterChar_inj i j hij
    simp [hc]
    all_goals
      intro h
      have := congrArg String.toList h
      simp at this
      exact hc (by tauto)

theorem sat_epsEqs : ∀ e ∈ epsEqs, ∀ ρ : Env stdInterp.car e.ctx,
    e.lhs.eval stdInterp ρ = e.rhs.eval stdInterp ρ := by
  intro e he
  obtain ⟨i, rfl | rfl⟩ := he <;>
  · dsimp only [eqn]
    intro ρ
    change evB ρ _ = evB ρ _
    simp only [ev_eqS, ev_dot, ev_lit, ev_eps, ev_not, ev_top]
    try generalize evS ρ v0 = a
    simp
    all_goals
      intro h
      have := congrArg String.length h
      simp at this

/-- **Paper issue.** The intended model `(ℤ, Bool, String)` violates `cancelAx`. -/
theorem stdInterp_not_sat : ¬ stdInterp.Sat TypeEqs := by
  intro h
  have hmem : cancelAx ∈ TypeEqs := by simp [TypeEqs, orderEqs]
  -- `x = 1, y = 0, z = 0`
  let ρ : Env stdInterp.car cancelAx.ctx := fun _ x => by
    match x with
    | .zero => exact (1 : ℤ)
    | .succ .zero => exact (0 : ℤ)
    | .succ (.succ .zero) => exact (0 : ℤ)
  have := h cancelAx hmem ρ
  have h2 : (false : Bool) = true := this
  exact absurd h2 (by decide)

/-- All other equations of Fig. 2 hold in `(ℤ, Bool, String)`. -/
theorem stdInterp_sat_drop_cancel : stdInterp.Sat (TypeEqs \ {cancelAx}) := by
  intro e he ρ
  obtain ⟨he, hne⟩ := he
  have hne : e ≠ cancelAx := fun h => hne h
  simp only [TypeEqs, Set.mem_union, Set.mem_setOf_eq, List.mem_append] at he
  rcases he with ((((((hb | hr) | ho) | hm) | hc) | hd) | hl) | he
  · exact sat_boolEqs e hb ρ
  · exact sat_ringEqs e hr ρ
  · exact sat_orderEqs e ho hne ρ
  · exact sat_monoidEqs e hm ρ
  · exact sat_congEqs e hc ρ
  · exact sat_decEqs e hd ρ
  · exact sat_letterEqs e hl ρ
  · exact sat_epsEqs e he ρ

/-- **Erratum (candidate fix).** The cancellation axiom with a *strict* premise
`(x×z ≤ y×z) ∧ (0 ≤ z) ∧ ¬(z ≤ 0) ⇒ (x ≤ y)`, i.e. `0 < z`. -/
def cancelAxStrict : Equation TypeSig :=
  eqn [int, int, int] bool
    (or (not (and (and (le (mul v0 v2) (mul v1 v2)) (le c0 v2)) (not (le v2 c0)))) (le v0 v1)) top

/-- **Erratum.** Fig. 2 with the cancellation axiom replaced by its strict-premise form. -/
def TypeEqs_strict_paper : Set (Equation TypeSig) :=
  (TypeEqs \ {cancelAx}) ∪ {cancelAxStrict}

/-- **Erratum.** The intended model `(ℤ, Bool, String)` satisfies the corrected Fig. 2. -/
theorem stdInterp_sat_strict_paper : stdInterp.Sat TypeEqs_strict_paper := by
  intro e he
  rcases he with he | he
  · exact stdInterp_sat_drop_cancel e he
  · rw [Set.mem_singleton_iff] at he
    subst he
    dsimp only [cancelAxStrict, eqn]
    intro ρ
    change evB ρ _ = evB ρ _
    rw [Bool.eq_iff_iff]
    simp only [ev_or_t, ev_and_t, ev_not_t, ev_le_t, ev_top_t, ev_mul, ev_c0]
    generalize evI ρ v0 = a
    generalize evI ρ v1 = b
    generalize evI ρ v2 = c
    refine iff_true_intro ?_
    rcases le_or_gt a b with h | h
    · exact Or.inr h
    · refine Or.inl ?_
      rintro ⟨⟨h1, h2⟩, h3⟩
      have hc : 0 < c := lt_of_le_of_ne h2 (fun e => h3 (e ▸ le_refl _))
      nlinarith

end TypeSide

end AlgDB.Syntax
