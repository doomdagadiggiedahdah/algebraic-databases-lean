import AlgDB.Tests.Presented
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Non-triviality: the schema `S` of Example 5.8 and the instance `J` of Example 6.3 / Fig. 4

Typeside: the semantic stand-in `Ty` of `AlgDB/Tests/Typeside.lean` (not the paper's syntactic
`Type`). Entity category `S_e`: written out by hand from the presentation of Example 5.8
(`mgr.mgr = mgr`, `mgr.wrk = wrk`, `sec.wrk = id`); normal forms
`Emp→Emp = {id, mgr, wrk.sec, wrk.sec.mgr}`, `Emp→Dept = {wrk}`, `Dept→Emp = {sec, sec.mgr}`,
`Dept→Dept = {id}`. The observable equation is `e : Emp ⊢ (e.sal ≤ e.mgr.sal) = ⊤`.

`J`'s type algebra: the paper's is `κ[x : Int]/(150 ≤ x = ⊤)` (one labelled null `x`, Hypatia's
salary). DEVIATION: we use its semantic counterpart `Ty({x : ℤ // 150 ≤ x}, -)`: a value of sort
`t` is a function of the unknown `x ≥ 150`. Constants are constant functions; `x` is `Subtype.val`.
-/

namespace AlgDB.Tests.Ex

open CategoryTheory Limits Opposite

/-- Entities of `S`. -/
inductive SOb | emp | dept
  deriving DecidableEq

/-- Morphisms of `S_e` in normal form (`ws = wrk.sec`, `wsm = wrk.sec.mgr`, `secm = sec.mgr`). -/
inductive SHom : SOb → SOb → Type
  | idE : SHom .emp .emp
  | mgr : SHom .emp .emp
  | ws : SHom .emp .emp
  | wsm : SHom .emp .emp
  | wrk : SHom .emp .dept
  | sec : SHom .dept .emp
  | secm : SHom .dept .emp
  | idD : SHom .dept .dept

open SHom in
/-- Composition `f ≫ g` (first `f`), reduced with the path equations of Example 5.8. -/
def SHom.comp : {a b c : SOb} → SHom a b → SHom b c → SHom a c
  | _, _, _, idE, g => g
  | _, _, _, idD, g => g
  | _, _, _, f, idE => f
  | _, _, _, f, idD => f
  | _, _, _, mgr, mgr => mgr | _, _, _, mgr, ws => ws | _, _, _, mgr, wsm => wsm
  | _, _, _, ws, mgr => wsm | _, _, _, ws, ws => ws | _, _, _, ws, wsm => wsm
  | _, _, _, wsm, mgr => wsm | _, _, _, wsm, ws => ws | _, _, _, wsm, wsm => wsm
  | _, _, _, mgr, wrk => wrk | _, _, _, ws, wrk => wrk | _, _, _, wsm, wrk => wrk
  | _, _, _, wrk, sec => ws | _, _, _, wrk, secm => wsm
  | _, _, _, sec, mgr => secm | _, _, _, sec, ws => sec | _, _, _, sec, wsm => secm
  | _, _, _, secm, mgr => secm | _, _, _, secm, ws => sec | _, _, _, secm, wsm => secm
  | _, _, _, sec, wrk => idD | _, _, _, secm, wrk => idD

instance : SmallCategory SOb where
  Hom := SHom
  id | .emp => .idE | .dept => .idD
  comp := SHom.comp
  id_comp := by rintro _ _ f; cases f <;> rfl
  comp_id := by rintro _ _ f; cases f <;> rfl
  assoc := by rintro _ _ _ _ f g h; cases f <;> cases g <;> cases h <;> rfl

/-- Attributes of `S`. -/
inductive SAtt : SOb → Type
  | sal : SAtt .emp
  | last : SAtt .emp
  | name : SAtt .dept

/-- The attribute part of Example 5.8. -/
def S : Pres SOb where
  Att := SAtt
  srt | .sal => .int | .last => .str | .name => .str
  Q
    | .emp, w => @LE.le ℤ _ (w .emp SHom.idE .sal) (w .emp SHom.mgr .sal)
    | .dept, _ => True

/-- Labelled-null space of `J`: Hypatia's unknown salary `x`, with `150 ≤ x`. -/
abbrev Null := {x : ℤ // 150 ≤ x}

/-- `J(wrk)`, `J(mgr)`, `J(sec)` from Fig. 4 (`eᵢ ↦ i-1`, `dᵢ ↦ i-1`). -/
def jwrk : Fin 7 → Fin 3 := ![2, 1, 0, 1, 2, 1, 1]
def jmgr : Fin 7 → Fin 7 := ![0, 3, 2, 3, 0, 6, 6]
def jsec : Fin 3 → Fin 7 := ![2, 5, 4]

/-- Entity part of `J`. -/
def JE : SOb ⥤ Type where
  obj | .emp => Fin 7 | .dept => Fin 3
  map {a b} f := match a, b, f with
    | _, _, .idE => 𝟙 _ | _, _, .idD => 𝟙 _
    | _, _, .mgr => TypeCat.ofHom jmgr
    | _, _, .ws => TypeCat.ofHom (jsec ∘ jwrk)
    | _, _, .wsm => TypeCat.ofHom (jmgr ∘ jsec ∘ jwrk)
    | _, _, .wrk => TypeCat.ofHom jwrk
    | _, _, .sec => TypeCat.ofHom jsec
    | _, _, .secm => TypeCat.ofHom (jmgr ∘ jsec)
  map_id := by rintro (_ | _) <;> rfl
  map_comp := by
    rintro _ _ _ f g; cases f <;> cases g <;> (ext x; revert x; decide +kernel)

/-- Attribute columns of Fig. 4 (`sal` of e7 is the null `x`). -/
def jval : ∀ d (a : S.Att d), JE.obj d → Null → (S.srt a).denote
  | _, .sal, i, x => (![250, 200, 300, 400, 100, 150, x.1] i : ℤ)
  | _, .last, i, _ =>
    (!["Gauss", "Noether", "Einstein", "Turing", "Newton", "Euclid", "Hypatia"] i : String)
  | _, .name, i, _ => (!["HR", "Admin", "IT"] i : String)

/-- **Example 6.3, Fig. 4**: the `S`-instance `J`. -/
def J : Instance S.schema :=
  S.inst JE Null jval (by
    rintro (_ | _) i ⟨x, hx⟩
    · change Fin 7 at i
      change @LE.le ℤ _ (jval .emp .sal i ⟨x, hx⟩) (jval .emp .sal (jmgr i) ⟨x, hx⟩)
      fin_cases i <;> simp [jval, jmgr]; omega
    · trivial)

/-- `J(Emp)` has the 7 rows of Fig. 4. -/
theorem J_emp_card : Nat.card (J.obj.obj (.ent .emp)) = 7 := by
  show Nat.card (Fin 7) = 7; simp

/-- `J(Dept)` has the 3 rows of Fig. 4. -/
theorem J_dept_card : Nat.card (J.obj.obj (.ent .dept)) = 3 := by
  show Nat.card (Fin 3) = 3; simp

/-- Hypatia's salary is a genuine null: not equal to any constant. -/
theorem J_hypatia_sal_nonconst (c : ℤ) :
    J.obj.map (S.schema.attr (S.obs (𝟙 SOb.emp) .sal)) (6 : Fin 7) ≠ TypeCat.ofHom fun _ => c := by
  intro h
  have h1 := types_congr_hom h ⟨150, le_rfl⟩
  have h2 := types_congr_hom h ⟨151, by omega⟩
  change (150 : ℤ) = c at h1
  change (151 : ℤ) = c at h2
  omega

/-- The product condition is not vacuous: the empty functor is not an `S`-instance (it sends the
terminal type `unit` to `∅`). -/
theorem not_isInstance_empty :
    ¬ IsInstance S.schema ((Functor.const _).obj PEmpty) := fun h => by
  have : PreservesFiniteProducts (S.schema.ιT ⋙ (Functor.const _).obj PEmpty) := h
  exact ((isLimitOfHasTerminalOfPreservesLimit
    (S.schema.ιT ⋙ (Functor.const _).obj PEmpty)).from PUnit PUnit.unit).elim

end AlgDB.Tests.Ex
