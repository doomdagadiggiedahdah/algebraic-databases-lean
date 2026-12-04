import AlgDB.Paper.C6_8
import AlgDB.Paper.DB_5
import AlgDB.Paper.R5_3b

/-!
# P8.11, part 1: the initial bimodule (sub-lemmas)

Paper `ref/paper.txt` lines 4326-4335 (proof of Prop 8.11): "The initial object of R Bimod S is
given by the left Kan extension of the Yoneda embedding `Typeᵒᵖ → S-Inst` along the collage
inclusion `Typeᵒᵖ → R̃ᵒᵖ`."

Here: `initial R S` has underlying functor `Lan_{i_Tᵒᵖ} (y ∘ i_Tᵒᵖ)` and `α` the inverse of the
Kan extension unit, which is an iso because `i_T` is fully faithful.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace Bimodule

variable (R S : Schema 𝒯)

/-- `y ∘ i_Tᵒᵖ : Typeᵒᵖ ⥤ S-Inst`, the fixed type part of every bimodule. -/
abbrev typeRep : 𝒯ᵒᵖ ⥤ Instance S := S.ιT.op ⋙ yInst S

/-- **Sub-lemma P8_11_init.unit (easy).** The unit of `Lan_{i_Tᵒᵖ}` at `y ∘ i_Tᵒᵖ` is an iso
(`i_T` is fully faithful; Mathlib has the instance for `L.lanUnit` when `L` is full and
faithful, `Functor/KanExtension/Adjunction.lean`). -/
theorem initUnit_isIso : IsIso ((R.ιT.op.lanUnit).app (typeRep S)) := by
  obtain ⟨ff⟩ := R.ιT_fullyFaithful
  haveI := ff.full
  haveI := ff.faithful
  infer_instance

/-- The initial bimodule `0 := Lan_{i_Tᵒᵖ}(y ∘ i_Tᵒᵖ)`, with `α` inverse to the unit. -/
noncomputable def initial : Bimodule R S :=
  haveI := initUnit_isIso R S
  { M := R.ιT.op.lan.obj (typeRep S)
    α := (asIso ((R.ιT.op.lanUnit).app (typeRep S))).symm }

/-- **Sub-lemma P8_11_init.isInitial (medium).** `initial R S` is initial in `R Bimod S`.
Route: `Functor.homEquivOfIsLeftKanExtension` (or `Functor.lanAdjunction`): a morphism
`initial ⟶ N` is a transformation `Lan G ⟶ N.M`, i.e. `G ⟶ i_Tᵒᵖ ⋙ N.M`; the `comm` condition
forces that transformation to be `N.α.inv`. -/
theorem initial_isInitial : Nonempty (IsInitial (initial R S)) := by
  haveI := initUnit_isIso R S
  let adj := R.ιT.op.lanAdjunction (Instance S)
  -- `comm` for `φ : initial ⟶ N` says exactly `homEquiv φ = N.α.inv`
  have key : ∀ (N : Bimodule R S) (φ : R.ιT.op.lan.obj (typeRep S) ⟶ N.M),
      Functor.whiskerLeft R.ιT.op φ ≫ N.α.hom = inv ((R.ιT.op.lanUnit).app (typeRep S)) ↔
        adj.homEquiv _ _ φ = N.α.inv := by
    intro N φ
    rw [Adjunction.homEquiv_unit, Functor.lanAdjunction_unit]
    change _ ↔ (R.ιT.op.lanUnit).app (typeRep S) ≫ Functor.whiskerLeft R.ιT.op φ = _
    constructor
    · intro h
      rw [← cancel_mono N.α.hom, Category.assoc, h]
      simp
    · intro h
      rw [← cancel_epi ((R.ιT.op.lanUnit).app (typeRep S)), ← Category.assoc, h]
      simp
  refine ⟨IsInitial.ofUniqueHom
    (fun N => ⟨(adj.homEquiv _ _).symm N.α.inv, (key N _).2 (by simp)⟩) ?_⟩
  intro N f
  apply hom_ext
  exact (Equiv.eq_symm_apply _).2 ((key N f.φ).1 f.comm)

end Bimodule

end AlgDB
