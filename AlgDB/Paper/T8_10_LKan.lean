import AlgDB.Paper.T8_10_Defs
import AlgDB.Paper.R6_11b
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Functor.KanExtension.Dense

/-!
# Theorem 8.10, sub-lemma: a left adjoint out of `R-Inst` is `Lan_y` of its restriction

Sub-lemma of T8.10 (architect: w-arch1). For `L : R-Inst ⥤ 𝒟` a left adjoint, `L` (with the
identity unit) is a left Kan extension of `y ⋙ L` along `y : R̃ᵒᵖ ⥤ R-Inst`.

Hints: `y` is dense (`yInst_isDense`, R6.11b), so `𝟭` is a (pointwise) left Kan extension of
`y` along itself (Mathlib instance in `KanExtension/Dense.lean`); a left adjoint preserves
colimits, hence preserves that pointwise Kan extension (`KanExtension/Preserves.lean`,
e.g. `Functor.LeftExtension.IsPointwiseLeftKanExtension` + `isColimitOfPreserves`); then
transport along `𝟭 ⋙ L = L` and `y.rightUnitor.inv ≫ ... = 𝟙`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- **T8.10 sub-lemma (LKan).** [medium] A left adjoint `L : R-Inst ⥤ 𝒟` is the left Kan
extension of `y ⋙ L` along `y`, with identity unit. -/
theorem T8_10_isLeftKanExtension_of_isLeftAdjoint (R : Schema 𝒯) {𝒟 : Type*} [Category 𝒟]
    (L : Instance R ⥤ 𝒟) [L.IsLeftAdjoint] :
    L.IsLeftKanExtension (𝟙 (yInst R ⋙ L)) := by
  haveI := yInst_isDense R
  have h : (Functor.LeftExtension.mk L (𝟙 (yInst R ⋙ L))).IsPointwiseLeftKanExtension :=
    fun I => IsColimit.ofIsoColimit (isColimitOfPreserves L ((yInst R).denseAt I))
      (Cocone.ext (Iso.refl _) (fun k => by simp))
  exact h.isLeftKanExtension

end AlgDB
