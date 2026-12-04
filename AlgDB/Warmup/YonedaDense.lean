import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Theorem 3.5(i): the Yoneda embedding `y : 𝒯ᵒᵖ → 𝒯-Alg` is dense

Schultz–Spivak–Vasilakopoulou–Wisnesky, *Algebraic Databases* (arXiv 1602.03501v3), §3.

Paper, Definitions and results 3.3-3.5 (paraphrased; arXiv 1602.03501v3, §3). An algebra of an algebraic
theory 𝒯 is a finite-product-preserving functor 𝒯 → Set, and 𝒯-Alg is the full subcategory of [𝒯, Set] on these.
Example 3.4: each representable 𝒯(t, −) preserves finite products, so the Yoneda embedding 𝒯ᵒᵖ → [𝒯, Set] factors
through 𝒯-Alg. Theorem 3.5: for any algebraic theory 𝒯, the Yoneda embedding 𝒯ᵒᵖ → 𝒯-Alg is dense.

Here an algebraic theory is modelled by a category `𝒯` with finite products (the paper's extra
structure, a strict monoidal structure free on a set of base sorts, plays no role in density).
In Mathlib, `y : 𝒯ᵒᵖ ⥤ (𝒯 ⥤ Type v)` is `coyoneda`, and Mathlib already proves
`coyoneda.IsDense` (`Mathlib/CategoryTheory/Functor/KanExtension/DenseAtCoyoneda.lean`).

What Mathlib did not have: density passes to the corestriction through a full subcategory
containing the image. We prove that (`isDense_of_comp_fullyFaithful`) and deduce the paper's
statement for `𝒯-Alg := ObjectProperty.FullSubcategory (PreservesFiniteProducts ·)`.
-/

universe v u v₁ v₂ v₃ u₁ u₂ u₃

namespace AlgDB.Warmup.YonedaDense

open CategoryTheory Limits

section Corestriction

variable {A : Type u₁} [Category.{v₁} A] {D : Type u₂} [Category.{v₂} D]
  {C : Type u₃} [Category.{v₃} C]

/-- If `G ⋙ ι` is dense at `ι.obj Y` and `ι` is fully faithful, then `G` is dense at `Y`. -/
noncomputable def denseAtOfCompFullyFaithful (G : A ⥤ D) (ι : D ⥤ C) [ι.Full] [ι.Faithful]
    (Y : D) (h : (G ⋙ ι).DenseAt (ι.obj Y)) : G.DenseAt Y :=
  isColimitOfReflects ι
    (IsColimit.ofIsoColimit (h.whiskerEquivalence (CostructuredArrow.post G ι Y).asEquivalence)
      (Cocone.ext (Iso.refl _)))

/-- Density passes to the corestriction through a fully faithful functor. -/
theorem isDense_of_comp_fullyFaithful (G : A ⥤ D) (ι : D ⥤ C) [ι.Full] [ι.Faithful]
    [(G ⋙ ι).IsDense] : G.IsDense where
  isDenseAt Y := ⟨denseAtOfCompFullyFaithful G ι Y ((G ⋙ ι).denseAt (ι.obj Y))⟩

end Corestriction

variable (𝒯 : Type u) [Category.{v} 𝒯]

/-- `𝒯-Alg`: the full subcategory of `𝒯 ⥤ Type v` on the finite-product-preserving functors. -/
def algProp : ObjectProperty (𝒯 ⥤ Type v) := fun M => PreservesFiniteProducts M

/-- `𝒯-Alg` (Definition 3.3). -/
abbrev Alg := (algProp 𝒯).FullSubcategory

/-- Example 3.4: representables `𝒯(t, −)` preserve finite products. -/
theorem coyoneda_obj_mem (t : 𝒯ᵒᵖ) : algProp 𝒯 (coyoneda.obj t) :=
  ⟨fun _ => inferInstance⟩

/-- The Yoneda embedding `y : 𝒯ᵒᵖ ⥤ 𝒯-Alg` (Example 3.4). -/
abbrev yAlg : 𝒯ᵒᵖ ⥤ Alg 𝒯 := (algProp 𝒯).lift coyoneda (coyoneda_obj_mem 𝒯)

/-- Theorem 3.5(i), in `[𝒯, Set]`: this is Mathlib's `coyoneda.IsDense`. -/
theorem yoneda_dense_functorCategory : (coyoneda : 𝒯ᵒᵖ ⥤ 𝒯 ⥤ Type v).IsDense :=
  inferInstance

/-- **Theorem 3.5(i)** (arXiv 1602.03501v3, paraphrased): for any algebraic theory 𝒯, the Yoneda embedding
𝒯ᵒᵖ → 𝒯-Alg is dense.

`𝒯` is any category with finite products standing in for an algebraic theory (the hypothesis
is not actually needed for density). -/
theorem yoneda_dense [HasFiniteProducts 𝒯] : (yAlg 𝒯).IsDense :=
  haveI : (yAlg 𝒯 ⋙ (algProp 𝒯).ι).IsDense := (inferInstance : (coyoneda (C := 𝒯)).IsDense)
  isDense_of_comp_fullyFaithful (yAlg 𝒯) (algProp 𝒯).ι

end AlgDB.Warmup.YonedaDense
