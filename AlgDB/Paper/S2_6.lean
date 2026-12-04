import AlgDB.Paper.S2_1
import Mathlib.CategoryTheory.Profunctor.Bicategory

/-!
# Definition S2.6: the bicategory `Prof`

Mathlib's `ProfCat` has categories as objects and Mathlib profunctors as 1-cells. The paper's
`Prof` has `𝒞 ⇸ 𝒟` (curried `Prof C D`) as hom-categories; under the bridge of S2.1 these are
the hom-categories of `ProfCat` between the opposites.
-/

namespace AlgDB.Paper

open CategoryTheory Opposite Bicategory

universe u

variable (C D : Type u) [SmallCategory C] [SmallCategory D]

/-- **S2.6**: the hom-category `𝒞 ⇸ 𝒟` of the paper is the hom-category
`ProfCat(𝒞ᵒᵖ, 𝒟ᵒᵖ)`. -/
theorem S2_6 : Nonempty (Prof.{u} C D ≌ (ProfCat.of Cᵒᵖ ⟶ ProfCat.of Dᵒᵖ)) := by
  exact ⟨profEquiv C D⟩

end AlgDB.Paper
