import AlgDB.Defs.Instance
import Mathlib.Tactic.TFAE
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Lemma 3.9 (first three conditions)

Lemma 3.9 says that for a profunctor M : 𝒞ᵒᵖ × 𝒯 → Set four conditions are equivalent. First, each functor M(c, –) : 𝒯 → Set, for c ∈ 𝒞, preserves finite products. Second, M, read as 𝒯 → Set^{𝒞ᵒᵖ}, preserves finite products. Third, M, read as 𝒞ᵒᵖ → Set^𝒯, lands in the full subcategory 𝒯-Alg. Fourth, the inclusion i_𝒯 : 𝒯 → M̃ into the collage of M preserves finite products.
(`ref/paper.txt`, lines 1811-1818; the fourth bullet is L3.9b.)

`M` is curried as `𝒞ᵒᵖ ⥤ 𝒯 ⥤ Type u`, as in `Schema.O`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒞 𝒯 : Type u} [SmallCategory 𝒞] [SmallCategory 𝒯]

theorem lemma_3_9a (M : 𝒞ᵒᵖ ⥤ 𝒯 ⥤ Type u) :
    List.TFAE
      [ ∀ c : 𝒞ᵒᵖ, PreservesFiniteProducts (M.obj c),
        PreservesFiniteProducts M.flip,
        ∃ N : 𝒞ᵒᵖ ⥤ Alg 𝒯, Nonempty (N ⋙ (IsAlg 𝒯).ι ≅ M) ] := by
  tfae_have 1 → 2 := by
    intro h
    refine ⟨fun n => preservesLimitsOfShape_of_evaluation M.flip _ fun c => ?_⟩
    haveI := h c
    exact PreservesFiniteProducts.preserves (F := M.obj c) n
  tfae_have 2 → 1 := by
    intro h c
    haveI := h
    exact ⟨fun n => (inferInstance : PreservesLimitsOfShape (Discrete (Fin n))
      (M.flip ⋙ (evaluation 𝒞ᵒᵖ (Type u)).obj c))⟩
  tfae_have 1 → 3 := by
    intro h
    exact ⟨(IsAlg 𝒯).lift M h, ⟨Iso.refl _⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨N, ⟨e⟩⟩ c
    haveI : PreservesFiniteProducts (N.obj c).obj := (N.obj c).property
    exact preservesFiniteProducts_of_iso (F := (N.obj c).obj) (e.app c)
  tfae_finish

end AlgDB
