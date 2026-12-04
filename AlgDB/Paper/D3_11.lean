import AlgDB.Paper.S3_8

/-!
# D3.11: the left tensor `M ⊗ N`

Paper `ref/paper.txt` line 1902 (Def 3.11): "Let `M ∈ ℙrof(𝒞, 𝒟)` be a profunctor, and let
`N ∈ Prof×(𝒟, 𝒯)` be an algebraic profunctor. The left tensor of `M` on `N`, denoted
`M ⊗ N ∈ Prof×(𝒞, 𝒯)` is defined by the composition `Λ×_N ∘ M : 𝒞ᵒᵖ → 𝒯-Alg`."

Encoding: a profunctor `M : 𝒞 ⇸ 𝒟` is `𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u` (as `Schema.O`); an algebraic
profunctor `N : 𝒟 ⇸ 𝒯` is `𝒟ᵒᵖ ⥤ 𝒯-Alg` (Lemma 3.9).
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯] {𝒞 : Type u} [SmallCategory 𝒞]
  {𝒟 : Type u} [SmallCategory 𝒟]

/-- The left tensor `M ⊗ N := Λ×_N ∘ M : 𝒞ᵒᵖ → 𝒯-Alg` (paper Def 3.11). -/
noncomputable def leftTensor (M : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u) (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) : 𝒞ᵒᵖ ⥤ Alg 𝒯 :=
  M ⋙ lambdaTimes N

end AlgDB
