import AlgDB.Paper.S2_5
import AlgDB.Paper.S2_2
import AlgDB.Paper.TensorLanFlip

/-!
# S2.5 (paper-faithful additions): tensor of profunctors via Λ

Paper `ref/paper.txt` lines 289-330 (§2.5): "there is a tensor product M ⊙ N : 𝒞 ⇸ ℰ, given by
the coend formula (M ⊙ N)(c, e) = ∫^{d∈𝒟} M(c, d) × N(d, e) ... analogous to matrix multiplication."
Together with §2.2 (`Λ_N` is the left Kan extension of `N` along co-Yoneda), the tensor is
`Λ_N ∘ M` (the dual form uses `Λ′_M`). The locked `S2_5` only gives the unit laws; these add
the link to Λ.
-/

namespace AlgDB.Paper

open CategoryTheory Opposite

universe u

variable {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]

/-- `M ⊙ N ≅ Λ_N ∘ M`: the tensor is `M : 𝒞 → Set^𝒟` followed by `Λ_N : Set^𝒟 → Set^ℰ`. -/
theorem tensor_iso_lambda_paper (M : Prof.{u} C D) (N : Prof.{u} D E) :
    Nonempty (tensor M N ≅ M ⋙ lambdaProf N) :=
  ⟨LanCoyo.bridge M N⟩

/-- Dual form: `(M ⊙ N)ᵀ ≅ Λ′_M ∘ Nᵀ`, with `Nᵀ : ℰ → Set^{𝒟ᵒᵖ}`. -/
theorem tensor_flip_iso_lambda'_aux (M : Prof.{u} C D) (N : Prof.{u} D E) :
    Nonempty ((tensor M N).flip ≅ N.flip ⋙ lambdaProf' M) :=
  ⟨LanCoyo.bridge' M N⟩

/-- `Λ_{M ⊙ N} ≅ Λ_M ⋙ Λ_N` (composition of profunctors is composition of the Λ functors). -/
theorem lambdaProf_tensor_aux (M : Prof.{u} C D) (N : Prof.{u} D E) :
    Nonempty (lambdaProf (tensor M N) ≅ lambdaProf M ⋙ lambdaProf N) := by
  haveI := lambdaProf_preservesColimits N
  exact ⟨(coyoneda : Cᵒᵖ ⥤ C ⥤ Type u).lan.mapIso (LanCoyo.bridge M N) ≪≫
    (LanCoyo.compIso M (lambdaProf N)).symm⟩

end AlgDB.Paper
