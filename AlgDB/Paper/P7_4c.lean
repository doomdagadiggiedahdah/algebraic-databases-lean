import AlgDB.Paper.P7_4b
import AlgDB.Paper.R6_11b

/-!
# P7.4c: Σ_F is the left Kan extension of `y ∘ F̃ᵒᵖ` along `y`

Paper `ref/paper.txt` line 3518 ff. (Prop 7.4, second part, formula (31)):
"Σ_F(I) ≅ ∫^{s∈S̃} I(s) · y(F̃s) [...] In other words, Σ_F is the left Kan extension of
`y ∘ F̃ᵒᵖ` along `y`."

Formal form: there is a natural *isomorphism* `α : y_T ∘ F̃ᵒᵖ ⟶ Σ_F ∘ y_S` (square (32), P7.4b)
exhibiting `Σ_F` as a *pointwise* left Kan extension of `y_T ∘ F̃ᵒᵖ` along `y_S`; pointwise means
`Σ_F(I)` is the colimit over the category of elements `(y_S ↓ I)`, the coend (31).
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- **Proposition 7.4 (formula (31)).** `Σ_F` is a pointwise left Kan extension of
`y_T ∘ F̃ᵒᵖ` along `y_S`, via an isomorphism `α`. -/
theorem sigma_isPointwiseLeftKanExtension (F : SchemaMapping S T) :
    ∃ α : F.collage.op ⋙ yInst T ⟶ yInst S ⋙ Sigma F, IsIso α ∧
      Nonempty ((Functor.LeftExtension.mk (Sigma F) α).IsPointwiseLeftKanExtension) := by
  obtain ⟨e⟩ := sigma_yInst F
  refine ⟨e.inv, inferInstance, ⟨fun I => ?_⟩⟩
  have := yInst_isDense (S := S)
  have : (Sigma F).IsLeftAdjoint := (adjSigma F).isLeftAdjoint
  have hc := isColimitOfPreserves (Sigma F) ((yInst S).denseAt I)
  exact (IsColimit.precomposeHomEquiv
    (Functor.isoWhiskerLeft (CostructuredArrow.proj (yInst S) I) e.symm) _).symm hc

end AlgDB
