import AlgDB.Paper.L8_18
import AlgDB.Paper.S8_29
import AlgDB.Paper.X8_a

/-!
# Corollary 8.34: Λ_M and Γ_M through the collage

`ref/paper.txt` lines 5396-5410:

Paper, Cor 8.34, paraphrased: for a bimodule M : R ⇸ S with collage inclusions i_R : R → Col(M) and i_S : S → Col(M), there are isomorphisms Λ_M ≅ Δ_{i_S} ∘ Σ_{i_R} and Γ_M ≅ Δ_{i_R} ∘ Π_{i_S}.

Composition `∘` is applicative (`g ∘ f` = first `f`): `Λ_M = Σ_{i_R} ⋙ Δ_{i_S}` and
`Γ_M = Π_{i_S} ⋙ Δ_{i_R}`. `Σ`, `Π` are the chosen adjoints of `Δ` (`AlgDB.Sigma`, `AlgDB.Pi`,
P7.3/P7.4); `i_R`, `i_S`, `Col(M)` are S8.29's `iR M`, `iS M`, `colSchema M`.
-/

universe u

namespace AlgDB

open CategoryTheory Bimodule

attribute [local instance] instance_hasColimits

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

/-- **Corollary 8.34 (Λ).** `Λ_M ≅ Δ_{i_S} ∘ Σ_{i_R}`. -/
theorem C8_34_lambda (M : Bimodule R S) : Nonempty (M.Lambda ≅ Sigma (iR M) ⋙ delta (iS M)) := by
  have : (delta (iS M)).IsLeftAdjoint := prop_7_3 (iS M)
  let G : R.Collageᵒᵖ ⥤ Instance (colSchema M) := (iR M).collage.op ⋙ yInst (colSchema M)
  let i : M.M ≅ G ⋙ delta (iS M) :=
    (restriction_of_unit M).some ≪≫ (Functor.associator _ _ _).symm
  obtain ⟨α, -, ⟨hP⟩⟩ := sigma_isPointwiseLeftKanExtension (iR M)
  have h1 : (Sigma (iR M)).IsLeftKanExtension (F := G) (L := yInst R) α := hP.isLeftKanExtension
  have h2 : (yInst R).pointwiseLeftKanExtension G ≅ Sigma (iR M) :=
    Functor.leftKanExtensionUnique (F := G) (L := yInst R) _
      ((yInst R).pointwiseLeftKanExtensionUnit G) _ α
  have h3 := (Bimodule.lemma_8_7_2_general (R := R) (S := colSchema M) (T := S) G (delta (iS M))).some
  have hL : M.Lambda.IsLeftKanExtension M.lambdaUnit := M.lambda_isLeftKanExtension
  have h4 : M.Lambda ≅ (yInst R).pointwiseLeftKanExtension (G ⋙ delta (iS M)) :=
    Functor.leftKanExtensionUniqueOfIso M.Lambda M.lambdaUnit i _
      ((yInst R).pointwiseLeftKanExtensionUnit _)
  exact ⟨h4 ≪≫ h3 ≪≫ Functor.isoWhiskerRight h2 _⟩

/-- **Corollary 8.34 (Γ).** `Γ_M ≅ Δ_{i_R} ∘ Π_{i_S}`. -/
theorem C8_34_gamma (M : Bimodule R S) : Nonempty (M.Gamma ≅ Pi (iS M) ⋙ delta (iR M)) := by
  have adj : (Sigma (iR M) ⋙ delta (iS M)) ⊣ (Pi (iS M) ⋙ delta (iR M)) :=
    (adjSigma (iR M)).comp (adjPi (iS M))
  exact ⟨Adjunction.rightAdjointUniq M.lambda_adj_gamma.some
    (adj.ofNatIsoLeft (C8_34_lambda M).some.symm)⟩

end AlgDB
