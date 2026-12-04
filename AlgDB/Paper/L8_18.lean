import AlgDB.Paper.R8_15d
import AlgDB.Paper.P8_6
import AlgDB.Paper.L8_7
import Mathlib.CategoryTheory.Adjunction.Unique
import AlgDB.Paper.P7_4c
import AlgDB.Paper.X7_a

/-!
# Lemma 8.18: Σ, Δ, Π via the companion and conjoint bimodules

`ref/paper.txt` lines 4688-4727:

Lemma 8.18. For any schema mapping F there are isomorphisms and adjunctions, forming the chain (Σ_F ≅ Λ_F̂) ⊣ (Δ_F ≅ Γ_F̂ ≅ Λ_F̌) ⊣ (Π_F ≅ Γ_F̌). The adjunctions are those of Propositions 7.3 and 7.4, so only the isomorphisms are proved here.

Formalisation: the four isomorphisms, then the adjunctions in the paper's form (`Λ_F̂ ⊣ Γ_F̂`,
`Λ_F̌ ⊣ Γ_F̌` from P8.6, and the chain `Λ_F̂ ⊣ Λ_F̌`, `Γ_F̂ ⊣ Γ_F̌` transported from
`adjSigma`/`adjPi`), with `F̂ = F.companion : S ⇸ T` and
`F̌ = F.conjoint : T ⇸ S` (R8.15, paper (42)).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

attribute [local instance] instance_hasColimits

namespace SchemaMapping

/-- **Lemma 8.18** `Λ_F̂ ≅ Σ_F`. -/
theorem lambda_companion (F : SchemaMapping S T) : Nonempty (F.companion.Lambda ≅ Sigma F) := by
  obtain ⟨α, -, ⟨hP⟩⟩ := sigma_isPointwiseLeftKanExtension F
  have h1 : (Sigma F).IsLeftKanExtension (F := F.companion.M) (L := yInst S) α :=
    hP.isLeftKanExtension
  have h2 : F.companion.Lambda.IsLeftKanExtension F.companion.lambdaUnit :=
    F.companion.lambda_isLeftKanExtension
  exact ⟨Functor.leftKanExtensionUnique (F := F.companion.M) (L := yInst S) _
    F.companion.lambdaUnit _ α⟩

/-- **Lemma 8.18** `Γ_F̂ ≅ Δ_F`. -/
theorem gamma_companion (F : SchemaMapping S T) : Nonempty (F.companion.Gamma ≅ delta F) :=
  ⟨Adjunction.rightAdjointUniq F.companion.lambda_adj_gamma.some
    ((adjSigma F).ofNatIsoLeft (lambda_companion F).some.symm)⟩

/-- **Lemma 8.18** `Λ_F̌ ≅ Δ_F`. -/
theorem lambda_conjoint (F : SchemaMapping S T) : Nonempty (F.conjoint.Lambda ≅ delta F) := by
  have : (delta F).IsLeftAdjoint := prop_7_3 F
  exact ⟨(Bimodule.lemma_8_7_2_bimodule (Bimodule.unit T) (delta F)).some ≪≫
    Functor.isoWhiskerRight (Bimodule.lambda_unit T).some (delta F) ≪≫ Functor.leftUnitor _⟩

/-- **Lemma 8.18** `Γ_F̌ ≅ Π_F`. -/
theorem gamma_conjoint (F : SchemaMapping S T) : Nonempty (F.conjoint.Gamma ≅ Pi F) :=
  ⟨Adjunction.rightAdjointUniq F.conjoint.lambda_adj_gamma.some
    ((adjPi F).ofNatIsoLeft (lambda_conjoint F).some.symm)⟩

/-- **Lemma 8.18** `Λ_F̂ ⊣ Γ_F̂` (P8.6 for `F̂`; matches `Σ_F ⊣ Δ_F` under the isos above). -/
theorem companion_lambda_adj_gamma (F : SchemaMapping S T) :
    Nonempty (F.companion.Lambda ⊣ F.companion.Gamma) :=
  F.companion.lambda_adj_gamma

/-- **Lemma 8.18** `Λ_F̌ ⊣ Γ_F̌` (P8.6 for `F̌`; matches `Δ_F ⊣ Π_F` under the isos above). -/
theorem conjoint_lambda_adj_gamma (F : SchemaMapping S T) :
    Nonempty (F.conjoint.Lambda ⊣ F.conjoint.Gamma) :=
  F.conjoint.lambda_adj_gamma

/-- **Lemma 8.18** `Λ_F̂ ⊣ Λ_F̌` (the chain's first adjunction `Σ_F ⊣ Δ_F`, with `Δ_F ≅ Λ_F̌`). -/
theorem lambda_companion_adj_lambda_conjoint (F : SchemaMapping S T) :
    Nonempty (F.companion.Lambda ⊣ F.conjoint.Lambda) :=
  ⟨((adjSigma F).ofNatIsoLeft (lambda_companion F).some.symm).ofNatIsoRight
    (lambda_conjoint F).some.symm⟩

/-- **Lemma 8.18** `Γ_F̂ ⊣ Γ_F̌` (the chain's second adjunction `Δ_F ⊣ Π_F`, with `Δ_F ≅ Γ_F̂`). -/
theorem gamma_companion_adj_gamma_conjoint (F : SchemaMapping S T) :
    Nonempty (F.companion.Gamma ⊣ F.conjoint.Gamma) :=
  ⟨((adjPi F).ofNatIsoLeft (gamma_companion F).some.symm).ofNatIsoRight
    (gamma_conjoint F).some.symm⟩

end SchemaMapping

end AlgDB
