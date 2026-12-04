import AlgDB.Paper.S8_12
import AlgDB.Paper.S8_5

/-!
# 8.15 (definitions): companion and conjoint bimodules `F̂`, `F̌` of a schema mapping

Paper, Remark 8.15, l.4570-4577 (summary; `ref/paper.txt`). For a schema mapping F : R → S, the
companion and conjoint bimodules are F̂ = y ∘ F̃ᵒᵖ : R̃ᵒᵖ → S̃ᵒᵖ → S-Inst and
F̌ = Δ_F ∘ y : S̃ᵒᵖ → S-Inst → R-Inst (42).

`F̂ : R ⇸ S` and `F̌ : S ⇸ R`. (Definitions only; the equivalence with the equipment ℙrof
statements is not formalised here.) These are the bimodules used by L8.18.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

namespace SchemaMapping

/-- The companion `F̂ := y ∘ F̃ᵒᵖ : R ⇸ S` (paper (42)). -/
def companion (F : SchemaMapping R S) : Bimodule R S where
  M := F.collage.op ⋙ yInst S
  α := Iso.refl _

/-- The conjoint `F̌ := Δ_F ∘ y : S ⇸ R` (paper (42)). -/
noncomputable def conjoint (F : SchemaMapping R S) : Bimodule S R where
  M := yInst S ⋙ delta F
  α := deltaYNatIso F

end SchemaMapping

end AlgDB
