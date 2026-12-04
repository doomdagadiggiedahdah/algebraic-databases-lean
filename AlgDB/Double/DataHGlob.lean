import AlgDB.Double.DataDouble

/-!
# `hcomp_globular` (moved from `Double/DataH.lean`, statement unchanged)

It is `dataPre`'s `HLaws.globular_hcomp` with `dataGlobular` unfolded, so it is derived here from
`dataPre_hlaws` (which goes through the quintet equivalence and does not use it).
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

variable {R S T R' S' T' : Schema 𝒯}

/-- Compatibility of `hcomp` with globular cells (D2.8, `globular_hcomp`): for cells with identity
frames, `θ ⊙ φ` is the whiskering `θ ▷ M' ≫ N ◁ φ` of the underlying 2-cells of `H(𝔻ata)`. -/
theorem hcomp_globular {M N : of R ⟶ of S} {M' N' : of S ⟶ of T}
    (θ : DataCell (SchemaMapping.id R) (SchemaMapping.id S) M N)
    (φ : DataCell (SchemaMapping.id S) (SchemaMapping.id T) M' N') :
    hcomp θ φ ≫ (Bimodule.restrictIdIso (N ≫ N')).hom =
      (θ ≫ (Bimodule.restrictIdIso N).hom) ▷ M' ≫ N ◁ (φ ≫ (Bimodule.restrictIdIso N').hom) := by
  have h := (dataPre_hlaws (𝒯 := 𝒯)).globular_hcomp θ φ
  simp only [dataPre, dataGlobular] at h
  erw [Iso.homCongr_apply, Iso.homCongr_apply, Iso.homCongr_apply] at h
  erw [Iso.refl_inv, Iso.refl_inv, Iso.refl_inv, Category.id_comp, Category.id_comp,
    Category.id_comp] at h
  exact h

end HData

end AlgDB
