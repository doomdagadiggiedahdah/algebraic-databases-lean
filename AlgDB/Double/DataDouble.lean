import AlgDB.Double.Equipment
import AlgDB.Double.DataH
import AlgDB.Double.DataCart
import AlgDB.Double.Reduce
import AlgDB.Double.DataQuintV
import AlgDB.Paper.P8_31_double

/-!
# 𝔻ata as a pseudo double category (phase 2, items 9, 10 and the row restatements)

Statements were fixed before the proofs were written.

* **Item 9.** `dataPre` (the data: `DataCell`, `idCell`, `vcomp`, `globular` via `restrictIdIso`,
  `hU`, `hcomp` from `Double/DataH.lean`), its two law groups `dataPre_vlaws`, `dataPre_hlaws`
  (route: `Pre.Equiv` with `quintetsPre`, `Double/Reduce.lean`), and `dataDouble := ofPre …`.
* **Item 10, clause (b).** `data_equipment_eq_wood`: companions are `hat`, conjoints are `check`,
  and cells are `M ⟶ hat F ≫ N ≫ check G`.
* **Rows (c).** D8.13 is `dataDouble`; P8.14 `IsEquipment`; C8.23 `isCartesian ↔` components
  bijective; S8.30 `μ` is a `dataDouble` cell (rfl); P8.31 `HasNormalCollages`. P8.22 needs no
  restating (already on `DataCell`). The rows (item 10 (b).2-3, P8.14, C8.23, P8.31) live in `Double/DataDoubleRows.lean`, so the laws and the rows are separate worker files. PA.3 and LA.2 are out of this file (PA.3 waits on PA.1, LA.2 is deferred).
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

open Bimodule Double

/-- The globular bijection of 𝔻ata: a cell over identity frames is a bimodule morphism,
through `restrictIdIso`. -/
noncomputable def dataGlobular {R S : Schema 𝒯} {M N : Bimodule R S} :
    DataCell (SchemaMapping.id R) (SchemaMapping.id S) M N ≃ (M ⟶ N) :=
  ((Iso.refl M).homCongr (restrictIdIso N))

/-- **Item 9 (data).** The pre-double-category of 𝔻ata. -/
noncomputable def dataPre : Pre (Schema 𝒯) (HData 𝒯) of where
  Cell F G M N := DataCell F G M N
  vid M := idCell M
  vcomp θ θ' := vcomp θ θ'
  globular := dataGlobular
  hU F := hU F
  hcomp θ φ := hcomp θ φ

/-- Helper for `globular_vcomp`. -/
theorem dataGlobular_vcomp_aux {R S : Schema 𝒯} {M N Q : Bimodule R S}
    (α : M ⟶ restrict N (SchemaMapping.id R) (SchemaMapping.id S))
    (β : N ⟶ restrict Q (SchemaMapping.id R) (SchemaMapping.id S)) :
    𝟙 M ≫ (α ≫ restrictMap (SchemaMapping.id R) (SchemaMapping.id S) β ≫
        (restrictCompIso Q (SchemaMapping.id R) (SchemaMapping.id R) (SchemaMapping.id S)
          (SchemaMapping.id S)).hom) ≫ (restrictIdIso Q).hom =
      (𝟙 M ≫ α ≫ (restrictIdIso N).hom) ≫ (𝟙 N ≫ β ≫ (restrictIdIso Q).hom) := by
  rw [restrictCompIso_id_left_aux]
  simp only [Category.id_comp]
  have h2 := congrArg (α ≫ · ≫ (restrictIdIso Q).hom) (restrictIdIso_natural β)
  simp only [Category.assoc] at h2 ⊢
  exact h2

/-- Helper for `globular_vid`. -/
theorem dataGlobular_vid_aux {R S : Schema 𝒯} (M : Bimodule R S) :
    𝟙 M ≫ (restrictIdIso M).inv ≫ (restrictIdIso M).hom = 𝟙 M := by
  simp

/-- **Item 9 (vertical laws).** -/
theorem dataPre_vlaws : (dataPre (𝒯 := 𝒯)).VLaws where
  vid_vcomp θ := Bimodule.vcomp_id_left_aux θ
  vcomp_vid θ := Bimodule.vcomp_id_right_aux θ
  vcomp_assoc θ θ' θ'' := Bimodule.vcomp_assoc_aux θ θ' θ''
  globular_vid M := dataGlobular_vid_aux M
  globular_vcomp α β := dataGlobular_vcomp_aux α β

/-- 𝔻ata cells are quintets of the companion pseudofunctor `hatPF` (`Double/DataQuint.lean`). -/
noncomputable def dataQuintEquiv : (dataPre (𝒯 := 𝒯)).Equiv (quintetsPre hatPF) where
  e := dqE
  vid M := dq_vid M
  vcomp θ θ' := dq_vcomp θ θ'
  globular θ := dq_globular θ
  hU F := dq_hU F
  hcomp θ φ := dq_hcomp θ φ

/-- **Item 9 (horizontal laws: interchange, unit, associator/unitor naturality).** -/
theorem dataPre_hlaws : (dataPre (𝒯 := 𝒯)).HLaws :=
  dataQuintEquiv.hlaws (quintets_hlaws hatPF)

/-- **D8.13 (double form).** 𝔻ata is a pseudo double category. -/
noncomputable def dataDouble : PseudoDoubleCat (Schema 𝒯) (HData 𝒯) :=
  ofPre dataPre dataPre_vlaws dataPre_hlaws

attribute [local instance] dataDouble

/-- **Item 10 (b).1.** The horizontal bicategory is `HData` and the cells are `DataCell`s. -/
theorem dataDouble_cell {R S R' S' : Schema 𝒯} (F : SchemaMapping R R') (G : SchemaMapping S S')
    (M : Bimodule R S) (N : Bimodule R' S') :
    PseudoDoubleCat.Cell (V := Schema 𝒯) F G (M : of R ⟶ of S) (N : of R' ⟶ of S') =
      DataCell F G M N := rfl

end HData

end AlgDB
