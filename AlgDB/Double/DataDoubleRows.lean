import AlgDB.Double.DataDouble
import AlgDB.Double.Companions
import AlgDB.Bicat.Equipment_paper

/-!
# 𝔻ata rows on `dataDouble` (phase 2, item 10 (b).2-3 and the row restatements)

These were split out of `Double/DataDouble.lean` (statements unchanged) so the proofs of the rows
and of `dataPre_vlaws`/`dataPre_hlaws` live in separate files.
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

open Bimodule Double

attribute [local instance] dataDouble

/-- Helper: on `dataDouble`, the double-category `IsCartesian` is D8.13's `IsCartesianDouble`. -/
theorem isCartesian_dataDouble_iff {R S R' S' : Schema 𝒯} {F : SchemaMapping R R'}
    {G : SchemaMapping S S'} {M : Bimodule R S} {N : Bimodule R' S'} (θ : DataCell F G M N) :
    Double.IsCartesian (V := Schema 𝒯) (H := HData 𝒯) θ ↔ IsCartesianDouble θ :=
  Iff.rfl

/-- **Item 10 (b).2.** The companion of `F` is `hat F`, the conjoint is `check F`. -/
theorem data_companion_conjoint {R S : Schema 𝒯} (F : SchemaMapping R S) :
    (∃ c : Companion (V := Schema 𝒯) (H := HData 𝒯) F, c.hat = hat F) ∧
      (∃ c : Conjoint (V := Schema 𝒯) (H := HData 𝒯) F, c.check = check F) := by
  obtain ⟨ci⟩ := check_id S
  let f : R ⟶ S := F
  constructor
  · let i1 : (𝟙 (of S) ≫ check (SchemaMapping.id S) : of S ⟶ of S) ≅ 𝟙 (of S) := λ_ _ ≪≫ ci
    let i2 : (hat F ≫ 𝟙 (of S) ≫ check (SchemaMapping.id S) : of R ⟶ of S) ≅ hat F :=
      whiskerLeftIso (hat F) i1 ≪≫ ρ_ (hat F)
    let e : (show of R ⟶ of S from Bimodule.restrict (Bimodule.unit S) F (SchemaMapping.id S)) ≅
        hat F := restrictIso F (SchemaMapping.id S) (Bimodule.unit S) ≪≫ i2
    let p₁ : PseudoDoubleCat.Cell (V := Schema 𝒯) f (𝟙 S) (hat F) (𝟙 (of S)) := e.inv
    have hp : Double.IsCartesian (V := Schema 𝒯) (H := HData 𝒯) p₁ :=
      (isCartesian_dataDouble_iff (F := F) (G := SchemaMapping.id S) (M := hat F)
        (N := Bimodule.unit S) e.inv).2 ((isCartesianDouble_iff _).2 (Iso.isIso_inv e))
    obtain ⟨p₂, hp₂, -⟩ := hp (𝟙 R) f (𝟙 (of R))
      (PseudoDoubleCat.reframe (Category.id_comp f).symm (Category.comp_id f).symm
        (PseudoDoubleCat.hU f))
    exact ⟨⟨hat F, p₁, p₂, hp₂, companion_horiz_of_cartesian hp hp₂⟩, rfl⟩
  · let i1 : (hat (SchemaMapping.id S) ≫ 𝟙 (of S) ≫ check F : of S ⟶ of R) ≅ check F :=
      whiskerRightIso (hatIdIso S) _ ≪≫ λ_ _ ≪≫ λ_ (check F)
    let e : (show of S ⟶ of R from Bimodule.restrict (Bimodule.unit S) (SchemaMapping.id S) F) ≅
        check F := restrictIso (SchemaMapping.id S) F (Bimodule.unit S) ≪≫ i1
    let q₂ : PseudoDoubleCat.Cell (V := Schema 𝒯) (𝟙 S) f (check F) (𝟙 (of S)) := e.inv
    have hp : Double.IsCartesian (V := Schema 𝒯) (H := HData 𝒯) q₂ :=
      (isCartesian_dataDouble_iff (F := SchemaMapping.id S) (G := F) (M := check F)
        (N := Bimodule.unit S) e.inv).2 ((isCartesianDouble_iff _).2 (Iso.isIso_inv e))
    obtain ⟨q₁, hq₁, -⟩ := hp f (𝟙 R) (𝟙 (of R))
      (PseudoDoubleCat.reframe (Category.comp_id f).symm (Category.id_comp f).symm
        (PseudoDoubleCat.hU f))
    exact ⟨⟨check F, q₁, q₂, hq₁, conjoint_horiz_of_cartesian hp hq₁⟩, rfl⟩

/-- **Item 10 (b).3.** Cells are maps into `hat F ≫ N ≫ check G` (the Wood form), the
bijection taking `vcomp` to pasting along `hat`/`check` composition and `hcomp` to whiskering
with the counit `check G ≫ hat G ⟶ 𝟙`. -/
theorem data_equipment_eq_wood {R S R' S' : Schema 𝒯} (F : SchemaMapping R R')
    (G : SchemaMapping S S') (M : Bimodule R S) (N : Bimodule R' S') :
    ∃ e : DataCell F G M N ≃ ((M : of R ⟶ of S) ⟶ hat F ≫ (N : of R' ⟶ of S') ≫ check G),
      (∀ θ, e θ = DataCell.toWood θ) := by
  refine ⟨
    { toFun := DataCell.toWood
      invFun := fun w => w ≫ (restrictIso F G N).inv
      left_inv := fun θ =>
        (Category.assoc (obj := Bimodule R S) θ _ _).trans
          ((congrArg (θ ≫ ·) (restrictIso F G N).hom_inv_id).trans (Category.comp_id θ))
      right_inv := fun w =>
        (Category.assoc (obj := Bimodule R S) w _ _).trans
          ((congrArg (w ≫ ·) (restrictIso F G N).inv_hom_id).trans (Category.comp_id w)) },
    fun _ => rfl⟩

/-- **P8.14 (row).** 𝔻ata is an equipment. -/
theorem P8_14_dataDouble : IsEquipment (Schema 𝒯) (HData 𝒯) := by
  exact fun F G N => ⟨_, restrictCell F G N,
    (isCartesian_dataDouble_iff _).2 (restrictCell_isCartesianDouble F G N)⟩

/-- **C8.23 (row).** A cell of `dataDouble` is cartesian iff its components are bijective. -/
theorem C8_23_dataDouble {R S R' S' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {M : Bimodule R S} {N : Bimodule R' S'} (θ : DataCell F G M N) :
    Double.IsCartesian (V := Schema 𝒯) (H := HData 𝒯) θ ↔
      (∀ (r : R.E) (s : S.E), Function.Bijective (((thetaE θ).app (op r)).app s)) ∧
      (∀ (r : R.E) (t : 𝒯), Function.Bijective (((thetaT θ).app (op r)).app t)) := by
  exact (isCartesian_dataDouble_iff θ).trans (C8_23_double θ)

/-- **P8.31 (row).** 𝔻ata has normal collages. -/
theorem P8_31_dataDouble : HasNormalCollages (Schema 𝒯) (HData 𝒯) := by
  intro R S M
  refine ⟨colSchema M, iR M, iS M, muCell M, ?_, ?_⟩
  · intro Y fA fB φ
    obtain ⟨φbar, ⟨hF, hG, hφ⟩, huniq⟩ := P8_31_double M Y φ
    refine ⟨φbar, ⟨hF, hG, hφ.symm⟩, ?_⟩
    rintro ψ ⟨h₁, h₂, hψ⟩
    exact huniq ψ ⟨h₁, h₂, hψ.symm⟩
  · exact (isCartesian_dataDouble_iff _).2 ((isCartesianDouble_iff _).2 (P8_31_normal M))

end HData

end AlgDB
