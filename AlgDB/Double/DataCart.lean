import AlgDB.Paper.D8_13
import AlgDB.Paper.C8_23

/-!
# 𝔻ata: cartesian cells in double-category form (phase 2, items 11 and 12)

Paper `ref/paper.txt` P8.14 (lines 4554-4569) and C8.23 (4974-4975). Design:
Items 11-12 of the double-category plan.

`dataDouble : PseudoDoubleCat` does not exist yet (critical-path items 3-9), so here the
Grothendieck cartesian property of `AlgDB.Double.IsCartesian` is spelled out directly for
`HData.DataCell` with D8.13's vertical composite `HData.vcomp`. Once `dataDouble` exists,
`Double.IsCartesian (θ : dataDouble.Cell F G M N) ↔ IsCartesianDouble θ` should be `Iff.rfl`.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

variable {R S R' S' : Schema 𝒯}

/-! Generic category facts used below (stated over an arbitrary category, so they apply to
`DataCell`s regardless of whether the hom-category or `Bimodule.category` instance is visible). -/

private theorem existsUnique_comp_iso {C : Type*} [Category C] {K X Y Z : C} (m : X ≅ Y)
    (c : Y ≅ Z) (φ : K ⟶ Z) : ∃! ψ : K ⟶ X, ψ ≫ m.hom ≫ c.hom = φ :=
  ⟨φ ≫ c.inv ≫ m.inv, by simp, fun ψ hψ => by rw [← hψ]; simp⟩

private theorem isIso_of_factor {C : Type*} [Category C] {M X Y TM TX : C} (θ : M ⟶ X)
    (Tθ : TM ⟶ TX) (iM : TM ≅ M) (iX : TX ≅ X) (nat : Tθ ≫ iX.hom = iM.hom ≫ θ) (c : TX ≅ Y)
    (h : ∀ (K : C) (φ : K ⟶ Y), ∃! ψ : K ⟶ TM, ψ ≫ Tθ ≫ c.hom = φ) : IsIso θ := by
  have hT : Tθ = iM.hom ≫ θ ≫ iX.inv := by rw [← Category.assoc, ← nat]; simp
  obtain ⟨ψ, hψ, -⟩ := h X (iX.inv ≫ c.hom)
  have hψ' : ψ ≫ Tθ = iX.inv := by
    rw [← cancel_mono c.hom]; simpa only [Category.assoc] using hψ
  obtain ⟨_, -, huniq⟩ := h M (θ ≫ iX.inv ≫ c.hom)
  have h1 := huniq (θ ≫ ψ) (by dsimp only; rw [Category.assoc, reassoc_of% hψ'])
  have h2 := huniq iM.inv (by dsimp only; rw [hT]; simp)
  refine ⟨ψ ≫ iM.hom, ?_, ?_⟩
  · rw [← Category.assoc, h1.trans h2.symm, Iso.inv_hom_id]
  · rw [Category.assoc, ← nat, ← Category.assoc, hψ', Iso.inv_hom_id]

/-- Grothendieck-cartesian 2-cell of 𝔻ata for the frame functor (D2.10): every cell over
`(F' ; F, G' ; G)` with bottom `N` factors uniquely through `θ` by a cell over `(F', G')`. -/
def IsCartesianDouble {F : SchemaMapping R R'} {G : SchemaMapping S S'} {M : Bimodule R S}
    {N : Bimodule R' S'} (θ : DataCell F G M N) : Prop :=
  ∀ {R₀ S₀ : Schema 𝒯} (F' : SchemaMapping R₀ R) (G' : SchemaMapping S₀ S) (K : Bimodule R₀ S₀)
    (φ : DataCell (F'.comp F) (G'.comp G) K N), ∃! ψ : DataCell F' G' K M, vcomp ψ θ = φ

/-- The restriction cell `F N G ⇒ N` over `(F, G)` (S8.12): the identity of `F N G`. -/
noncomputable def restrictCell (F : SchemaMapping R R') (G : SchemaMapping S S')
    (N : Bimodule R' S') : DataCell F G (Bimodule.restrict N F G) N :=
  𝟙 _

/-- **Proposition 8.14 (double form), item 11.** The restriction cell is cartesian. -/
theorem restrictCell_isCartesianDouble (F : SchemaMapping R R') (G : SchemaMapping S S')
    (N : Bimodule R' S') : IsCartesianDouble (restrictCell F G N) := by
  intro R₀ S₀ F' G' K φ
  exact existsUnique_comp_iso (C := Bimodule R₀ S₀)
    ((Bimodule.restrictFunctor F' G').mapIso (Iso.refl (Bimodule.restrict N F G)))
    (Bimodule.restrictCompIso N F' F G' G) φ

/-- **Proposition 8.14 (double form).** 𝔻ata is an equipment: every niche `(F, G, N)` has a
cartesian filler. -/
theorem P8_14_double (F : SchemaMapping R R') (G : SchemaMapping S S') (N : Bimodule R' S') :
    ∃ (M : Bimodule R S) (θ : DataCell F G M N), IsCartesianDouble θ :=
  ⟨_, _, restrictCell_isCartesianDouble F G N⟩

/-- **Item 12.** The double-category notion of cartesian agrees with phase 1's
`HData.IsCartesian θ := IsIso θ` (C8.23's definition). -/
theorem isCartesianDouble_iff {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {M : Bimodule R S} {N : Bimodule R' S'} (θ : DataCell F G M N) :
    IsCartesianDouble θ ↔ IsCartesian θ := by
  constructor
  · intro hθ
    exact isIso_of_factor (C := Bimodule R S) θ
      (Bimodule.restrictMap (SchemaMapping.id R) (SchemaMapping.id S) θ)
      (Bimodule.restrictIdIso M) (Bimodule.restrictIdIso (Bimodule.restrict N F G))
      (Bimodule.restrictIdIso_natural θ)
      (Bimodule.restrictCompIso N (SchemaMapping.id R) F (SchemaMapping.id S) G)
      (fun K φ => hθ _ _ K φ)
  · intro hθ R₀ S₀ F' G' K φ
    exact existsUnique_comp_iso (C := Bimodule R₀ S₀)
      ((Bimodule.restrictFunctor F' G').mapIso (@asIso (Bimodule R S) _ _ _ θ hθ))
      (Bimodule.restrictCompIso N F' F G' G) φ

/-- **Corollary 8.23 (double form).** A 2-cell is cartesian in the double-category sense iff
`θ_e` and `θ_t` are componentwise bijective (cartesian in ℙrof). -/
theorem C8_23_double {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {M : Bimodule R S} {N : Bimodule R' S'} (θ : DataCell F G M N) :
    IsCartesianDouble θ ↔
      (∀ (r : R.E) (s : S.E), Function.Bijective (((thetaE θ).app (op r)).app s)) ∧
      (∀ (r : R.E) (t : 𝒯), Function.Bijective (((thetaT θ).app (op r)).app t)) :=
  (isCartesianDouble_iff θ).trans (C8_23 θ)

end HData

end AlgDB
