import AlgDB.Paper.D8_13
import AlgDB.Double.Basic

/-!
# 𝔻ata: the unit cell `hU` and the horizontal composite `hcomp` of cells (phase 2, items 5 and 6)

Paper D8.13: the unit cell `U_F : U_R ⇒ U_{R'}` over `(F, F)` and the horizontal composite (41) of
2-cells. Both are built in Wood form from the adjunction `F̂ ⊣ F̌` of `H(𝔻ata)`
(`companion_adj_conjoint`) and the restriction iso `restrictIso : F N G ≅ F̂ ⊙ N ⊙ Ǧ`:

* `hU F` is the unit `U_R ⇒ F̂ ⊙ Ǧ` pushed through `restrictIso F F U_{R'}` (unit of `Σ_F ⊣ Δ_F`
  in companion form);
* `hcomp θ φ` is `θ ⊙ φ` followed by the counit `Ǧ ⊙ Ĝ ⇒ U_S` of `Ĝ ⊣ Ǧ`, then back along
  `restrictIso F H (N ⊙ N')` (this is the mate pasting (41)).
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

variable {R S T R' S' T' : Schema 𝒯}

/-- **Unit cell** `U_F : U_R ⇒ U_{R'}` over `(F, F)` (paper D2.8, `ref/paper.txt` l.429-430: the unit
functor `U` on vertical arrows; D8.13, l.4402-4530). Unit of `Σ_F ⊣ Δ_F` in companion form. -/
noncomputable def hU (F : SchemaMapping R R') :
    DataCell F F (𝟙 (of R)) (𝟙 (of R')) :=
  (adjUnit F : 𝟙 (of R) ⟶ hat F ≫ check F) ≫ hat F ◁ (λ_ (check F)).inv ≫
    (restrictIso F F (Bimodule.unit R')).inv

/-- The Wood-form of a cell: `M ⇒ F̂ ⊙ N ⊙ Ǧ`. -/
noncomputable def DataCell.toWood {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {M : of R ⟶ of S} {N : of R' ⟶ of S'} (θ : DataCell F G M N) : M ⟶ hat F ≫ N ≫ check G :=
  θ ≫ (restrictIso F G N).hom

/-- The counit `Ǧ ⊙ Ĝ ⇒ U_S` of `Ĝ ⊣ Ǧ`, retyped in `H(𝔻ata)`. -/
noncomputable abbrev hcounit (G : SchemaMapping S S') : check G ≫ hat G ⟶ 𝟙 (of S') :=
  adjCounit G

/-- The Wood-form of the horizontal composite (41): `θ ⊙ φ`, then the counit of `Ĝ ⊣ Ǧ`. -/
noncomputable def hcompW {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} (θ : DataCell F G M N) (φ : DataCell G H M' N') :
    M ≫ M' ⟶ hat F ≫ (N ≫ N') ≫ check H :=
  θ.toWood ▷ M' ≫ (hat F ≫ N ≫ check G) ◁ φ.toWood ⊗≫
    hat F ◁ N ◁ hcounit G ▷ N' ▷ check H ⊗≫ 𝟙 _

/-- **Horizontal composite of cells** (41). -/
noncomputable def hcomp {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} (θ : DataCell F G M N) (φ : DataCell G H M' N') :
    DataCell F H (M ≫ M') (N ≫ N') :=
  hcompW θ φ ≫ (restrictIso F H (N ≫ N')).inv

/-! ### Helpers for the laws: `U_F` on elements (copied from `Paper/P8_31_double`, `_dh` names) -/

section helpers

open Opposite Bimodule

theorem hU_φ_app_dh {R R' : Schema 𝒯} (F : SchemaMapping R R') (a : R.Collage) :
    (hU F).φ.app (op a) =
      (haveI := F.companion.isIso_lambdaUnit
       (hatAdj F).unit.app ((yInst R).obj (op a)) ≫
        (delta F).map ((asIso F.companion.lambdaUnit).inv.app (op a))) := by
  have := F.companion.isIso_lambdaUnit
  have := F.conjoint.isIso_lambdaUnit
  have := ((Bimodule.unit R').comp F.conjoint).isIso_lambdaUnit
  set X : R'.Collageᵒᵖ := op (F.collage.obj a)
  -- B: the whiskered inverse unitor is the unit of `U ⊙ F̌`
  have hB : (Bimodule.whiskerLeft F.companion (Bimodule.leftUnitor F.conjoint).inv).φ.app (op a) =
      ((Bimodule.unit R').comp F.conjoint).lambdaUnit.app X := by
    rw [Bimodule.whiskerLeft_φ_app]
    have h2 := inv_lambdaUnit_app (Bimodule.leftUnitor F.conjoint).inv X
    rw [IsIso.comp_inv_eq, Bimodule.leftUnitor_inv_φ_app] at h2
    erw [IsIso.inv_hom_id, Category.id_comp] at h2
    exact h2
  -- C: the inverse of the restriction iso
  have hC : (restrictIso F F (Bimodule.unit R')).hom.φ.app (op a) =
      F.conjoint.lambdaUnit.app X ≫ ((Bimodule.unit R').comp F.conjoint).lambdaUnit.app X := by
    change 𝟙 _ ≫ (conjLambdaIso F).inv.app _ ≫ _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    erw [Category.id_comp, Category.comp_id, conjLambdaIso_inv_app]
    rfl
  have hHI : (restrictIso F F (Bimodule.unit R')).hom.φ.app (op a) ≫
      (restrictIso F F (Bimodule.unit R')).inv.φ.app (op a) = 𝟙 _ :=
    congrArg (fun f => f.φ.app (op a)) (restrictIso F F (Bimodule.unit R')).hom_inv_id
  have hA : (adjUnit F).φ.app (op a) =
      (hatAdj F).unit.app ((yInst R).obj (op a)) ≫
        (delta F).map ((asIso F.companion.lambdaUnit).inv.app (op a)) ≫
          F.conjoint.lambdaUnit.app X := by
    change _ ≫ _ ≫ (conjLambdaIso F).inv.app _ = _
    erw [conjLambdaIso_inv_app]
    rfl
  change (adjUnit F).φ.app (op a) ≫
      (Bimodule.whiskerLeft F.companion (Bimodule.leftUnitor F.conjoint).inv).φ.app (op a) ≫
      (restrictIso F F (Bimodule.unit R')).inv.φ.app (op a) = _
  have e : F.conjoint.lambdaUnit.app X ≫ ((Bimodule.unit R').comp F.conjoint).lambdaUnit.app X ≫
      (restrictIso F F (Bimodule.unit R')).inv.φ.app (op a) = 𝟙 _ := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hC.symm).trans hHI)
  rw [hA, hB]
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) e).trans ?_
  exact Category.comp_id _

theorem yE_hatAdj_unit_dh {R R' : Schema 𝒯} (F : SchemaMapping R R') (a : R.Collage) :
    Bimodule.yE (op a)
      (haveI := F.companion.isIso_lambdaUnit
       (hatAdj F).unit.app ((yInst R).obj (op a)) ≫
        (delta F).map ((asIso F.companion.lambdaUnit).inv.app (op a))) =
      (𝟙 (F.collage.obj a) : F.collage.obj a ⟶ _) := by
  have := F.companion.isIso_lambdaUnit
  have hc : (Bimodule.lamCocone F.companion ((yInst R).obj (op a))).ι.app
      (CostructuredArrow.mk (𝟙 _)) ≫ (asIso F.companion.lambdaUnit).inv.app (op a) = 𝟙 _ := by
    rw [lamCocone_mk_id]
    exact (asIso F.companion.lambdaUnit).hom_inv_id_app _
  rw [← Adjunction.homEquiv_unit, hatAdj_homEquiv, Bimodule.yE_comp, yE_lamHomEquiv, hc]
  rfl

theorem yE_hU_dh {R R' : Schema 𝒯} (F : SchemaMapping R R') (a : R.Collage) :
    Bimodule.yE (op a) ((hU F).φ.app (op a)) = (𝟙 (F.collage.obj a) : F.collage.obj a ⟶ _) := by
  rw [hU_φ_app_dh]; exact yE_hatAdj_unit_dh F a

theorem hU_apply_dh {R R' : Schema 𝒯} (F : SchemaMapping R R') {a b : R.Collage} (f : a ⟶ b) :
    ((hU F).φ.app (op a)).hom.app b f = F.collage.map f := by
  have h := Bimodule.yE_naturality_left f.op ((hU F).φ.app (op a))
  rw [yE_hU_dh] at h
  have h1 : Bimodule.yE (X := (yInst R).obj (op a)) (op b) ((yInst R).map f.op) = f :=
    Category.comp_id f
  refine (congrArg (((hU F).φ.app (op a)).hom.app b) h1.symm).trans ?_
  exact h.trans (Category.id_comp (F.collage.map f))

theorem yE_def_dh {R : Schema 𝒯} {J : Instance R} (r : R.Collageᵒᵖ) (g : (yInst R).obj r ⟶ J) :
    Bimodule.yE r g = g.hom.app r.unop (𝟙 _) := rfl

end helpers

/-! ### Laws (statements for LOCK; proofs pending) -/

open Opposite in
set_option maxHeartbeats 1000000 in
/-- `hU` respects identities. (`SchemaMapping.id`/`comp` are `rfl`-unital, so no `reframe`.) -/
theorem hU_id (R : Schema 𝒯) : hU (SchemaMapping.id R) = idCell (𝟙 (of R)) := by
  apply Bimodule.hom_ext
  apply NatTrans.ext; funext X
  obtain ⟨a⟩ := X
  have hhi : (Bimodule.restrictIdIso (𝟙 (of R))).hom.φ.app (op a) ≫
      (Bimodule.restrictIdIso (𝟙 (of R))).inv.φ.app (op a) = 𝟙 _ :=
    congrArg (fun k => k.φ.app (op a)) (Bimodule.restrictIdIso (𝟙 (of R))).hom_inv_id
  have e1 : (hU (SchemaMapping.id R)).φ.app (op a) ≫
      (Bimodule.restrictIdIso (𝟙 (of R))).hom.φ.app (op a) = 𝟙 _ := by
    apply (Bimodule.yE (op a)).injective
    erw [Bimodule.yE_comp, yE_hU_dh]
    cases a with
    | ent c =>
      erw [yE_def_dh]
      simp only [Bimodule.restrictIdIso, Bimodule.isoMk]
      erw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app]
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      erw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
      have hmap : ((Bimodule.unit R).M ⋙ delta (SchemaMapping.id R)).map
          ((NatIso.op (collageIdIso R)).symm.hom.app (op (Schema.Collage.ent c))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      erw [hmap]
      rfl
    | ty t =>
      erw [yE_def_dh]
      simp only [Bimodule.restrictIdIso, Bimodule.isoMk]
      erw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app]
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      erw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
      have hmap : ((Bimodule.unit R).M ⋙ delta (SchemaMapping.id R)).map
          ((NatIso.op (collageIdIso R)).symm.hom.app (op (Schema.Collage.ty t))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      erw [hmap]
      rfl
  have h1 : (hU (SchemaMapping.id R)).φ.app (op a) =
      (hU (SchemaMapping.id R)).φ.app (op a) ≫
        ((Bimodule.restrictIdIso (𝟙 (of R))).hom.φ.app (op a) ≫
          (Bimodule.restrictIdIso (𝟙 (of R))).inv.φ.app (op a)) := by
    erw [hhi, Category.comp_id]
  refine h1.trans ?_
  erw [← Category.assoc, e1, Category.id_comp]
  rfl

/-- `hU` respects vertical composition. -/
theorem hU_comp {R'' : Schema 𝒯} (F : SchemaMapping R R') (F' : SchemaMapping R' R'') :
    hU (F.comp F') = vcomp (hU F) (hU F') := by
  apply Bimodule.hom_ext; apply NatTrans.ext; funext X; obtain ⟨a⟩ := X
  apply (Bimodule.yE (Opposite.op a)).injective
  erw [yE_hU_dh]
  simp only [vcomp]
  erw [Bimodule.yE_comp, yE_hU_dh]
  have key := (yE_hU_dh F' (F.collage.obj a)).symm.trans (yE_def_dh _ _)
  cases a with
  | ent c =>
    refine key.trans ?_
    generalize hU F' = u at key ⊢
    erw [Bimodule.comp_φ_app, ConcreteCategory.comp_apply]
    simp only [Bimodule.restrictCompIso, Bimodule.isoMk]
    erw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app]
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    erw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
    have hmap : ((Bimodule.unit R'').M ⋙ delta (F.comp F')).map
        ((NatIso.op (collageCompIso F F')).hom.app (Opposite.op (Schema.Collage.ent c))) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    erw [hmap]
    rfl
  | ty t =>
    refine key.trans ?_
    generalize hU F' = u at key ⊢
    erw [Bimodule.comp_φ_app, ConcreteCategory.comp_apply]
    simp only [Bimodule.restrictCompIso, Bimodule.isoMk]
    erw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app]
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    erw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
    have hmap : ((Bimodule.unit R'').M ⋙ delta (F.comp F')).map
        ((NatIso.op (collageCompIso F F')).hom.app (Opposite.op (Schema.Collage.ty t))) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    erw [hmap]
    rfl

end HData

end AlgDB
