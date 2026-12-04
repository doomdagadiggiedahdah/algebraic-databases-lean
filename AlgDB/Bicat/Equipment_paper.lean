import AlgDB.Bicat.Equipment
import AlgDB.Paper.D8_13

/-!
# P8.14, paper-faithful siblings: coherent companions and natural restriction

`ref/paper.txt` lines 4554-4577 (P8.14, R8.15). A fidelity review of
P8.14 flagged two gaps in the locked Wood-form statement `HData.P8_14`:

* `hat_id` / `hat_comp` are free-standing `Nonempty` isos with no coherence, but a Wood
  equipment needs `(–)^ : Schema → H(𝔻ata)` to be a *pseudofunctor*;
* `restrict_iso` (`F N G ≅ F̂ ⊙ N ⊙ Ǧ`) is not natural in `N`.

This file states the `_paper` siblings: chosen unit/composition comparisons for `hat` satisfying
the pseudofunctor axioms (associativity against the associator, unit laws against the unitors,
with the 1-cell equalities coming from the category laws of `Schema`, D5.11), and the
restriction iso as a family natural in `N`. Statements only (pending LOCK).
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

/-- `(id_R)^ ≅ U_R` as data (the iso of `hat_id`). -/
noncomputable def hatIdIso (R : Schema 𝒯) : hat (SchemaMapping.id R) ≅ 𝟙 (of R) :=
  Bimodule.isoMk (Functor.isoWhiskerRight (NatIso.op (collageIdIso R)).symm (yInst R) ≪≫
    (Iso.refl _ : (𝟭 R.Collage).op ⋙ yInst R ≅ yInst R)) (by
  ext t : 2
  apply ObjectProperty.hom_ext
  ext x h
  exact Category.id_comp (obj := R.Collage) h)

theorem hatCompIso_hom_app_ent {R S T : Schema 𝒯} (F : SchemaMapping R S)
    (G : SchemaMapping S T) (c : R.E) :
    (hatCompIso F G).hom.φ.app (Opposite.op (.ent c)) =
      G.companion.lambdaUnit.app (Opposite.op (.ent (F.E.obj c))) := by
  change (yInst T).map (𝟙 (Opposite.op (Schema.Collage.ent (G.E.obj (F.E.obj c))))) ≫
    G.companion.lambdaUnit.app (Opposite.op (.ent (F.E.obj c))) = _
  rw [CategoryTheory.Functor.map_id]; exact Category.id_comp _

theorem hatCompIso_hom_app_ty {R S T : Schema 𝒯} (F : SchemaMapping R S)
    (G : SchemaMapping S T) (t : 𝒯) :
    (hatCompIso F G).hom.φ.app (Opposite.op (.ty t)) =
      G.companion.lambdaUnit.app (Opposite.op (.ty t)) := by
  change (yInst T).map (𝟙 (Opposite.op (Schema.Collage.ty t))) ≫
    G.companion.lambdaUnit.app (Opposite.op (.ty t)) = _
  rw [CategoryTheory.Functor.map_id]; exact Category.id_comp _

theorem hatIdIso_hom_app_ent (R : Schema 𝒯) (c : R.E) :
    (hatIdIso R).hom.φ.app (Opposite.op (.ent c)) = 𝟙 _ := by
  change (yInst R).map (𝟙 (Opposite.op (Schema.Collage.ent c))) ≫ 𝟙 _ = _
  rw [CategoryTheory.Functor.map_id]; exact Category.id_comp _

theorem hatIdIso_hom_app_ty (R : Schema 𝒯) (t : 𝒯) :
    (hatIdIso R).hom.φ.app (Opposite.op (.ty t)) = 𝟙 _ := by
  change (yInst R).map (𝟙 (Opposite.op (Schema.Collage.ty t))) ≫ 𝟙 _ = _
  rw [CategoryTheory.Functor.map_id]; exact Category.id_comp _

theorem lambdaCompIso_inv_aux {R S T : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T)
    (X : R.Collageᵒᵖ) :
    N.Lambda.map (M.lambdaUnit.app X) ≫ (Bimodule.lambdaCompIso M N).inv.app ((yInst R).obj X) =
      (M.comp N).lambdaUnit.app X := by
  rw [← Bimodule.lambdaUnit_lambdaCompIso_hom_app]
  erw [Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

theorem hat_assoc_bimod {R S T U : Schema 𝒯} (F : SchemaMapping R S) (G : SchemaMapping S T)
    (H : SchemaMapping T U) :
    (hatCompIso (F.comp G) H).hom ≫ Bimodule.whiskerRight (hatCompIso F G).hom H.companion ≫
      (Bimodule.associator F.companion G.companion H.companion).hom =
    (hatCompIso F (G.comp H)).hom ≫ Bimodule.whiskerLeft F.companion (hatCompIso G H).hom := by
  apply Bimodule.hom_ext; apply NatTrans.ext; funext X
  simp only [Bimodule.comp_φ_app, Bimodule.whiskerRight_φ_app, Bimodule.whiskerLeft_φ_app,
    Bimodule.associator_hom_φ_app]
  obtain ⟨x⟩ := X
  cases x with
  | ent c =>
    have h1 := hatCompIso_hom_app_ent (F.comp G) H c
    have h2 := hatCompIso_hom_app_ent F G c
    have h3 := hatCompIso_hom_app_ent F (G.comp H) c
    have h4 := hatCompIso_hom_app_ent G H (F.E.obj c)
    have h5 := lambdaCompIso_inv_aux G.companion H.companion (Opposite.op (.ent (F.E.obj c)))
    have h6 := Bimodule.lambdaUnit_lambdaMap_app (hatCompIso G H).hom (Opposite.op (.ent (F.E.obj c)))
    erw [h1, h2, h3]
    exact (congrArg (_ ≫ ·) h5).trans ((congrArg (· ≫ _) h4).symm.trans h6.symm)
  | ty t =>
    have h1 := hatCompIso_hom_app_ty (F.comp G) H t
    have h2 := hatCompIso_hom_app_ty F G t
    have h3 := hatCompIso_hom_app_ty F (G.comp H) t
    have h4 := hatCompIso_hom_app_ty G H t
    have h5 := lambdaCompIso_inv_aux G.companion H.companion (Opposite.op (.ty t))
    have h6 := Bimodule.lambdaUnit_lambdaMap_app (hatCompIso G H).hom (Opposite.op (.ty t))
    erw [h1, h2, h3]
    exact (congrArg (_ ≫ ·) h5).trans ((congrArg (· ≫ _) h4).symm.trans h6.symm)


theorem hat_leftUnit_bimod {R S : Schema 𝒯} (F : SchemaMapping R S) :
    (hatCompIso (SchemaMapping.id R) F).hom ≫
      Bimodule.whiskerRight (hatIdIso R).hom F.companion ≫ (Bimodule.leftUnitor F.companion).hom =
    𝟙 _ := by
  have := F.companion.isIso_lambdaUnit
  apply Bimodule.hom_ext; apply NatTrans.ext; funext X
  erw [Bimodule.comp_φ_app, Bimodule.comp_φ_app, Bimodule.whiskerRight_φ_app]
  obtain ⟨x⟩ := X
  cases x with
  | ent c =>
    have h1 := hatCompIso_hom_app_ent (SchemaMapping.id R) F c
    have h2 := hatIdIso_hom_app_ent R c
    erw [h1, h2, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans ((asIso F.companion.lambdaUnit).hom_inv_id_app _)
  | ty t =>
    have h1 := hatCompIso_hom_app_ty (SchemaMapping.id R) F t
    have h2 := hatIdIso_hom_app_ty R t
    erw [h1, h2, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans ((asIso F.companion.lambdaUnit).hom_inv_id_app _)


theorem hat_rightUnit_bimod {R S : Schema 𝒯} (F : SchemaMapping R S) :
    (hatCompIso F (SchemaMapping.id S)).hom ≫
      Bimodule.whiskerLeft F.companion (hatIdIso S).hom ≫ (Bimodule.rightUnitor F.companion).hom =
    𝟙 _ := by
  apply Bimodule.hom_ext; apply NatTrans.ext; funext X
  erw [Bimodule.comp_φ_app, Bimodule.comp_φ_app, Bimodule.whiskerLeft_φ_app,
    Bimodule.rightUnitor_hom_φ_app]
  obtain ⟨x⟩ := X
  cases x with
  | ent c =>
    have h1 := hatCompIso_hom_app_ent F (SchemaMapping.id S) c
    have h6 := Bimodule.lambdaUnit_lambdaMap_app (hatIdIso S).hom (Opposite.op (.ent (F.E.obj c)))
    have h7 := hatIdIso_hom_app_ent S (F.E.obj c)
    have h8 := Bimodule.lambdaUnit_lambdaUnitIso_hom_app S (Opposite.op (.ent (F.E.obj c)))
    erw [h1]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h6.trans
      ((congrArg (· ≫ _) h7).trans (Category.id_comp _)))).trans h8)
  | ty t =>
    have h1 := hatCompIso_hom_app_ty F (SchemaMapping.id S) t
    have h6 := Bimodule.lambdaUnit_lambdaMap_app (hatIdIso S).hom (Opposite.op (.ty t))
    have h7 := hatIdIso_hom_app_ty S t
    have h8 := Bimodule.lambdaUnit_lambdaUnitIso_hom_app S (Opposite.op (.ty t))
    erw [h1]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h6.trans
      ((congrArg (· ≫ _) h7).trans (Category.id_comp _)))).trans h8)

/-- **Companions are pseudofunctorial (paper form of `hat_id`/`hat_comp`).** There are chosen
comparisons `ĥid_R : (id_R)^ ≅ U_R` and `ĥcomp_{F,G} : (F;G)^ ≅ F̂ ⊙ Ĝ` satisfying the
pseudofunctor axioms: compatibility with the associator, and with the left and right unitors.
The 1-cell equalities `((F;G);H)^ = (F;(G;H))^`, `(id;F)^ = F̂`, `(F;id)^ = F̂` are transported
along the category laws of `Schema` (D5.11) by `eqToHom`. -/
theorem hat_pseudofunctor_paper :
    ∃ (hid : ∀ R : Schema 𝒯, hat (SchemaMapping.id R) ≅ 𝟙 (of R))
      (hcomp : ∀ {R S T : Schema 𝒯} (F : SchemaMapping R S) (G : SchemaMapping S T),
        hat (F.comp G) ≅ hat F ≫ hat G),
      (∀ {R S T U : Schema 𝒯} (F : SchemaMapping R S) (G : SchemaMapping S T)
          (H : SchemaMapping T U),
        (hcomp (F.comp G) H).hom ≫ (hcomp F G).hom ▷ hat H ≫ (α_ (hat F) (hat G) (hat H)).hom =
          eqToHom (congrArg (hat (R := R) (S := U))
              (Category.assoc (obj := Schema 𝒯) F G H)) ≫
            (hcomp F (G.comp H)).hom ≫ hat F ◁ (hcomp G H).hom) ∧
      (∀ {R S : Schema 𝒯} (F : SchemaMapping R S),
        (hcomp (SchemaMapping.id R) F).hom ≫ (hid R).hom ▷ hat F ≫ (λ_ (hat F)).hom =
          eqToHom (congrArg (hat (R := R) (S := S)) (Category.id_comp (obj := Schema 𝒯) F))) ∧
      (∀ {R S : Schema 𝒯} (F : SchemaMapping R S),
        (hcomp F (SchemaMapping.id S)).hom ≫ hat F ◁ (hid S).hom ≫ (ρ_ (hat F)).hom =
          eqToHom (congrArg (hat (R := R) (S := S)) (Category.comp_id (obj := Schema 𝒯) F))) := by
  refine ⟨hatIdIso, fun F G => hatCompIso F G, ?_, ?_, ?_⟩
  · intro R S T U F G H
    have e : eqToHom (congrArg (hat (R := R) (S := U))
        (Category.assoc (obj := Schema 𝒯) F G H)) = 𝟙 (hat (F.comp (G.comp H))) :=
      eqToHom_refl _ _
    exact (hat_assoc_bimod F G H).trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) e.symm))
  · intro R S F
    exact (hat_leftUnit_bimod F).trans (eqToHom_refl _ _).symm
  · intro R S F
    exact (hat_rightUnit_bimod F).trans (eqToHom_refl _ _).symm

/-- **`F N G ≅ F̂ ⊙ N ⊙ Ǧ`, natural in `N` (paper form of `restrict_iso`).** A chosen family of
isos `e_N`, natural in bimodule morphisms `θ : N ⟶ N'`: `(F θ G) ; e_{N'} = e_N ; (F̂ ◁ θ ▷ Ǧ)`. -/
theorem restrict_iso_natural_paper {R S R' S' : Schema 𝒯} (F : SchemaMapping R R')
    (G : SchemaMapping S S') :
    ∃ e : ∀ N : Bimodule R' S',
        Bimodule.restrict N F G ≅ F.companion.comp (N.comp G.conjoint),
      ∀ {N N' : Bimodule R' S'} (θ : N ⟶ N'),
        Bimodule.restrictMap F G θ ≫ (e N').hom =
          (e N).hom ≫ Bimodule.whiskerLeft F.companion (Bimodule.whiskerRight θ G.conjoint) := by
  refine ⟨fun N => restrictIso F G N, fun {N N'} θ => ?_⟩
  apply Bimodule.hom_ext; apply NatTrans.ext; funext X
  change (delta G).map (θ.φ.app (Opposite.op (F.collage.obj X.unop))) ≫ 𝟙 _ ≫
      ((conjLambdaIso G).inv.app (N'.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
        (N'.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) ≫ 𝟙 _ ≫ 𝟙 _) =
    (𝟙 _ ≫ ((conjLambdaIso G).inv.app (N.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
        (N.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) ≫ 𝟙 _ ≫ 𝟙 _)) ≫
      (Bimodule.lambdaMap (Bimodule.whiskerRight θ G.conjoint)).app
        ((yInst R').obj (Opposite.op (F.collage.obj X.unop)))
  change (delta G).map (θ.φ.app (Opposite.op (F.collage.obj X.unop))) ≫
      (conjLambdaIso G).inv.app (N'.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
        (N'.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) =
    (conjLambdaIso G).inv.app (N.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
      (N.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) ≫
      (Bimodule.lambdaMap (Bimodule.whiskerRight θ G.conjoint)).app
        ((yInst R').obj (Opposite.op (F.collage.obj X.unop)))
  have h2 := (conjLambdaIso G).inv.naturality (θ.φ.app (Opposite.op (F.collage.obj X.unop)))
  have h1 := Bimodule.lambdaUnit_lambdaMap_app (Bimodule.whiskerRight θ G.conjoint)
    (Opposite.op (F.collage.obj X.unop))
  exact (Category.assoc _ _ _).symm.trans ((h2 =≫ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1.symm)))

end HData

end AlgDB
