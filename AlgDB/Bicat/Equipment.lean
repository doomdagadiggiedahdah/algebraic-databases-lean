import AlgDB.Bicat.Horizontal
import AlgDB.Paper.R8_15d
import AlgDB.Paper.D5_11
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import AlgDB.Paper.P7_3
import AlgDB.Paper.P8_6

/-!
# Wood-style equipment on `H(𝔻ata)`: companions `F̂ ⊣ F̌` (P8.14 / R8.15)

`ref/paper.txt` lines 4554-4577:

Paper, Prop 8.14 / Remark 8.15 (ref/paper.txt lines 4554-4577), summary: 𝔻ata is an equipment. Cartesian fillers exist: for niches F, G and a bimodule N, the filler is the bimodule F N G of Section 8.12. For a schema mapping F : R → S, the companion F̂ = y ∘ F̃ᵒᵖ and conjoint F̌ = Δ_F ∘ y (42) are bimodules, and F̂ ⊙ N ⊙ Ǧ in 𝔻ata matches the paper's expression.

The equivalence is presented in Wood's style: as the horizontal bicategory H(𝔻ata), together with a companion 1-cell F̂ for every schema mapping F, pseudo-functorial in F and with a right adjoint F̌ in H(𝔻ata). The 2-cells of 𝔻ata with vertical boundary (F, G) become globular cells M ⟶ F N G (`DataCell`), which is the paper's own definition in D8.13. The isomorphism F N G ≅ F̂ ⊙ N ⊙ Ǧ (`restrict_iso`) gives the Wood-style form. The equivalence "Wood equipment = framed bicategory" (Shulman) is cited, not formalised. The double category 𝔻ata itself is not built in this file.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite Bicategory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

variable {R S T R' S' : Schema 𝒯}

/-- The companion `F̂ = y ∘ F̃ᵒᵖ : R ⇸ S` as a 1-cell of `H(𝔻ata)` (paper (42)). -/
def hat (F : SchemaMapping R S) : of R ⟶ of S := F.companion

/-- The conjoint `F̌ = Δ_F ∘ y : S ⇸ R` as a 1-cell of `H(𝔻ata)` (paper (42)). -/
noncomputable def check (F : SchemaMapping R S) : of S ⟶ of R := F.conjoint

attribute [local instance] instance_hasColimits

open Functor

/-! ### Helper isos (objectwise identities, built by cases on the collage) -/

/-- `(id_R)~ ≅ 𝟭` with identity components. -/
def collageIdIso (R : Schema 𝒯) : (SchemaMapping.id R).collage ≅ 𝟭 R.Collage :=
  NatIso.ofComponents (fun X => match X with | .ent _ => Iso.refl _ | .ty _ => Iso.refl _)
    (by
      rintro (a | s) (b | t) f <;>
        first | exact PEmpty.elim f | exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `(F ; G)~ ≅ F̃ ⋙ G̃` with identity components. -/
def collageCompIso {S T : Schema 𝒯} (F : SchemaMapping R S) (G : SchemaMapping S T) :
    (F.comp G).collage ≅ F.collage ⋙ G.collage :=
  NatIso.ofComponents (fun X => match X with | .ent _ => Iso.refl _ | .ty _ => Iso.refl _)
    (by
      rintro (a | s) (b | t) f <;>
        first | exact PEmpty.elim f | exact (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp] theorem collageIdIso_inv_app_ty (R : Schema 𝒯) (τ : 𝒯) :
    (collageIdIso R).inv.app (.ty τ) = 𝟙 _ := rfl

@[simp] theorem collageCompIso_inv_app_ty {S T : Schema 𝒯} (F : SchemaMapping R S)
    (G : SchemaMapping S T) (τ : 𝒯) : (collageCompIso F G).inv.app (.ty τ) = 𝟙 _ := rfl

@[simp] theorem collageCompIso_inv_app_ιT {S T : Schema 𝒯} (F : SchemaMapping R S)
    (G : SchemaMapping S T) (τ : 𝒯) : (collageCompIso F G).inv.app (R.ιT.obj τ) = 𝟙 _ := rfl

@[simp] theorem companion_α_hom_app (F : SchemaMapping R S) (t : 𝒯ᵒᵖ) :
    F.companion.α.hom.app t = 𝟙 _ := rfl

/-- `Δ_{id} ≅ 𝟭` with identity components. -/
def deltaIdIso (R : Schema 𝒯) : delta (SchemaMapping.id R) ≅ 𝟭 (Instance R) :=
  NatIso.ofComponents
    (fun I => (IsInstance R).isoMk
      (NatIso.ofComponents (fun X => match X with | .ent _ => Iso.refl _ | .ty _ => Iso.refl _)
        (by rintro (a | s) (b | t) f <;> first | exact PEmpty.elim f | rfl)))
    (by
      intro I J f
      apply ObjectProperty.hom_ext
      ext X x
      cases X <;> rfl)

/-- `Δ_{F;G} ≅ Δ_G ⋙ Δ_F` with identity components. -/
def deltaCompIso {S T : Schema 𝒯} (F : SchemaMapping R S) (G : SchemaMapping S T) :
    delta (F.comp G) ≅ delta G ⋙ delta F :=
  NatIso.ofComponents
    (fun I => (IsInstance R).isoMk
      (NatIso.ofComponents (fun X => match X with | .ent _ => Iso.refl _ | .ty _ => Iso.refl _)
        (by rintro (a | s) (b | t) f <;> first | exact PEmpty.elim f | rfl)))
    (by
      intro I J f
      apply ObjectProperty.hom_ext
      ext X x
      cases X <;> rfl)

/-- `Λ_{F̌} ≅ Δ_F` as data: `Λ_{F̌} = Lan_y(Δ_F ∘ y) ≅ Δ_F ∘ Lan_y y ≅ Δ_F` (`Δ_F` is a left
adjoint, P7.3, so it preserves the pointwise Kan extension). -/
noncomputable def conjLambdaIso (F : SchemaMapping R S) : F.conjoint.Lambda ≅ delta F :=
  haveI := P7_3.delta_isLeftAdjoint F
  (pointwiseLeftKanExtensionCompIsoOfPreserves (delta F) (yInst S) (yInst S)).symm ≪≫
    isoWhiskerRight (Bimodule.lambdaUnitIso S) (delta F) ≪≫ (delta F).leftUnitor

theorem lambdaUnit_conjLambdaIso_hom_app (F : SchemaMapping R S) (X : S.Collageᵒᵖ) :
    F.conjoint.lambdaUnit.app X ≫ (conjLambdaIso F).hom.app ((yInst S).obj X) = 𝟙 _ := by
  haveI := P7_3.delta_isLeftAdjoint F
  have h1 := pointwiseLeftKanExtensionCompIsoOfPreserves_fac_app (delta F) (yInst S) (yInst S) X
  have h2 := Bimodule.lambdaUnit_lambdaUnitIso_hom_app S X
  change F.conjoint.lambdaUnit.app X ≫
    (pointwiseLeftKanExtensionCompIsoOfPreserves (delta F) (yInst S) (yInst S)).inv.app _ ≫
      (delta F).map ((Bimodule.lambdaUnitIso S).hom.app _) ≫ 𝟙 _ = 𝟙 _
  erw [Category.comp_id, reassoc_of% h1, ← (delta F).map_comp, h2, (delta F).map_id]
  rfl

theorem conjLambdaIso_inv_app (F : SchemaMapping R S) (X : S.Collageᵒᵖ) :
    (conjLambdaIso F).inv.app ((yInst S).obj X) = F.conjoint.lambdaUnit.app X := by
  exact ((Iso.comp_hom_eq_id ((conjLambdaIso F).app ((yInst S).obj X))).1
    (lambdaUnit_conjLambdaIso_hom_app F X)).symm

/-- `(F ; G)^ ≅ F̂ ⊙ Ĝ` as data. -/
noncomputable def hatCompIso {S T : Schema 𝒯} (F : SchemaMapping R S) (G : SchemaMapping S T) :
    (F.comp G).companion ≅ F.companion.comp G.companion :=
  haveI := G.companion.isIso_lambdaUnit
  Bimodule.isoMk
    ((Iso.refl _ : (F.comp G).companion.M ≅ (F.comp G).collage.op ⋙ yInst T) ≪≫
    isoWhiskerRight (NatIso.op (collageCompIso F G)).symm (yInst T) ≪≫
    (Iso.refl _ : (F.collage ⋙ G.collage).op ⋙ yInst T ≅ F.collage.op ⋙ G.companion.M) ≪≫
    isoWhiskerLeft F.collage.op (asIso G.companion.lambdaUnit) ≪≫
    (Iso.refl _ : F.collage.op ⋙ (yInst S ⋙ G.companion.Lambda) ≅
      (F.companion.comp G.companion).M)) (by
      apply NatTrans.ext; funext t
      simp [Bimodule.comp, Bimodule.postcomp, Bimodule.lambdaTypeIso, Iso.trans_hom,
        NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, companion_α_hom_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, IsIso.comp_inv_eq,
        Category.id_comp]
      change (yInst T).map ((collageCompIso F G).inv.app (R.ιT.obj t.unop)).op ≫
        G.companion.lambdaUnit.app (op (F.collage.obj (R.ιT.obj t.unop))) ≫ 𝟙 _ = _
      erw [collageCompIso_inv_app_ιT, op_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]
      rfl)

/-- `F N G ≅ F̂ ⊙ (N ⊙ Ǧ)` as data. -/
noncomputable def restrictIso (F : SchemaMapping R R') (G : SchemaMapping S S')
    (N : Bimodule R' S') :
    Bimodule.restrict N F G ≅ F.companion.comp (N.comp G.conjoint) :=
  Bimodule.isoMk
    ((Iso.refl _ : (Bimodule.restrict N F G).M ≅ F.collage.op ⋙ (N.M ⋙ delta G)) ≪≫
    isoWhiskerLeft F.collage.op (isoWhiskerLeft N.M (conjLambdaIso G).symm) ≪≫
    isoWhiskerLeft F.collage.op (@asIso _ _ _ _ (N.comp G.conjoint).lambdaUnit
      (N.comp G.conjoint).isIso_lambdaUnit) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    (Iso.refl _ : (F.collage.op ⋙ yInst R') ⋙ (N.comp G.conjoint).Lambda ≅
      (F.companion.comp (N.comp G.conjoint)).M)) (by
      apply NatTrans.ext; funext t
      simp [Bimodule.comp, Bimodule.postcomp, Bimodule.lambdaTypeIso, Iso.trans_hom,
        NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, companion_α_hom_app,
        Bimodule.restrict]
      haveI := (N.comp G.conjoint).isIso_lambdaUnit
      haveI := G.conjoint.isIso_lambdaUnit
      change (conjLambdaIso G).inv.app (N.M.obj (op (R'.ιT.obj t.unop))) ≫
        (N.comp G.conjoint).lambdaUnit.app (op (R'.ιT.obj t.unop)) ≫ 𝟙 _ ≫
        (N.comp G.conjoint).Lambda.map (𝟙 _) ≫
        inv ((N.comp G.conjoint).lambdaUnit.app (op (R'.ιT.obj t.unop))) ≫
        G.conjoint.Lambda.map (N.α.hom.app t) ≫
        inv (G.conjoint.lambdaUnit.app (op (S'.ιT.obj t.unop))) ≫ G.conjoint.α.hom.app t =
        (delta G).map (N.α.hom.app t) ≫ (deltaYNatIso G).hom.app t
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
        IsIso.hom_inv_id_assoc, ← NatTrans.naturality_assoc, conjLambdaIso_inv_app,
        IsIso.hom_inv_id_assoc]
      rfl)

/-- `(F ; G)ˇ ≅ Ǧ ⊙ F̌` as data. -/
noncomputable def checkCompIso {S T : Schema 𝒯} (F : SchemaMapping R S) (G : SchemaMapping S T) :
    (F.comp G).conjoint ≅ G.conjoint.comp F.conjoint :=
  Bimodule.isoMk
    ((Iso.refl _ : (F.comp G).conjoint.M ≅ yInst T ⋙ delta (F.comp G)) ≪≫
    isoWhiskerLeft (yInst T) (deltaCompIso F G) ≪≫
    (Iso.refl _ : yInst T ⋙ delta G ⋙ delta F ≅ G.conjoint.M ⋙ delta F) ≪≫
    isoWhiskerLeft G.conjoint.M (conjLambdaIso F).symm ≪≫
    (Iso.refl _ : G.conjoint.M ⋙ F.conjoint.Lambda ≅ (G.conjoint.comp F.conjoint).M)) (by
      haveI := F.conjoint.isIso_lambdaUnit
      apply NatTrans.ext; funext t
      simp [Bimodule.comp, Bimodule.postcomp, Bimodule.lambdaTypeIso, Iso.trans_hom,
        NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
        Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
      change (deltaCompIso F G).hom.app ((yInst T).obj (op (T.ιT.obj t.unop))) ≫
        (conjLambdaIso F).inv.app (G.conjoint.M.obj (op (T.ιT.obj t.unop))) ≫ 𝟙 _ ≫
        F.conjoint.Lambda.map (G.conjoint.α.hom.app t) ≫
        inv (F.conjoint.lambdaUnit.app (op (S.ιT.obj (unop t)))) ≫ F.conjoint.α.hom.app t =
        (F.comp G).conjoint.α.hom.app t
      erw [Category.id_comp, ← NatTrans.naturality_assoc, conjLambdaIso_inv_app,
        IsIso.hom_inv_id_assoc]
      apply ObjectProperty.hom_ext
      ext x h
      cases x with
      | ent c => exact PEmpty.elim (show PEmpty from h)
      | ty s => rfl)

/-! ### The adjunction `Λ_{F̂} ⊣ Δ_F` (P8.6 with `Γ_{F̂} ≅ Δ_F` by Yoneda) -/

/-- `Γ_{F̂} ≅ Δ_F`: `S-Inst(y(F r), J) ≅ J(F r)` (Yoneda). -/
noncomputable def gammaHatIso (F : SchemaMapping R S) : F.companion.Gamma ≅ delta F :=
  NatIso.ofComponents
    (fun J => (IsInstance R).isoMk
      (NatIso.ofComponents (fun r => Equiv.toIso (Bimodule.yE (X := J) (op (F.collage.obj r))))
        (by
          intro r r' f; ext x
          exact Bimodule.yE_naturality_left (X := J) (F.collage.map f).op x)))
    (by
      intro J J' g
      apply ObjectProperty.hom_ext
      ext r x
      rfl)

/-- `Λ_{F̂} ⊣ Δ_F`. -/
noncomputable def hatAdj (F : SchemaMapping R S) : F.companion.Lambda ⊣ delta F :=
  (Adjunction.mkOfHomEquiv
    { homEquiv := Bimodule.lamHomEquiv F.companion
      homEquiv_naturality_left_symm := fun f g =>
        Bimodule.lamHomEquiv_naturality_left_symm F.companion f g
      homEquiv_naturality_right := fun f g =>
        Bimodule.lamHomEquiv_naturality_right F.companion f g }).ofNatIsoRight (gammaHatIso F)

theorem hatAdj_homEquiv (F : SchemaMapping R S) (I : Instance R) (J : Instance S)
    (f : F.companion.Lambda.obj I ⟶ J) :
    (hatAdj F).homEquiv I J f =
      Bimodule.lamHomEquiv F.companion I J f ≫ (gammaHatIso F).hom.app J := by
  rw [hatAdj, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.mkOfHomEquiv_homEquiv]

theorem yE_lamHomEquiv {S : Schema 𝒯} (M : Bimodule R S) (r : R.Collageᵒᵖ) (J : Instance S)
    (φ : M.Lambda.obj ((yInst R).obj r) ⟶ J) :
    Bimodule.yE r (Bimodule.lamHomEquiv M _ J φ) =
      (Bimodule.lamCocone M ((yInst R).obj r)).ι.app (CostructuredArrow.mk (𝟙 _)) ≫ φ := by
  have h := Bimodule.dense_fac (Bimodule.toCocone M φ) (CostructuredArrow.mk (𝟙 ((yInst R).obj r)))
  have h' : Bimodule.lamHomEquiv M _ J φ = (Bimodule.yE r).symm
      ((Bimodule.lamCocone M ((yInst R).obj r)).ι.app (CostructuredArrow.mk (𝟙 _)) ≫ φ) :=
    (Category.id_comp _).symm.trans h
  rw [h']
  exact Equiv.apply_symm_apply _ _

theorem lamCocone_mk_id {S : Schema 𝒯} (M : Bimodule R S) (r : R.Collageᵒᵖ) :
    (Bimodule.lamCocone M ((yInst R).obj r)).ι.app (CostructuredArrow.mk (𝟙 _)) =
      M.lambdaUnit.app r := by
  change M.lambdaUnit.app r ≫ M.Lambda.map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The key identity: the transpose of `Λ_{F̂}(y τ) ≅ y τ` is `y τ ≅ Δ_F (y τ)`. -/
theorem hatAdj_homEquiv_type (F : SchemaMapping R S) (t : 𝒯) :
    (hatAdj F).homEquiv _ _
      (haveI := F.companion.isIso_lambdaUnit
       (asIso F.companion.lambdaUnit).inv.app (op (R.ιT.obj t))) =
      (deltaYNatIso F).inv.app (op t) := by
  haveI := F.companion.isIso_lambdaUnit
  have hc : (Bimodule.lamCocone F.companion ((yInst R).obj (op (R.ιT.obj t)))).ι.app
      (CostructuredArrow.mk (𝟙 _)) ≫ (asIso F.companion.lambdaUnit).inv.app (op (R.ιT.obj t)) =
      𝟙 _ := by
    rw [lamCocone_mk_id]
    exact (asIso F.companion.lambdaUnit).hom_inv_id_app _
  rw [hatAdj_homEquiv]
  apply (Bimodule.yE (op (R.ιT.obj t))).injective
  rw [Bimodule.yE_comp, yE_lamHomEquiv, hc]
  rfl

/-- The unit `U_R ⇒ F̂ ⊙ F̌`: `y ⟶ Δ_F Λ_{F̂} y ≅ Δ_F F̂ ≅ Λ_{F̌} F̂`. -/
noncomputable def adjUnit (F : SchemaMapping R S) :
    Bimodule.unit R ⟶ F.companion.comp F.conjoint :=
  haveI := F.companion.isIso_lambdaUnit
  ⟨(whiskerLeft (yInst R) (hatAdj F).unit ≫
      whiskerRight (asIso F.companion.lambdaUnit).inv (delta F) ≫
      whiskerLeft F.companion.M (conjLambdaIso F).inv :
      yInst R ⟶ F.companion.M ⋙ F.conjoint.Lambda), by
    apply NatTrans.ext; funext t
    simp [Bimodule.comp, Bimodule.postcomp, Bimodule.lambdaTypeIso, Iso.trans_hom,
      NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, companion_α_hom_app]
    haveI := F.conjoint.isIso_lambdaUnit
    change ((hatAdj F).unit.app ((yInst R).obj (op (R.ιT.obj t.unop))) ≫
      (delta F).map ((asIso F.companion.lambdaUnit).inv.app (op (R.ιT.obj t.unop))) ≫
      (conjLambdaIso F).inv.app ((yInst S).obj (op (S.ιT.obj t.unop)))) ≫
      F.conjoint.Lambda.map (𝟙 _) ≫ inv (F.conjoint.lambdaUnit.app (op (S.ιT.obj (unop t)))) ≫
      F.conjoint.α.hom.app t = 𝟙 _
    have h := hatAdj_homEquiv_type F t.unop
    rw [Adjunction.homEquiv_unit] at h
    erw [reassoc_of% h, conjLambdaIso_inv_app, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.assoc, IsIso.hom_inv_id_assoc]
    exact (deltaYNatIso F).inv_hom_id_app t⟩

/-- The counit `F̌ ⊙ F̂ ⇒ U_S`: the counit of `Λ_{F̂} ⊣ Δ_F` at representables. -/
noncomputable def adjCounit (F : SchemaMapping R S) :
    F.conjoint.comp F.companion ⟶ Bimodule.unit S :=
  ⟨(whiskerLeft (yInst S) (hatAdj F).counit : F.conjoint.M ⋙ F.companion.Lambda ⟶ yInst S), by
    apply NatTrans.ext; funext t
    simp [Bimodule.comp, Bimodule.postcomp, Bimodule.lambdaTypeIso, Iso.trans_hom,
      NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, companion_α_hom_app]
    haveI := F.companion.isIso_lambdaUnit
    change (hatAdj F).counit.app ((yInst S).obj (op (S.ιT.obj t.unop))) ≫ 𝟙 _ =
      F.companion.Lambda.map ((deltaYNatIso F).hom.app t) ≫
      inv (F.companion.lambdaUnit.app (op (R.ιT.obj (unop t)))) ≫ 𝟙 _
    have hi : (asIso F.companion.lambdaUnit).inv.app (op (R.ιT.obj t.unop)) =
        inv (F.companion.lambdaUnit.app (op (R.ιT.obj (unop t)))) :=
      IsIso.eq_inv_of_hom_inv_id ((asIso F.companion.lambdaUnit).hom_inv_id_app _)
    have h := hatAdj_homEquiv_type F t.unop
    rw [hi] at h
    have hs := congrArg ((hatAdj F).homEquiv _ _).symm h
    rw [Equiv.symm_apply_apply] at hs
    erw [Adjunction.homEquiv_counit] at hs
    erw [Category.comp_id, Category.comp_id, hs, ← F.companion.Lambda.map_comp_assoc,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl⟩

/-- Generic triangle-identity computation used for `adj_left_triangle`. -/
theorem adj_aux {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {G : D ⥤ C} (A : L ⊣ G)
    {c : C} {d : D} {Z : C} (v : d ≅ L.obj c) (w : G.obj d ≅ Z) :
    L.map (A.unit.app c ≫ G.map v.inv ≫ w.hom) ≫ (L.mapIso w).inv ≫ A.counit.app d = v.inv := by
  rw [Functor.mapIso_inv, L.map_comp, L.map_comp, Category.assoc, Category.assoc,
    ← L.map_comp_assoc w.hom, w.hom_inv_id, L.map_id, Category.id_comp]
  erw [A.counit_naturality, A.left_triangle_components_assoc]

theorem adj_left_triangle (F : SchemaMapping R S) :
    Bimodule.whiskerRight (adjUnit F) F.companion ≫
      (Bimodule.associator F.companion F.conjoint F.companion).hom ≫
      Bimodule.whiskerLeft F.companion (adjCounit F) =
    (Bimodule.leftUnitor F.companion).hom ≫ (Bimodule.rightUnitor F.companion).inv := by
  haveI := F.companion.isIso_lambdaUnit
  haveI := F.conjoint.isIso_lambdaUnit
  haveI := (F.conjoint.comp F.companion).isIso_lambdaUnit
  haveI := (Bimodule.unit S).isIso_lambdaUnit
  apply Bimodule.hom_ext; apply NatTrans.ext; funext X
  let Y : S.Collageᵒᵖ := op (F.collage.obj X.unop)
  haveI : IsIso (F.companion.lambdaUnit.app X) := NatIso.isIso_app_of_isIso _ X
  haveI : IsIso (F.conjoint.lambdaUnit.app Y) := NatIso.isIso_app_of_isIso _ Y
  haveI : IsIso ((F.conjoint.comp F.companion).lambdaUnit.app Y) := NatIso.isIso_app_of_isIso _ Y
  haveI : IsIso ((Bimodule.unit S).lambdaUnit.app Y) := NatIso.isIso_app_of_isIso _ Y
  have hL : (Bimodule.leftUnitor F.companion).hom.φ.app X =
      (asIso F.companion.lambdaUnit).inv.app X := rfl
  have hU : (Bimodule.lambdaUnitIso S).inv.app ((yInst S).obj Y) =
      (Bimodule.unit S).lambdaUnit.app Y :=
    ((Iso.comp_hom_eq_id ((Bimodule.lambdaUnitIso S).app _)).1
      (Bimodule.lambdaUnit_lambdaUnitIso_hom_app S Y)).symm
  have hb : (Bimodule.lambdaMap (adjCounit F)).app ((yInst S).obj Y) =
      inv ((F.conjoint.comp F.companion).lambdaUnit.app Y) ≫ (adjCounit F).φ.app Y ≫
        (Bimodule.unit S).lambdaUnit.app Y := by
    have := Bimodule.inv_lambdaUnit_app (adjCounit F) Y
    rw [IsIso.comp_inv_eq] at this
    rw [this, Category.assoc]
  have ha : (Bimodule.lambdaCompIso F.conjoint F.companion).inv.app ((yInst S).obj Y) ≫
      inv ((F.conjoint.comp F.companion).lambdaUnit.app Y) =
      (F.companion.Lambda.mapIso ((asIso F.conjoint.lambdaUnit).app Y)).inv :=
    (Bimodule.inv_lambdaCompIso_app F.conjoint F.companion Y).symm.trans
      (IsIso.inv_eq_of_hom_inv_id
        (f := (F.companion.Lambda.mapIso ((asIso F.conjoint.lambdaUnit).app Y)).hom)
        (F.companion.Lambda.mapIso ((asIso F.conjoint.lambdaUnit).app Y)).hom_inv_id)
  have hη : (adjUnit F).φ.app X = (hatAdj F).unit.app ((yInst R).obj X) ≫
      (delta F).map ((asIso F.companion.lambdaUnit).inv.app X) ≫ F.conjoint.lambdaUnit.app Y := by
    rw [← conjLambdaIso_inv_app]; rfl
  have hε : (adjCounit F).φ.app Y = (hatAdj F).counit.app ((yInst S).obj Y) := rfl
  simp only [Bimodule.comp_φ_app, Bimodule.whiskerRight_φ_app, Bimodule.associator_hom_φ_app,
    Bimodule.whiskerLeft_φ_app, Bimodule.rightUnitor_inv_φ_app]
  have C' : F.companion.Lambda.map ((adjUnit F).φ.app X) ≫
      (F.companion.Lambda.mapIso ((asIso F.conjoint.lambdaUnit).app Y)).inv ≫ (adjCounit F).φ.app Y =
      ((asIso F.companion.lambdaUnit).app X).inv := by
    rw [hη, hε]
    exact adj_aux (hatAdj F) ((asIso F.companion.lambdaUnit).app X)
      ((asIso F.conjoint.lambdaUnit).app Y)
  change F.companion.Lambda.map ((adjUnit F).φ.app X) ≫
      (F.conjoint.lambdaCompIso F.companion).inv.app ((yInst S).obj Y) ≫
        (Bimodule.lambdaMap (adjCounit F)).app ((yInst S).obj Y) =
    (Bimodule.leftUnitor F.companion).hom.φ.app X ≫
      (Bimodule.lambdaUnitIso S).inv.app ((yInst S).obj Y)
  rw [hL, hU, hb]
  erw [reassoc_of% ha, reassoc_of% C']
  rfl

/-- Generic triangle-identity computation used for `adj_right_triangle`. -/
theorem adj_aux2 {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {G Hc : D ⥤ C}
    (A : L ⊣ G) (e : Hc ≅ G) {P : C ⥤ C} (p : P ⟶ 𝟭 C) (θ : P ⟶ L ⋙ Hc)
    (K : θ ≫ Functor.whiskerLeft L e.hom = p ≫ A.unit) {d : D} (w : G.obj d ⟶ Hc.obj d)
    (hw : w ≫ e.hom.app d = 𝟙 _) :
    θ.app (G.obj d) ≫ Hc.map (A.counit.app d) = p.app (G.obj d) ≫ w := by
  rw [← cancel_mono (e.hom.app d), Category.assoc, Category.assoc, hw]
  erw [Category.comp_id, e.hom.naturality]
  have hK := congrArg (fun t => NatTrans.app t (G.obj d)) K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hK
  erw [reassoc_of% hK, A.right_triangle_components, Category.comp_id]

theorem adj_aux3 {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {G Hc : D ⥤ C}
    (A : L ⊣ G) (e : Hc ≅ G) {c : C} {m : D} (v : m ≅ L.obj c) :
    (A.unit.app c ≫ G.map v.inv ≫ e.inv.app m) ≫ Hc.map v.hom ≫ e.hom.app (L.obj c) =
      A.unit.app c := by
  rw [e.hom.naturality, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← G.map_comp, v.inv_hom_id, G.map_id]
  exact Category.comp_id _

theorem leftZigzag_eq' {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
  dsimp only [leftZigzag]; bicategory

theorem rightZigzag_eq' {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
  dsimp only [rightZigzag]; bicategory

/-- Claim K: `Λ(η)` followed by `Λ_{F̂⊙F̌} ≅ Λ_{F̂} ⋙ Λ_{F̌} ≅ Λ_{F̂} ⋙ Δ_F` is the unit of
`Λ_{F̂} ⊣ Δ_F`. -/
theorem adj_unit_K (F : SchemaMapping R S) :
    (Bimodule.lambdaMap (adjUnit F) ≫ (Bimodule.lambdaCompIso F.companion F.conjoint).hom) ≫
      Functor.whiskerLeft F.companion.Lambda (conjLambdaIso F).hom =
    (Bimodule.lambdaUnitIso R).hom ≫ (hatAdj F).unit := by
  haveI := F.companion.isIso_lambdaUnit
  apply Bimodule.lambda_hom_ext
  apply NatTrans.ext; funext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
  rw [Bimodule.lambdaUnit_lambdaMap_app_assoc, Bimodule.lambdaUnit_lambdaCompIso_hom_app_assoc,
    Bimodule.lambdaUnit_lambdaUnitIso_hom_app_assoc]
  exact adj_aux3 (hatAdj F) (conjLambdaIso F) ((asIso F.companion.lambdaUnit).app X)

theorem adj_right_triangle (F : SchemaMapping R S) :
    Bimodule.whiskerLeft F.conjoint (adjUnit F) ≫
      (Bimodule.associator F.conjoint F.companion F.conjoint).inv ≫
      Bimodule.whiskerRight (adjCounit F) F.conjoint =
    (Bimodule.rightUnitor F.conjoint).hom ≫ (Bimodule.leftUnitor F.conjoint).inv := by
  apply Bimodule.hom_ext; apply NatTrans.ext; funext Y
  simp only [Bimodule.comp_φ_app, Bimodule.whiskerRight_φ_app, Bimodule.associator_inv_φ_app,
    Bimodule.whiskerLeft_φ_app, Bimodule.rightUnitor_hom_φ_app, Bimodule.leftUnitor_inv_φ_app]
  have h := adj_aux2 (hatAdj F) (conjLambdaIso F) (Bimodule.lambdaUnitIso R).hom _
    (adj_unit_K F) (d := (yInst S).obj Y) (F.conjoint.lambdaUnit.app Y)
    (lambdaUnit_conjLambdaIso_hom_app F Y)
  simp only [NatTrans.comp_app, Category.assoc] at h
  exact h

/-- **Companion ⊣ conjoint** (the Wood-equipment axiom, P8.14/R8.15): `F̂ ⊣ F̌` in `H(𝔻ata)`,
with unit `U_R ⇒ F̂ ⊙ F̌` and counit `F̌ ⊙ F̂ ⇒ U_S`. -/
theorem companion_adj_conjoint (F : SchemaMapping R S) :
    Nonempty (Bicategory.Adjunction (hat F) (check F)) :=
  ⟨{ unit := adjUnit F
     counit := adjCounit F
     left_triangle := by
       have h : leftZigzag (f := hat F) (g := check F) (adjUnit F) (adjCounit F) =
           adjUnit F ▷ hat F ≫ (α_ _ _ _).hom ≫ hat F ◁ adjCounit F := by
         exact leftZigzag_eq' _ _
       rw [h]; exact adj_left_triangle F
     right_triangle := by
       have h : rightZigzag (f := hat F) (g := check F) (adjUnit F) (adjCounit F) =
           check F ◁ (show 𝟙 (of R) ⟶ hat F ≫ check F from adjUnit F) ≫
             (α_ (check F) (hat F) (check F)).inv ≫
             (show check F ≫ hat F ⟶ 𝟙 (of S) from adjCounit F) ▷ check F := by
         exact rightZigzag_eq' _ _
       rw [h]; exact adj_right_triangle F }⟩

/-- The companion of an identity is the unit: `(id_R)^ ≅ U_R`. -/
theorem hat_id (R : Schema 𝒯) : Nonempty (hat (SchemaMapping.id R) ≅ 𝟙 (of R)) := by
  refine ⟨Bimodule.isoMk (isoWhiskerRight (NatIso.op (collageIdIso R)).symm (yInst R) ≪≫
    (Iso.refl _ : (𝟭 R.Collage).op ⋙ yInst R ≅ yInst R)) ?_⟩
  ext t : 2
  apply ObjectProperty.hom_ext
  ext x h
  exact Category.id_comp (obj := R.Collage) h

/-- Companions compose: `(F ; G)^ ≅ F̂ ⊙ Ĝ`. -/
theorem hat_comp (F : SchemaMapping R S) (G : SchemaMapping S T) :
    Nonempty (hat (F.comp G) ≅ hat F ≫ hat G) := ⟨hatCompIso F G⟩

/-- The conjoint of an identity is the unit: `(id_R)ˇ ≅ U_R`. -/
theorem check_id (R : Schema 𝒯) : Nonempty (check (SchemaMapping.id R) ≅ 𝟙 (of R)) := by
  refine ⟨Bimodule.isoMk (isoWhiskerLeft (yInst R) (deltaIdIso R) ≪≫ (yInst R).rightUnitor) ?_⟩
  ext t : 2
  apply ObjectProperty.hom_ext
  ext x h
  cases x with
  | ent c => exact PEmpty.elim (show PEmpty from h)
  | ty s => rfl

/-- Conjoints compose contravariantly: `(F ; G)ˇ ≅ Ǧ ⊙ F̌`. -/
theorem check_comp (F : SchemaMapping R S) (G : SchemaMapping S T) :
    Nonempty (check (F.comp G) ≅ check G ≫ check F) := ⟨checkCompIso F G⟩

/-- A 2-cell of 𝔻ata with vertical boundary `F : R → R'`, `G : S → S'`, top `M : R ⇸ S` and
bottom `N : R' ⇸ S'` (paper (39), Def 8.13): a bimodule morphism `M ⟶ F N G`. -/
abbrev DataCell (F : SchemaMapping R R') (G : SchemaMapping S S') (M : of R ⟶ of S)
    (N : of R' ⟶ of S') :=
  M ⟶ (show of R ⟶ of S from Bimodule.restrict N F G)

/-- The restriction `F N G` (S8.12) is `F̂ ⊙ N ⊙ Ǧ` in `H(𝔻ata)` (R8.15; this makes the
cartesian filler of P8.14 the Wood-style restriction). -/
theorem restrict_iso (F : SchemaMapping R R') (G : SchemaMapping S S') (N : of R' ⟶ of S') :
    Nonempty ((show of R ⟶ of S from Bimodule.restrict N F G) ≅ hat F ≫ N ≫ check G) :=
  ⟨restrictIso F G N⟩

/-- Hence a 2-cell of 𝔻ata is a globular 2-cell `M ⇒ F̂ ⊙ N ⊙ Ǧ` of `H(𝔻ata)`. -/
theorem dataCell_equiv (F : SchemaMapping R R') (G : SchemaMapping S S') (M : of R ⟶ of S)
    (N : of R' ⟶ of S') : Nonempty (DataCell F G M N ≃ (M ⟶ hat F ≫ N ≫ check G)) :=
  ⟨((restrict_iso F G N).some).homToEquiv⟩

end HData

end AlgDB
