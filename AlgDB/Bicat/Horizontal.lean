import AlgDB.Paper.L8_7
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The horizontal bicategory `H(𝔻ata)` of schemas and bimodules (Definition 8.13)

`ref/paper.txt` lines 4402-4450 (Definition 8.13), paraphrased: for bimodules M : R ⇸ S and N : S ⇸ T, the composite M ⊙ N is Λ_N ∘ M, a functor R̃ᵒᵖ → S-Inst → T-Inst (equation (40)). The unit bimodule U_R : R ⇸ R is the Yoneda embedding y : R̃ᵒᵖ → R-Inst, since Λ_M ∘ y ≅ M by (34). These data satisfy the double-category axioms of Definition 2.8, with vertical category Schema and horizontal bicategory H(𝔻ata)(R, S) = R Bimod S.

This file builds only the horizontal bicategory `H(𝔻ata)`, as a Mathlib `Bicategory`:
objects are schemas over `𝒯`, 1-cells are (weak, DB.5) bimodules, 2-cells are bimodule morphisms.
Composition is `M ⊙ N := Λ_N ∘ M` (`Bimodule.comp`, L8.7), the unit is `y` (`Bimodule.unit`).
The associator comes from L8.7.3 (`Λ_{N ⊙ P} ≅ Λ_N ⋙ Λ_P`), the left unitor from (34)
(`Λ_M ∘ y ≅ M`, S8.5) and the right unitor from L8.7.1 (`Λ_y ≅ id`).

`HData 𝒯` is a type synonym for `Schema 𝒯`, so that `⟶` means bimodules, not schema mappings
(D5.11's `Category (Schema 𝒯)`).
-/

universe u

set_option linter.style.haveILetI false

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace Bimodule

variable {R S T U : Schema 𝒯}

/-- Build an isomorphism of bimodules from an iso of underlying functors compatible with `α`. -/
def isoMk {M N : Bimodule R S} (e : M.M ≅ N.M)
    (h : Functor.whiskerLeft R.ιT.op e.hom ≫ N.α.hom = M.α.hom) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← h, ← Category.assoc, ← Functor.whiskerLeft_comp, e.inv_hom_id,
      Functor.whiskerLeft_id', Category.id_comp]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- `Λ` on bimodule morphisms: `η : N ⟶ N'` induces `Λ_N ⟶ Λ_{N'}` by the universal property of
the left Kan extension (34). -/
noncomputable def lambdaMap {N N' : Bimodule S T} (η : N ⟶ N') : N.Lambda ⟶ N'.Lambda :=
  haveI := N.lambda_isLeftKanExtension
  N.Lambda.descOfIsLeftKanExtension N.lambdaUnit N'.Lambda (η.φ ≫ N'.lambdaUnit)


/-- Maps out of `Λ_N` are determined by their restriction along the unit (Kan extension). -/
theorem lambda_hom_ext {N : Bimodule S T} {G : Instance S ⥤ Instance T} (a b : N.Lambda ⟶ G)
    (h : N.lambdaUnit ≫ Functor.whiskerLeft (yInst S) a =
      N.lambdaUnit ≫ Functor.whiskerLeft (yInst S) b) : a = b := by
  haveI := N.lambda_isLeftKanExtension
  exact Functor.hom_ext_of_isLeftKanExtension _ N.lambdaUnit a b h

@[reassoc]
theorem lambdaUnit_lambdaMap {N N' : Bimodule S T} (η : N ⟶ N') :
    N.lambdaUnit ≫ Functor.whiskerLeft (yInst S) (lambdaMap η) = η.φ ≫ N'.lambdaUnit := by
  haveI := N.lambda_isLeftKanExtension
  exact Functor.descOfIsLeftKanExtension_fac _ _ _ _

@[reassoc]
theorem lambdaUnit_lambdaMap_app {N N' : Bimodule S T} (η : N ⟶ N') (X : S.Collageᵒᵖ) :
    N.lambdaUnit.app X ≫ (lambdaMap η).app ((yInst S).obj X) = η.φ.app X ≫ N'.lambdaUnit.app X :=
  congrArg (fun t => NatTrans.app t X) (lambdaUnit_lambdaMap η)

@[reassoc]
theorem inv_lambdaUnit_app {N N' : Bimodule S T} (η : N ⟶ N') (X : S.Collageᵒᵖ) :
    (haveI := N'.isIso_lambdaUnit; (lambdaMap η).app ((yInst S).obj X) ≫ inv (N'.lambdaUnit.app X)) =
      (haveI := N.isIso_lambdaUnit; inv (N.lambdaUnit.app X) ≫ η.φ.app X) := by
  haveI := N.isIso_lambdaUnit; haveI := N'.isIso_lambdaUnit
  rw [IsIso.eq_inv_comp, ← Category.assoc, lambdaUnit_lambdaMap_app, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

theorem lambdaMap_id (N : Bimodule S T) : lambdaMap (𝟙 N) = 𝟙 N.Lambda :=
  lambda_hom_ext _ _ (by rw [lambdaUnit_lambdaMap]; rfl)

theorem lambdaMap_comp {N N' N'' : Bimodule S T} (η : N ⟶ N') (θ : N' ⟶ N'') :
    lambdaMap (η ≫ θ) = lambdaMap η ≫ lambdaMap θ :=
  lambda_hom_ext _ _ (by
    rw [lambdaUnit_lambdaMap, Functor.whiskerLeft_comp, lambdaUnit_lambdaMap_assoc,
      lambdaUnit_lambdaMap]; rfl)

/-- `Λ_y ≅ id_{S-Inst}` as data (L8.7.1). -/
noncomputable def lambdaUnitIso (S : Schema 𝒯) : (unit S).Lambda ≅ 𝟭 (Instance S) := by
  haveI := yInst_isDense S
  have h1 : (𝟭 (Instance S)).IsLeftKanExtension (yInst S).rightUnitor.inv := inferInstance
  have h2 : (unit S).Lambda.IsLeftKanExtension (F := yInst S) (L := yInst S)
      (unit S).lambdaUnit := (unit S).lambda_isLeftKanExtension
  exact Functor.leftKanExtensionUnique (F := yInst S) (L := yInst S) _ (unit S).lambdaUnit _
    (yInst S).rightUnitor.inv

/-- `Λ_{M ⊙ N} ≅ Λ_M ⋙ Λ_N` as data (L8.7.3). -/
noncomputable def lambdaCompIso (M : Bimodule R S) (N : Bimodule S T) :
    (M.comp N).Lambda ≅ M.Lambda ⋙ N.Lambda :=
  haveI : N.Lambda.IsLeftAdjoint := (N.lambda_adj_gamma.some).isLeftAdjoint
  (Functor.pointwiseLeftKanExtensionCompIsoOfPreserves N.Lambda M.M (yInst R)).symm

@[reassoc]
theorem lambdaUnit_lambdaCompIso_hom_app (M : Bimodule R S) (N : Bimodule S T)
    (X : R.Collageᵒᵖ) :
    (M.comp N).lambdaUnit.app X ≫ (lambdaCompIso M N).hom.app ((yInst R).obj X) =
      N.Lambda.map (M.lambdaUnit.app X) := by
  haveI : N.Lambda.IsLeftAdjoint := (N.lambda_adj_gamma.some).isLeftAdjoint
  exact Functor.pointwiseLeftKanExtensionCompIsoOfPreserves_fac_app N.Lambda M.M (yInst R) X

@[reassoc]
theorem lambdaUnit_lambdaUnitIso_hom_app (S : Schema 𝒯) (X : S.Collageᵒᵖ) :
    (unit S).lambdaUnit.app X ≫ (lambdaUnitIso S).hom.app ((yInst S).obj X) = 𝟙 _ := by
  haveI := yInst_isDense S
  haveI h2 : (unit S).Lambda.IsLeftKanExtension (F := yInst S) (L := yInst S)
      (unit S).lambdaUnit := (unit S).lambda_isLeftKanExtension
  refine (Functor.descOfIsLeftKanExtension_fac_app (F := yInst S) (L := yInst S) (unit S).Lambda
    (unit S).lambdaUnit (𝟭 _) ((Iso.refl _).hom ≫ (yInst S).rightUnitor.inv) X).trans ?_
  simp
  rfl

theorem inv_lambdaCompIso_app (M : Bimodule R S) (N : Bimodule S T) (X : R.Collageᵒᵖ) :
    (haveI := M.isIso_lambdaUnit; inv (N.Lambda.map (M.lambdaUnit.app X))) =
      (haveI := (M.comp N).isIso_lambdaUnit
       (lambdaCompIso M N).inv.app ((yInst R).obj X) ≫ inv ((M.comp N).lambdaUnit.app X)) := by
  haveI := (M.comp N).isIso_lambdaUnit; haveI := M.isIso_lambdaUnit
  apply IsIso.inv_eq_of_hom_inv_id
  have h := lambdaUnit_lambdaCompIso_hom_app M N X
  erw [← h]
  erw [Category.assoc, Iso.hom_inv_id_app_assoc, IsIso.hom_inv_id]

/-- Left whiskering `M ◁ η : M ⊙ N ⟶ M ⊙ N'`, i.e. `Λ_η ∘ M`. -/
noncomputable def whiskerLeft (M : Bimodule R S) {N N' : Bimodule S T} (η : N ⟶ N') :
    M.comp N ⟶ M.comp N' :=
  ⟨Functor.whiskerLeft M.M (lambdaMap η), by
    haveI := N.isIso_lambdaUnit; haveI := N'.isIso_lambdaUnit
    apply NatTrans.ext; funext t
    have h := NatTrans.congr_app η.comm t
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj] at h
    simp [comp, postcomp, lambdaTypeIso]
    rw [← NatTrans.naturality_assoc, inv_lambdaUnit_app_assoc, h]⟩

/-- Right whiskering `η ▷ N : M ⊙ N ⟶ M' ⊙ N`, i.e. `Λ_N ∘ η`. -/
noncomputable def whiskerRight {M M' : Bimodule R S} (η : M ⟶ M') (N : Bimodule S T) :
    M.comp N ⟶ M'.comp N :=
  ⟨Functor.whiskerRight η.φ N.Lambda, by
    haveI := N.isIso_lambdaUnit
    apply NatTrans.ext; funext t
    have h := NatTrans.congr_app η.comm t
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj] at h
    simp [comp, postcomp, lambdaTypeIso]
    rw [← Functor.map_comp_assoc, h]⟩

/-- The associator `(M ⊙ N) ⊙ P ≅ M ⊙ (N ⊙ P)`, from L8.7.3. -/
noncomputable def associator (M : Bimodule R S) (N : Bimodule S T) (P : Bimodule T U) :
    (M.comp N).comp P ≅ M.comp (N.comp P) :=
  isoMk (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft M.M (lambdaCompIso N P).symm)
    (by
      haveI := N.isIso_lambdaUnit; haveI := P.isIso_lambdaUnit; haveI := (N.comp P).isIso_lambdaUnit
      apply NatTrans.ext; funext t
      simp [comp, postcomp, lambdaTypeIso, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
      erw [← (lambdaCompIso N P).inv.naturality_assoc]
      erw [inv_lambdaCompIso_app N P (op (S.ιT.obj (unop t)))]
      erw [Category.assoc]
      rfl)

/-- The left unitor `U_R ⊙ M = Λ_M ∘ y ≅ M` (paper (34), S8.5). -/
noncomputable def leftUnitor (M : Bimodule R S) : (unit R).comp M ≅ M :=
  haveI := M.isIso_lambdaUnit
  isoMk (asIso M.lambdaUnit).symm (by
    apply NatTrans.ext; funext t
    simp [comp, postcomp, lambdaTypeIso, unit]
    )

/-- The right unitor `M ⊙ U_S = Λ_y ∘ M ≅ M` (L8.7.1). -/
noncomputable def rightUnitor (M : Bimodule R S) : M.comp (unit S) ≅ M :=
  isoMk (Functor.isoWhiskerLeft M.M (lambdaUnitIso S) ≪≫ M.M.rightUnitor) (by
    haveI := (unit S).isIso_lambdaUnit
    apply NatTrans.ext; funext t
    have he := IsIso.inv_eq_of_hom_inv_id
      (lambdaUnit_lambdaUnitIso_hom_app S (op (S.ιT.obj (unop t))))
    simp [comp, postcomp, lambdaTypeIso, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
    erw [he, (lambdaUnitIso S).hom.naturality_assoc]
    exact (Category.comp_id _).symm)

/-! ### Component formulas for the structure 2-cells -/

@[simp] theorem comp_φ_app {M N P : Bimodule R S} (f : M ⟶ N) (g : N ⟶ P) (X : R.Collageᵒᵖ) :
    (f ≫ g).φ.app X = f.φ.app X ≫ g.φ.app X := rfl

@[simp] theorem id_φ_app (M : Bimodule R S) (X : R.Collageᵒᵖ) :
    (𝟙 M : M ⟶ M).φ.app X = 𝟙 _ := rfl

@[simp] theorem whiskerLeft_φ_app (M : Bimodule R S) {N N' : Bimodule S T} (η : N ⟶ N')
    (X : R.Collageᵒᵖ) : (whiskerLeft M η).φ.app X = (lambdaMap η).app (M.M.obj X) := rfl

@[simp] theorem whiskerRight_φ_app {M M' : Bimodule R S} (η : M ⟶ M') (N : Bimodule S T)
    (X : R.Collageᵒᵖ) : (whiskerRight η N).φ.app X = N.Lambda.map (η.φ.app X) := rfl

@[simp] theorem associator_hom_φ_app (M : Bimodule R S) (N : Bimodule S T) (P : Bimodule T U)
    (X : R.Collageᵒᵖ) :
    (associator M N P).hom.φ.app X = (lambdaCompIso N P).inv.app (M.M.obj X) :=
  Category.id_comp _

@[simp] theorem associator_inv_φ_app (M : Bimodule R S) (N : Bimodule S T) (P : Bimodule T U)
    (X : R.Collageᵒᵖ) :
    (associator M N P).inv.φ.app X = (lambdaCompIso N P).hom.app (M.M.obj X) :=
  Category.comp_id _

theorem leftUnitor_hom_φ_app_comp (M : Bimodule R S) (X : R.Collageᵒᵖ) :
    (leftUnitor M).hom.φ.app X ≫ M.lambdaUnit.app X = 𝟙 _ := by
  haveI := M.isIso_lambdaUnit
  exact NatTrans.congr_app (asIso M.lambdaUnit).inv_hom_id X

@[simp] theorem leftUnitor_inv_φ_app (M : Bimodule R S) (X : R.Collageᵒᵖ) :
    (leftUnitor M).inv.φ.app X = M.lambdaUnit.app X := rfl

@[simp] theorem rightUnitor_hom_φ_app (M : Bimodule R S) (X : R.Collageᵒᵖ) :
    (rightUnitor M).hom.φ.app X = (lambdaUnitIso S).hom.app (M.M.obj X) :=
  Category.comp_id _

@[simp] theorem rightUnitor_inv_φ_app (M : Bimodule R S) (X : R.Collageᵒᵖ) :
    (rightUnitor M).inv.φ.app X = (lambdaUnitIso S).inv.app (M.M.obj X) :=
  Category.id_comp _

/-! ### Naturality of `Λ_{N ⊙ P} ≅ Λ_N ⋙ Λ_P` and the coherence identities on `Λ` -/

theorem lambdaMap_whiskerLeft (N : Bimodule S T) {P P' : Bimodule T U} (η : P ⟶ P') :
    lambdaMap (whiskerLeft N η) ≫ (lambdaCompIso N P').hom =
      (lambdaCompIso N P).hom ≫ Functor.whiskerLeft N.Lambda (lambdaMap η) := by
  apply lambda_hom_ext
  apply NatTrans.ext; funext X
  simp only [Functor.whiskerLeft_comp, NatTrans.comp_app, Functor.whiskerLeft_app]
  erw [lambdaUnit_lambdaMap_app_assoc, lambdaUnit_lambdaCompIso_hom_app,
    lambdaUnit_lambdaCompIso_hom_app_assoc]
  exact ((lambdaMap η).naturality _).symm

theorem lambdaMap_whiskerRight {N N' : Bimodule S T} (η : N ⟶ N') (P : Bimodule T U) :
    lambdaMap (whiskerRight η P) ≫ (lambdaCompIso N' P).hom =
      (lambdaCompIso N P).hom ≫ Functor.whiskerRight (lambdaMap η) P.Lambda := by
  apply lambda_hom_ext
  apply NatTrans.ext; funext X
  simp only [Functor.whiskerLeft_comp, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  erw [lambdaUnit_lambdaMap_app_assoc, lambdaUnit_lambdaCompIso_hom_app,
    lambdaUnit_lambdaCompIso_hom_app_assoc]
  have := congrArg P.Lambda.map (lambdaUnit_lambdaMap_app η X)
  simp only [Functor.map_comp] at this
  exact this.symm

theorem lambdaMap_associator (N : Bimodule S T) (P : Bimodule T U) {V : Schema 𝒯}
    (Q : Bimodule U V) :
    lambdaMap (associator N P Q).hom ≫ (lambdaCompIso N (P.comp Q)).hom ≫
        Functor.whiskerLeft N.Lambda (lambdaCompIso P Q).hom =
      (lambdaCompIso (N.comp P) Q).hom ≫
        Functor.whiskerRight (lambdaCompIso N P).hom Q.Lambda := by
  apply lambda_hom_ext
  apply NatTrans.ext; funext X
  simp only [Functor.whiskerLeft_comp, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  erw [lambdaUnit_lambdaMap_app_assoc (associator N P Q).hom X,
    lambdaUnit_lambdaCompIso_hom_app_assoc N (P.comp Q) X,
    lambdaUnit_lambdaCompIso_hom_app_assoc (N.comp P) Q X]
  erw [associator_hom_φ_app N P Q X]
  erw [(lambdaCompIso P Q).hom.naturality (N.lambdaUnit.app X)]
  erw [Iso.inv_hom_id_app_assoc]
  have := congrArg Q.Lambda.map (lambdaUnit_lambdaCompIso_hom_app N P X)
  rw [Functor.map_comp] at this
  exact this.symm

theorem lambdaMap_associator_inv (N : Bimodule S T) (P : Bimodule T U) {V : Schema 𝒯}
    (Q : Bimodule U V) (Y : Instance S) :
    Q.Lambda.map ((lambdaCompIso N P).inv.app Y) ≫ (lambdaCompIso (N.comp P) Q).inv.app Y ≫
        (lambdaMap (associator N P Q).hom).app Y =
      (lambdaCompIso P Q).inv.app (N.Lambda.obj Y) ≫ (lambdaCompIso N (P.comp Q)).inv.app Y := by
  have h := NatTrans.congr_app (lambdaMap_associator N P Q) Y
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  rw [← cancel_mono ((lambdaCompIso N (P.comp Q)).hom.app Y ≫
    (lambdaCompIso P Q).hom.app (N.Lambda.obj Y))]
  simp only [Category.assoc]
  erw [h, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  erw [← Functor.map_comp, Iso.inv_hom_id_app]
  exact Q.Lambda.map_id _

theorem lambdaMap_leftUnitor (N : Bimodule S T) :
    lambdaMap (leftUnitor N).hom =
      (lambdaCompIso (unit S) N).hom ≫ Functor.whiskerRight (lambdaUnitIso S).hom N.Lambda ≫
        N.Lambda.leftUnitor.hom := by
  haveI := N.isIso_lambdaUnit
  apply lambda_hom_ext
  apply NatTrans.ext; funext X
  simp only [Functor.whiskerLeft_comp, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
  erw [lambdaUnit_lambdaMap_app (leftUnitor N).hom X,
    lambdaUnit_lambdaCompIso_hom_app_assoc (unit S) N X]
  erw [leftUnitor_hom_φ_app_comp N X]
  have := congrArg N.Lambda.map (lambdaUnit_lambdaUnitIso_hom_app S X)
  erw [Functor.map_comp] at this
  refine ((N.Lambda.map_id _).symm.trans this.symm).trans ?_
  simp
  rfl

/-! ### The bicategory laws -/

theorem whiskerLeft_id' (M : Bimodule R S) (N : Bimodule S T) :
    whiskerLeft M (𝟙 N) = 𝟙 (M.comp N) := by
  apply hom_ext; apply NatTrans.ext; funext X
  rw [whiskerLeft_φ_app, lambdaMap_id]; rfl

theorem whiskerLeft_comp' (M : Bimodule R S) {N N' N'' : Bimodule S T} (η : N ⟶ N')
    (θ : N' ⟶ N'') : whiskerLeft M (η ≫ θ) = whiskerLeft M η ≫ whiskerLeft M θ := by
  apply hom_ext; apply NatTrans.ext; funext X
  rw [whiskerLeft_φ_app, lambdaMap_comp]; rfl

theorem id_whiskerLeft' {N N' : Bimodule R S} (η : N ⟶ N') :
    whiskerLeft (unit R) η = (leftUnitor N).hom ≫ η ≫ (leftUnitor N').inv := by
  haveI := N.isIso_lambdaUnit; haveI := N'.isIso_lambdaUnit
  apply hom_ext; apply NatTrans.ext; funext X
  rw [comp_φ_app, comp_φ_app, leftUnitor_inv_φ_app, whiskerLeft_φ_app]
  erw [← lambdaUnit_lambdaMap_app η X, ← Category.assoc, leftUnitor_hom_φ_app_comp N X,
    Category.id_comp]
  rfl

theorem comp_whiskerLeft' (M : Bimodule R S) (N : Bimodule S T) {P P' : Bimodule T U}
    (η : P ⟶ P') :
    whiskerLeft (M.comp N) η =
      (associator M N P).hom ≫ whiskerLeft M (whiskerLeft N η) ≫ (associator M N P').inv := by
  apply hom_ext; apply NatTrans.ext; funext X
  have h := NatTrans.congr_app (lambdaMap_whiskerLeft N η) (M.M.obj X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h
  simp only [comp_φ_app, associator_hom_φ_app, associator_inv_φ_app, whiskerLeft_φ_app]
  erw [h, Iso.inv_hom_id_app_assoc]
  rfl

theorem id_whiskerRight' (M : Bimodule R S) (N : Bimodule S T) :
    whiskerRight (𝟙 M) N = 𝟙 (M.comp N) := by
  apply hom_ext; apply NatTrans.ext; funext X
  rw [whiskerRight_φ_app]; exact N.Lambda.map_id _

theorem comp_whiskerRight' {M M' M'' : Bimodule R S} (η : M ⟶ M') (θ : M' ⟶ M'')
    (N : Bimodule S T) : whiskerRight (η ≫ θ) N = whiskerRight η N ≫ whiskerRight θ N := by
  apply hom_ext; apply NatTrans.ext; funext X
  rw [whiskerRight_φ_app]; exact N.Lambda.map_comp _ _

theorem whiskerRight_id' {M M' : Bimodule R S} (η : M ⟶ M') :
    whiskerRight η (unit S) = (rightUnitor M).hom ≫ η ≫ (rightUnitor M').inv := by
  apply hom_ext; apply NatTrans.ext; funext X
  simp only [comp_φ_app, rightUnitor_hom_φ_app, rightUnitor_inv_φ_app, whiskerRight_φ_app]
  erw [← (lambdaUnitIso S).hom.naturality_assoc (η.φ.app X), Iso.hom_inv_id_app,
    Category.comp_id]

theorem whiskerRight_comp' {M M' : Bimodule R S} (η : M ⟶ M') (N : Bimodule S T)
    (P : Bimodule T U) :
    whiskerRight η (N.comp P) =
      (associator M N P).inv ≫ whiskerRight (whiskerRight η N) P ≫ (associator M' N P).hom := by
  apply hom_ext; apply NatTrans.ext; funext X
  simp only [comp_φ_app, associator_hom_φ_app, associator_inv_φ_app, whiskerRight_φ_app]
  erw [← (lambdaCompIso N P).hom.naturality_assoc (η.φ.app X), Iso.hom_inv_id_app,
    Category.comp_id]

theorem whisker_assoc' (M : Bimodule R S) {N N' : Bimodule S T} (η : N ⟶ N')
    (P : Bimodule T U) :
    whiskerRight (whiskerLeft M η) P =
      (associator M N P).hom ≫ whiskerLeft M (whiskerRight η P) ≫ (associator M N' P).inv := by
  apply hom_ext; apply NatTrans.ext; funext X
  have h := NatTrans.congr_app (lambdaMap_whiskerRight η P) (M.M.obj X)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at h
  simp only [comp_φ_app, associator_hom_φ_app, associator_inv_φ_app, whiskerLeft_φ_app,
    whiskerRight_φ_app]
  erw [h, Iso.inv_hom_id_app_assoc]
  rfl

theorem whisker_exchange' {M M' : Bimodule R S} {N N' : Bimodule S T} (η : M ⟶ M')
    (θ : N ⟶ N') : whiskerLeft M θ ≫ whiskerRight η N' = whiskerRight η N ≫ whiskerLeft M' θ := by
  apply hom_ext; apply NatTrans.ext; funext X
  simp only [comp_φ_app, whiskerLeft_φ_app, whiskerRight_φ_app]
  exact ((lambdaMap θ).naturality (η.φ.app X)).symm

theorem pentagon' {V : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T) (P : Bimodule T U)
    (Q : Bimodule U V) :
    whiskerRight (associator M N P).hom Q ≫ (associator M (N.comp P) Q).hom ≫
        whiskerLeft M (associator N P Q).hom =
      (associator (M.comp N) P Q).hom ≫ (associator M N (P.comp Q)).hom := by
  apply hom_ext; apply NatTrans.ext; funext X
  simp only [comp_φ_app, associator_hom_φ_app, whiskerLeft_φ_app, whiskerRight_φ_app]
  exact lambdaMap_associator_inv N P Q (M.M.obj X)

theorem triangle' (M : Bimodule R S) (N : Bimodule S T) :
    (associator M (unit S) N).hom ≫ whiskerLeft M (leftUnitor N).hom =
      whiskerRight (rightUnitor M).hom N := by
  apply hom_ext; apply NatTrans.ext; funext X
  have h := NatTrans.congr_app (lambdaMap_leftUnitor N) (M.M.obj X)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
  simp only [comp_φ_app, associator_hom_φ_app, whiskerLeft_φ_app, whiskerRight_φ_app,
    rightUnitor_hom_φ_app]
  erw [h, Iso.inv_hom_id_app_assoc, Category.comp_id]
  rfl

end Bimodule

variable (𝒯) in
/-- The horizontal bicategory `H(𝔻ata)` (paper Def 8.13): objects are schemas over `𝒯`.
A type synonym for `Schema 𝒯`, so that its `⟶` is bimodules rather than schema mappings. -/
def HData := Schema 𝒯

namespace HData

/-- A schema, viewed as an object of `H(𝔻ata)`. -/
def of (R : Schema 𝒯) : HData 𝒯 := R

/-- The schema underlying an object of `H(𝔻ata)`. -/
def schema (R : HData 𝒯) : Schema 𝒯 := R

/-- **Definition 8.13 (horizontal part).** `H(𝔻ata)` is a bicategory: 1-cells `R ⟶ S` are
bimodules `R ⇸ S`, 2-cells are bimodule morphisms, `M ≫ N := M ⊙ N = Λ_N ∘ M`, `𝟙 R := U_R = y`. -/
noncomputable instance bicategory : Bicategory.{u, u + 1} (HData 𝒯) where
  Hom R S := Bimodule R.schema S.schema
  id R := Bimodule.unit R.schema
  comp M N := M.comp N
  homCategory _ _ := Bimodule.category
  whiskerLeft M _ _ η := Bimodule.whiskerLeft M η
  whiskerRight η N := Bimodule.whiskerRight η N
  associator M N P := Bimodule.associator M N P
  leftUnitor M := Bimodule.leftUnitor M
  rightUnitor M := Bimodule.rightUnitor M
  whiskerLeft_id := by intros; apply Bimodule.whiskerLeft_id'
  whiskerLeft_comp := by intros; apply Bimodule.whiskerLeft_comp'
  id_whiskerLeft := by intros; apply Bimodule.id_whiskerLeft'
  comp_whiskerLeft := by intros; apply Bimodule.comp_whiskerLeft'
  id_whiskerRight := by intros; apply Bimodule.id_whiskerRight'
  comp_whiskerRight := by intros; apply Bimodule.comp_whiskerRight'
  whiskerRight_id := by intros; apply Bimodule.whiskerRight_id'
  whiskerRight_comp := by intros; apply Bimodule.whiskerRight_comp'
  whisker_assoc := by intros; apply Bimodule.whisker_assoc'
  whisker_exchange := by intros; apply Bimodule.whisker_exchange'
  pentagon := by intros; apply Bimodule.pentagon'
  triangle := by intros; apply Bimodule.triangle'

/-- 1-cells of `H(𝔻ata)` are bimodules (definitionally). -/
theorem hom_eq (R S : HData 𝒯) : (R ⟶ S) = Bimodule R.schema S.schema := rfl

/-- Composition of 1-cells is `M ⊙ N = Λ_N ∘ M` (paper (40)), definitionally. -/
theorem comp_eq {R S T : HData 𝒯} (M : R ⟶ S) (N : S ⟶ T) :
    M ≫ N = Bimodule.comp (R := R.schema) (S := S.schema) (T := T.schema) M N := rfl

/-- The identity 1-cell is `U_R = y` (paper Def 8.13), definitionally. -/
theorem id_eq (R : HData 𝒯) : 𝟙 R = Bimodule.unit R.schema := rfl

end HData

end AlgDB
