import AlgDB.Double.DataH
import AlgDB.Double.Reduce
import AlgDB.Bicat.Equipment_paper
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# 𝔻ata cells are quintets of `hat` (route to `dataPre_hlaws`)

Item 9 of the double-category plan (route through `Double/Reduce.lean`).

* `hatPF`: the companion pseudofunctor `Schema ⥤ᵖ H(𝔻ata)`, `F ↦ F̂`, with comparisons
  `hatIdIso`, `hatCompIso` (coherence: `hat_assoc_bimod`, `hat_leftUnit_bimod`,
  `hat_rightUnit_bimod`).
* `dqE`: a 𝔻ata cell `M ⟶ F N G ≅ F̂ ⊙ N ⊙ Ǧ` is, by the mate along `Ĝ ⊣ Ǧ`, a quintet
  `M ⊙ Ĝ ⟶ F̂ ⊙ N`.
* The five compatibilities of `dqE` with the operations of `dataPre` (`dq_vid`, `dq_vcomp`,
  `dq_globular`, `dq_hU`, `dq_hcomp`); `Double/DataDouble.lean` assembles them into
  `Pre.Equiv dataPre (quintetsPre hatPF)`.
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

variable {R S T R' S' T' : Schema 𝒯}

/-! ### Retyped structure maps (stated in `H(𝔻ata)`, so `simp` sees type-correct terms) -/

/-- `hatCompIso`, typed in `H(𝔻ata)`. -/
noncomputable def hatC (F : SchemaMapping R S) (G : SchemaMapping S T) :
    hat (F.comp G) ≅ hat F ≫ hat G := hatCompIso F G

/-- `adjUnit`, typed in `H(𝔻ata)`. -/
noncomputable def hunit (F : SchemaMapping R S) : 𝟙 (of R) ⟶ hat F ≫ check F := adjUnit F

/-- `restrictIso`, typed in `H(𝔻ata)`. -/
noncomputable def rIso (F : SchemaMapping R R') (G : SchemaMapping S S') (N : of R' ⟶ of S') :
    (show of R ⟶ of S from Bimodule.restrict N F G) ≅ hat F ≫ N ≫ check G :=
  restrictIso F G N

theorem toWood_eq {F : SchemaMapping R R'} {G : SchemaMapping S S'} {M : of R ⟶ of S}
    {N : of R' ⟶ of S'} (θ : DataCell F G M N) : θ.toWood = θ ≫ (rIso F G N).hom := rfl

/-- `F̂ ⊣ F̌` as data (`companion_adj_conjoint` with the chosen unit and counit). -/
noncomputable def hatAdjB (F : SchemaMapping R S) : Bicategory.Adjunction (hat F) (check F) where
  unit := hunit F
  counit := hcounit F
  left_triangle := by
    have h : leftZigzag (f := hat F) (g := check F) (adjUnit F) (adjCounit F) =
        adjUnit F ▷ hat F ≫ (α_ _ _ _).hom ≫ hat F ◁ adjCounit F := by
      exact leftZigzag_eq' _ _
    exact h.trans (adj_left_triangle F)
  right_triangle := by
    have h : rightZigzag (f := hat F) (g := check F) (adjUnit F) (adjCounit F) =
        check F ◁ (show 𝟙 (of R) ⟶ hat F ≫ check F from adjUnit F) ≫
          (α_ (check F) (hat F) (check F)).inv ≫
          (show check F ≫ hat F ⟶ 𝟙 (of S) from adjCounit F) ▷ check F := by
      exact rightZigzag_eq' _ _
    exact h.trans (adj_right_triangle F)

theorem hatPF_assoc {U : Schema 𝒯} (F : SchemaMapping R S) (G : SchemaMapping S T)
    (H : SchemaMapping T U) :
    (hatC (F.comp G) H).hom ≫ (hatC F G).hom ▷ hat H ≫
      (α_ (hat F) (hat G) (hat H)).hom ≫ hat F ◁ (hatC G H).inv ≫
        (hatC F (G.comp H)).inv = 𝟙 (hat ((F.comp G).comp H)) := by
  have h : (hatC (F.comp G) H).hom ≫ (hatC F G).hom ▷ hat H ≫
      (α_ (hat F) (hat G) (hat H)).hom =
      (hatC F (G.comp H)).hom ≫ hat F ◁ (hatC G H).hom :=
    hat_assoc_bimod F G H
  rw [reassoc_of% h]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerLeft_hom_inv_assoc _ _ _)).trans
    (Iso.hom_inv_id _))

/-- **The companion pseudofunctor** `F ↦ F̂` of `H(𝔻ata)`. -/
noncomputable def hatPF : Pseudofunctor (LocallyDiscrete (Schema 𝒯)) (HData 𝒯) :=
  LocallyDiscrete.mkPseudofunctor (fun R => of R) (fun F => hat F) (fun R => hatIdIso R)
    (fun F G => hatC F G)
    (fun F G H => (hatPF_assoc F G H).trans (eqToHom_refl _ _).symm)
    (fun F => (hat_leftUnit_bimod F).trans (eqToHom_refl _ _).symm)
    (fun F => (hat_rightUnit_bimod F).trans (eqToHom_refl _ _).symm)

/-- **Cells as quintets.** `(M ⟶ F N G) ≃ (M ⊙ Ĝ ⟶ F̂ ⊙ N)`: `restrictIso`, then the mate along
`Ĝ ⊣ Ǧ`. -/
noncomputable def dqE {F : SchemaMapping R R'} {G : SchemaMapping S S'} {M : of R ⟶ of S}
    {N : of R' ⟶ of S'} : DataCell F G M N ≃ (M ≫ hat G ⟶ hat F ≫ N) :=
  ((Iso.refl M).homCongr (rIso F G N ≪≫ (α_ (hat F) N (check G)).symm)).trans
    (hatAdjB G).homEquiv₂.symm

theorem dqE_apply {F : SchemaMapping R R'} {G : SchemaMapping S S'} {M : of R ⟶ of S}
    {N : of R' ⟶ of S'} (θ : DataCell F G M N) :
    dqE θ = ((θ ≫ (rIso F G N).hom) ≫ (α_ _ _ _).inv) ▷ hat G ≫ (α_ _ _ _).hom ≫
      (hat F ≫ N) ◁ hcounit G ≫ (ρ_ _).hom := by
  simp [dqE, Adjunction.homEquiv₂_symm_apply, hatAdjB]

theorem dqE_symm_toWood {F : SchemaMapping R R'} {G : SchemaMapping S S'} {M : of R ⟶ of S}
    {N : of R' ⟶ of S'} (a : M ≫ hat G ⟶ hat F ≫ N) :
    (dqE.symm a : DataCell F G M N) ≫ (rIso F G N).hom =
      (ρ_ M).inv ≫ M ◁ hunit G ≫ (α_ _ _ _).inv ≫ a ▷ check G ≫ (α_ _ _ _).hom := by
  simp [dqE, Adjunction.homEquiv₂_apply, hatAdjB]

/-! ### Bicategorical cores (stated in an arbitrary bicategory) -/

section Core

variable {B : Type*} [Bicategory B]

theorem hU_core {a a' : B} {f : a ⟶ a'} {g : a' ⟶ a} (u : 𝟙 a ⟶ f ≫ g) :
    (ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ u ≫ (α_ _ _ _).inv ≫ ((λ_ f).hom ≫ (ρ_ f).inv) ▷ g ≫
      (α_ _ _ _).hom = u ≫ f ◁ (λ_ g).inv := by
  bicategory

theorem hcomp_core {a b c a' b' c' : B} {M : a ⟶ b} {M' : b ⟶ c} {N : a' ⟶ b'} {N' : b' ⟶ c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {g' : b' ⟶ b} {h' : c' ⟶ c}
    (cg : g' ≫ g ⟶ 𝟙 b') (ch : h' ≫ h ⟶ 𝟙 c') (t : M ⟶ f ≫ N ≫ g') (p : M' ⟶ g ≫ N' ≫ h') :
    ((t ▷ M' ≫ (f ≫ N ≫ g') ◁ p ⊗≫ f ◁ N ◁ cg ▷ N' ▷ h' ⊗≫ 𝟙 _) ≫ (α_ _ _ _).inv) ▷ h ≫
        (α_ _ _ _).hom ≫ (f ≫ N ≫ N') ◁ ch ≫ (ρ_ _).hom =
      (α_ M M' h).hom ≫ M ◁ ((p ≫ (α_ _ _ _).inv) ▷ h ≫ (α_ _ _ _).hom ≫ (g ≫ N') ◁ ch ≫
        (ρ_ _).hom) ≫ (α_ M g N').inv ≫ ((t ≫ (α_ _ _ _).inv) ▷ g ≫ (α_ _ _ _).hom ≫
        (f ≫ N) ◁ cg ≫ (ρ_ _).hom) ▷ N' ≫ (α_ f N N').hom := by
  calc _ = 𝟙 _ ⊗≫ (t ▷ (M' ≫ h) ≫ (f ≫ N ≫ g') ◁ (p ▷ h)) ⊗≫ f ◁ N ◁ cg ▷ N' ▷ h' ▷ h ⊗≫
          f ◁ N ◁ N' ◁ ch ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (M ◁ (p ▷ h) ≫ t ▷ ((g ≫ N' ≫ h') ≫ h)) ⊗≫ f ◁ N ◁ cg ▷ N' ▷ h' ▷ h ⊗≫
          f ◁ N ◁ N' ◁ ch ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ M ◁ (p ▷ h) ⊗≫ t ▷ (g ≫ N' ≫ h' ≫ h) ⊗≫
          (f ≫ N) ◁ (cg ▷ (N' ≫ h' ≫ h) ≫ 𝟙 b' ◁ N' ◁ ch) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ M ◁ (p ▷ h) ⊗≫ t ▷ (g ≫ N' ≫ h' ≫ h) ⊗≫
          (f ≫ N) ◁ ((g' ≫ g) ◁ N' ◁ ch ≫ cg ▷ (N' ≫ 𝟙 c')) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ M ◁ (p ▷ h) ⊗≫
          (t ▷ (g ≫ N' ≫ h' ≫ h) ≫ (f ≫ N ≫ g') ◁ (g ◁ N' ◁ ch)) ⊗≫
          (f ≫ N) ◁ cg ▷ N' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ M ◁ (p ▷ h) ⊗≫
          (M ◁ (g ◁ N' ◁ ch) ≫ t ▷ (g ≫ N' ≫ 𝟙 c')) ⊗≫
          (f ≫ N) ◁ cg ▷ N' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by bicategory

end Core

/-! ### `hU` and `hcomp` -/

theorem hU_toWood (F : SchemaMapping R R') :
    hU F ≫ (rIso F F (𝟙 (of R'))).hom = hunit F ≫ hat F ◁ (λ_ (check F)).inv := by
  show (hunit F ≫ hat F ◁ (λ_ (check F)).inv ≫ (rIso F F (𝟙 (of R'))).inv) ≫
    (rIso F F (𝟙 (of R'))).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem dq_hU (F : SchemaMapping R R') :
    dqE (hU F) = (λ_ (hat F)).hom ≫ (ρ_ (hat F)).inv := by
  rw [← Equiv.eq_symm_apply]
  apply (cancel_mono (rIso F F (𝟙 (of R'))).hom).1
  rw [dqE_symm_toWood, hU_toWood]
  exact (hU_core (hunit F)).symm

theorem hcomp_toWood {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} (θ : DataCell F G M N) (φ : DataCell G H M' N') :
    hcomp θ φ ≫ (rIso F H (N ≫ N')).hom = hcompW θ φ := by
  show (hcompW θ φ ≫ (rIso F H (N ≫ N')).inv) ≫ (rIso F H (N ≫ N')).hom = _
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
    (Category.comp_id _))

theorem dq_hcomp {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} (θ : DataCell F G M N) (φ : DataCell G H M' N') :
    dqE (hcomp θ φ) = (α_ M M' _).hom ≫ M ◁ dqE φ ≫ (α_ M _ N').inv ≫ dqE θ ▷ N' ≫
      (α_ _ N N').hom := by
  rw [dqE_apply, dqE_apply, dqE_apply, hcomp_toWood]
  unfold hcompW
  rw [toWood_eq, toWood_eq]
  exact hcomp_core _ _ _ _

section DQG
open Opposite
attribute [local instance] instance_hasColimits

noncomputable def checkIdIso (R : Schema 𝒯) : check (SchemaMapping.id R) ≅ 𝟙 (of R) :=
  Bimodule.isoMk (Functor.isoWhiskerLeft (yInst R) (deltaIdIso R) ≪≫ (yInst R).rightUnitor) (by
    ext t : 2
    apply ObjectProperty.hom_ext
    ext x h
    cases x with
    | ent c => exact PEmpty.elim (show PEmpty from h)
    | ty s => rfl)

theorem lambdaMap_checkId (S : Schema 𝒯) :
    Bimodule.lambdaMap (checkIdIso S).hom ≫ (Bimodule.lambdaUnitIso S).hom =
      (conjLambdaIso (SchemaMapping.id S)).hom ≫ (deltaIdIso S).hom := by
  apply Bimodule.lambda_hom_ext
  apply NatTrans.ext; funext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerLeft_comp]
  erw [Bimodule.lambdaUnit_lambdaMap_app_assoc, Bimodule.lambdaUnit_lambdaUnitIso_hom_app,
    reassoc_of% (lambdaUnit_conjLambdaIso_hom_app (SchemaMapping.id S) X)]
  rfl

theorem rIso_hom_app {R S R' S' : Schema 𝒯} (F : SchemaMapping R R') (G : SchemaMapping S S')
    (N : of R' ⟶ of S') (X : R.Collageᵒᵖ) :
    (rIso F G N).hom.φ.app X = (conjLambdaIso G).inv.app (N.M.obj (op (F.collage.obj X.unop))) ≫
      (N.comp G.conjoint).lambdaUnit.app (op (F.collage.obj X.unop)) := by
  change 𝟙 _ ≫ (_ ≫ _ ≫ 𝟙 _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

theorem lambdaUnit_leftUnitor_app {R S : Schema 𝒯} (P : of R ⟶ of S) (X : R.Collageᵒᵖ) :
    (Bimodule.lambdaUnit P).app X ≫ (λ_ P).hom.φ.app X = 𝟙 _ := by
  have := Bimodule.isIso_lambdaUnit P
  exact NatTrans.congr_app (asIso (Bimodule.lambdaUnit P)).hom_inv_id X

theorem restrictIdIso_eq {R S : Schema 𝒯} (N : of R ⟶ of S) :
    (rIso (SchemaMapping.id R) (SchemaMapping.id S) N).hom ≫
      (hatIdIso R).hom ▷ (N ≫ check (SchemaMapping.id S)) ≫ (λ_ _).hom ≫
      N ◁ (checkIdIso S).hom ≫ (ρ_ N).hom = (Bimodule.restrictIdIso (R := R) (S := S) N).hom := by
  apply Bimodule.hom_ext; apply NatTrans.ext; funext X
  have hA : (Bimodule.lambdaMap (checkIdIso S).hom).app (N.M.obj X) ≫
      (Bimodule.lambdaUnitIso S).hom.app (N.M.obj X) =
      (conjLambdaIso (SchemaMapping.id S)).hom.app (N.M.obj X) ≫
        (deltaIdIso S).hom.app (N.M.obj X) :=
    NatTrans.congr_app (lambdaMap_checkId S) (N.M.obj X)
  have hL := lambdaUnit_leftUnitor_app (N ≫ check (SchemaMapping.id S)) X
  have hR := rIso_hom_app (SchemaMapping.id R) (SchemaMapping.id S) N X
  erw [Bimodule.comp_φ_app, Bimodule.comp_φ_app, Bimodule.comp_φ_app, Bimodule.comp_φ_app,
    Bimodule.whiskerRight_φ_app, Bimodule.whiskerLeft_φ_app, Bimodule.rightUnitor_hom_φ_app, hR,
    Category.assoc]
  obtain ⟨x⟩ := X
  cases x with
  | ent c =>
    erw [hatIdIso_hom_app_ent, CategoryTheory.Functor.map_id, Category.id_comp]
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hL).trans (Category.id_comp _)))).trans ?_
    refine (congrArg (_ ≫ ·) hA).trans ?_
    refine (Iso.inv_hom_id_app_assoc _ _ _).trans ?_
    symm
    change (delta (SchemaMapping.id S)).map (N.M.map (𝟙 _)) ≫ (deltaIdIso S).hom.app _ ≫ 𝟙 _ = _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
    rfl
  | ty t =>
    erw [hatIdIso_hom_app_ty, CategoryTheory.Functor.map_id, Category.id_comp]
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hL).trans (Category.id_comp _)))).trans ?_
    refine (congrArg (_ ≫ ·) hA).trans ?_
    refine (Iso.inv_hom_id_app_assoc _ _ _).trans ?_
    symm
    change (delta (SchemaMapping.id S)).map (N.M.map (𝟙 _)) ≫ (deltaIdIso S).hom.app _ ≫ 𝟙 _ = _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
    rfl


section Core2
variable {B : Type*} [Bicategory B]

theorem dqg_glob_core {a b : B} {M N : a ⟶ b} {f : a ⟶ a} {g c : b ⟶ b} (hf : f ≅ 𝟙 a)
    (hg : g ≅ 𝟙 b) (hc : c ≅ 𝟙 b) (u : 𝟙 b ⟶ g ≫ c)
    (hu : u ≫ g ◁ (λ_ c).inv ≫ hg.hom ▷ (𝟙 b ≫ c) ≫ (λ_ _).hom ≫ 𝟙 b ◁ hc.hom ≫ (ρ_ _).hom = 𝟙 _)
    (x : M ≫ g ⟶ f ≫ N) :
    (ρ_ M).inv ≫ M ◁ hg.inv ≫ x ≫ hf.hom ▷ N ≫ (λ_ N).hom =
      ((ρ_ M).inv ≫ M ◁ u ≫ (α_ _ _ _).inv ≫ x ▷ c ≫ (α_ _ _ _).hom) ≫
        hf.hom ▷ (N ≫ c) ≫ (λ_ _).hom ≫ N ◁ hc.hom ≫ (ρ_ N).hom := by
  have hu2 : u = (ρ_ (𝟙 b)).inv ≫ 𝟙 b ◁ hc.inv ≫ (λ_ _).inv ≫ hg.inv ▷ (𝟙 b ≫ c) ≫
      g ◁ (λ_ c).hom := by
    calc u = (u ≫ g ◁ (λ_ c).inv ≫ hg.hom ▷ (𝟙 b ≫ c) ≫ (λ_ _).hom ≫ 𝟙 b ◁ hc.hom ≫ (ρ_ _).hom) ≫
          (ρ_ (𝟙 b)).inv ≫ 𝟙 b ◁ hc.inv ≫ (λ_ _).inv ≫ hg.inv ▷ (𝟙 b ≫ c) ≫
            g ◁ (λ_ c).hom := by simp
      _ = _ := by rw [hu, Category.id_comp]
  rw [hu2]
  symm
  calc _ = (ρ_ M).inv ≫ M ◁ hc.inv ≫
        ((ρ_ M).inv ≫ M ◁ hg.inv ≫ x ≫ hf.hom ▷ N ≫ (λ_ N).hom) ▷ c ≫ N ◁ hc.hom ≫ (ρ_ N).hom := by
        bicategory
    _ = _ := by
        rw [whisker_exchange_assoc]; simp

theorem dqg_vid_core {a b : B} {M : a ⟶ b} {f : a ⟶ a} {g : b ⟶ b} (hf : f ≅ 𝟙 a) (hg : g ≅ 𝟙 b)
    (x : M ≫ g ⟶ f ≫ M)
    (h : (ρ_ M).inv ≫ M ◁ hg.inv ≫ x ≫ hf.hom ▷ M ≫ (λ_ M).hom = 𝟙 M) :
    x = M ◁ hg.hom ≫ (ρ_ M).hom ≫ (λ_ M).inv ≫ hf.inv ▷ M := by
  calc x = (M ◁ hg.hom ≫ (ρ_ M).hom) ≫ ((ρ_ M).inv ≫ M ◁ hg.inv ≫ x ≫ hf.hom ▷ M ≫ (λ_ M).hom) ≫
        (λ_ M).inv ≫ hf.inv ▷ M := by simp
    _ = _ := by rw [h]; simp
end Core2

theorem dqg_hunit_id (S : Schema 𝒯) :
    hunit (SchemaMapping.id S) ≫ hat (SchemaMapping.id S) ◁ (λ_ _).inv ≫
      (hatIdIso S).hom ▷ (𝟙 (of S) ≫ check (SchemaMapping.id S)) ≫ (λ_ _).hom ≫
      𝟙 (of S) ◁ (checkIdIso S).hom ≫ (ρ_ _).hom = 𝟙 _ := by
  rw [← Category.assoc (hunit _), ← hU_toWood, Category.assoc, restrictIdIso_eq, hU_id]
  exact Iso.inv_hom_id _

theorem dqg_globular {R S : Schema 𝒯} {M N : of R ⟶ of S}
    (θ : DataCell (SchemaMapping.id R) (SchemaMapping.id S) M N) :
    (ρ_ M).inv ≫ M ◁ (hatIdIso S).inv ≫ dqE θ ≫ (hatIdIso R).hom ▷ N ≫ (λ_ N).hom =
      θ ≫ (Bimodule.restrictIdIso (R := R) (S := S) N).hom := by
  have hw := dqE_symm_toWood (dqE θ)
  rw [Equiv.symm_apply_apply] at hw
  rw [← restrictIdIso_eq, ← Category.assoc θ, hw]
  exact dqg_glob_core (hatIdIso R) (hatIdIso S) (checkIdIso S) _ (dqg_hunit_id S) (dqE θ)

end DQG

/-! ### `vid`, `vcomp`, `globular` (statements; proofs pending) -/

/-- `dqE` sends the vertical identity cell to the quintet identity. -/
theorem dq_vid (M : of R ⟶ of S) :
    dqE (idCell M) = M ◁ (hatIdIso S).hom ≫ (ρ_ M).hom ≫ (λ_ M).inv ≫ (hatIdIso R).inv ▷ M := by
  apply dqg_vid_core (hatIdIso R) (hatIdIso S)
  refine (dqg_globular (idCell M)).trans ?_
  exact (Bimodule.restrictIdIso M).inv_hom_id

/-- `dqE` intertwines the globular bijections (quintet side: conjugation by `hatIdIso`;
𝔻ata side: `restrictIdIso`). -/
theorem dq_globular {M N : of R ⟶ of S}
    (θ : DataCell (SchemaMapping.id R) (SchemaMapping.id S) M N) :
    (ρ_ M).inv ≫ M ◁ (hatIdIso S).inv ≫ dqE θ ≫ (hatIdIso R).hom ▷ N ≫ (λ_ N).hom =
      θ ≫ (Bimodule.restrictIdIso (R := R) (S := S) N).hom :=
  dqg_globular θ

end HData

end AlgDB
