import AlgDB.Double.DataQuint

/-!
# `dq_vcomp` (split out of `Double/DataQuint.lean` so it can be proved in parallel)

`dqE` sends 𝔻ata vertical composition to quintet vertical composition.
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory

variable {𝒯 : Type u} [SmallCategory 𝒯]

section Core

variable {B : Type*} [Bicategory B]

theorem vcomp_core2 {r s r' s' r'' s'' : B} {M : r ⟶ s} {N : r' ⟶ s'} {P : r'' ⟶ s''}
    {hf : r ⟶ r'} {hf' : r' ⟶ r''} {hff : r ⟶ r''} {hg : s ⟶ s'} {hg' : s' ⟶ s''}
    {hgg : s ⟶ s''} {cg : s' ⟶ s} {cg' : s'' ⟶ s'} {cgg : s'' ⟶ s}
    (a : M ≫ hg ⟶ hf ≫ N) (a' : N ≫ hg' ⟶ hf' ≫ P) (u : 𝟙 s ⟶ hg ≫ cg)
    (u' : 𝟙 s' ⟶ hg' ≫ cg') (ugg : 𝟙 s ⟶ hgg ≫ cgg)
    (iF : hff ≅ hf ≫ hf') (iG : hgg ≅ hg ≫ hg') (iC : cgg ≅ cg' ≫ cg)
    (hU : ugg = u ⊗≫ hg ◁ u' ▷ cg ⊗≫ iG.inv ▷ (cg' ≫ cg) ≫ hgg ◁ iC.inv) :
    (ρ_ M).inv ≫ M ◁ ugg ≫ (α_ _ _ _).inv ≫
        (M ◁ iG.hom ≫ (α_ _ _ _).inv ≫ a ▷ hg' ≫ (α_ _ _ _).hom ≫ hf ◁ a' ≫
          (α_ _ _ _).inv ≫ iF.inv ▷ P) ▷ cgg ≫ (α_ _ _ _).hom =
      ((ρ_ M).inv ≫ M ◁ u ≫ (α_ _ _ _).inv ≫ a ▷ cg ≫ (α_ _ _ _).hom) ⊗≫
        hf ◁ ((ρ_ N).inv ≫ N ◁ u' ≫ (α_ _ _ _).inv ≫ a' ▷ cg' ≫ (α_ _ _ _).hom) ▷ cg ⊗≫
        (hf ≫ hf') ◁ P ◁ iC.inv ≫ iF.inv ▷ (P ≫ cgg) := by
  calc _ = 𝟙 _ ⊗≫ M ◁ u ⊗≫ M ◁ hg ◁ u' ▷ cg ⊗≫ M ◁ iG.inv ▷ (cg' ≫ cg) ⊗≫
          ((M ≫ hgg) ◁ iC.inv ≫ (M ◁ iG.hom ≫ (α_ _ _ _).inv ≫ a ▷ hg' ≫ (α_ _ _ _).hom ≫
            hf ◁ a' ≫ (α_ _ _ _).inv ≫ iF.inv ▷ P) ▷ cgg) ⊗≫ 𝟙 _ := by
        rw [hU]; bicategory
    _ = 𝟙 _ ⊗≫ M ◁ u ⊗≫ M ◁ hg ◁ u' ▷ cg ⊗≫ M ◁ iG.inv ▷ (cg' ≫ cg) ⊗≫
          ((M ◁ iG.hom ≫ (α_ _ _ _).inv ≫ a ▷ hg' ≫ (α_ _ _ _).hom ≫
            hf ◁ a' ≫ (α_ _ _ _).inv ≫ iF.inv ▷ P) ▷ (cg' ≫ cg) ≫ (hff ≫ P) ◁ iC.inv) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ M ◁ u ⊗≫ M ◁ hg ◁ u' ▷ cg ⊗≫ M ◁ ((iG.inv ≫ iG.hom) ▷ (cg' ≫ cg)) ⊗≫
          a ▷ hg' ▷ (cg' ≫ cg) ⊗≫ hf ◁ a' ▷ (cg' ≫ cg) ⊗≫
          (iF.inv ▷ (P ≫ cg' ≫ cg) ≫ hff ◁ P ◁ iC.inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ M ◁ u ⊗≫ M ◁ hg ◁ u' ▷ cg ⊗≫
          a ▷ hg' ▷ (cg' ≫ cg) ⊗≫ hf ◁ a' ▷ (cg' ≫ cg) ⊗≫
          ((hf ≫ hf') ◁ P ◁ iC.inv ≫ iF.inv ▷ (P ≫ cgg)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ M ◁ u ⊗≫
          ((M ≫ hg) ◁ (u' ▷ cg) ≫ a ▷ ((hg' ≫ cg') ≫ cg)) ⊗≫ hf ◁ a' ▷ (cg' ≫ cg) ⊗≫
          (hf ≫ hf') ◁ P ◁ iC.inv ⊗≫ iF.inv ▷ (P ≫ cgg) := by
        bicategory
    _ = 𝟙 _ ⊗≫ M ◁ u ⊗≫
          (a ▷ (𝟙 s' ≫ cg) ≫ (hf ≫ N) ◁ (u' ▷ cg)) ⊗≫ hf ◁ a' ▷ (cg' ≫ cg) ⊗≫
          (hf ≫ hf') ◁ P ◁ iC.inv ⊗≫ iF.inv ▷ (P ≫ cgg) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

theorem unit_shape {s s' s'' : B} {hg : s ⟶ s'} {hg' : s' ⟶ s''} {hgg : s ⟶ s''}
    {cg : s' ⟶ s} {cg' : s'' ⟶ s'} {cgg : s'' ⟶ s}
    (u : 𝟙 s ⟶ hg ≫ cg) (u' : 𝟙 s' ⟶ hg' ≫ cg') (ugg : 𝟙 s ⟶ hgg ≫ cgg)
    (iG : hgg ≅ hg ≫ hg') (iC : cgg ≅ cg' ≫ cg)
    (h : ugg ≫ hgg ◁ (λ_ cgg).inv = (u ≫ hg ◁ (λ_ cg).inv) ⊗≫
      hg ◁ (u' ≫ hg' ◁ (λ_ cg').inv) ▷ cg ⊗≫ (hg ≫ hg') ◁ 𝟙 s'' ◁ iC.inv ≫
      iG.inv ▷ (𝟙 s'' ≫ cgg)) :
    ugg = u ⊗≫ hg ◁ u' ▷ cg ⊗≫ iG.inv ▷ (cg' ≫ cg) ≫ hgg ◁ iC.inv := by
  have e : ugg = (ugg ≫ hgg ◁ (λ_ cgg).inv) ≫ hgg ◁ (λ_ cgg).hom := by
    rw [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  rw [e, h]
  calc _ = 𝟙 _ ⊗≫ u ⊗≫ hg ◁ u' ▷ cg ⊗≫ (hg ≫ hg') ◁ 𝟙 s'' ◁ iC.inv ⊗≫
          (iG.inv ▷ (𝟙 s'' ≫ cgg) ≫ hgg ◁ (λ_ cgg).hom) := by bicategory
    _ = 𝟙 _ ⊗≫ u ⊗≫ hg ◁ u' ▷ cg ⊗≫ ((hg ≫ hg') ◁ iC.inv ≫ iG.inv ▷ cgg) := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Core

namespace HData

variable {R S T R' S' T' : Schema 𝒯}

/-- `checkCompIso`, typed in `H(𝔻ata)`. -/
noncomputable def checkCQ {R'' : Schema 𝒯} (G : SchemaMapping S S') (G' : SchemaMapping S' R'') :
    check (G.comp G') ≅ check G' ≫ check G := checkCompIso G G'

theorem rIso_natural (F : SchemaMapping R R') (G : SchemaMapping S S') {N N' : of R' ⟶ of S'}
    (y : N ⟶ N') :
    (show (show of R ⟶ of S from Bimodule.restrict N F G) ⟶
        (show of R ⟶ of S from Bimodule.restrict N' F G) from Bimodule.restrictMap F G y) ≫
      (rIso F G N').hom = (rIso F G N).hom ≫ hat F ◁ y ▷ check G := by
  apply Bimodule.hom_ext; apply NatTrans.ext; funext X
  change (delta G).map (y.φ.app (Opposite.op (F.collage.obj X.unop))) ≫ 𝟙 _ ≫
      ((conjLambdaIso G).inv.app (N'.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
        (N'.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) ≫ 𝟙 _ ≫ 𝟙 _) =
    (𝟙 _ ≫ ((conjLambdaIso G).inv.app (N.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
        (N.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) ≫ 𝟙 _ ≫ 𝟙 _)) ≫
      (Bimodule.lambdaMap (Bimodule.whiskerRight y G.conjoint)).app
        ((yInst R').obj (Opposite.op (F.collage.obj X.unop)))
  change (delta G).map (y.φ.app (Opposite.op (F.collage.obj X.unop))) ≫
      (conjLambdaIso G).inv.app (N'.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
        (N'.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) =
    (conjLambdaIso G).inv.app (N.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
      (N.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) ≫
      (Bimodule.lambdaMap (Bimodule.whiskerRight y G.conjoint)).app
        ((yInst R').obj (Opposite.op (F.collage.obj X.unop)))
  have h2 := (conjLambdaIso G).inv.naturality (y.φ.app (Opposite.op (F.collage.obj X.unop)))
  have h1 := Bimodule.lambdaUnit_lambdaMap_app (Bimodule.whiskerRight y G.conjoint)
    (Opposite.op (F.collage.obj X.unop))
  exact (Category.assoc _ _ _).symm.trans ((h2 =≫ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1.symm)))

section RIsoCompHelpers
open Opposite

theorem lambdaMap_checkComp_inv {S'' : Schema 𝒯} (G : SchemaMapping S S') (G' : SchemaMapping S' S'') :
    Bimodule.lambdaMap (checkCompIso G G').inv =
      (Bimodule.lambdaCompIso G'.conjoint G.conjoint).hom ≫
        Functor.whiskerRight (conjLambdaIso G').hom G.conjoint.Lambda ≫
        Functor.whiskerLeft (delta G') (conjLambdaIso G).hom ≫
        (deltaCompIso G G').inv ≫ (conjLambdaIso (G.comp G')).inv := by
  apply Bimodule.lambda_hom_ext
  apply NatTrans.ext; funext t
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  erw [Bimodule.lambdaUnit_lambdaMap_app]
  have h3 : (G'.conjoint.comp G.conjoint).lambdaUnit.app t ≫
      (Bimodule.lambdaCompIso G'.conjoint G.conjoint).hom.app ((yInst S'').obj t) ≫
      G.conjoint.Lambda.map ((conjLambdaIso G').hom.app ((yInst S'').obj t)) = 𝟙 _ := by
    refine (Bimodule.lambdaUnit_lambdaCompIso_hom_app_assoc _ _ _ _).trans ?_
    exact (G.conjoint.Lambda.map_comp _ _).symm.trans
      ((congrArg G.conjoint.Lambda.map (lambdaUnit_conjLambdaIso_hom_app G' t)).trans
        (G.conjoint.Lambda.map_id _))
  rw [reassoc_of% h3]
  refine Eq.trans ?_ (Category.id_comp _).symm
  rw [conjLambdaIso_inv_app (G.comp G') t]
  have e : (checkCompIso G G').inv.φ.app t =
      (conjLambdaIso G).hom.app ((delta G').obj ((yInst S'').obj t)) ≫
        (deltaCompIso G G').inv.app ((yInst S'').obj t) := by
    simp [checkCompIso, Bimodule.isoMk]
    rfl
  rw [e]
  exact Category.assoc _ _ _


theorem restrictIso_hom_app' {R'' S'' : Schema 𝒯} (F : SchemaMapping R R'') (G : SchemaMapping S S'')
    (N : Bimodule R'' S'') (X : R.Collageᵒᵖ) :
    (restrictIso F G N).hom.φ.app X =
      (conjLambdaIso G).inv.app (N.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
        (N.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) := by
  change 𝟙 _ ≫ ((conjLambdaIso G).inv.app (N.M.obj (Opposite.op (F.collage.obj X.unop))) ≫
        (N.comp G.conjoint).lambdaUnit.app (Opposite.op (F.collage.obj X.unop)) ≫ 𝟙 _ ≫ 𝟙 _) = _
  simp
  erw [Category.comp_id]

theorem claimC {A B C : Schema 𝒯} (H : Bimodule A B) {N N' : Bimodule B C} (ζ : N ⟶ N')
    (Z : A.Collageᵒᵖ) :
    haveI := H.isIso_lambdaUnit
    (H.comp N).lambdaUnit.app Z ≫ (Bimodule.lambdaCompIso H N).hom.app ((yInst A).obj Z) ≫
      (Bimodule.lambdaMap ζ).app (H.Lambda.obj ((yInst A).obj Z)) ≫
      N'.Lambda.map (inv (H.lambdaUnit.app Z)) = (Bimodule.lambdaMap ζ).app (H.M.obj Z) := by
  have := H.isIso_lambdaUnit
  have h1 := (Bimodule.lambdaMap ζ).naturality (H.lambdaUnit.app Z)
  have h2 : N.Lambda.map (H.lambdaUnit.app Z) ≫
      (Bimodule.lambdaMap ζ).app (H.Lambda.obj ((yInst A).obj Z)) ≫
      N'.Lambda.map (inv (H.lambdaUnit.app Z)) = (Bimodule.lambdaMap ζ).app (H.M.obj Z) := by
    rw [← Category.assoc]
    erw [h1]
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  exact (Bimodule.lambdaUnit_lambdaCompIso_hom_app_assoc _ _ _ _).trans h2

theorem theta {S'' : Schema 𝒯} (G : SchemaMapping S S') (G' : SchemaMapping S' S'')
    (W : Instance S'') :
    (conjLambdaIso G).inv.app ((delta G').obj W) ≫
      G.conjoint.Lambda.map ((conjLambdaIso G').inv.app W) ≫
      (Bimodule.lambdaCompIso G'.conjoint G.conjoint).inv.app W ≫
      (Bimodule.lambdaMap (checkCompIso G G').inv).app W =
    (deltaCompIso G G').inv.app W ≫ (conjLambdaIso (G.comp G')).inv.app W := by
  rw [lambdaMap_checkComp_inv]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  simp

theorem tailE {R'' S'' : Schema 𝒯} (G : SchemaMapping S S') (G' : SchemaMapping S' S'')
    (P : Bimodule R'' S'') (Z : R''.Collageᵒᵖ) :
    (conjLambdaIso G).inv.app ((delta G').obj (P.M.obj Z)) ≫
    G.conjoint.Lambda.map ((conjLambdaIso G').inv.app (P.M.obj Z)) ≫
    G.conjoint.Lambda.map ((P.comp G'.conjoint).lambdaUnit.app Z) ≫
    (Bimodule.lambdaCompIso (P.comp G'.conjoint) G.conjoint).inv.app ((yInst R'').obj Z) ≫
    (Bimodule.lambdaMap (Bimodule.associator P G'.conjoint G.conjoint).hom).app ((yInst R'').obj Z) ≫
    (Bimodule.lambdaMap (Bimodule.whiskerLeft P (checkCompIso G G').inv)).app ((yInst R'').obj Z) =
    (deltaCompIso G G').inv.app (P.M.obj Z) ≫ (conjLambdaIso (G.comp G')).inv.app (P.M.obj Z) ≫
      (P.comp (G.comp G').conjoint).lambdaUnit.app Z := by
  have aux := lambdaCompIso_inv_aux (P.comp G'.conjoint) G.conjoint Z
  have p1 := Bimodule.lambdaUnit_lambdaMap_app (Bimodule.associator P G'.conjoint G.conjoint).hom Z
  have p2 := Bimodule.lambdaUnit_lambdaMap_app (Bimodule.whiskerLeft P (checkCompIso G G').inv) Z
  have th := theta G G' (P.M.obj Z)
  have q := aux =≫ ((Bimodule.lambdaMap (Bimodule.associator P G'.conjoint G.conjoint).hom).app ((yInst R'').obj Z) ≫
    (Bimodule.lambdaMap (Bimodule.whiskerLeft P (checkCompIso G G').inv)).app ((yInst R'').obj Z))
  have q2 := p1 =≫ (Bimodule.lambdaMap (Bimodule.whiskerLeft P (checkCompIso G G').inv)).app ((yInst R'').obj Z)
  simp only [Category.assoc] at q q2
  have e := (q.trans q2).trans (congrArg (fun z => (Bimodule.associator P G'.conjoint G.conjoint).hom.φ.app Z ≫ z) p2)
  refine (congrArg (fun z => (conjLambdaIso G).inv.app ((delta G').obj (P.M.obj Z)) ≫
    G.conjoint.Lambda.map ((conjLambdaIso G').inv.app (P.M.obj Z)) ≫ z) e).trans ?_
  have th' := congrArg (fun z => z ≫ (P.comp (G.comp G').conjoint).lambdaUnit.app Z) th
  exact th'

set_option maxHeartbeats 1600000 in
theorem E2core {R'' S'' : Schema 𝒯} (F : SchemaMapping R R') (F' : SchemaMapping R' R'')
    (G : SchemaMapping S S') (G' : SchemaMapping S' S'') (P : Bimodule R'' S'') :
    (Bimodule.restrictCompIso P F F' G G').hom ≫ (restrictIso (F.comp F') (G.comp G') P).hom =
      (restrictIso F G (Bimodule.restrict P F' G')).hom ≫
      Bimodule.whiskerLeft F.companion (Bimodule.whiskerRight (restrictIso F' G' P).hom G.conjoint) ≫
      Bimodule.whiskerLeft F.companion
        (Bimodule.associator F'.companion (P.comp G'.conjoint) G.conjoint).hom ≫
      Bimodule.whiskerLeft F.companion (Bimodule.whiskerLeft F'.companion
        (Bimodule.associator P G'.conjoint G.conjoint).hom) ≫
      (Bimodule.associator F.companion F'.companion (P.comp (G'.conjoint.comp G.conjoint))).inv ≫
      Bimodule.whiskerLeft (F.companion.comp F'.companion) (Bimodule.whiskerLeft P
        (checkCompIso G G').inv) ≫
      Bimodule.whiskerRight (hatCompIso F F').inv (P.comp (G.comp G').conjoint) := by
  apply Bimodule.hom_ext; apply NatTrans.ext; funext X; obtain ⟨x⟩ := X
  cases x with
  | ent c =>
    have f1 : (hatCompIso F F').hom.φ.app (op (Schema.Collage.ent c)) =
        (show (F.comp F').companion.M.obj (op (Schema.Collage.ent c)) ⟶ (F.companion.comp F'.companion).M.obj (op (Schema.Collage.ent c)) from
          F'.companion.lambdaUnit.app (op (F.collage.obj (Schema.Collage.ent c)))) := hatCompIso_hom_app_ent F F' c
    have f2 : (Bimodule.restrictCompIso P F F' G G').hom.φ.app (op (Schema.Collage.ent c)) =
        (deltaCompIso G G').inv.app (P.M.obj (op (F'.collage.obj (F.collage.obj (Schema.Collage.ent c))))) := by
      have hmap : (P.M ⋙ delta (G.comp G')).map
          ((NatIso.op (collageCompIso F F')).hom.app (op (Schema.Collage.ent c))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      exact (Category.id_comp _).trans ((congrArg (fun z => (deltaCompIso G G').inv.app _ ≫ z) hmap).trans
        (Category.comp_id _))
    have hLHS : (Bimodule.restrictCompIso P F F' G G').hom.φ.app (op (Schema.Collage.ent c)) ≫
        (restrictIso (F.comp F') (G.comp G') P).hom.φ.app (op (Schema.Collage.ent c)) =
        (deltaCompIso G G').inv.app (P.M.obj (op (F'.collage.obj (F.collage.obj (Schema.Collage.ent c))))) ≫
        (conjLambdaIso (G.comp G')).inv.app (P.M.obj (op (F'.collage.obj (F.collage.obj (Schema.Collage.ent c))))) ≫
        (P.comp (G.comp G').conjoint).lambdaUnit.app (op (F'.collage.obj (F.collage.obj (Schema.Collage.ent c)))) := by
      rw [f2]
      erw [restrictIso_hom_app', Category.assoc]
      rfl
    have hh : (hatCompIso F F').hom.φ.app (op (Schema.Collage.ent c)) ≫ (hatCompIso F F').inv.φ.app (op (Schema.Collage.ent c)) = 𝟙 _ := by
      rw [← Bimodule.comp_φ_app, Iso.hom_inv_id]; rfl
    have := F'.companion.isIso_lambdaUnit
    have hu : IsIso (F'.companion.lambdaUnit.app (op (F.collage.obj (Schema.Collage.ent c)))) :=
      NatIso.isIso_app_of_isIso F'.companion.lambdaUnit _
    have hh' : F'.companion.lambdaUnit.app (op (F.collage.obj (Schema.Collage.ent c))) ≫
        (hatCompIso F F').inv.φ.app (op (Schema.Collage.ent c)) = 𝟙 _ := by
      rw [f1] at hh
      exact hh
    have hinv : (hatCompIso F F').inv.φ.app (op (Schema.Collage.ent c)) = inv (F'.companion.lambdaUnit.app (op (F.collage.obj (Schema.Collage.ent c)))) :=
      (IsIso.inv_eq_of_hom_inv_id hh').symm
    simp only [Bimodule.comp_φ_app, Bimodule.whiskerRight_φ_app, Bimodule.whiskerLeft_φ_app,
      Bimodule.associator_inv_φ_app]
    refine hLHS.trans ?_
    refine (tailE G G' P (op (F'.collage.obj (F.collage.obj (Schema.Collage.ent c))))).symm.trans ?_
    erw [restrictIso_hom_app' F G (P.restrict F' G') (op (Schema.Collage.ent c))]
    have hA := Bimodule.lambdaUnit_lambdaMap_app
      (Bimodule.whiskerRight (restrictIso F' G' P).hom G.conjoint) (op (F.collage.obj (Schema.Collage.ent c)))
    have hB := Bimodule.lambdaUnit_lambdaMap_app
      (F'.companion.associator (P.comp G'.conjoint) G.conjoint).hom (op (F.collage.obj (Schema.Collage.ent c)))
    have hC := Bimodule.lambdaUnit_lambdaMap_app
      (F'.companion.whiskerLeft (P.associator G'.conjoint G.conjoint).hom) (op (F.collage.obj (Schema.Collage.ent c)))
    have hD := claimC F'.companion (P.whiskerLeft (checkCompIso G G').inv) (op (F.collage.obj (Schema.Collage.ent c)))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    simp only [Opposite.unop_op]
    erw [reassoc_of% hA]
    erw [reassoc_of% hB]
    erw [reassoc_of% hC]
    rw [hinv]
    erw [hD]
    simp only [Bimodule.whiskerRight_φ_app, Bimodule.associator_hom_φ_app, Bimodule.whiskerLeft_φ_app]
    erw [restrictIso_hom_app' F' G' P]
    have hm := Functor.map_comp G.conjoint.Lambda
      ((conjLambdaIso G').inv.app (P.M.obj (op (F'.collage.obj (F.collage.obj (Schema.Collage.ent c))))))
      ((P.comp G'.conjoint).lambdaUnit.app (op (F'.collage.obj (F.collage.obj (Schema.Collage.ent c)))))
    refine Eq.trans ?_ (congrArg (fun z => (conjLambdaIso G).inv.app _ ≫ z ≫ _) hm).symm
    exact congrArg (fun z => (conjLambdaIso G).inv.app _ ≫ z) (Category.assoc _ _ _).symm
  | ty t =>
    have f1 : (hatCompIso F F').hom.φ.app (op (Schema.Collage.ty t)) =
        (show (F.comp F').companion.M.obj (op (Schema.Collage.ty t)) ⟶ (F.companion.comp F'.companion).M.obj (op (Schema.Collage.ty t)) from
          F'.companion.lambdaUnit.app (op (F.collage.obj (Schema.Collage.ty t)))) := hatCompIso_hom_app_ty F F' t
    have f2 : (Bimodule.restrictCompIso P F F' G G').hom.φ.app (op (Schema.Collage.ty t)) =
        (deltaCompIso G G').inv.app (P.M.obj (op (F'.collage.obj (F.collage.obj (Schema.Collage.ty t))))) := by
      have hmap : (P.M ⋙ delta (G.comp G')).map
          ((NatIso.op (collageCompIso F F')).hom.app (op (Schema.Collage.ty t))) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      exact (Category.id_comp _).trans ((congrArg (fun z => (deltaCompIso G G').inv.app _ ≫ z) hmap).trans
        (Category.comp_id _))
    have hLHS : (Bimodule.restrictCompIso P F F' G G').hom.φ.app (op (Schema.Collage.ty t)) ≫
        (restrictIso (F.comp F') (G.comp G') P).hom.φ.app (op (Schema.Collage.ty t)) =
        (deltaCompIso G G').inv.app (P.M.obj (op (F'.collage.obj (F.collage.obj (Schema.Collage.ty t))))) ≫
        (conjLambdaIso (G.comp G')).inv.app (P.M.obj (op (F'.collage.obj (F.collage.obj (Schema.Collage.ty t))))) ≫
        (P.comp (G.comp G').conjoint).lambdaUnit.app (op (F'.collage.obj (F.collage.obj (Schema.Collage.ty t)))) := by
      rw [f2]
      erw [restrictIso_hom_app', Category.assoc]
      rfl
    have hh : (hatCompIso F F').hom.φ.app (op (Schema.Collage.ty t)) ≫ (hatCompIso F F').inv.φ.app (op (Schema.Collage.ty t)) = 𝟙 _ := by
      rw [← Bimodule.comp_φ_app, Iso.hom_inv_id]; rfl
    have := F'.companion.isIso_lambdaUnit
    have hu : IsIso (F'.companion.lambdaUnit.app (op (F.collage.obj (Schema.Collage.ty t)))) :=
      NatIso.isIso_app_of_isIso F'.companion.lambdaUnit _
    have hh' : F'.companion.lambdaUnit.app (op (F.collage.obj (Schema.Collage.ty t))) ≫
        (hatCompIso F F').inv.φ.app (op (Schema.Collage.ty t)) = 𝟙 _ := by
      rw [f1] at hh
      exact hh
    have hinv : (hatCompIso F F').inv.φ.app (op (Schema.Collage.ty t)) = inv (F'.companion.lambdaUnit.app (op (F.collage.obj (Schema.Collage.ty t)))) :=
      (IsIso.inv_eq_of_hom_inv_id hh').symm
    simp only [Bimodule.comp_φ_app, Bimodule.whiskerRight_φ_app, Bimodule.whiskerLeft_φ_app,
      Bimodule.associator_inv_φ_app]
    refine hLHS.trans ?_
    refine (tailE G G' P (op (F'.collage.obj (F.collage.obj (Schema.Collage.ty t))))).symm.trans ?_
    erw [restrictIso_hom_app' F G (P.restrict F' G') (op (Schema.Collage.ty t))]
    have hA := Bimodule.lambdaUnit_lambdaMap_app
      (Bimodule.whiskerRight (restrictIso F' G' P).hom G.conjoint) (op (F.collage.obj (Schema.Collage.ty t)))
    have hB := Bimodule.lambdaUnit_lambdaMap_app
      (F'.companion.associator (P.comp G'.conjoint) G.conjoint).hom (op (F.collage.obj (Schema.Collage.ty t)))
    have hC := Bimodule.lambdaUnit_lambdaMap_app
      (F'.companion.whiskerLeft (P.associator G'.conjoint G.conjoint).hom) (op (F.collage.obj (Schema.Collage.ty t)))
    have hD := claimC F'.companion (P.whiskerLeft (checkCompIso G G').inv) (op (F.collage.obj (Schema.Collage.ty t)))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    simp only [Opposite.unop_op]
    erw [reassoc_of% hA]
    erw [reassoc_of% hB]
    erw [reassoc_of% hC]
    rw [hinv]
    erw [hD]
    simp only [Bimodule.whiskerRight_φ_app, Bimodule.associator_hom_φ_app, Bimodule.whiskerLeft_φ_app]
    erw [restrictIso_hom_app' F' G' P]
    have hm := Functor.map_comp G.conjoint.Lambda
      ((conjLambdaIso G').inv.app (P.M.obj (op (F'.collage.obj (F.collage.obj (Schema.Collage.ty t))))))
      ((P.comp G'.conjoint).lambdaUnit.app (op (F'.collage.obj (F.collage.obj (Schema.Collage.ty t)))))
    refine Eq.trans ?_ (congrArg (fun z => (conjLambdaIso G).inv.app _ ≫ z ≫ _) hm).symm
    exact congrArg (fun z => (conjLambdaIso G).inv.app _ ≫ z) (Category.assoc _ _ _).symm

end RIsoCompHelpers

theorem rIso_comp {R'' S'' : Schema 𝒯} (F : SchemaMapping R R') (F' : SchemaMapping R' R'')
    (G : SchemaMapping S S') (G' : SchemaMapping S' S'') (P : of R'' ⟶ of S'') :
    (show (show of R ⟶ of S from Bimodule.restrict (Bimodule.restrict P F' G') F G) ⟶
        (show of R ⟶ of S from Bimodule.restrict P (F.comp F') (G.comp G')) from
        (Bimodule.restrictCompIso P F F' G G').hom) ≫ (rIso (F.comp F') (G.comp G') P).hom =
      (rIso F G (show of R' ⟶ of S' from Bimodule.restrict P F' G')).hom ≫
        hat F ◁ (rIso F' G' P).hom ▷ check G ⊗≫
        (hat F ≫ hat F') ◁ P ◁ (checkCQ G G').inv ≫ (hatC F F').inv ▷ (P ≫ check (G.comp G')) := by
  refine (E2core F F' G G' P).trans ?_
  change (rIso F G (show of R' ⟶ of S' from Bimodule.restrict P F' G')).hom ≫
    hat F ◁ ((rIso F' G' P).hom ▷ check G) ≫
    hat F ◁ (α_ (hat F') (P ≫ check G') (check G)).hom ≫
    hat F ◁ hat F' ◁ (α_ P (check G') (check G)).hom ≫
    (α_ (hat F) (hat F') (P ≫ (check G' ≫ check G))).inv ≫
    (hat F ≫ hat F') ◁ P ◁ (checkCQ G G').inv ≫ (hatC F F').inv ▷ (P ≫ check (G.comp G')) = _
  bicategory


theorem vcomp_toWood {R'' S'' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {F' : SchemaMapping R' R''} {G' : SchemaMapping S' S''}
    {M : of R ⟶ of S} {N : of R' ⟶ of S'} {P : of R'' ⟶ of S''}
    (θ : DataCell F G M N) (θ' : DataCell F' G' N P) :
    vcomp θ θ' ≫ (rIso (F.comp F') (G.comp G') P).hom =
      (θ ≫ (rIso F G N).hom) ⊗≫ hat F ◁ (θ' ≫ (rIso F' G' P).hom) ▷ check G ⊗≫
        (hat F ≫ hat F') ◁ P ◁ (checkCQ G G').inv ≫ (hatC F F').inv ▷ (P ≫ check (G.comp G')) := by
  have e2 := rIso_comp F F' G G' P
  have e1 := rIso_natural F G θ'
  calc vcomp θ θ' ≫ (rIso (F.comp F') (G.comp G') P).hom
        = θ ≫ (Bimodule.restrictMap F G θ' ≫ (rIso F G (show of R' ⟶ of S' from Bimodule.restrict P F' G')).hom) ≫
          (hat F ◁ (rIso F' G' P).hom ▷ check G ⊗≫
          (hat F ≫ hat F') ◁ P ◁ (checkCQ G G').inv ≫ (hatC F F').inv ▷ (P ≫ check (G.comp G'))) := by
          exact (Category.assoc _ _ _).trans (congrArg (θ ≫ ·) ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) e2).trans (Category.assoc _ _ _).symm)))
    _ = θ ≫ ((rIso F G N).hom ≫ hat F ◁ θ' ▷ check G) ≫
          (hat F ◁ (rIso F' G' P).hom ▷ check G ⊗≫
          (hat F ≫ hat F') ◁ P ◁ (checkCQ G G').inv ≫ (hatC F F').inv ▷ (P ≫ check (G.comp G'))) := by
          exact congrArg (fun z => θ ≫ z ≫ _) e1
    _ = _ := by
          simp only [whiskerLeft_comp, comp_whiskerRight]
          bicategory


theorem hunit_comp {S'' : Schema 𝒯} (G : SchemaMapping S S') (G' : SchemaMapping S' S'') :
    hunit (G.comp G') = hunit G ⊗≫ hat G ◁ hunit G' ▷ check G ⊗≫
      (hatC G G').inv ▷ (check G' ≫ check G) ≫ hat (G.comp G') ◁ (checkCQ G G').inv := by
  have h := vcomp_toWood (hU G) (hU G')
  rw [← hU_comp, hU_toWood, hU_toWood, hU_toWood] at h
  refine unit_shape _ _ _ (hatC G G') (checkCQ G G') (h.trans ?_)
  bicategory

/-- `dqE` sends vertical composition to quintet vertical composition. -/
theorem dq_vcomp {R'' S'' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {F' : SchemaMapping R' R''} {G' : SchemaMapping S' S''}
    {M : of R ⟶ of S} {N : of R' ⟶ of S'} {P : of R'' ⟶ of S''}
    (θ : DataCell F G M N) (θ' : DataCell F' G' N P) :
    dqE (vcomp θ θ') = M ◁ (hatC G G').hom ≫ (α_ _ _ _).inv ≫ dqE θ ▷ hat G' ≫
      (α_ _ _ _).hom ≫ hat F ◁ dqE θ' ≫ (α_ _ _ _).inv ≫ (hatC F F').inv ▷ P := by
  rw [← Equiv.eq_symm_apply]
  apply (cancel_mono (rIso (F.comp F') (G.comp G') P).hom).1
  rw [dqE_symm_toWood, vcomp_toWood]
  have hθ : θ ≫ (rIso F G N).hom = (ρ_ M).inv ≫ M ◁ hunit G ≫ (α_ _ _ _).inv ≫
      dqE θ ▷ check G ≫ (α_ _ _ _).hom := by
    rw [← dqE_symm_toWood, Equiv.symm_apply_apply]
  have hθ' : θ' ≫ (rIso F' G' P).hom = (ρ_ N).inv ≫ N ◁ hunit G' ≫ (α_ _ _ _).inv ≫
      dqE θ' ▷ check G' ≫ (α_ _ _ _).hom := by
    rw [← dqE_symm_toWood, Equiv.symm_apply_apply]
  rw [hθ, hθ']
  exact (vcomp_core2 _ _ _ _ _ (hatC F F') (hatC G G') (checkCQ G G') (hunit_comp G G')).symm

end HData

end AlgDB
