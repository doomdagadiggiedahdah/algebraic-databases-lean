import AlgDB.Paper.P8_17
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Proposition 8.17 (faithful, bundled form)

`ref/paper.txt` l.4627, summary: a commuting diagram of pseudofunctors between bicategories, all
local equivalences: `Λ₋ : H(𝔻ata) → LAdj_Type`, `Γ₋ : H(𝔻ata) → RAdj_Typeᵒᵖ` and
`LAdj_Type ≃ RAdj_Typeᵒᵖ`.

Modelling choices.
* Bicategories (Mathlib `Bicategory`), objects = schemas:
  - `P8_17_paper_LAdj 𝒯`: `Hom R S := LAdjType R S`, i.e. left adjoint functors
    `R-Inst ⥤ S-Inst` under `Typeᵒᵖ` (weak coslice isos), 2-cells = coslice natural
    transformations; composition = functor composition.
  - `P8_17_paper_RAdj 𝒯`: `Hom S R := RAdjType S R` (right adjoint functors `S-Inst ⥤ R-Inst`
    over `Type-Alg`), composition = functor composition.
  - `P8_17_paper_Coop B`: the *full* opposite of a bicategory (1-cells AND 2-cells reversed).
    Mathlib only has `Bᵒᵖ` (1-cells reversed). The paper's `RAdj_Typeᵒᵖ` has to be the full
    one: `Γ_{M⊙N} ≅ Γ_N ⋙ Γ_M` reverses 1-cell composition and `gammaMap` reverses 2-cells
    (this is also the convention of `P8_17_local`: `Γ : Bimod ⥤ (RAdjType S R)ᵒᵖ`).
    Hom categories: `Hom R S` of `Coop B` is `(B.Hom S R)ᵒᵖ`.
* `P8_17_paper_Lambda`, `P8_17_paper_Gamma` : bundled `Pseudofunctor`s, with data reusing
  `lambdaLAdj`, `lambdaCompIso`, `lambdaUnitIso`, `gammaFunctor`, `gammaCompIso`,
  `gammaUnitIso`.
* local equivalence := every hom-functor of the pseudofunctor is an equivalence.
* The third edge `LAdj_Type ≃ RAdj_Typeᵒᵖ` is stated as the existence of a pseudofunctor `E`,
  identity on objects, local equivalence (hence a biequivalence), with a pseudonatural
  transformation `Λ ≫ E ⟹ Γ` whose components are (adjoint) equivalences (the identity-on-objects
  triangle commutes up to pseudonatural equivalence).
-/

universe u

namespace AlgDB

open CategoryTheory Opposite Bicategory Bimodule

theorem P8_17_coop_tri {B : Type*} [Bicategory B] {a b c : B} (g : c ⟶ b) (f : b ⟶ a) :
    (ρ_ g).inv ▷ f ≫ (α_ g (𝟙 b) f).hom = g ◁ (λ_ f).inv := by
  have h := triangle g f
  rw [← cancel_mono (g ◁ (λ_ f).hom), Category.assoc, h]
  rw [← comp_whiskerRight, ← whiskerLeft_comp]; simp

section Coop

variable (B : Type*) [Bicategory B]

/-- The full opposite of a bicategory: 1-cells and 2-cells both reversed (paper's `Cᵒᵖ`). -/
def P8_17_paper_Coop := B

variable {B}

instance P8_17_paper_Coop.bicategory : Bicategory (P8_17_paper_Coop B) where
  Hom a b := ((show B from b) ⟶ (show B from a))ᵒᵖ
  id a := op (𝟙 (show B from a))
  comp f g := op (g.unop ≫ f.unop)
  homCategory a b := inferInstanceAs (Category ((_ : B) ⟶ _)ᵒᵖ)
  whiskerLeft f _ _ η := Quiver.Hom.op (η.unop ▷ f.unop)
  whiskerRight η h := Quiver.Hom.op (h.unop ◁ η.unop)
  associator f g h := (α_ h.unop g.unop f.unop).op
  leftUnitor f := (ρ_ f.unop).symm.op
  rightUnitor f := (λ_ f.unop).symm.op
  whiskerLeft_id := by intros; apply Quiver.Hom.unop_inj; first | exact id_whiskerRight _ _ | exact comp_whiskerRight _ _ _ | exact whiskerLeft_id _ _ | exact whiskerLeft_comp _ _ _ | exact id_whiskerLeft _ | exact comp_whiskerLeft _ _ _ | exact whiskerRight_id _ | exact whiskerRight_comp _ _ _ | exact whisker_assoc _ _ _ | exact whisker_exchange _ _ | exact (whisker_exchange _ _).symm | exact pentagon _ _ _ _ | exact (pentagon _ _ _ _).symm | exact triangle _ _ | exact (triangle _ _).symm
  whiskerLeft_comp := by intros; apply Quiver.Hom.unop_inj; first | exact id_whiskerRight _ _ | exact comp_whiskerRight _ _ _ | exact whiskerLeft_id _ _ | exact whiskerLeft_comp _ _ _ | exact id_whiskerLeft _ | exact comp_whiskerLeft _ _ _ | exact whiskerRight_id _ | exact whiskerRight_comp _ _ _ | exact whisker_assoc _ _ _ | exact whisker_exchange _ _ | exact (whisker_exchange _ _).symm | exact pentagon _ _ _ _ | exact (pentagon _ _ _ _).symm | exact triangle _ _ | exact (triangle _ _).symm
  id_whiskerLeft := by
    intros; apply Quiver.Hom.unop_inj
    simp only [unop_comp, Iso.op_hom, Iso.op_inv, Quiver.Hom.unop_op, unop_op, Quiver.Hom.op_unop]
    simp only [Category.assoc]
    exact whiskerRight_id (B := B) _
  comp_whiskerLeft := by
    intros; apply Quiver.Hom.unop_inj
    simp only [unop_comp, Iso.op_hom, Iso.op_inv, Quiver.Hom.unop_op, unop_op, Category.assoc]
    exact whiskerRight_comp (B := B) _ _ _
  id_whiskerRight := by intros; apply Quiver.Hom.unop_inj; first | exact id_whiskerRight _ _ | exact comp_whiskerRight _ _ _ | exact whiskerLeft_id _ _ | exact whiskerLeft_comp _ _ _ | exact id_whiskerLeft _ | exact comp_whiskerLeft _ _ _ | exact whiskerRight_id _ | exact whiskerRight_comp _ _ _ | exact whisker_assoc _ _ _ | exact whisker_exchange _ _ | exact (whisker_exchange _ _).symm | exact pentagon _ _ _ _ | exact (pentagon _ _ _ _).symm | exact triangle _ _ | exact (triangle _ _).symm
  comp_whiskerRight := by intros; apply Quiver.Hom.unop_inj; first | exact id_whiskerRight _ _ | exact comp_whiskerRight _ _ _ | exact whiskerLeft_id _ _ | exact whiskerLeft_comp _ _ _ | exact id_whiskerLeft _ | exact comp_whiskerLeft _ _ _ | exact whiskerRight_id _ | exact whiskerRight_comp _ _ _ | exact whisker_assoc _ _ _ | exact whisker_exchange _ _ | exact (whisker_exchange _ _).symm | exact pentagon _ _ _ _ | exact (pentagon _ _ _ _).symm | exact triangle _ _ | exact (triangle _ _).symm
  whiskerRight_id := by
    intros; apply Quiver.Hom.unop_inj
    simp only [unop_comp, Iso.op_hom, Iso.op_inv, Quiver.Hom.unop_op, unop_op, Category.assoc]
    exact id_whiskerLeft (B := B) _
  whiskerRight_comp := by
    intros; apply Quiver.Hom.unop_inj
    simp only [unop_comp, Iso.op_hom, Iso.op_inv, Quiver.Hom.unop_op, unop_op, Category.assoc]
    exact comp_whiskerLeft (B := B) _ _ _
  whisker_assoc := by
    intro a b c d f g g' η h; apply Quiver.Hom.unop_inj
    simp only [unop_comp, Iso.op_hom, Iso.op_inv, Quiver.Hom.unop_op, unop_op, Category.assoc]
    rw [whisker_assoc (unop h) η.unop (unop f)]; simp
  whisker_exchange := by intros; apply Quiver.Hom.unop_inj; first | exact id_whiskerRight _ _ | exact comp_whiskerRight _ _ _ | exact whiskerLeft_id _ _ | exact whiskerLeft_comp _ _ _ | exact id_whiskerLeft _ | exact comp_whiskerLeft _ _ _ | exact whiskerRight_id _ | exact whiskerRight_comp _ _ _ | exact whisker_assoc _ _ _ | exact whisker_exchange _ _ | exact (whisker_exchange _ _).symm | exact pentagon _ _ _ _ | exact (pentagon _ _ _ _).symm | exact triangle _ _ | exact (triangle _ _).symm
  pentagon := by
    intros; apply Quiver.Hom.unop_inj
    simp only [unop_comp, Iso.op_hom, Iso.op_inv, Quiver.Hom.unop_op, unop_op, Category.assoc]
    exact pentagon (B := B) _ _ _ _
  triangle := by
    intro a b c f g
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Iso.op_hom, Iso.op_inv, Quiver.Hom.unop_op, unop_op, Category.assoc]
    exact P8_17_coop_tri (B := B) (unop g) (unop f)

end Coop

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-! ### `LAdj_Type` as a bicategory -/

section LAdj

/-- Composition in `LAdj_Type`: functor composition, with the coslice iso
`F ⋙ (X.H ⋙ Y.H) ≅ (F ⋙ X.H) ⋙ Y.H ≅ G ⋙ Y.H ≅ K`. -/
noncomputable def P8_17_paper_LAdjComp {R S T : Schema 𝒯} (X : LAdjType R S)
    (Y : LAdjType S T) : LAdjType R T :=
  ⟨⟨X.obj.H ⋙ Y.obj.H,
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight X.obj.iso Y.obj.H ≪≫ Y.obj.iso⟩,
    by
      have : X.obj.H.IsLeftAdjoint := X.property
      have : Y.obj.H.IsLeftAdjoint := Y.property
      show (X.obj.H ⋙ Y.obj.H).IsLeftAdjoint
      infer_instance⟩

/-- Identity of `LAdj_Type`. -/
noncomputable def P8_17_paper_LAdjId (R : Schema 𝒯) : LAdjType R R :=
  ⟨⟨𝟭 _, Functor.rightUnitor _⟩, ⟨_, ⟨CategoryTheory.Adjunction.id⟩⟩⟩

/-- Iso in a coslice hom-category from an iso of underlying functors compatible with the isos. -/
def P8_17_paper_coRAdjType.sliceIsoMk {𝒜 𝒞 𝒟 : Type*} [Category 𝒜] [Category 𝒞] [Category 𝒟]
    {F : 𝒜 ⥤ 𝒞} {G : 𝒜 ⥤ 𝒟} {X Y : CosliceHom F G} (e : X.H ≅ Y.H)
    (h : Functor.whiskerLeft F e.hom ≫ Y.iso.hom = X.iso.hom) : X ≅ Y where
  hom := CosliceHom.Hom.mk e.hom h
  inv := CosliceHom.Hom.mk e.inv (by
    rw [← h, ← Category.assoc, ← Functor.whiskerLeft_comp, e.inv_hom_id,
      Functor.whiskerLeft_id', Category.id_comp])
  hom_inv_id := CosliceHom.hom_ext e.hom_inv_id
  inv_hom_id := CosliceHom.hom_ext e.inv_hom_id

section FunctorLaws
variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]

theorem P8_17_paper_fl_id_whiskerLeft {F G : B ⥤ C} (τ : F ⟶ G) :
    Functor.whiskerLeft (𝟭 B) τ = F.leftUnitor.hom ≫ τ ≫ G.leftUnitor.inv := by
  ext; simp

theorem P8_17_paper_fl_comp_whiskerLeft (f : A ⥤ B) (g : B ⥤ C) {h h' : C ⥤ D} (τ : h ⟶ h') :
    Functor.whiskerLeft (f ⋙ g) τ =
      (Functor.associator f g h).hom ≫ Functor.whiskerLeft f (Functor.whiskerLeft g τ) ≫
        (Functor.associator f g h').inv := by
  ext; simp

theorem P8_17_paper_fl_whiskerRight_id {F G : B ⥤ C} (τ : F ⟶ G) :
    Functor.whiskerRight τ (𝟭 C) = F.rightUnitor.hom ≫ τ ≫ G.rightUnitor.inv := by
  ext; simp

theorem P8_17_paper_fl_whiskerRight_comp {f f' : A ⥤ B} (τ : f ⟶ f') (g : B ⥤ C) (h : C ⥤ D) :
    Functor.whiskerRight τ (g ⋙ h) =
      (Functor.associator f g h).inv ≫ Functor.whiskerRight (Functor.whiskerRight τ g) h ≫
        (Functor.associator f' g h).hom := by
  ext; simp

theorem P8_17_paper_fl_whisker_assoc (f : A ⥤ B) {g g' : B ⥤ C} (τ : g ⟶ g') (h : C ⥤ D) :
    Functor.whiskerRight (Functor.whiskerLeft f τ) h =
      (Functor.associator f g h).hom ≫ Functor.whiskerLeft f (Functor.whiskerRight τ h) ≫
        (Functor.associator f g' h).inv := by
  ext; simp

theorem P8_17_paper_fl_whisker_exchange {f g : A ⥤ B} {h i : B ⥤ C} (η : f ⟶ g) (θ : h ⟶ i) :
    Functor.whiskerLeft f θ ≫ Functor.whiskerRight η i =
      Functor.whiskerRight η h ≫ Functor.whiskerLeft g θ := by
  ext x; exact (θ.naturality _).symm

end FunctorLaws

@[simp] theorem P8_17_paper_LAdjComp_H {R S T : Schema 𝒯} (X : LAdjType R S) (Y : LAdjType S T) :
    (P8_17_paper_LAdjComp X Y).obj.H = X.obj.H ⋙ Y.obj.H := rfl

@[simp] theorem P8_17_paper_LAdjId_H (R : Schema 𝒯) : (P8_17_paper_LAdjId R).obj.H = 𝟭 _ := rfl

@[simp] theorem P8_17_paper_coRAdjType.sliceIsoMk_hom_τ {𝒜 𝒞 𝒟 : Type*} [Category 𝒜] [Category 𝒞]
    [Category 𝒟] {F : 𝒜 ⥤ 𝒞} {G : 𝒜 ⥤ 𝒟} {X Y : CosliceHom F G} (e : X.H ≅ Y.H)
    (h : Functor.whiskerLeft F e.hom ≫ Y.iso.hom = X.iso.hom) :
    (P8_17_paper_coRAdjType.sliceIsoMk e h).hom.τ = e.hom := rfl

@[simp] theorem P8_17_paper_coRAdjType.sliceIsoMk_inv_τ {𝒜 𝒞 𝒟 : Type*} [Category 𝒜] [Category 𝒞]
    [Category 𝒟] {F : 𝒜 ⥤ 𝒞} {G : 𝒜 ⥤ 𝒟} {X Y : CosliceHom F G} (e : X.H ≅ Y.H)
    (h : Functor.whiskerLeft F e.hom ≫ Y.iso.hom = X.iso.hom) :
    (P8_17_paper_coRAdjType.sliceIsoMk e h).inv.τ = e.inv := rfl

variable (𝒯) in
/-- The bicategory `LAdj_Type`: objects schemas, `Hom R S = LAdj_Type(R-Inst, S-Inst)`. -/
def P8_17_paper_LAdj := Schema 𝒯

noncomputable instance P8_17_paper_LAdj.bicategory : Bicategory (P8_17_paper_LAdj 𝒯) where
  Hom R S := LAdjType (show Schema 𝒯 from R) (show Schema 𝒯 from S)
  id R := P8_17_paper_LAdjId (show Schema 𝒯 from R)
  comp X Y := P8_17_paper_LAdjComp X Y
  homCategory R S := inferInstanceAs (Category (LAdjType (𝒯 := 𝒯) _ _))
  whiskerLeft X _ _ η := ObjectProperty.homMk
    (CosliceHom.Hom.mk (Functor.whiskerLeft X.obj.H η.hom.τ) (by
      refine NatTrans.ext (funext fun c => ?_)
      have := congrArg (fun t => t.app c) η.hom.comm
      simp [P8_17_paper_LAdjComp] at this ⊢; rw [← Category.assoc, ← η.hom.τ.naturality, Category.assoc, this]))
  whiskerRight η Y := ObjectProperty.homMk
    (CosliceHom.Hom.mk (Functor.whiskerRight η.hom.τ Y.obj.H) (by
      refine NatTrans.ext (funext fun c => ?_)
      have := congrArg (fun t => t.app c) η.hom.comm
      simp [P8_17_paper_LAdjComp] at this ⊢
      rw [← Category.assoc, ← Functor.map_comp, this]))
  associator X Y Z := ObjectProperty.isoMk _
    (P8_17_paper_coRAdjType.sliceIsoMk (Functor.associator X.obj.H Y.obj.H Z.obj.H) (by
      refine NatTrans.ext (funext fun c => ?_)
      simp [P8_17_paper_LAdjComp, P8_17_paper_LAdjId]))
  leftUnitor X := ObjectProperty.isoMk _
    (P8_17_paper_coRAdjType.sliceIsoMk (Functor.leftUnitor X.obj.H) (by
      refine NatTrans.ext (funext fun c => ?_)
      simp [P8_17_paper_LAdjComp, P8_17_paper_LAdjId]))
  rightUnitor X := ObjectProperty.isoMk _
    (P8_17_paper_coRAdjType.sliceIsoMk (Functor.rightUnitor X.obj.H) (by
      refine NatTrans.ext (funext fun c => ?_)
      simp [P8_17_paper_LAdjComp, P8_17_paper_LAdjId]))
  whiskerLeft_id := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact Functor.whiskerLeft_id _
  whiskerLeft_comp := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact Functor.whiskerLeft_comp _ _ _
  id_whiskerLeft := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact P8_17_paper_fl_id_whiskerLeft _
  comp_whiskerLeft := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact P8_17_paper_fl_comp_whiskerLeft _ _ _
  id_whiskerRight := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact Functor.whiskerRight_id _
  comp_whiskerRight := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact Functor.whiskerRight_comp _ _ _
  whiskerRight_id := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact P8_17_paper_fl_whiskerRight_id _
  whiskerRight_comp := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact P8_17_paper_fl_whiskerRight_comp _ _ _
  whisker_assoc := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact P8_17_paper_fl_whisker_assoc _ _ _
  whisker_exchange := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact P8_17_paper_fl_whisker_exchange _ _
  pentagon := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact Functor.pentagon _ _ _ _
  triangle := by
    intros
    apply ObjectProperty.hom_ext
    refine CosliceHom.hom_ext ?_
    exact Functor.triangle _ _

end LAdj

/-! ### `RAdj_Type` as a bicategory -/

section RAdj

/-- Composition in `RAdj_Type`: `(X.H ⋙ Y.H) ⋙ Q_c ≅ X.H ⋙ (Y.H ⋙ Q_c) ≅ X.H ⋙ Q_b ≅ Q_a`. -/
noncomputable def P8_17_paper_RAdjComp {a b c : Schema 𝒯} (X : RAdjType a b)
    (Y : RAdjType b c) : RAdjType a c :=
  ⟨⟨X.obj.H ⋙ Y.obj.H,
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft X.obj.H Y.obj.iso ≪≫ X.obj.iso⟩,
    by
      have : X.obj.H.IsRightAdjoint := X.property
      have : Y.obj.H.IsRightAdjoint := Y.property
      show (X.obj.H ⋙ Y.obj.H).IsRightAdjoint
      infer_instance⟩

/-- Identity of `RAdj_Type`. -/
noncomputable def P8_17_paper_RAdjId (a : Schema 𝒯) : RAdjType a a :=
  ⟨⟨𝟭 _, Functor.leftUnitor _⟩, ⟨_, ⟨CategoryTheory.Adjunction.id⟩⟩⟩

@[simp] theorem P8_17_paper_RAdjComp_H {a b c : Schema 𝒯} (X : RAdjType a b) (Y : RAdjType b c) :
    (P8_17_paper_RAdjComp X Y).obj.H = X.obj.H ⋙ Y.obj.H := rfl

@[simp] theorem P8_17_paper_RAdjId_H (a : Schema 𝒯) : (P8_17_paper_RAdjId a).obj.H = 𝟭 _ := rfl

variable (𝒯) in
/-- The bicategory `RAdj_Type`: objects schemas, `Hom a b = RAdj_Type(a-Inst, b-Inst)`. -/
def P8_17_paper_RAdj := Schema 𝒯

noncomputable instance P8_17_paper_RAdj.bicategory : Bicategory (P8_17_paper_RAdj 𝒯) where
  Hom a b := RAdjType (show Schema 𝒯 from a) (show Schema 𝒯 from b)
  id a := P8_17_paper_RAdjId (show Schema 𝒯 from a)
  comp X Y := P8_17_paper_RAdjComp X Y
  homCategory a b := inferInstanceAs (Category (RAdjType (𝒯 := 𝒯) _ _))
  whiskerLeft X _ _ η := ObjectProperty.homMk
    (SliceHom.Hom.mk (Functor.whiskerLeft X.obj.H η.hom.τ) (by
      refine NatTrans.ext (funext fun c => ?_)
      have := congrArg (fun t => t.app (X.obj.H.obj c)) η.hom.comm
      simp [P8_17_paper_RAdjComp] at this ⊢
      rw [← Category.assoc, this]))
  whiskerRight η Y := ObjectProperty.homMk
    (SliceHom.Hom.mk (Functor.whiskerRight η.hom.τ Y.obj.H) (by
      refine NatTrans.ext (funext fun c => ?_)
      have := congrArg (fun t => t.app c) η.hom.comm
      have n := Y.obj.iso.hom.naturality (η.hom.τ.app c)
      simp [P8_17_paper_RAdjComp] at this n ⊢
      rw [← Category.assoc, n, Category.assoc, this]))
  associator X Y Z := ObjectProperty.isoMk _
    (RAdjType.sliceIsoMk (Functor.associator X.obj.H Y.obj.H Z.obj.H) (by
      refine NatTrans.ext (funext fun c => ?_)
      simp [P8_17_paper_RAdjComp, P8_17_paper_RAdjId]))
  leftUnitor X := ObjectProperty.isoMk _ (RAdjType.sliceIsoMk (Functor.leftUnitor X.obj.H) (by
      refine NatTrans.ext (funext fun c => ?_)
      simp [P8_17_paper_RAdjComp, P8_17_paper_RAdjId]))
  rightUnitor X := ObjectProperty.isoMk _ (RAdjType.sliceIsoMk (Functor.rightUnitor X.obj.H) (by
      refine NatTrans.ext (funext fun c => ?_)
      simp [P8_17_paper_RAdjComp, P8_17_paper_RAdjId]))
  whiskerLeft_id := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact Functor.whiskerLeft_id _
  whiskerLeft_comp := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact Functor.whiskerLeft_comp _ _ _
  id_whiskerLeft := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact P8_17_paper_fl_id_whiskerLeft _
  comp_whiskerLeft := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact P8_17_paper_fl_comp_whiskerLeft _ _ _
  id_whiskerRight := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact Functor.whiskerRight_id _
  comp_whiskerRight := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact Functor.whiskerRight_comp _ _ _
  whiskerRight_id := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact P8_17_paper_fl_whiskerRight_id _
  whiskerRight_comp := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact P8_17_paper_fl_whiskerRight_comp _ _ _
  whisker_assoc := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact P8_17_paper_fl_whisker_assoc _ _ _
  whisker_exchange := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact P8_17_paper_fl_whisker_exchange _ _
  pentagon := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact Functor.pentagon _ _ _ _
  triangle := by
    intros
    apply ObjectProperty.hom_ext
    refine SliceHom.hom_ext ?_
    exact Functor.triangle _ _

end RAdj

/-! ### The pseudofunctors `Λ₋` and `Γ₋` -/

open Bimodule in
theorem P8_17_paper_lambdaId_comm (S : Schema 𝒯) :
    Functor.whiskerLeft (S.ιT.op ⋙ yInst S) (lambdaUnitIso S).hom ≫
      (P8_17_paper_LAdjId S).obj.iso.hom = (unit S).lambdaTypeIso.hom := by
  haveI := (unit S).isIso_lambdaUnit
  apply NatTrans.ext; funext t
  have he := IsIso.inv_eq_of_hom_inv_id
      (lambdaUnit_lambdaUnitIso_hom_app S (op (S.ιT.obj (unop t))))
  simp [lambdaTypeIso, unit, P8_17_paper_LAdjId]
  exact he.symm

open Bimodule in
theorem P8_17_paper_lambdaComp_comm {R S T : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T) :
    Functor.whiskerLeft (R.ιT.op ⋙ yInst R) (lambdaCompIso M N).hom ≫
      (P8_17_paper_LAdjComp ((lambdaLAdj R S).obj M) ((lambdaLAdj S T).obj N)).obj.iso.hom
      = (M.comp N).lambdaTypeIso.hom := by
  haveI := M.isIso_lambdaUnit; haveI := N.isIso_lambdaUnit; haveI := (M.comp N).isIso_lambdaUnit
  apply NatTrans.ext; funext t
  have he := inv_lambdaCompIso_app M N (op (R.ιT.obj (unop t)))
  have hα : (M.comp N).α.hom.app t =
      N.Lambda.map (M.α.hom.app t) ≫ N.lambdaTypeIso.hom.app t := by
    simp [Bimodule.comp, Bimodule.postcomp]
  have h1 : (M.comp N).lambdaTypeIso.hom.app t =
      inv ((M.comp N).lambdaUnit.app (op (R.ιT.obj (unop t)))) ≫ (M.comp N).α.hom.app t := by
    simp [lambdaTypeIso]
  have h2 : (N.lambdaTypeIso).hom.app t =
      inv (N.lambdaUnit.app (op (S.ιT.obj (unop t)))) ≫ N.α.hom.app t := by
    simp [lambdaTypeIso]
  have h3 : (M.lambdaTypeIso).hom.app t =
      inv (M.lambdaUnit.app (op (R.ιT.obj (unop t)))) ≫ M.α.hom.app t := by
    simp [lambdaTypeIso]
  change (lambdaCompIso M N).hom.app ((yInst R).obj (op (R.ιT.obj (unop t)))) ≫
      (𝟙 _ ≫ N.Lambda.map (M.lambdaTypeIso.hom.app t) ≫ N.lambdaTypeIso.hom.app t) = _
  rw [h1, hα, h3, Category.id_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, Functor.map_inv, he]
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_app_assoc]
  rfl


/-- `Λ₋ : H(𝔻ata) ⥤ᵖ LAdj_Type`: identity on objects (schema `S ↦ y : Typeᵒᵖ → S-Inst`),
`M ↦ Λ_M`, `φ ↦ Λ_φ`, with `Λ_{M⊙N} ≅ Λ_M ⋙ Λ_N` and `Λ_{U_S} ≅ 𝟭` (Lemma 8.7). -/
noncomputable def P8_17_paper_Lambda : HData 𝒯 ⥤ᵖ P8_17_paper_LAdj 𝒯 where
  obj R := R.schema
  map {R S} M := (lambdaLAdj R.schema S.schema).obj M
  map₂ {R S M N} η := (lambdaLAdj R.schema S.schema).map η
  map₂_id := by intros; exact (lambdaLAdj _ _).map_id _
  map₂_comp := by intros; exact (lambdaLAdj _ _).map_comp _ _
  mapId S := ObjectProperty.isoMk _
    (P8_17_paper_coRAdjType.sliceIsoMk (lambdaUnitIso S.schema) (P8_17_paper_lambdaId_comm S.schema))
  mapComp {R S T} M N := ObjectProperty.isoMk _
    (P8_17_paper_coRAdjType.sliceIsoMk (lambdaCompIso M N) (P8_17_paper_lambdaComp_comm M N))
  map₂_whisker_left := by
    intro R S T f g g' η
    apply ObjectProperty.hom_ext; refine CosliceHom.hom_ext ?_
    have hh := (P8_17_lambda_pseudofunctor (𝒯 := 𝒯)).2.2.1 f η
    have key : lambdaMap (Bimodule.whiskerLeft f η) = (lambdaCompIso f g).hom ≫
        Functor.whiskerLeft f.Lambda (lambdaMap η) ≫ (lambdaCompIso f g').inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]; exact hh
    exact key
  map₂_whisker_right := by
    intro R S T f g η h
    apply ObjectProperty.hom_ext; refine CosliceHom.hom_ext ?_
    have hh := (P8_17_lambda_pseudofunctor (𝒯 := 𝒯)).2.2.2.1 η h
    have key : lambdaMap (Bimodule.whiskerRight η h) = (lambdaCompIso f h).hom ≫
        Functor.whiskerRight (lambdaMap η) h.Lambda ≫ (lambdaCompIso g h).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]; exact hh
    exact key
  map₂_associator := by
    intro R S T U f g h
    apply ObjectProperty.hom_ext; refine CosliceHom.hom_ext ?_
    have hh := (P8_17_lambda_pseudofunctor (𝒯 := 𝒯)).2.2.2.2.1 f g h
    have key : lambdaMap (Bimodule.associator f g h).hom =
        (lambdaCompIso (f.comp g) h).hom ≫ Functor.whiskerRight (lambdaCompIso f g).hom h.Lambda ≫
          (Functor.associator f.Lambda g.Lambda h.Lambda).hom ≫
          Functor.whiskerLeft f.Lambda (lambdaCompIso g h).inv ≫ (lambdaCompIso f (g.comp h)).inv := by
      simp only [← Category.assoc]
      rw [Iso.eq_comp_inv, ← cancel_mono (Functor.whiskerLeft f.Lambda (lambdaCompIso g h).hom)]
      simp only [Category.assoc, ← Functor.whiskerLeft_comp, Iso.inv_hom_id,
        Functor.whiskerLeft_id', Category.comp_id]
      simpa only [Category.assoc] using hh
    exact key
  map₂_left_unitor := by
    intro R S f
    apply ObjectProperty.hom_ext; refine CosliceHom.hom_ext ?_
    exact (P8_17_lambda_pseudofunctor (𝒯 := 𝒯)).2.2.2.2.2.1 f
  map₂_right_unitor := by
    intro R S f
    apply ObjectProperty.hom_ext; refine CosliceHom.hom_ext ?_
    exact (P8_17_lambda_pseudofunctor (𝒯 := 𝒯)).2.2.2.2.2.2 f

theorem P8_17_paper_mate_id {C D : Type*} [Category C] [Category D] {L1 L2 : C ⥤ D} {R1 R2 : D ⥤ C}
    (adj1 : L1 ⊣ R1) (adj2 : L2 ⊣ R2) (α : L2 ⟶ L1) (I : C) (J : D) (f : L1.obj I ⟶ J) :
    adj2.homEquiv _ _ (α.app I ≫ f) = adj1.homEquiv _ _ f ≫ (conjugateEquiv adj1 adj2 α).app J := by
  rw [conjugateEquiv_apply_app]
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  have h1 : R1.map f ≫ adj2.unit.app (R1.obj J) =
      adj2.unit.app (R1.obj (L1.obj I)) ≫ R2.map (L2.map (R1.map f)) := adj2.unit.naturality (R1.map f)
  have h2 : L2.map (R1.map f) ≫ α.app (R1.obj J) = α.app (R1.obj (L1.obj I)) ≫ L1.map (R1.map f) :=
    α.naturality (R1.map f)
  have h3 : adj1.unit.app I ≫ adj2.unit.app (R1.obj (L1.obj I)) =
      adj2.unit.app I ≫ R2.map (L2.map (adj1.unit.app I)) := adj2.unit.naturality (adj1.unit.app I)
  have h4 : L1.map (R1.map f) ≫ adj1.counit.app J = adj1.counit.app (L1.obj I) ≫ f :=
    adj1.counit.naturality f
  have h5 : L2.map (adj1.unit.app I) ≫ α.app (R1.obj (L1.obj I)) = α.app I ≫ L1.map (adj1.unit.app I) :=
    α.naturality (adj1.unit.app I)
  have h6 : L1.map (adj1.unit.app I) ≫ adj1.counit.app (L1.obj I) = 𝟙 _ := adj1.left_triangle_components I
  rw [reassoc_of% h1]
  have e : R2.map (L2.map (R1.map f)) ≫ R2.map (α.app (R1.obj J)) ≫ R2.map (adj1.counit.app J) =
      R2.map (α.app (R1.obj (L1.obj I)) ≫ adj1.counit.app (L1.obj I) ≫ f) := by
    rw [← R2.map_comp, ← R2.map_comp, reassoc_of% h2, h4]
  rw [e, reassoc_of% h3, ← R2.map_comp (L2.map (adj1.unit.app I)), reassoc_of% h5, reassoc_of% h6]
  simp

theorem P8_17_paper_yE_homEquiv {R S : Schema 𝒯} (M : Bimodule R S) (r : R.Collageᵒᵖ) (J : Instance S)
    (f : M.Lambda.obj ((yInst R).obj r) ⟶ J) :
    yE r ((lambdaGammaAdj M).homEquiv _ _ f) = (show M.M.obj r ⟶ J from M.lambdaUnit.app r ≫ f) := by
  have hN : (lambdaGammaAdj M).homEquiv = lamHomEquiv M := Adjunction.mkOfHomEquiv_homEquiv _
  rw [hN]
  have h := dense_fac (toCocone M f) (CostructuredArrow.mk (𝟙 ((yInst R).obj r)))
  change 𝟙 _ ≫ (denseIsColimit _).desc (toCocone M f) = _ at h
  rw [Category.id_comp] at h
  change yE r ((denseIsColimit _).desc (toCocone M f)) = _
  rw [h]
  have h2 : (toCocone M f).ι.app (CostructuredArrow.mk (𝟙 ((yInst R).obj r))) =
      (yE r).symm ((lamCocone M ((yInst R).obj r)).ι.app (CostructuredArrow.mk (𝟙 ((yInst R).obj r))) ≫ f) := rfl
  have h3 : (lamCocone M ((yInst R).obj r)).ι.app (CostructuredArrow.mk (𝟙 ((yInst R).obj r))) =
      M.lambdaUnit.app r ≫ M.Lambda.map (𝟙 _) := rfl
  rw [h2]
  refine (Equiv.apply_symm_apply _ _).trans ?_
  refine (congrArg (· ≫ f) h3).trans ?_
  show (M.lambdaUnit.app r ≫ M.Lambda.map (𝟙 _)) ≫ f = M.lambdaUnit.app r ≫ f
  rw [CategoryTheory.Functor.map_id]
  exact congrArg (· ≫ f) (Category.comp_id _)

theorem P8_17_paper_hβ {R S : Schema 𝒯} (M : Bimodule R S) (J : Instance S) (t : 𝒯)
    (f : M.Lambda.obj ((yInst R).obj (op (R.ιT.obj t))) ⟶ J) :
    (M.gammaSliceIso.hom.app J).hom.app t
        (yE (op (R.ιT.obj t)) ((lambdaGammaAdj M).homEquiv _ _ f)) =
      yE (op (S.ιT.obj t)) (M.lambdaTypeIso.inv.app (op t) ≫ f) := by
  haveI := M.isIso_lambdaUnit
  rw [P8_17_paper_yE_homEquiv]
  refine (gammaSliceIso_hom_apply M J t _).trans ?_
  congr 1

theorem P8_17_paper_gammaUnit_comm (S : Schema 𝒯) :
    (unit S).gammaSliceIso.hom = Functor.whiskerRight (gammaUnitIso S).hom (restrictAlg S) ≫
      (Functor.leftUnitor (restrictAlg S)).hom := by
  ext J t x
  obtain ⟨g, hg⟩ := (yE (R := S) (X := (unit S).Gamma.obj J) (op (S.ιT.obj t))).surjective x
  obtain ⟨f, rfl⟩ := ((lambdaGammaAdj (unit S)).homEquiv _ _).surjective g
  subst hg
  refine (P8_17_paper_hβ (unit S) J t f).trans ?_
  have hm := P8_17_paper_mate_id (lambdaGammaAdj (unit S)) Adjunction.id (lambdaUnitIso S).inv
    ((yInst S).obj (op (S.ιT.obj t))) J f
  have hT : (unit S).lambdaTypeIso.inv.app (op t) =
      (lambdaUnitIso S).inv.app ((yInst S).obj (op (S.ιT.obj t))) := by
    have h1 := congrArg (fun τ => τ.app (op t)) (P8_17_paper_lambdaId_comm S)
    have hh : (unit S).lambdaTypeIso.hom.app (op t) =
        (lambdaUnitIso S).hom.app ((yInst S).obj (op (S.ιT.obj t))) := by
      simpa [P8_17_paper_LAdjId] using h1.symm
    rw [← cancel_epi ((unit S).lambdaTypeIso.hom.app (op t)), Iso.hom_inv_id_app, hh,
      Iso.hom_inv_id_app]
    rfl
  have hm' : (lambdaGammaAdj (unit S)).homEquiv _ _ f ≫ (gammaUnitIso S).hom.app J =
      (lambdaUnitIso S).inv.app ((yInst S).obj (op (S.ιT.obj t))) ≫ f := hm.symm
  rw [hT, ← hm', yE_comp]
  rfl

theorem P8_17_paper_gammaComp_comm {R S T : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T) :
    (M.comp N).gammaSliceIso.hom = Functor.whiskerRight (gammaCompIso M N).hom (restrictAlg R) ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft N.Gamma M.gammaSliceIso.hom ≫
        N.gammaSliceIso.hom := by
  haveI := M.isIso_lambdaUnit; haveI := N.isIso_lambdaUnit; haveI := (M.comp N).isIso_lambdaUnit
  ext J t x
  obtain ⟨g, hg⟩ := (yE (R := R) (X := (M.comp N).Gamma.obj J) (op (R.ιT.obj t))).surjective x
  obtain ⟨f, rfl⟩ := ((lambdaGammaAdj (M.comp N)).homEquiv _ _).surjective g
  subst hg
  refine (P8_17_paper_hβ (M.comp N) J t f).trans ?_
  have hm := P8_17_paper_mate_id (lambdaGammaAdj (M.comp N))
    ((lambdaGammaAdj M).comp (lambdaGammaAdj N)) (lambdaCompIso M N).inv
    ((yInst R).obj (op (R.ιT.obj t))) J f
  have hm' : (lambdaGammaAdj (M.comp N)).homEquiv _ _ f ≫ (gammaCompIso M N).hom.app J =
      (lambdaGammaAdj M).homEquiv _ _ ((lambdaGammaAdj N).homEquiv _ _
        ((lambdaCompIso M N).inv.app ((yInst R).obj (op (R.ιT.obj t))) ≫ f)) := by
    rw [gammaCompIso_hom_eq, ← hm]
    exact congrFun (congrFun (Adjunction.comp_homEquiv (lambdaGammaAdj M) (lambdaGammaAdj N)) _) _ |>.symm ▸ rfl
  have hc := congrArg (fun τ => τ.app (op t)) (P8_17_paper_lambdaComp_comm M N)
  have hc' : (lambdaCompIso M N).hom.app ((yInst R).obj (op (R.ιT.obj t))) ≫
      (N.Lambda.map (M.lambdaTypeIso.hom.app (op t)) ≫ N.lambdaTypeIso.hom.app (op t)) =
      (M.comp N).lambdaTypeIso.hom.app (op t) := by
    refine Eq.trans ?_ hc
    change _ = _ ≫ (𝟙 _ ≫ _)
    erw [Category.id_comp]
    rfl
  have hinv : (M.comp N).lambdaTypeIso.inv.app (op t) = N.lambdaTypeIso.inv.app (op t) ≫
      N.Lambda.map (M.lambdaTypeIso.inv.app (op t)) ≫
        (lambdaCompIso M N).inv.app ((yInst R).obj (op (R.ιT.obj t))) := by
    rw [← cancel_epi ((M.comp N).lambdaTypeIso.hom.app (op t)), Iso.hom_inv_id_app, ← hc']
    simp [← Functor.map_comp_assoc]
  change _ = (N.gammaSliceIso.hom.app J).hom.app t ((M.gammaSliceIso.hom.app (N.Gamma.obj J)).hom.app t
    (((restrictAlg R).map ((gammaCompIso M N).hom.app J)).hom.app t
      (yE (op (R.ιT.obj t)) (((M.comp N).lambdaGammaAdj.homEquiv ((yInst R).obj (op (R.ιT.obj t))) J) f))))
  erw [← yE_comp, hm', P8_17_paper_hβ, ← (lambdaGammaAdj N).homEquiv_naturality_left,
    P8_17_paper_hβ, hinv]
  simp only [Category.assoc]
  rfl

theorem P8_17_paper_gammaWL {R S T : Schema 𝒯} (N : Bimodule R S) {P P' : Bimodule S T}
    (η : P ⟶ P') : gammaMap (Bimodule.whiskerLeft N η) = (gammaCompIso N P').hom ≫
      Functor.whiskerRight (gammaMap η) N.Gamma ≫ (gammaCompIso N P).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact (P8_17_gamma_pseudofunctor (𝒯 := 𝒯)).2.2.1 N η

theorem P8_17_paper_gammaWR {R S T : Schema 𝒯} {N N' : Bimodule R S} (η : N ⟶ N')
    (P : Bimodule S T) : gammaMap (Bimodule.whiskerRight η P) = (gammaCompIso N' P).hom ≫
      Functor.whiskerLeft P.Gamma (gammaMap η) ≫ (gammaCompIso N P).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact (P8_17_gamma_pseudofunctor (𝒯 := 𝒯)).2.2.2.1 η P

theorem P8_17_paper_gammaAssoc {R S T U : Schema 𝒯} (N : Bimodule R S) (P : Bimodule S T)
    (Q : Bimodule T U) : gammaMap (associator N P Q).hom = (gammaCompIso N (P.comp Q)).hom ≫
      Functor.whiskerRight (gammaCompIso P Q).hom N.Gamma ≫
      (Functor.associator Q.Gamma P.Gamma N.Gamma).hom ≫
      Functor.whiskerLeft Q.Gamma (gammaCompIso N P).inv ≫ (gammaCompIso (N.comp P) Q).inv := by
  have hh := (P8_17_gamma_pseudofunctor (𝒯 := 𝒯)).2.2.2.2.1 N P Q
  rw [← cancel_mono (gammaCompIso (N.comp P) Q).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (Functor.whiskerLeft Q.Gamma (gammaCompIso N P).hom)]
  simp only [Category.assoc, ← Functor.whiskerLeft_comp, Iso.inv_hom_id, Functor.whiskerLeft_id',
    Category.comp_id]
  exact hh

theorem P8_17_paper_gammaLU {R S : Schema 𝒯} (N : Bimodule R S) :
    gammaMap (leftUnitor N).hom = N.Gamma.rightUnitor.inv ≫
      Functor.whiskerLeft N.Gamma (gammaUnitIso R).inv ≫ (gammaCompIso (unit R) N).inv := by
  have hh := (P8_17_gamma_pseudofunctor (𝒯 := 𝒯)).2.2.2.2.2.1 N
  rw [← cancel_mono (gammaCompIso (unit R) N).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (Functor.whiskerLeft N.Gamma (gammaUnitIso R).hom)]
  simp only [Category.assoc, ← Functor.whiskerLeft_comp, Iso.inv_hom_id, Functor.whiskerLeft_id',
    Category.comp_id]
  rw [← cancel_mono N.Gamma.rightUnitor.hom]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hh

theorem P8_17_paper_gammaRU {R S : Schema 𝒯} (N : Bimodule R S) :
    gammaMap (rightUnitor N).hom = N.Gamma.leftUnitor.inv ≫
      Functor.whiskerRight (gammaUnitIso S).inv N.Gamma ≫ (gammaCompIso N (unit S)).inv := by
  have hh := (P8_17_gamma_pseudofunctor (𝒯 := 𝒯)).2.2.2.2.2.2 N
  rw [← cancel_mono (gammaCompIso N (unit S)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (Functor.whiskerRight (gammaUnitIso S).hom N.Gamma)]
  simp only [Category.assoc, ← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id',
    Category.comp_id]
  rw [← cancel_mono N.Gamma.leftUnitor.hom]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hh

/-- `Γ₋ : H(𝔻ata) ⥤ᵖ RAdj_Typeᵒᵖ` (full opposite): `M ↦ Γ_M`, `φ ↦ Γ_φ` (contravariant on
2-cells in `RAdj_Type`), `Γ_{M⊙N} ≅ Γ_N ⋙ Γ_M`, `Γ_{U_S} ≅ 𝟭`. -/
noncomputable def P8_17_paper_Gamma :
    HData 𝒯 ⥤ᵖ P8_17_paper_Coop (P8_17_paper_RAdj 𝒯) where
  obj R := R.schema
  map {R S} M := (RAdjType.gammaFunctor R.schema S.schema).obj M
  map₂ {R S M N} η := (RAdjType.gammaFunctor R.schema S.schema).map η
  map₂_id := by intros; exact (RAdjType.gammaFunctor _ _).map_id _
  map₂_comp := by intros; exact (RAdjType.gammaFunctor _ _).map_comp _ _
  mapId S := (ObjectProperty.isoMk _
    (RAdjType.sliceIsoMk (gammaUnitIso S.schema).symm (by
      rw [Iso.symm_hom]
      erw [P8_17_paper_gammaUnit_comm S.schema]
      rw [← Category.assoc]
      erw [← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id',
        Category.id_comp]
      rfl))).op
  mapComp {R S T} M N := (ObjectProperty.isoMk _
    (RAdjType.sliceIsoMk (gammaCompIso M N).symm (by
      rw [Iso.symm_hom]
      erw [P8_17_paper_gammaComp_comm M N]
      rw [← Category.assoc]
      erw [← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id',
        Category.id_comp]
      rfl))).op
  map₂_whisker_left := by
    intro R S T f g g' η
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext; refine SliceHom.hom_ext ?_
    exact P8_17_paper_gammaWL f η
  map₂_whisker_right := by
    intro R S T f g η h
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext; refine SliceHom.hom_ext ?_
    exact P8_17_paper_gammaWR η h
  map₂_associator := by
    intro R S T U f g h
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext; refine SliceHom.hom_ext ?_
    exact P8_17_paper_gammaAssoc f g h
  map₂_left_unitor := by
    intro R S f
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext; refine SliceHom.hom_ext ?_
    exact P8_17_paper_gammaLU f
  map₂_right_unitor := by
    intro R S f
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext; refine SliceHom.hom_ext ?_
    exact P8_17_paper_gammaRU f

/-! ### The theorem -/

/-- A pseudofunctor is a *local equivalence* when each hom-functor is an equivalence. -/
def P8_17_paper_IsLocalEquiv {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C) : Prop :=
  ∀ a b : B, (F.toPrelaxFunctor.mapFunctor a b).IsEquivalence


theorem P8_17_paper_lambda_localEquiv :
    P8_17_paper_IsLocalEquiv (P8_17_paper_Lambda (𝒯 := 𝒯)) := by
  intro a b
  have := LAdjType.T8_10_restrictY_faithful a.schema b.schema
  have := LAdjType.T8_10_restrictY_full a.schema b.schema
  have := LAdjType.T8_10_restrictY_essSurj a.schema b.schema
  have : (LAdjType.restrictY a.schema b.schema).IsEquivalence := ⟨‹_›, ‹_›, ‹_›⟩
  have : (lambdaLAdj a.schema b.schema ⋙ LAdjType.restrictY a.schema b.schema).IsEquivalence :=
    Functor.isEquivalence_of_iso (lambdaLAdjRestrictIso a.schema b.schema).symm
  exact Functor.isEquivalence_of_comp_right (lambdaLAdj a.schema b.schema)
    (LAdjType.restrictY a.schema b.schema)

theorem P8_17_paper_gamma_localEquiv :
    P8_17_paper_IsLocalEquiv (P8_17_paper_Gamma (𝒯 := 𝒯)) := by
  intro a b
  have := RAdjType.T8_10_gammaFunctor_faithful a.schema b.schema
  have := RAdjType.T8_10_gammaFunctor_full a.schema b.schema
  have := RAdjType.gammaFunctor_essSurj a.schema b.schema
  exact (⟨‹_›, ‹_›, ‹_›⟩ : (RAdjType.gammaFunctor a.schema b.schema).IsEquivalence)

/-! ### Conjunct 3: abstract transfer lemmas (item 8.17) -/

section E817abs

open Bicategory

variable {H L : Type*} [Bicategory H] [Bicategory L]

/-- Horizontal composite of two 2-isos (whisker right, then whisker left). -/
def P8_17_paper_E_W {a b c : L} {f f' : a ⟶ b} {g g' : b ⟶ c} (e : f ≅ f') (e' : g ≅ g') :
    f ≫ g ≅ f' ≫ g' := whiskerRightIso e g ≪≫ whiskerLeftIso f' e'

@[simp] theorem P8_17_paper_E_W_hom {a b c : L} {f f' : a ⟶ b} {g g' : b ⟶ c} (e : f ≅ f')
    (e' : g ≅ g') : (P8_17_paper_E_W e e').hom = e.hom ▷ g ≫ f' ◁ e'.hom := rfl

@[simp] theorem P8_17_paper_E_W_inv {a b c : L} {f f' : a ⟶ b} {g g' : b ⟶ c} (e : f ≅ f')
    (e' : g ≅ g') : (P8_17_paper_E_W e e').inv = f' ◁ e'.inv ≫ e.inv ▷ g := rfl

variable (Λ : H ⥤ᵖ L)

theorem P8_17_paper_E_abs_wl {x y z : H}
    (faith : ∀ {f g : x ⟶ z} (θ θ' : f ⟶ g), Λ.map₂ θ = Λ.map₂ θ' → θ = θ')
    {X : Λ.obj x ⟶ Λ.obj y} {Y Y' : Λ.obj y ⟶ Λ.obj z} (θ : Y ⟶ Y')
    {fX : x ⟶ y} {fY fY' : y ⟶ z} {fXY fXY' : x ⟶ z}
    (eX : Λ.map fX ≅ X) (eY : Λ.map fY ≅ Y) (eY' : Λ.map fY' ≅ Y')
    (eXY : Λ.map fXY ≅ X ≫ Y) (eXY' : Λ.map fXY' ≅ X ≫ Y')
    (Fθ : fY ⟶ fY') (hFθ : Λ.map₂ Fθ = eY.hom ≫ θ ≫ eY'.inv)
    (Fw : fXY ⟶ fXY') (hFw : Λ.map₂ Fw = eXY.hom ≫ X ◁ θ ≫ eXY'.inv)
    (m : fXY ≅ fX ≫ fY)
    (hm : Λ.map₂ m.hom = eXY.hom ≫ (P8_17_paper_E_W eX eY).inv ≫ (Λ.mapComp fX fY).inv)
    (m' : fXY' ≅ fX ≫ fY')
    (hm' : Λ.map₂ m'.inv = (Λ.mapComp fX fY').hom ≫ (P8_17_paper_E_W eX eY').hom ≫ eXY'.inv) :
    Fw = m.hom ≫ fX ◁ Fθ ≫ m'.inv := by
  apply faith
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, hm, hm', hFθ, hFw,
    Category.assoc, Iso.inv_hom_id_assoc]
  simp [whisker_exchange_assoc]

theorem P8_17_paper_E_abs_wr {x y z : H}
    (faith : ∀ {f g : x ⟶ z} (θ θ' : f ⟶ g), Λ.map₂ θ = Λ.map₂ θ' → θ = θ')
    {X X' : Λ.obj x ⟶ Λ.obj y} {Y : Λ.obj y ⟶ Λ.obj z} (θ : X ⟶ X')
    {fX fX' : x ⟶ y} {fY : y ⟶ z} {fXY fX'Y : x ⟶ z}
    (eX : Λ.map fX ≅ X) (eX' : Λ.map fX' ≅ X') (eY : Λ.map fY ≅ Y)
    (eXY : Λ.map fXY ≅ X ≫ Y) (eX'Y : Λ.map fX'Y ≅ X' ≫ Y)
    (Fθ : fX ⟶ fX') (hFθ : Λ.map₂ Fθ = eX.hom ≫ θ ≫ eX'.inv)
    (Fw : fXY ⟶ fX'Y) (hFw : Λ.map₂ Fw = eXY.hom ≫ θ ▷ Y ≫ eX'Y.inv)
    (m : fXY ≅ fX ≫ fY)
    (hm : Λ.map₂ m.hom = eXY.hom ≫ (P8_17_paper_E_W eX eY).inv ≫ (Λ.mapComp fX fY).inv)
    (m' : fX'Y ≅ fX' ≫ fY)
    (hm' : Λ.map₂ m'.inv = (Λ.mapComp fX' fY).hom ≫ (P8_17_paper_E_W eX' eY).hom ≫ eX'Y.inv) :
    Fw = m.hom ≫ Fθ ▷ fY ≫ m'.inv := by
  apply faith
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, hm, hm', hFθ, hFw,
    Category.assoc, Iso.inv_hom_id_assoc]
  simp [whisker_exchange_assoc]

theorem P8_17_paper_E_abs_assoc {x y z w : H}
    (faith : ∀ {f g : x ⟶ w} (θ θ' : f ⟶ g), Λ.map₂ θ = Λ.map₂ θ' → θ = θ')
    {X : Λ.obj x ⟶ Λ.obj y} {Y : Λ.obj y ⟶ Λ.obj z} {Z : Λ.obj z ⟶ Λ.obj w}
    {fX : x ⟶ y} {fY : y ⟶ z} {fZ : z ⟶ w} {fXY : x ⟶ z} {fYZ : y ⟶ w} {fXY_Z fX_YZ : x ⟶ w}
    (eX : Λ.map fX ≅ X) (eY : Λ.map fY ≅ Y) (eZ : Λ.map fZ ≅ Z)
    (eXY : Λ.map fXY ≅ X ≫ Y) (eYZ : Λ.map fYZ ≅ Y ≫ Z)
    (eXY_Z : Λ.map fXY_Z ≅ (X ≫ Y) ≫ Z) (eX_YZ : Λ.map fX_YZ ≅ X ≫ (Y ≫ Z))
    (Fα : fXY_Z ⟶ fX_YZ) (hFα : Λ.map₂ Fα = eXY_Z.hom ≫ (α_ X Y Z).hom ≫ eX_YZ.inv)
    (m1 : fXY_Z ≅ fXY ≫ fZ)
    (h1 : Λ.map₂ m1.hom = eXY_Z.hom ≫ (P8_17_paper_E_W eXY eZ).inv ≫ (Λ.mapComp fXY fZ).inv)
    (m2 : fXY ≅ fX ≫ fY)
    (h2 : Λ.map₂ m2.hom = eXY.hom ≫ (P8_17_paper_E_W eX eY).inv ≫ (Λ.mapComp fX fY).inv)
    (m3 : fYZ ≅ fY ≫ fZ)
    (h3 : Λ.map₂ m3.inv = (Λ.mapComp fY fZ).hom ≫ (P8_17_paper_E_W eY eZ).hom ≫ eYZ.inv)
    (m4 : fX_YZ ≅ fX ≫ fYZ)
    (h4 : Λ.map₂ m4.inv = (Λ.mapComp fX fYZ).hom ≫ (P8_17_paper_E_W eX eYZ).hom ≫ eX_YZ.inv) :
    Fα = m1.hom ≫ m2.hom ▷ fZ ≫ (α_ fX fY fZ).hom ≫ fX ◁ m3.inv ≫ m4.inv := by
  apply faith
  simp [h1, h2, h3, h4, hFα, whisker_exchange_assoc]
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  simp

theorem P8_17_paper_E_abs_lu {x y : H}
    (faith : ∀ {f g : x ⟶ y} (θ θ' : f ⟶ g), Λ.map₂ θ = Λ.map₂ θ' → θ = θ')
    {X : Λ.obj x ⟶ Λ.obj y} {f1 : x ⟶ x} {fX f1X : x ⟶ y}
    (e1 : Λ.map f1 ≅ 𝟙 (Λ.obj x)) (eX : Λ.map fX ≅ X) (e1X : Λ.map f1X ≅ 𝟙 _ ≫ X)
    (Flu : f1X ⟶ fX) (hFlu : Λ.map₂ Flu = e1X.hom ≫ (λ_ X).hom ≫ eX.inv)
    (m : f1X ≅ f1 ≫ fX)
    (hm : Λ.map₂ m.hom = e1X.hom ≫ (P8_17_paper_E_W e1 eX).inv ≫ (Λ.mapComp f1 fX).inv)
    (p : f1 ≅ 𝟙 x) (hp : Λ.map₂ p.hom = e1.hom ≫ (Λ.mapId x).inv) :
    Flu = m.hom ≫ p.hom ▷ fX ≫ (λ_ fX).hom := by
  apply faith
  simp [hm, hp, hFlu]

theorem P8_17_paper_E_abs_ru {x y : H}
    (faith : ∀ {f g : x ⟶ y} (θ θ' : f ⟶ g), Λ.map₂ θ = Λ.map₂ θ' → θ = θ')
    {X : Λ.obj x ⟶ Λ.obj y} {f1 : y ⟶ y} {fX fX1 : x ⟶ y}
    (e1 : Λ.map f1 ≅ 𝟙 (Λ.obj y)) (eX : Λ.map fX ≅ X) (eX1 : Λ.map fX1 ≅ X ≫ 𝟙 _)
    (Fρ : fX1 ⟶ fX) (hFρ : Λ.map₂ Fρ = eX1.hom ≫ (ρ_ X).hom ≫ eX.inv)
    (m : fX1 ≅ fX ≫ f1)
    (hm : Λ.map₂ m.hom = eX1.hom ≫ (P8_17_paper_E_W eX e1).inv ≫ (Λ.mapComp fX f1).inv)
    (p : f1 ≅ 𝟙 y) (hp : Λ.map₂ p.hom = e1.hom ≫ (Λ.mapId y).inv) :
    Fρ = m.hom ≫ fX ◁ p.hom ≫ (ρ_ fX).hom := by
  apply faith
  simp [hm, hp, hFρ, whisker_exchange_assoc]

/-! θ-level lemmas in `H`. -/

theorem P8_17_paper_E_abs_tnn {x y : H}
    (faith : ∀ {f g : x ⟶ y} (θ θ' : f ⟶ g), Λ.map₂ θ = Λ.map₂ θ' → θ = θ')
    {f g fF fG : x ⟶ y} (η : f ⟶ g) (εf : Λ.map fF ≅ Λ.map f) (εg : Λ.map fG ≅ Λ.map g)
    (ψf : fF ≅ f) (hψf : Λ.map₂ ψf.hom = εf.hom) (ψg : fG ≅ g) (hψg : Λ.map₂ ψg.hom = εg.hom)
    (Fη : fF ⟶ fG) (hFη : Λ.map₂ Fη = εf.hom ≫ Λ.map₂ η ≫ εg.inv) :
    Fη ≫ ψg.hom = ψf.hom ≫ η := by
  apply faith
  simp [hψf, hψg, hFη]

theorem P8_17_paper_E_abs_tid {x : H}
    (faith : ∀ {f g : x ⟶ x} (θ θ' : f ⟶ g), Λ.map₂ θ = Λ.map₂ θ' → θ = θ')
    {fΛ1 f1 : x ⟶ x} (ε1' : Λ.map fΛ1 ≅ Λ.map (𝟙 x)) (ψ1 : fΛ1 ≅ 𝟙 x)
    (hψ1 : Λ.map₂ ψ1.hom = ε1'.hom) (ε1 : Λ.map f1 ≅ 𝟙 (Λ.obj x))
    (Fm : fΛ1 ⟶ f1) (hFm : Λ.map₂ Fm = ε1'.hom ≫ (Λ.mapId x).hom ≫ ε1.inv)
    (p : f1 ≅ 𝟙 x) (hp : Λ.map₂ p.hom = ε1.hom ≫ (Λ.mapId x).inv) :
    ψ1.hom = Fm ≫ p.hom := by
  apply faith
  simp [hψ1, hFm, hp]

theorem P8_17_paper_E_abs_tcomp {x y z : H}
    (faith : ∀ {f g : x ⟶ z} (θ θ' : f ⟶ g), Λ.map₂ θ = Λ.map₂ θ' → θ = θ')
    {M : x ⟶ y} {N : y ⟶ z} {fM : x ⟶ y} {fN : y ⟶ z} {fMN fM_N : x ⟶ z}
    (εMN : Λ.map fMN ≅ Λ.map (M ≫ N)) (ε' : Λ.map fM_N ≅ Λ.map M ≫ Λ.map N)
    (εM : Λ.map fM ≅ Λ.map M) (εN : Λ.map fN ≅ Λ.map N)
    (ψMN : fMN ≅ M ≫ N) (hψMN : Λ.map₂ ψMN.hom = εMN.hom)
    (ψM : fM ≅ M) (hψM : Λ.map₂ ψM.hom = εM.hom) (ψN : fN ≅ N) (hψN : Λ.map₂ ψN.hom = εN.hom)
    (Fc : fMN ⟶ fM_N) (hFc : Λ.map₂ Fc = εMN.hom ≫ (Λ.mapComp M N).hom ≫ ε'.inv)
    (m : fM_N ≅ fM ≫ fN)
    (hm : Λ.map₂ m.hom = ε'.hom ≫ (P8_17_paper_E_W εM εN).inv ≫ (Λ.mapComp fM fN).inv) :
    ψMN.hom = (Fc ≫ m.hom) ≫ ψM.hom ▷ fN ≫ M ◁ ψN.hom := by
  apply faith
  simp [hψMN, hψM, hψN, hFc, hm, whisker_exchange_assoc]

/-! θ-level lemmas in the target bicategory (component `𝟙`). -/

variable {C : Type*} [Bicategory C] (Γ : H ⥤ᵖ C)

/-- The naturality iso of the identity-component transformation. -/
def P8_17_paper_E_natIso {x y : H} {f fF : x ⟶ y} (ψ : fF ≅ f) :
    Γ.map fF ≫ 𝟙 (Γ.obj y) ≅ 𝟙 (Γ.obj x) ≫ Γ.map f :=
  ρ_ _ ≪≫ Γ.map₂Iso ψ ≪≫ (λ_ _).symm

theorem P8_17_paper_E_abs_cnn {x y : H} {f g fF fG : x ⟶ y} (η : f ⟶ g)
    (ψf : fF ≅ f) (ψg : fG ≅ g) (Fη : fF ⟶ fG) (h : Fη ≫ ψg.hom = ψf.hom ≫ η) :
    Γ.map₂ Fη ▷ 𝟙 (Γ.obj y) ≫ (P8_17_paper_E_natIso Γ ψg).hom =
      (P8_17_paper_E_natIso Γ ψf).hom ≫ 𝟙 (Γ.obj x) ◁ Γ.map₂ η := by
  have h' := congrArg Γ.map₂ h
  simp only [PrelaxFunctor.map₂_comp] at h'
  simp [P8_17_paper_E_natIso, reassoc_of% h']

theorem P8_17_paper_E_abs_cid {x : H} {f1 : x ⟶ x} (ψ1 : f1 ≅ 𝟙 x)
    (I : Γ.map f1 ≅ 𝟙 (Γ.obj x)) (hI : I.hom = Γ.map₂ ψ1.hom ≫ (Γ.mapId x).hom) :
    (P8_17_paper_E_natIso Γ ψ1).hom ≫ 𝟙 (Γ.obj x) ◁ (Γ.mapId x).hom =
      I.hom ▷ 𝟙 (Γ.obj x) ≫ (λ_ (𝟙 (Γ.obj x))).hom ≫ (ρ_ (𝟙 (Γ.obj x))).inv := by
  rw [hI]
  simp [P8_17_paper_E_natIso, unitors_equal, unitors_inv_equal]

theorem P8_17_paper_E_abs_ccomp {x y z : H} {M : x ⟶ y} {N : y ⟶ z} {fM : x ⟶ y} {fN : y ⟶ z}
    {fMN : x ⟶ z} (ψM : fM ≅ M) (ψN : fN ≅ N) (ψMN : fMN ≅ M ≫ N) (κ : fMN ⟶ fM ≫ fN)
    (hψ : ψMN.hom = κ ≫ ψM.hom ▷ fN ≫ M ◁ ψN.hom)
    (K : Γ.map fMN ≅ Γ.map fM ≫ Γ.map fN) (hK : K.hom = Γ.map₂ κ ≫ (Γ.mapComp fM fN).hom) :
    (P8_17_paper_E_natIso Γ ψMN).hom ≫ 𝟙 (Γ.obj x) ◁ (Γ.mapComp M N).hom =
      K.hom ▷ 𝟙 (Γ.obj z) ≫ (α_ _ _ _).hom ≫ Γ.map fM ◁ (P8_17_paper_E_natIso Γ ψN).hom ≫
        (α_ _ _ _).inv ≫ (P8_17_paper_E_natIso Γ ψM).hom ▷ Γ.map N ≫ (α_ _ _ _).hom := by
  rw [hK]
  simp only [P8_17_paper_E_natIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, hψ,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc]
  bicategory

end E817abs

/-! ### Conjunct 3: the transfer pseudofunctor `E := Λ⁻¹ ⋙ Γ` and `θ` -/

section E817conc

open Bicategory


/-- The hom-functor of `Λ₋` at `(a, b)`, as an equivalence of categories. -/
noncomputable def P8_17_paper_E_eq (a b : P8_17_paper_LAdj 𝒯) :
    (HData.of (𝒯 := 𝒯) a ⟶ HData.of b) ≌ (a ⟶ b) :=
  haveI := P8_17_paper_lambda_localEquiv (𝒯 := 𝒯) (HData.of a) (HData.of b)
  ((P8_17_paper_Lambda (𝒯 := 𝒯)).toPrelaxFunctor.mapFunctor (HData.of a) (HData.of b)).asEquivalence

/-- A chosen inverse of the hom-functor of `Λ₋`. -/
noncomputable abbrev P8_17_paper_E_Fi (a b : P8_17_paper_LAdj 𝒯) :
    (a ⟶ b) ⥤ (HData.of (𝒯 := 𝒯) a ⟶ HData.of b) := (P8_17_paper_E_eq a b).inverse

/-- The counit `Λ (Fi X) ≅ X`. -/
noncomputable def P8_17_paper_E_eps {a b : P8_17_paper_LAdj 𝒯} (X : a ⟶ b) :
    (P8_17_paper_Lambda (𝒯 := 𝒯)).map ((P8_17_paper_E_Fi a b).obj X) ≅ X := (P8_17_paper_E_eq a b).counitIso.app X

theorem P8_17_paper_E_eps_map {a b : P8_17_paper_LAdj 𝒯} {X Y : a ⟶ b} (θ : X ⟶ Y) :
    (P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ ((P8_17_paper_E_Fi a b).map θ) =
      (P8_17_paper_E_eps X).hom ≫ θ ≫ (P8_17_paper_E_eps Y).inv := by
  have h := (P8_17_paper_E_eq a b).counitIso.hom.naturality θ
  have h' : (P8_17_paper_E_eq a b).functor.map ((P8_17_paper_E_eq a b).inverse.map θ) =
      ((P8_17_paper_E_eq a b).counitIso.app X).hom ≫ θ ≫
        ((P8_17_paper_E_eq a b).counitIso.app Y).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact h
  exact h'

theorem P8_17_paper_E_faithH {R S : HData 𝒯} {f g : R ⟶ S} (θ θ' : f ⟶ g)
    (h : (P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ θ = (P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ θ') : θ = θ' :=
  haveI := P8_17_paper_lambda_localEquiv (𝒯 := 𝒯) R S
  ((P8_17_paper_Lambda (𝒯 := 𝒯)).toPrelaxFunctor.mapFunctor R S).map_injective h

/-- Preimage of a 2-iso under `Λ₋` (local full faithfulness). -/
noncomputable def P8_17_paper_E_pre {R S : HData 𝒯} {f g : R ⟶ S} (e : (P8_17_paper_Lambda (𝒯 := 𝒯)).map f ≅ (P8_17_paper_Lambda (𝒯 := 𝒯)).map g) :
    f ≅ g :=
  haveI := P8_17_paper_lambda_localEquiv (𝒯 := 𝒯) R S
  ((P8_17_paper_Lambda (𝒯 := 𝒯)).toPrelaxFunctor.mapFunctor R S).preimageIso e

theorem P8_17_paper_E_pre_hom {R S : HData 𝒯} {f g : R ⟶ S} (e : (P8_17_paper_Lambda (𝒯 := 𝒯)).map f ≅ (P8_17_paper_Lambda (𝒯 := 𝒯)).map g) :
    (P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ (P8_17_paper_E_pre e).hom = e.hom := by
  have := P8_17_paper_lambda_localEquiv (𝒯 := 𝒯) R S
  exact ((P8_17_paper_Lambda (𝒯 := 𝒯)).toPrelaxFunctor.mapFunctor R S).map_preimage e.hom

theorem P8_17_paper_E_pre_inv {R S : HData 𝒯} {f g : R ⟶ S} (e : (P8_17_paper_Lambda (𝒯 := 𝒯)).map f ≅ (P8_17_paper_Lambda (𝒯 := 𝒯)).map g) :
    (P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ (P8_17_paper_E_pre e).inv = e.inv := by
  have := P8_17_paper_lambda_localEquiv (𝒯 := 𝒯) R S
  exact ((P8_17_paper_Lambda (𝒯 := 𝒯)).toPrelaxFunctor.mapFunctor R S).map_preimage e.inv

/-- Composition constraint of `Λ⁻¹`. -/
noncomputable def P8_17_paper_E_mc {a b c : P8_17_paper_LAdj 𝒯} (X : a ⟶ b) (Y : b ⟶ c) :
    (P8_17_paper_E_Fi a c).obj (X ≫ Y) ≅
      (P8_17_paper_E_Fi a b).obj X ≫ (P8_17_paper_E_Fi b c).obj Y :=
  P8_17_paper_E_pre (P8_17_paper_E_eps (X ≫ Y) ≪≫
    (P8_17_paper_E_W (P8_17_paper_E_eps X) (P8_17_paper_E_eps Y)).symm ≪≫ ((P8_17_paper_Lambda (𝒯 := 𝒯)).mapComp _ _).symm)

/-- Unit constraint of `Λ⁻¹`. -/
noncomputable def P8_17_paper_E_mi (a : P8_17_paper_LAdj 𝒯) :
    (P8_17_paper_E_Fi a a).obj (𝟙 a) ≅ 𝟙 (HData.of (𝒯 := 𝒯) a) :=
  P8_17_paper_E_pre (P8_17_paper_E_eps (𝟙 a) ≪≫ ((P8_17_paper_Lambda (𝒯 := 𝒯)).mapId (HData.of a)).symm)

theorem P8_17_paper_E_mc_hom {a b c : P8_17_paper_LAdj 𝒯} (X : a ⟶ b) (Y : b ⟶ c) :
    (P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ (P8_17_paper_E_mc X Y).hom = (P8_17_paper_E_eps (X ≫ Y)).hom ≫
      (P8_17_paper_E_W (P8_17_paper_E_eps X) (P8_17_paper_E_eps Y)).inv ≫
        ((P8_17_paper_Lambda (𝒯 := 𝒯)).mapComp _ _).inv := by
  exact P8_17_paper_E_pre_hom _

theorem P8_17_paper_E_mc_inv {a b c : P8_17_paper_LAdj 𝒯} (X : a ⟶ b) (Y : b ⟶ c) :
    (P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ (P8_17_paper_E_mc X Y).inv = ((P8_17_paper_Lambda (𝒯 := 𝒯)).mapComp _ _).hom ≫
      (P8_17_paper_E_W (P8_17_paper_E_eps X) (P8_17_paper_E_eps Y)).hom ≫
        (P8_17_paper_E_eps (X ≫ Y)).inv := by
  exact P8_17_paper_E_pre_inv _

theorem P8_17_paper_E_mi_hom (a : P8_17_paper_LAdj 𝒯) :
    (P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ (P8_17_paper_E_mi a).hom =
      (P8_17_paper_E_eps (𝟙 a)).hom ≫ ((P8_17_paper_Lambda (𝒯 := 𝒯)).mapId (HData.of (𝒯 := 𝒯) a)).inv := by
  exact P8_17_paper_E_pre_hom _

/-- `Λ⁻¹ : LAdj_Type ⥤ᵖ H(𝔻ata)`, a pseudo-inverse of `Λ₋` (identity on objects). -/
noncomputable def P8_17_paper_E_inv : P8_17_paper_LAdj 𝒯 ⥤ᵖ HData 𝒯 where
  obj a := HData.of a
  map {a b} X := (P8_17_paper_E_Fi a b).obj X
  map₂ {a b} _ _ θ := (P8_17_paper_E_Fi a b).map θ
  map₂_id := by intros; exact CategoryTheory.Functor.map_id _ _
  map₂_comp := by intros; exact CategoryTheory.Functor.map_comp _ _ _
  mapId a := P8_17_paper_E_mi a
  mapComp X Y := P8_17_paper_E_mc X Y
  map₂_whisker_left := by
    intro a b c X Y Y' θ
    exact P8_17_paper_E_abs_wl (P8_17_paper_Lambda (𝒯 := 𝒯)) (x := HData.of a) (y := HData.of b) (z := HData.of c)
      (fun θ θ' h => P8_17_paper_E_faithH θ θ' h) θ (P8_17_paper_E_eps X)
      (P8_17_paper_E_eps Y) (P8_17_paper_E_eps Y') (P8_17_paper_E_eps (X ≫ Y))
      (P8_17_paper_E_eps (X ≫ Y')) _ (P8_17_paper_E_eps_map θ) _
      (P8_17_paper_E_eps_map (X ◁ θ)) _ (P8_17_paper_E_mc_hom X Y) _ (P8_17_paper_E_mc_inv X Y')
  map₂_whisker_right := by
    intro a b c X X' θ Y
    exact P8_17_paper_E_abs_wr (P8_17_paper_Lambda (𝒯 := 𝒯)) (x := HData.of a) (y := HData.of b) (z := HData.of c)
      (fun θ θ' h => P8_17_paper_E_faithH θ θ' h) θ (P8_17_paper_E_eps X)
      (P8_17_paper_E_eps X') (P8_17_paper_E_eps Y) (P8_17_paper_E_eps (X ≫ Y))
      (P8_17_paper_E_eps (X' ≫ Y)) _ (P8_17_paper_E_eps_map θ) _
      (P8_17_paper_E_eps_map (θ ▷ Y)) _ (P8_17_paper_E_mc_hom X Y) _ (P8_17_paper_E_mc_inv X' Y)
  map₂_associator := by
    intro a b c d X Y Z
    exact P8_17_paper_E_abs_assoc (P8_17_paper_Lambda (𝒯 := 𝒯)) (x := HData.of a) (y := HData.of b) (z := HData.of c)
      (w := HData.of d) (fun θ θ' h => P8_17_paper_E_faithH θ θ' h) (P8_17_paper_E_eps X)
      (P8_17_paper_E_eps Y) (P8_17_paper_E_eps Z) (P8_17_paper_E_eps (X ≫ Y))
      (P8_17_paper_E_eps (Y ≫ Z)) (P8_17_paper_E_eps ((X ≫ Y) ≫ Z))
      (P8_17_paper_E_eps (X ≫ (Y ≫ Z))) _ (P8_17_paper_E_eps_map (α_ X Y Z).hom)
      _ (P8_17_paper_E_mc_hom (X ≫ Y) Z) _ (P8_17_paper_E_mc_hom X Y)
      _ (P8_17_paper_E_mc_inv Y Z) _ (P8_17_paper_E_mc_inv X (Y ≫ Z))
  map₂_left_unitor := by
    intro a b X
    exact P8_17_paper_E_abs_lu (P8_17_paper_Lambda (𝒯 := 𝒯)) (x := HData.of a) (y := HData.of b)
      (fun θ θ' h => P8_17_paper_E_faithH θ θ' h) (P8_17_paper_E_eps (𝟙 a))
      (P8_17_paper_E_eps X) (P8_17_paper_E_eps (𝟙 a ≫ X)) _
      (P8_17_paper_E_eps_map (λ_ X).hom) _ (P8_17_paper_E_mc_hom (𝟙 a) X) _
      (P8_17_paper_E_mi_hom a)
  map₂_right_unitor := by
    intro a b X
    exact P8_17_paper_E_abs_ru (P8_17_paper_Lambda (𝒯 := 𝒯)) (x := HData.of a) (y := HData.of b)
      (fun θ θ' h => P8_17_paper_E_faithH θ θ' h) (P8_17_paper_E_eps (𝟙 b))
      (P8_17_paper_E_eps X) (P8_17_paper_E_eps (X ≫ 𝟙 b)) _
      (P8_17_paper_E_eps_map (ρ_ X).hom) _ (P8_17_paper_E_mc_hom X (𝟙 b)) _
      (P8_17_paper_E_mi_hom b)

/-- The comparison `E := Λ⁻¹ ⋙ Γ : LAdj_Type ⥤ᵖ RAdj_Typeᵒᵖ`. -/
noncomputable def P8_17_paper_E : P8_17_paper_LAdj 𝒯 ⥤ᵖ P8_17_paper_Coop (P8_17_paper_RAdj 𝒯) :=
  (P8_17_paper_E_inv (𝒯 := 𝒯)).comp (P8_17_paper_Gamma (𝒯 := 𝒯))

theorem P8_17_paper_E_localEquiv : P8_17_paper_IsLocalEquiv (P8_17_paper_E (𝒯 := 𝒯)) := by
  intro a b
  have := P8_17_paper_gamma_localEquiv (𝒯 := 𝒯) (HData.of a) (HData.of b)
  have : ((P8_17_paper_E_eq a b).inverse ⋙
      (P8_17_paper_Gamma (𝒯 := 𝒯)).toPrelaxFunctor.mapFunctor (HData.of a) (HData.of b)).IsEquivalence := inferInstance
  exact this

/-- `Λ⁻¹ (Λ M) ≅ M`. -/
noncomputable def P8_17_paper_E_psi {R S : HData 𝒯} (M : R ⟶ S) :
    ((P8_17_paper_E_Fi ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj R) ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj S)).obj ((P8_17_paper_Lambda (𝒯 := 𝒯)).map M) : R ⟶ S) ≅ M :=
  P8_17_paper_E_pre (R := R) (S := S) (P8_17_paper_E_eps ((P8_17_paper_Lambda (𝒯 := 𝒯)).map M))

theorem P8_17_paper_E_psi_hom {R S : HData 𝒯} (M : R ⟶ S) :
    (P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ (P8_17_paper_E_psi M).hom = (P8_17_paper_E_eps ((P8_17_paper_Lambda (𝒯 := 𝒯)).map M)).hom :=
  P8_17_paper_E_pre_hom _

theorem P8_17_paper_E_tnn {R S : HData 𝒯} {f g : R ⟶ S} (η : f ⟶ g) :
    ((P8_17_paper_E_Fi ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj R) ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj S)).map ((P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ η) : _) ≫ (P8_17_paper_E_psi g).hom =
      (P8_17_paper_E_psi f).hom ≫ η :=
  P8_17_paper_E_abs_tnn (P8_17_paper_Lambda (𝒯 := 𝒯)) (x := R) (y := S) (fun θ θ' h => P8_17_paper_E_faithH θ θ' h) η
    (P8_17_paper_E_eps ((P8_17_paper_Lambda (𝒯 := 𝒯)).map f)) (P8_17_paper_E_eps ((P8_17_paper_Lambda (𝒯 := 𝒯)).map g)) (P8_17_paper_E_psi f)
    (P8_17_paper_E_psi_hom f) (P8_17_paper_E_psi g) (P8_17_paper_E_psi_hom g) _
    (P8_17_paper_E_eps_map ((P8_17_paper_Lambda (𝒯 := 𝒯)).map₂ η))

theorem P8_17_paper_E_tid (R : HData 𝒯) :
    (P8_17_paper_E_psi (𝟙 R)).hom =
      (P8_17_paper_E_Fi ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj R) ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj R)).map ((P8_17_paper_Lambda (𝒯 := 𝒯)).mapId R).hom ≫
        (P8_17_paper_E_mi ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj R)).hom :=
  P8_17_paper_E_abs_tid (P8_17_paper_Lambda (𝒯 := 𝒯)) (x := R) (fun θ θ' h => P8_17_paper_E_faithH θ θ' h)
    (P8_17_paper_E_eps ((P8_17_paper_Lambda (𝒯 := 𝒯)).map (𝟙 R))) (P8_17_paper_E_psi (𝟙 R)) (P8_17_paper_E_psi_hom _)
    (P8_17_paper_E_eps (𝟙 ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj R))) _ (P8_17_paper_E_eps_map ((P8_17_paper_Lambda (𝒯 := 𝒯)).mapId R).hom) _
    (P8_17_paper_E_mi_hom ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj R))

theorem P8_17_paper_E_tcomp {R S T : HData 𝒯} (M : R ⟶ S) (N : S ⟶ T) :
    (P8_17_paper_E_psi (M ≫ N)).hom =
      ((P8_17_paper_E_Fi ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj R) ((P8_17_paper_Lambda (𝒯 := 𝒯)).obj T)).map ((P8_17_paper_Lambda (𝒯 := 𝒯)).mapComp M N).hom ≫
        (P8_17_paper_E_mc ((P8_17_paper_Lambda (𝒯 := 𝒯)).map M) ((P8_17_paper_Lambda (𝒯 := 𝒯)).map N)).hom) ≫
        (P8_17_paper_E_psi M).hom ▷ _ ≫ M ◁ (P8_17_paper_E_psi N).hom :=
  P8_17_paper_E_abs_tcomp (P8_17_paper_Lambda (𝒯 := 𝒯)) (x := R) (y := S) (z := T)
    (fun θ θ' h => P8_17_paper_E_faithH θ θ' h) (P8_17_paper_E_eps ((P8_17_paper_Lambda (𝒯 := 𝒯)).map (M ≫ N)))
    (P8_17_paper_E_eps ((P8_17_paper_Lambda (𝒯 := 𝒯)).map M ≫ (P8_17_paper_Lambda (𝒯 := 𝒯)).map N)) (P8_17_paper_E_eps ((P8_17_paper_Lambda (𝒯 := 𝒯)).map M))
    (P8_17_paper_E_eps ((P8_17_paper_Lambda (𝒯 := 𝒯)).map N)) (P8_17_paper_E_psi (M ≫ N)) (P8_17_paper_E_psi_hom _)
    (P8_17_paper_E_psi M) (P8_17_paper_E_psi_hom M) (P8_17_paper_E_psi N)
    (P8_17_paper_E_psi_hom N) _ (P8_17_paper_E_eps_map ((P8_17_paper_Lambda (𝒯 := 𝒯)).mapComp M N).hom) _
    (P8_17_paper_E_mc_hom _ _)

/-- `θ : Λ ⋙ E ⟹ Γ`, with identity components. -/
noncomputable def P8_17_paper_E_theta :
    Pseudofunctor.StrongTrans ((P8_17_paper_Lambda (𝒯 := 𝒯)).comp (P8_17_paper_E (𝒯 := 𝒯))) (P8_17_paper_Gamma (𝒯 := 𝒯)) where
  app R := 𝟙 ((P8_17_paper_Gamma (𝒯 := 𝒯)).obj R)
  naturality {R S} M := P8_17_paper_E_natIso (P8_17_paper_Gamma (𝒯 := 𝒯)) (P8_17_paper_E_psi M)
  naturality_naturality {R S f g} η :=
    P8_17_paper_E_abs_cnn (P8_17_paper_Gamma (𝒯 := 𝒯)) η (P8_17_paper_E_psi f) (P8_17_paper_E_psi g) _
      (P8_17_paper_E_tnn η)
  naturality_id R :=
    P8_17_paper_E_abs_cid (P8_17_paper_Gamma (𝒯 := 𝒯)) (P8_17_paper_E_psi (𝟙 R)) _ (by
      rw [P8_17_paper_E_tid, PrelaxFunctor.map₂_comp, Category.assoc]; rfl)
  naturality_comp {R S T} M N :=
    P8_17_paper_E_abs_ccomp (P8_17_paper_Gamma (𝒯 := 𝒯)) (P8_17_paper_E_psi M) (P8_17_paper_E_psi N)
      (P8_17_paper_E_psi (M ≫ N)) _ (P8_17_paper_E_tcomp M N) _ (by
        rw [PrelaxFunctor.map₂_comp, Category.assoc]; rfl)

end E817conc

/-- **Proposition 8.17.** `Λ₋ : H(𝔻ata) → LAdj_Type` and `Γ₋ : H(𝔻ata) → RAdj_Typeᵒᵖ` are
pseudofunctors (bundled above) and local equivalences, and there is a local-equivalence
pseudofunctor `E : LAdj_Type ⥤ᵖ RAdj_Typeᵒᵖ` (identity on objects, so a biequivalence) making the
triangle commute up to a pseudonatural transformation with equivalence components. -/
theorem P8_17_paper :
    P8_17_paper_IsLocalEquiv (P8_17_paper_Lambda (𝒯 := 𝒯)) ∧
    P8_17_paper_IsLocalEquiv (P8_17_paper_Gamma (𝒯 := 𝒯)) ∧
    ∃ E : P8_17_paper_LAdj 𝒯 ⥤ᵖ P8_17_paper_Coop (P8_17_paper_RAdj 𝒯),
      P8_17_paper_IsLocalEquiv E ∧
      (∀ a : P8_17_paper_LAdj 𝒯, E.obj a = (show P8_17_paper_Coop (P8_17_paper_RAdj 𝒯) from a)) ∧
      ∃ θ : Pseudofunctor.StrongTrans ((P8_17_paper_Lambda (𝒯 := 𝒯)).comp E)
          (P8_17_paper_Gamma (𝒯 := 𝒯)),
        ∀ a : HData 𝒯, ∃ e : Bicategory.Equivalence
          (((P8_17_paper_Lambda (𝒯 := 𝒯)).comp E).obj a) (P8_17_paper_Gamma.obj a),
          e.hom = θ.app a := by
  exact ⟨P8_17_paper_lambda_localEquiv, P8_17_paper_gamma_localEquiv, P8_17_paper_E,
    P8_17_paper_E_localEquiv, fun _ => rfl, P8_17_paper_E_theta,
    fun _ => ⟨Bicategory.Equivalence.id _, rfl⟩⟩

end AlgDB
