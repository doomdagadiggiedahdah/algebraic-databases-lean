import AlgDB.Paper.S2_6_bicat
import AlgDB.Paper.S2_4
import AlgDB.Double.Reduce
import AlgDB.Double.Equipment

/-!
# Example 2.12: the double category ℙrof (stage 1: the horizontal bicategory)
-/

universe u

namespace AlgDB.Double.ProfDouble

open CategoryTheory Bicategory Opposite AlgDB.Paper AlgDB.Double

/-- Objects of the horizontal bicategory of ℙrof: small categories, kept on their own type. -/
structure ProfH : Type (u + 1) where
  of ::
  obj : Type u
  [str : SmallCategory obj]

attribute [instance] ProfH.str

noncomputable section

variable {C D E F : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory F]

theorem Φ_inj {M N : Prof.{u} C D} {a b : M ⟶ N}
    (h : (profEquiv C D).functor.map a = (profEquiv C D).functor.map b) : a = b :=
  (profEquiv C D).functor.map_injective h

/-- The composition constraint, typed at the bicategory level of `ProfCat` (so that Mathlib's
bicategory simp lemmas see the right `Category` instance on hom-categories). -/
abbrev cI (M : Prof.{u} C D) (N : Prof.{u} D E) :
    @Iso (ProfCat.of Cᵒᵖ ⟶ ProfCat.of Eᵒᵖ)
      (Bicategory.homCategory (ProfCat.of Cᵒᵖ) (ProfCat.of Eᵒᵖ))
      (toProfCat (tensor M N)) (toProfCat M ≫ toProfCat N) := tensorCompIso M N

/-- The unit constraint, typed at the bicategory level. -/
abbrev ιI (C : Type u) [SmallCategory C] :
    @Iso (ProfCat.of Cᵒᵖ ⟶ ProfCat.of Cᵒᵖ)
      (Bicategory.homCategory (ProfCat.of Cᵒᵖ) (ProfCat.of Cᵒᵖ))
      (toProfCat (homProf C)) (𝟙 (ProfCat.of Cᵒᵖ)) :=
  homUnitIso C

/-- A `Prof`-2-cell seen as a 2-cell of Mathlib's `ProfCat` (typed at the bicategory level). -/
abbrev Φ2 {M N : Prof.{u} C D} (η : M ⟶ N) : toProfCat M ⟶ toProfCat N :=
  (profEquiv C D).functor.map η

/-- Left whiskering in `Prof`: `⊙` on 2-cells with the left factor held fixed. -/
def wl (f : Prof.{u} C D) {g h : Prof.{u} D E} (η : g ⟶ h) : tensor f g ⟶ tensor f h :=
  (tensorFunctor C D E).map (X := (f, g)) (Y := (f, h)) (𝟙 f, η)

/-- Right whiskering in `Prof`. -/
def wr {f g : Prof.{u} C D} (η : f ⟶ g) (h : Prof.{u} D E) : tensor f h ⟶ tensor g h :=
  (tensorFunctor C D E).map (X := (f, h)) (Y := (g, h)) (η, 𝟙 h)

theorem Φ_wl (f : Prof.{u} C D) {g h : Prof.{u} D E} (η : g ⟶ h) :
    (profEquiv C E).functor.map (wl f η) =
      (cI f g).hom ≫ (toProfCat f ◁ Φ2 η) ≫
        (cI f h).inv := by
  have := S2_6_tensor_natIso C D E (𝟙 f) η
  rw [← Category.assoc, Iso.eq_comp_inv]
  simp at this
  exact this

theorem Φ_wr {f g : Prof.{u} C D} (η : f ⟶ g) (h : Prof.{u} D E) :
    (profEquiv C E).functor.map (wr η h) =
      (cI f h).hom ≫ (Φ2 η ▷ toProfCat h) ≫
        (cI g h).inv := by
  have := S2_6_tensor_natIso C D E η (𝟙 h)
  rw [← Category.assoc, Iso.eq_comp_inv]
  simp at this
  exact this

/-- The associator of `Prof`, as the preimage of the evident iso in `ProfCat`. -/
def profAssoc (M : Prof.{u} C D) (N : Prof.{u} D E) (P : Prof.{u} E F) :
    tensor (tensor M N) P ≅ tensor M (tensor N P) :=
  (profEquiv C F).functor.preimageIso
    (cI (tensor M N) P ≪≫ whiskerRightIso (cI M N) (toProfCat P) ≪≫
      α_ (toProfCat M) (toProfCat N) (toProfCat P) ≪≫
      (whiskerLeftIso (toProfCat M) (cI N P)).symm ≪≫
      (cI M (tensor N P)).symm)

def profLeftUnitor (M : Prof.{u} C D) : tensor (homProf C) M ≅ M :=
  (profEquiv C D).functor.preimageIso
    (cI (homProf C) M ≪≫ whiskerRightIso (ιI C) (toProfCat M) ≪≫
      λ_ (toProfCat M))

def profRightUnitor (M : Prof.{u} C D) : tensor M (homProf D) ≅ M :=
  (profEquiv C D).functor.preimageIso
    (cI M (homProf D) ≪≫ whiskerLeftIso (toProfCat M) (ιI D) ≪≫
      ρ_ (toProfCat M))

theorem Φ_assoc (M : Prof.{u} C D) (N : Prof.{u} D E) (P : Prof.{u} E F) :
    (profEquiv C F).functor.map (profAssoc M N P).hom =
      (cI (tensor M N) P).hom ≫ ((cI M N).hom ▷ toProfCat P) ≫
        (α_ (toProfCat M) (toProfCat N) (toProfCat P)).hom ≫
        (toProfCat M ◁ (cI N P).inv) ≫ (cI M (tensor N P)).inv := by
  simp [profAssoc]

theorem Φ_leftUnitor (M : Prof.{u} C D) :
    (profEquiv C D).functor.map (profLeftUnitor M).hom =
      (cI (homProf C) M).hom ≫ ((ιI C).hom ▷ toProfCat M) ≫
        (λ_ (toProfCat M)).hom := by
  simp [profLeftUnitor]

theorem Φ_rightUnitor (M : Prof.{u} C D) :
    (profEquiv C D).functor.map (profRightUnitor M).hom =
      (cI M (homProf D)).hom ≫ (toProfCat M ◁ (ιI D).hom) ≫
        (ρ_ (toProfCat M)).hom := by
  simp [profRightUnitor]


theorem Φ_assoc_inv (M : Prof.{u} C D) (N : Prof.{u} D E) (P : Prof.{u} E F) :
    (profEquiv C F).functor.map (profAssoc M N P).inv =
      (cI M (tensor N P)).hom ≫ (toProfCat M ◁ (cI N P).hom) ≫
        (α_ (toProfCat M) (toProfCat N) (toProfCat P)).inv ≫
        ((cI M N).inv ▷ toProfCat P) ≫ (cI (tensor M N) P).inv := by
  simp [profAssoc]

theorem Φ_leftUnitor_inv (M : Prof.{u} C D) :
    (profEquiv C D).functor.map (profLeftUnitor M).inv =
      (λ_ (toProfCat M)).inv ≫ ((ιI C).inv ▷ toProfCat M) ≫
        (cI (homProf C) M).inv := by
  simp [profLeftUnitor]

theorem Φ_rightUnitor_inv (M : Prof.{u} C D) :
    (profEquiv C D).functor.map (profRightUnitor M).inv =
      (ρ_ (toProfCat M)).inv ≫ (toProfCat M ◁ (ιI D).inv) ≫
        (cI M (homProf D)).inv := by
  simp [profRightUnitor]

theorem wl_id (f : Prof.{u} C D) (g : Prof.{u} D E) : wl f (𝟙 g) = 𝟙 (tensor f g) :=
  (tensorFunctor C D E).map_id (f, g)

theorem wr_id (f : Prof.{u} C D) (g : Prof.{u} D E) : wr (𝟙 f) g = 𝟙 (tensor f g) :=
  (tensorFunctor C D E).map_id (f, g)

theorem wl_comp (f : Prof.{u} C D) {g h i : Prof.{u} D E} (η : g ⟶ h) (θ : h ⟶ i) :
    wl f (η ≫ θ) = wl f η ≫ wl f θ := by
  apply Φ_inj
  simp [Φ_wl]

theorem wr_comp {f g h : Prof.{u} C D} (η : f ⟶ g) (θ : g ⟶ h) (i : Prof.{u} D E) :
    wr (η ≫ θ) i = wr η i ≫ wr θ i := by
  apply Φ_inj
  simp [Φ_wr]



section cancel
variable {W : Type u} [SmallCategory W]

@[reassoc (attr := simp)]
theorem cI_L_ih (A : ProfCat.of Wᵒᵖ ⟶ ProfCat.of Cᵒᵖ) (M : Prof.{u} C D) (N : Prof.{u} D E) :
    A ◁ (cI M N).inv ≫ A ◁ (cI M N).hom = 𝟙 _ :=
  (Bicategory.whiskerLeftIso A (cI M N).symm).hom_inv_id

@[reassoc (attr := simp)]
theorem cI_L_hi (A : ProfCat.of Wᵒᵖ ⟶ ProfCat.of Cᵒᵖ) (M : Prof.{u} C D) (N : Prof.{u} D E) :
    A ◁ (cI M N).hom ≫ A ◁ (cI M N).inv = 𝟙 _ :=
  (Bicategory.whiskerLeftIso A (cI M N)).hom_inv_id

@[reassoc (attr := simp)]
theorem cI_R_ih (A : ProfCat.of Eᵒᵖ ⟶ ProfCat.of Wᵒᵖ) (M : Prof.{u} C D) (N : Prof.{u} D E) :
    (cI M N).inv ▷ A ≫ (cI M N).hom ▷ A = 𝟙 _ :=
  (Bicategory.whiskerRightIso (cI M N).symm A).hom_inv_id

@[reassoc (attr := simp)]
theorem cI_R_hi (A : ProfCat.of Eᵒᵖ ⟶ ProfCat.of Wᵒᵖ) (M : Prof.{u} C D) (N : Prof.{u} D E) :
    (cI M N).hom ▷ A ≫ (cI M N).inv ▷ A = 𝟙 _ :=
  (Bicategory.whiskerRightIso (cI M N) A).hom_inv_id

end cancel

local macro "psimp" : tactic => `(tactic| simp [-ProfCat.bicategory_whiskerLeft,
  -ProfCat.bicategory_whiskerRight, -ProfCat.bicategory_associator,
  -ProfCat.bicategory_leftUnitor, -ProfCat.bicategory_rightUnitor, -ProfCat.bicategory_id,
  -ProfCat.bicategory_comp, cI_L_ih, cI_L_ih_assoc, cI_L_hi, cI_L_hi_assoc, cI_R_ih, cI_R_ih_assoc,
  cI_R_hi, cI_R_hi_assoc])

theorem id_wl {f g : Prof.{u} C D} (η : f ⟶ g) :
    wl (homProf C) η = (profLeftUnitor f).hom ≫ η ≫ (profLeftUnitor g).inv := by
  apply Φ_inj
  simp only [Functor.map_comp, Φ_wl, Φ_leftUnitor, Φ_leftUnitor_inv, Category.assoc]
  have key : toProfCat (homProf C) ◁ Φ2 η = (ιI C).hom ▷ toProfCat f ≫ (λ_ (toProfCat f)).hom ≫ Φ2 η ≫ (λ_ (toProfCat g)).inv ≫ (ιI C).inv ▷ toProfCat g :=
    whiskerLeft_conj_iso (ιI C) (Φ2 η)
  rw [key]
  psimp

theorem comp_wl (f : Prof.{u} C D) (g : Prof.{u} D E) {h h' : Prof.{u} E F} (η : h ⟶ h') :
    wl (tensor f g) η = (profAssoc f g h).hom ≫ wl f (wl g η) ≫ (profAssoc f g h').inv := by
  apply Φ_inj
  simp only [Functor.map_comp, Φ_wl, Φ_assoc, Φ_assoc_inv, Category.assoc]
  psimp
  rw [← Bicategory.whiskerLeft_comp_assoc (toProfCat f) (cI g h).inv (cI g h).hom,
    ← Bicategory.whiskerLeft_comp_assoc (toProfCat f) (cI g h').inv (cI g h').hom]
  simp only [Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.id_comp]
  have e1 := Bicategory.associator_naturality_right (toProfCat f) (toProfCat g) (Φ2 η)
  have e2 := Bicategory.whisker_exchange (cI f g).hom (Φ2 η)
  rw [← Category.assoc ((α_ (toProfCat f) (toProfCat g) (toProfCat h)).hom), ← e1]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((cI f g).hom ▷ toProfCat h), ← e2]
  simp only [Category.assoc]
  have e4 : (cI f g).hom ▷ toProfCat h' ≫ (cI f g).inv ▷ toProfCat h' = 𝟙 _ :=
    (Bicategory.whiskerRightIso (cI f g) (toProfCat h')).hom_inv_id
  rw [← Category.assoc ((cI f g).hom ▷ toProfCat h'), e4, Category.id_comp]

theorem id_wr {f g : Prof.{u} C D} (η : f ⟶ g) :
    wr η (homProf D) = (profRightUnitor f).hom ≫ η ≫ (profRightUnitor g).inv := by
  apply Φ_inj
  simp only [Functor.map_comp, Φ_wr, Φ_rightUnitor, Φ_rightUnitor_inv, Category.assoc]
  have key : Φ2 η ▷ toProfCat (homProf D) = toProfCat f ◁ (ιI D).hom ≫ (ρ_ (toProfCat f)).hom ≫ Φ2 η ≫ (ρ_ (toProfCat g)).inv ≫ toProfCat g ◁ (ιI D).inv :=
    whiskerRight_conj_iso (ιI D) (Φ2 η)
  rw [key]
  psimp

theorem wr_comp' {f g : Prof.{u} C D} (η : f ⟶ g) (h : Prof.{u} D E) (i : Prof.{u} E F) :
    wr η (tensor h i) = (profAssoc f h i).inv ≫ wr (wr η h) i ≫ (profAssoc g h i).hom := by
  apply Φ_inj
  simp only [Functor.map_comp, Φ_wl, Φ_wr, Φ_assoc, Φ_assoc_inv, Category.assoc]
  psimp
  rw [cI_R_ih_assoc, cI_R_ih_assoc]
  have an := Bicategory.associator_inv_naturality_left (Φ2 η) (toProfCat h) (toProfCat i)
  rw [← Category.assoc (α_ (toProfCat f) (toProfCat h) (toProfCat i)).inv, ← an]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have ex := Bicategory.whisker_exchange (Φ2 η) (cI h i).hom
  rw [← Category.assoc, ex, Category.assoc, cI_L_hi_assoc]

theorem wl_wr_assoc (f : Prof.{u} C D) {g g' : Prof.{u} D E} (η : g ⟶ g') (h : Prof.{u} E F) :
    wr (wl f η) h = (profAssoc f g h).hom ≫ wl f (wr η h) ≫ (profAssoc f g' h).inv := by
  apply Φ_inj
  simp only [Functor.map_comp, Φ_wl, Φ_wr, Φ_assoc, Φ_assoc_inv, Category.assoc]
  psimp
  rw [cI_L_ih_assoc, cI_L_ih_assoc]

theorem wl_wr_exchange {f g : Prof.{u} C D} {h i : Prof.{u} D E} (η : f ⟶ g) (θ : h ⟶ i) :
    wl f θ ≫ wr η i = wr η h ≫ wl g θ := by
  have := ((tensorFunctor C D E).map_comp (X := (f, h)) (Y := (f, i)) (Z := (g, i)) (𝟙 f, θ) (η, 𝟙 i)).symm
  have h2 := ((tensorFunctor C D E).map_comp (X := (f, h)) (Y := (g, h)) (Z := (g, i)) (η, 𝟙 h) (𝟙 g, θ)).symm
  simp only [wl, wr]
  refine this.trans (Eq.trans ?_ h2.symm)
  congr 1

theorem profPentagon (f : Prof.{u} C D) (g : Prof.{u} D E) (h : Prof.{u} E F) {G : Type u}
    [SmallCategory G] (i : Prof.{u} F G) :
    wr (profAssoc f g h).hom i ≫ (profAssoc f (tensor g h) i).hom ≫ wl f (profAssoc g h i).hom =
      (profAssoc (tensor f g) h i).hom ≫ (profAssoc f g (tensor h i)).hom := by
  apply Φ_inj
  simp only [Functor.map_comp, Φ_wl, Φ_wr, Φ_assoc, Φ_assoc_inv, Category.assoc]
  psimp
  rw [cI_R_ih_assoc, cI_L_ih_assoc]
  have e : toProfCat f ◁ (cI g h).inv ▷ toProfCat i ≫ toProfCat f ◁ (cI g h).hom ▷ toProfCat i = 𝟙 _ :=
    (Bicategory.whiskerLeftIso (toProfCat f) (Bicategory.whiskerRightIso (cI g h).symm (toProfCat i))).hom_inv_id
  have pent := Bicategory.pentagon (toProfCat f) (toProfCat g) (toProfCat h) (toProfCat i)
  have nl := Bicategory.associator_naturality_left (cI f g).hom (toProfCat h) (toProfCat i)
  have nr := Bicategory.associator_naturality_right (toProfCat f) (toProfCat g) (cI h i).inv
  have ex := Bicategory.whisker_exchange (cI f g).hom (cI h i).inv
  simp only [Iso.inv_hom_id_assoc, Category.assoc]
  rw [reassoc_of% e]
  rw [reassoc_of% pent, ← reassoc_of% nr]
  rw [reassoc_of% nl, ← reassoc_of% ex]

theorem profTriangle (f : Prof.{u} C D) (g : Prof.{u} D E) :
    (profAssoc f (homProf D) g).hom ≫ wl f (profLeftUnitor g).hom =
      wr (profRightUnitor f).hom g := by
  apply Φ_inj
  simp only [Functor.map_comp, Φ_wl, Φ_wr, Φ_assoc, Φ_leftUnitor, Φ_rightUnitor, Category.assoc]
  psimp
  have e5 : toProfCat f ◁ (cI (homProf D) g).inv ≫ toProfCat f ◁ (cI (homProf D) g).hom = 𝟙 _ :=
    (Bicategory.whiskerLeftIso (toProfCat f) (cI (homProf D) g).symm).hom_inv_id
  rw [← Category.assoc (toProfCat f ◁ (cI (homProf D) g).inv), e5, Category.id_comp]


/-! ### The horizontal bicategory ℙrof_H -/

/-- **Paper Example 2.12 (horizontal bicategory).** Small categories, profunctors in the paper's
variance `M : Cᵒᵖ ⥤ D ⥤ Type`, composed by `AlgDB.Paper.tensor` (coend), unit `homProf`.
The structure is transported from Mathlib's `ProfCat` (opposite variance) along the fully
faithful `profEquiv`, with every axiom proved (`Φ_inj` + `ProfCat` coherence). -/
instance profBicategory : Bicategory.{u, u + 1} ProfH.{u} where
  Hom A B := Prof.{u} A.obj B.obj
  id A := homProf A.obj
  comp M N := tensor M N
  whiskerLeft f _ _ η := wl f η
  whiskerRight η h := wr η h
  associator f g h := profAssoc f g h
  leftUnitor f := profLeftUnitor f
  rightUnitor f := profRightUnitor f
  whiskerLeft_id := by intros; apply wl_id
  whiskerLeft_comp := by intros; apply wl_comp
  id_whiskerLeft := by intros; apply id_wl
  comp_whiskerLeft := by intros; apply comp_wl
  id_whiskerRight := by intros; apply wr_id
  comp_whiskerRight := by intros; apply wr_comp
  whiskerRight_id := by intros; apply id_wr
  whiskerRight_comp := by intros; apply wr_comp'
  whisker_assoc := by intros; apply wl_wr_assoc
  whisker_exchange := by intros; apply wl_wr_exchange
  pentagon := by intros; apply profPentagon
  triangle := by intros; apply profTriangle

/-! ### The double category ℙrof -/

/-- The vertical category of ℙrof: small categories and functors (`Cat`). -/
abbrev profOb (A : Cat.{u, u}) : ProfH.{u} := ProfH.of A

/-- Restriction `N(F-, G-)` of a profunctor `N : C ⇸ D` along `F : A ⥤ C`, `G : B ⥤ D`
(a functor `Prof C D ⥤ Prof A B`). -/
def restrictFun {A B C D : Cat.{u, u}} (f : A ⟶ C) (g : B ⟶ D) : Prof.{u} C D ⥤ Prof.{u} A B :=
  (Functor.whiskeringLeft _ _ _).obj f.toFunctor.op ⋙
    (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringLeft B D (Type u)).obj g.toFunctor)

/-- Paper 2.12 squares: `M ⟹ N(F-, G-)`, components `M(c, d) → N(Fc, Gd)`. -/
abbrev PCell {A B C D : Cat.{u, u}} (f : A ⟶ C) (g : B ⟶ D)
    (M : Prof.{u} A B) (N : Prof.{u} C D) : Type u :=
  M ⟶ (restrictFun f g).obj N

/-- Vertical composite of squares: `M ⟹ N(F,G) ⟹ P(F'F, G'G)`. -/
def pvcomp {A B C D E F : Cat.{u, u}} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F}
    {M : Prof.{u} A B} {N : Prof.{u} C D} {P : Prof.{u} E F}
    (θ : PCell f g M N) (θ' : PCell f' g' N P) : PCell (f ≫ f') (g ≫ g') M P :=
  θ ≫ (restrictFun f g).map θ'

/-- The unit square `U_f : U_A ⟹ U_C(f, f)`, `h ↦ f h`. -/
def phU {A C : Cat.{u, u}} (f : A ⟶ C) : PCell f f (homProf A) (homProf C) where
  app c :=
    { app := fun d => ↾(fun h => f.toFunctor.map h)
      naturality := by intros; ext x; exact f.toFunctor.map_comp _ _ }
  naturality := by intros; ext x; exact f.toFunctor.map_comp _ _

section API
open Limits
def tmk (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) (d : D) (m : (M.obj (op c)).obj d)
    (n : (N.obj (op d)).obj e) : ((tensor M N).obj (op c)).obj e :=
  Quot.mk _ ⟨op d, m, n⟩

theorem tmk_dinat (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) {d d' : D} (g : d ⟶ d')
    (m : (M.obj (op c)).obj d) (n : (N.obj (op d')).obj e) :
    tmk M N c e d' ((M.obj (op c)).map g m) n = tmk M N c e d m ((N.map g.op).app e n) := by
  apply Quot.sound
  rw [Limits.Types.coendRel_iff]
  exact ⟨g.op, ⟨m, n⟩, rfl, rfl⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tmk_mapR (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) {e e' : E} (k : e ⟶ e') (d : D)
    (m : (M.obj (op c)).obj d) (n : (N.obj (op d)).obj e) :
    ((tensor M N).obj (op c)).map k (tmk M N c e d m n) =
      tmk M N c e' d m ((N.obj (op d)).map k n) := by
  dsimp [tmk, tensor, Profunctor.comp, profEquiv, Equivalence.congrRight, Equivalence.congrLeft, ]
  simp [chosenCoend.map_apply, Types.chosenCoend_def]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tmk_mapL (M : Prof.{u} C D) (N : Prof.{u} D E) {c c' : C} (f : c ⟶ c') (e : E) (d : D)
    (m : (M.obj (op c')).obj d) (n : (N.obj (op d)).obj e) :
    ((tensor M N).map f.op).app e (tmk M N c' e d m n) =
      tmk M N c e d ((M.map f.op).app d m) n := by
  dsimp [tmk, tensor, Profunctor.comp, profEquiv, Equivalence.congrRight, Equivalence.congrLeft, ]
  refine (chosenCoend.map_apply _ _).trans ?_
  simp [Profunctor.compDiagramMap]

def tdescApp {M : Prof.{u} C D} {N : Prof.{u} D E} {P : Prof.{u} C E}
    (φ : ∀ (c : C) (e : E) (d : D), (M.obj (op c)).obj d → (N.obj (op d)).obj e → (P.obj (op c)).obj e)
    (dn : ∀ (c : C) (e : E) {d d' : D} (g : d ⟶ d') (m : (M.obj (op c)).obj d) (n : (N.obj (op d')).obj e),
      φ c e d' ((M.obj (op c)).map g m) n = φ c e d m ((N.map g.op).app e n)) (c : C) (e : E) :
    ((tensor M N).obj (op c)).obj e ⟶ (P.obj (op c)).obj e :=
  ↾ (Quot.lift (fun x => φ c e x.1.unop x.2.1 x.2.2) (by
        rintro _ _ ⟨g, x⟩
        obtain ⟨m, n⟩ := x
        exact (dn c e g.unop m n)))

theorem tdescApp_tmk {M : Prof.{u} C D} {N : Prof.{u} D E} {P : Prof.{u} C E}
    (φ : ∀ (c : C) (e : E) (d : D), (M.obj (op c)).obj d → (N.obj (op d)).obj e → (P.obj (op c)).obj e)
    (dn : ∀ (c : C) (e : E) {d d' : D} (g : d ⟶ d') (m : (M.obj (op c)).obj d) (n : (N.obj (op d')).obj e),
      φ c e d' ((M.obj (op c)).map g m) n = φ c e d m ((N.map g.op).app e n)) (c : C) (e : E) (d : D)
    (m : (M.obj (op c)).obj d) (n : (N.obj (op d)).obj e) :
    tdescApp φ dn c e (tmk M N c e d m n) = φ c e d m n := rfl

def tdesc {M : Prof.{u} C D} {N : Prof.{u} D E} {P : Prof.{u} C E}
    (φ : ∀ (c : C) (e : E) (d : D), (M.obj (op c)).obj d → (N.obj (op d)).obj e → (P.obj (op c)).obj e)
    (dn : ∀ (c : C) (e : E) {d d' : D} (g : d ⟶ d') (m : (M.obj (op c)).obj d) (n : (N.obj (op d')).obj e),
      φ c e d' ((M.obj (op c)).map g m) n = φ c e d m ((N.map g.op).app e n))
    (nl : ∀ {c c' : C} (f : c ⟶ c') (e : E) (d : D) (m : (M.obj (op c')).obj d) (n : (N.obj (op d)).obj e),
      φ c e d ((M.map f.op).app d m) n = (P.map f.op).app e (φ c' e d m n))
    (nr : ∀ (c : C) {e e' : E} (k : e ⟶ e') (d : D) (m : (M.obj (op c)).obj d) (n : (N.obj (op d)).obj e),
      φ c e' d m ((N.obj (op d)).map k n) = (P.obj (op c)).map k (φ c e d m n)) :
    tensor M N ⟶ P where
  app c :=
    { app e := tdescApp φ dn c.unop e
      naturality := by
        intro e e' k
        ext x
        induction x using Quot.ind with | _ x =>
        obtain ⟨d, m, n⟩ := x
        change tdescApp φ dn c.unop e' (((tensor M N).obj (op c.unop)).map k (tmk M N c.unop e d.unop m n)) =
          (P.obj (op c.unop)).map k (tdescApp φ dn c.unop e (tmk M N c.unop e d.unop m n))
        exact (congrArg (tdescApp φ dn c.unop e') (tmk_mapR M N c.unop k d.unop m n)).trans (nr c.unop k d.unop m n)}
  naturality := by
    intro c c' f
    ext e x
    induction x using Quot.ind with | _ x =>
    obtain ⟨d, m, n⟩ := x
    change tdescApp φ dn c'.unop e (((tensor M N).map f).app e (tmk M N c.unop e d.unop m n)) =
      (P.map f).app e (tdescApp φ dn c.unop e (tmk M N c.unop e d.unop m n))
    exact (congrArg (tdescApp φ dn c'.unop e) (tmk_mapL M N f.unop e d.unop m n)).trans (nl f.unop e d.unop m n)

theorem tdesc_tmk {M : Prof.{u} C D} {N : Prof.{u} D E} {P : Prof.{u} C E} φ dn nl nr (c : C) (e : E) (d : D)
    (m : (M.obj (op c)).obj d) (n : (N.obj (op d)).obj e) :
    ((tdesc (P := P) φ dn nl nr).app (op c)).app e (tmk M N c e d m n) = φ c e d m n := rfl

theorem tensor_hom_ext {M : Prof.{u} C D} {N : Prof.{u} D E} {P : Prof.{u} C E} {a b : tensor M N ⟶ P}
    (h : ∀ c e d m n, (a.app (op c)).app e (tmk M N c e d m n) = (b.app (op c)).app e (tmk M N c e d m n)) :
    a = b := by
  ext c e x
  induction x using Quot.ind with | _ x =>
  obtain ⟨d, m, n⟩ := x
  exact h c.unop e d.unop m n

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tmap_tmk {M M' : Prof.{u} C D} {N N' : Prof.{u} D E} (a : M ⟶ M') (b : N ⟶ N') (c : C) (e : E) (d : D)
    (m : (M.obj (op c)).obj d) (n : (N.obj (op d)).obj e) :
    (((tensorFunctor C D E).map (X := (M, N)) (Y := (M', N')) (a, b)).app (op c)).app e (tmk M N c e d m n) =
      tmk M' N' c e d ((a.app (op c)).app d m) ((b.app (op d)).app e n) := by
  dsimp [tensorFunctor, bicatCompFunctor, tmk, tensor, Profunctor.comp, profEquiv, Equivalence.congrRight, Equivalence.congrLeft]
  rfl

theorem Φ2_app {M N : Prof.{u} C D} (η : M ⟶ N) (c : C) (d : D) (x : (M.obj (op c)).obj d) :
    (((Φ2 η).app (op c)).app (op (op d))) x = (η.app (op c)).app d x := rfl


theorem pc_comp_app {X Y : Type u} [SmallCategory X] [SmallCategory Y]
    {f g h : ProfCat.of Xᵒᵖ ⟶ ProfCat.of Yᵒᵖ} (a : f ⟶ g) (b : g ⟶ h) (c : Xᵒᵖ) (d : Yᵒᵖᵒᵖ) (x : (f.obj c).obj d) :
    (((a ≫ b).app c).app d) x = ((b.app c).app d) (((a.app c).app d) x) := rfl

theorem cI_hom_elem (M : Prof.{u} C D) (N : Prof.{u} D E) (c : Cᵒᵖ) (e : Eᵒᵖᵒᵖ)
    (x : (((toProfCat (tensor M N)).obj c).obj e)) :
    ((((cI M N).hom.app c).app e) x) = x := by
  simp [cI, tensorCompIso, profEquiv, Equivalence.congrRight, Equivalence.congrLeft, Equivalence.funInvIdAssoc]
  rfl

theorem cI_inv_elem (M : Prof.{u} C D) (N : Prof.{u} D E) (c : Cᵒᵖ) (e : Eᵒᵖᵒᵖ)
    (x : ((((toProfCat M ≫ toProfCat N)).obj c).obj e)) :
    ((((cI M N).inv.app c).app e) x) = x := by
  simp [cI, tensorCompIso, profEquiv, Equivalence.congrRight, Equivalence.congrLeft, Equivalence.funInvIdAssoc]
  rfl
theorem wR_mk {A B X : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory X]
    {P Q : Profunctor.{u} A B} (R : Profunctor.{u} B X) (f : P ⟶ Q) (a : A) (y : Xᵒᵖ) (j : B)
    (p : (P.obj a).obj (op j)) (r : (R.obj j).obj y) :
    (((Profunctor.whiskerRight R f).app a).app y) (Quot.mk _ ⟨j, p, r⟩) =
      Quot.mk _ ⟨j, (f.app a).app (op j) p, r⟩ := rfl

theorem wL_mk {A B X : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory X]
    (P : Profunctor.{u} A B) {Q R : Profunctor.{u} B X} (f : Q ⟶ R) (a : A) (y : Xᵒᵖ) (j : B)
    (p : (P.obj a).obj (op j)) (r : (Q.obj j).obj y) :
    (((Profunctor.whiskerLeft P f).app a).app y) (Quot.mk _ ⟨j, p, r⟩) =
      Quot.mk _ ⟨j, p, (f.app j).app y r⟩ := rfl

theorem cmap_mk {J : Type u} [SmallCategory J] {F G : Jᵒᵖ ⥤ J ⥤ Type u} (f : F ⟶ G) (j : J)
    (y : (F.obj (op j)).obj j) :
    chosenCoend.map f (Quot.mk _ ⟨j, y⟩ : chosenCoend F) = (Quot.mk _ ⟨j, (f.app _).app _ y⟩ : chosenCoend G) := rfl

set_option maxHeartbeats 400000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem profAssoc_hom_tmk (M : Prof.{u} C D) (N : Prof.{u} D E) (P : Prof.{u} E F) (c : C) (f : F) (d : D) (e : E)
    (m : (M.obj (op c)).obj d) (n : (N.obj (op d)).obj e) (p : (P.obj (op e)).obj f) :
    (((profAssoc M N P).hom.app (op c)).app f) (tmk (tensor M N) P c f e (tmk M N c e d m n) p) =
      tmk M (tensor N P) c f d m (tmk N P d f e n p) := by
  have h := congrArg (fun a => ((a.app (op c)).app (op (op f))) (tmk (tensor M N) P c f e (tmk M N c e d m n) p)) (Φ_assoc M N P)
  dsimp only at h
  rw [Φ2_app] at h
  refine h.trans ?_
  simp only [pc_comp_app, ProfCat.bicategory_whiskerLeft, ProfCat.bicategory_whiskerRight, ProfCat.bicategory_associator, cI_hom_elem, cI_inv_elem]
  have h1 : (((Profunctor.whiskerRight (toProfCat P) (cI M N).hom).app (op c)).app (op (op f)))
      (tmk (tensor M N) P c f e (tmk M N c e d m n) p) =
    Quot.mk _ ⟨op e, (tmk M N c e d m n : ((toProfCat (tensor M N)).obj (op c)).obj (op (op e))), (p : ((toProfCat P).obj (op e)).obj (op (op f)))⟩ := by
    refine (wR_mk (toProfCat P) (cI M N).hom (op c) (op (op f)) (op e) _ _).trans ?_
    rw [cI_hom_elem]
  erw [h1]
  erw [Profunctor.associator_hom_app_app_mk (toProfCat M) (toProfCat N) (toProfCat P) (op c) (op (op f)) (op d) (op e) m n p]
  erw [wL_mk (toProfCat M) (cI N P).inv (op c) (op (op f)) (op d) m _]
  erw [cI_inv_elem]
  rfl

end API

section Unit
open Limits
set_option maxHeartbeats 400000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem profLeftUnitor_hom_tmk (M : Prof.{u} C D) (c : C) (e : D) (d : C) (h : c ⟶ d)
    (m : (M.obj (op d)).obj e) :
    (((profLeftUnitor M).hom.app (op c)).app e) (tmk (homProf C) M c e d h m) =
      (M.map h.op).app e m := by
  have h0 := congrArg (fun a => ((a.app (op c)).app (op (op e))) (tmk (homProf C) M c e d h m)) (Φ_leftUnitor M)
  dsimp only at h0
  refine h0.trans ?_
  simp only [pc_comp_app, ProfCat.bicategory_whiskerRight, ProfCat.bicategory_leftUnitor]
  erw [cI_hom_elem (homProf C) M (op c) (op (op e)) (tmk (homProf C) M c e d h m)]
  erw [wR_mk (toProfCat M) (ιI C).hom (op c) (op (op e)) (op d) h m]
  rfl

set_option maxHeartbeats 400000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem profRightUnitor_hom_tmk (M : Prof.{u} C D) (c : C) (e : D) (d : D) (m : (M.obj (op c)).obj d)
    (h : d ⟶ e) :
    (((profRightUnitor M).hom.app (op c)).app e) (tmk M (homProf D) c e d m h) =
      (M.obj (op c)).map h m := by
  have h0 := congrArg (fun a => ((a.app (op c)).app (op (op e))) (tmk M (homProf D) c e d m h)) (Φ_rightUnitor M)
  dsimp only at h0
  refine h0.trans ?_
  simp only [pc_comp_app, ProfCat.bicategory_whiskerLeft, ProfCat.bicategory_rightUnitor]
  erw [cI_hom_elem M (homProf D) (op c) (op (op e)) (tmk M (homProf D) c e d m h)]
  erw [wL_mk (toProfCat M) (ιI D).hom (op c) (op (op e)) (op d) m h]
  rfl

end Unit

/-- The comparison `N(F,G) ⊙ N'(G,H) ⟶ (N ⊙ N')(F,H)` of coends: class of `(d,n,n')` to class of `(G d,n,n')`. -/
def pkappa {A B E C D F : Cat.{u, u}} (f : A ⟶ C) (g : B ⟶ D) (h : E ⟶ F)
    (N : Prof.{u} C D) (N' : Prof.{u} D F) :
    tensor ((restrictFun f g).obj N) ((restrictFun g h).obj N') ⟶
      (restrictFun f h).obj (tensor N N') :=
  tdesc (fun c e d m n => tmk N N' (f.toFunctor.obj c) (h.toFunctor.obj e) (g.toFunctor.obj d) m n)
    (fun c e {d d'} k m n => tmk_dinat N N' (f.toFunctor.obj c) (h.toFunctor.obj e) (g.toFunctor.map k) m n)
    (fun {c c'} k e d m n => (tmk_mapL N N' (f.toFunctor.map k) (h.toFunctor.obj e) (g.toFunctor.obj d) m n).symm)
    (fun c {e e'} k d m n => (tmk_mapR N N' (f.toFunctor.obj c) (h.toFunctor.map k) (g.toFunctor.obj d) m n).symm)

theorem pkappa_tmk {A B E C D F : Cat.{u, u}} (f : A ⟶ C) (g : B ⟶ D) (h : E ⟶ F)
    (N : Prof.{u} C D) (N' : Prof.{u} D F) (c : A) (e : E) (d : B)
    (m : (N.obj (op (f.toFunctor.obj c))).obj (g.toFunctor.obj d))
    (n : (N'.obj (op (g.toFunctor.obj d))).obj (h.toFunctor.obj e)) :
    (((pkappa f g h N N').app (op c)).app e)
      (tmk ((restrictFun f g).obj N) ((restrictFun g h).obj N') c e d m n) =
      tmk N N' (f.toFunctor.obj c) (h.toFunctor.obj e) (g.toFunctor.obj d) m n := rfl


/-- Horizontal composite of squares: `M ⊙ M' ⟹ N(F,G) ⊙ N'(G,H) ⟹ (N ⊙ N')(F,H)`. -/
def phcomp {A B E C D F : Cat.{u, u}} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {M : Prof.{u} A B} {M' : Prof.{u} B E} {N : Prof.{u} C D} {N' : Prof.{u} D F}
    (θ : PCell f g M N) (φ : PCell g h M' N') : PCell f h (tensor M M') (tensor N N') :=
  (tensorFunctor A B E).map (X := (M, M')) (Y := ((restrictFun f g).obj N, (restrictFun g h).obj N'))
    (θ, φ) ≫ pkappa f g h N N'

/-- The pre-double category ℙrof: vertical category `Cat`, horizontal bicategory `ProfH`. -/
def profPre : Pre.{u} Cat.{u, u} ProfH.{u} profOb where
  Cell f g M N := PCell f g M N
  vid M := 𝟙 M
  vcomp θ θ' := pvcomp θ θ'
  globular := Equiv.refl _
  hU f := phU f
  hcomp θ φ := phcomp θ φ

theorem profPre_vlaws : profPre.VLaws where
  vid_vcomp := by intros; first | rfl | (simp [profPre, pvcomp]; done)
  vcomp_vid := by intros; first | rfl | (simp [profPre, pvcomp]; done)
  vcomp_assoc := by intros; first | rfl | (simp [profPre, pvcomp]; done)
  globular_vid := by intros; rfl
  globular_vcomp := by intros; first | rfl | (simp [profPre, pvcomp]; done)

section HL
open Limits
theorem tmk_surj (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) (x : ((tensor M N).obj (op c)).obj e) :
    ∃ d m n, x = tmk M N c e d m n := by
  induction x using Quot.ind with | _ x =>
  obtain ⟨d, m, n⟩ := x
  exact ⟨d.unop, m, n, rfl⟩

theorem wl_tmk (M : Prof.{u} C D) {N N' : Prof.{u} D E} (b : N ⟶ N') (c : C) (e : E) (d : D)
    (m : (M.obj (op c)).obj d) (n : (N.obj (op d)).obj e) :
    ((wl M b).app (op c)).app e (tmk M N c e d m n) = tmk M N' c e d m ((b.app (op d)).app e n) := by
  exact tmap_tmk (𝟙 M) b c e d m n

theorem wr_tmk {M M' : Prof.{u} C D} (a : M ⟶ M') (N : Prof.{u} D E) (c : C) (e : E) (d : D)
    (m : (M.obj (op c)).obj d) (n : (N.obj (op d)).obj e) :
    ((wr a N).app (op c)).app e (tmk M N c e d m n) = tmk M' N c e d ((a.app (op c)).app d m) n := by
  exact tmap_tmk a (𝟙 N) c e d m n

theorem phcomp_tmk {A B E C D F : Cat.{u, u}} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {M : Prof.{u} A B} {M' : Prof.{u} B E} {N : Prof.{u} C D} {N' : Prof.{u} D F}
    (θ : PCell f g M N) (φ : PCell g h M' N') (c : A) (e : E) (d : B)
    (m : (M.obj (op c)).obj d) (n : (M'.obj (op d)).obj e) :
    (((phcomp θ φ).app (op c)).app e) (tmk M M' c e d m n) =
      tmk N N' (f.toFunctor.obj c) (h.toFunctor.obj e) (g.toFunctor.obj d) ((θ.app (op c)).app d m) ((φ.app (op d)).app e n) := by
  unfold phcomp
  show ((pkappa f g h N N').app (op c)).app e ((((tensorFunctor A B E).map (X := (M, M')) (Y := ((restrictFun f g).obj N, (restrictFun g h).obj N')) (θ, φ)).app (op c)).app e (tmk M M' c e d m n)) = _
  exact congrArg (fun x => ((pkappa f g h N N').app (op c)).app e x) (tmap_tmk (M := M) (M' := (restrictFun f g).obj N) (N := M') (N' := (restrictFun g h).obj N') θ φ c e d m n)


set_option maxHeartbeats 800000 in
theorem profPre_hlaws : profPre.HLaws where
  globular_hcomp := by
    intro A B E M N M' N' α β
    apply tensor_hom_ext
    intro c e d m n
    show ((phcomp α β).app (op c)).app e (tmk M M' c e d m n) =
      ((wl N β).app (op c)).app e (((wr α M').app (op c)).app e (tmk M M' c e d m n))
    erw [phcomp_tmk α β c e d m n]
  hU_id := by
    intro A
    show phU (𝟙 A) = 𝟙 (homProf A)
    ext c d h
    rfl
  hU_comp := by
    intro A C E f f'
    show phU (f ≫ f') = pvcomp (phU f) (phU f')
    ext c d h
    rfl
  hcomp_vid := by
    intro A B E M M'
    exact tensor_hom_ext (a := profPre.hcomp (profPre.vid M) (profPre.vid M'))
      (b := profPre.vid (M ≫ M'))
      (fun c e d m n => phcomp_tmk (profPre.vid M) (profPre.vid M') c e d m n)
  interchange := by
    intro A B E C D F X Y Z f g h f' g' h' M M' N N' Q Q' θ θ' φ φ'
    refine tensor_hom_ext (fun c e d m n => ?_)
    exact phcomp_tmk (pvcomp θ θ') (pvcomp φ φ') c e d m n
  associator_naturality := by
    intro A B E G C D F K f g h k M M' M'' N N' N'' θ φ ψ
    apply eq_of_heq
    simp only [eqRec_heq_iff_heq, heq_eqRec_iff_heq]
    apply heq_of_eq
    refine tensor_hom_ext (fun c e d x p => ?_)
    obtain ⟨d', m, n, rfl⟩ := tmk_surj M M' c d x
    show ((profAssoc N N' N'').hom.app _).app _ (((phcomp (phcomp θ φ) ψ).app (op c)).app e (tmk (tensor M M') M'' c e d (tmk M M' c d d' m n) p)) = ((phcomp θ (phcomp φ ψ)).app (op c)).app e (((profAssoc M M' M'').hom.app (op c)).app e (tmk (tensor M M') M'' c e d (tmk M M' c d d' m n) p))
    erw [profAssoc_hom_tmk M M' M'' c e d' d m n p]
    erw [phcomp_tmk (phcomp θ φ) ψ c e d (tmk M M' c d d' m n) p]
    erw [phcomp_tmk θ φ c d d' m n]
    erw [profAssoc_hom_tmk N N' N'' (f.toFunctor.obj c) (k.toFunctor.obj e) (g.toFunctor.obj d') (h.toFunctor.obj d) _ _ _]
    erw [phcomp_tmk θ (phcomp φ ψ) c e d' m (tmk M' M'' d' e d n p)]
    erw [phcomp_tmk φ ψ d' e d n p]
  leftUnitor_naturality := by
    intro A B C D f g M N θ
    apply eq_of_heq
    simp only [eqRec_heq_iff_heq, heq_eqRec_iff_heq]
    apply heq_of_eq
    refine tensor_hom_ext (fun c e d h m => ?_)
    show ((profLeftUnitor N).hom.app _).app _ (((phcomp (phU f) θ).app (op c)).app e (tmk (homProf A) M c e d h m)) = ((θ.app (op c)).app e) (((profLeftUnitor M).hom.app (op c)).app e (tmk (homProf A) M c e d h m))
    erw [profLeftUnitor_hom_tmk M c e d h m]
    erw [phcomp_tmk (phU f) θ c e d h m]
    erw [profLeftUnitor_hom_tmk N (f.toFunctor.obj c) (g.toFunctor.obj e) (f.toFunctor.obj d) _ _]
    exact (congrArg (fun t => (t.app e) m) (θ.naturality h.op)).symm
  rightUnitor_naturality := by
    intro A B C D f g M N θ
    apply eq_of_heq
    simp only [eqRec_heq_iff_heq, heq_eqRec_iff_heq]
    apply heq_of_eq
    refine tensor_hom_ext (fun c e d m h => ?_)
    show ((profRightUnitor N).hom.app _).app _ (((phcomp θ (phU g)).app (op c)).app e (tmk M (homProf B) c e d m h)) = ((θ.app (op c)).app e) (((profRightUnitor M).hom.app (op c)).app e (tmk M (homProf B) c e d m h))
    erw [profRightUnitor_hom_tmk M c e d m h]
    erw [phcomp_tmk θ (phU g) c e d m h]
    erw [profRightUnitor_hom_tmk N (f.toFunctor.obj c) (g.toFunctor.obj e) (g.toFunctor.obj d) _ _]
    exact (congrArg (fun x => x m) ((θ.app (op c)).naturality h)).symm

end HL


/-- **Example 2.12.** The double category ℙrof. -/
noncomputable instance profDouble : PseudoDoubleCat.{u} Cat.{u, u} ProfH.{u} := ofPre profPre profPre_vlaws profPre_hlaws

/-- **Paper Example 2.12 (equipment claim).** ℙrof is an equipment: the cartesian filler of the
niche `(F, G, N)` is `N(F-, G-) ⟹ N` (identity natural transformation), so cartesianness is
the restriction-of-restriction identity. (Companion of `F`: `repFrom F`, conjoint: `repTo F`.) -/
theorem E2_12_isEquipment : IsEquipment Cat.{u, u} ProfH.{u} := by
  intro A B C D f g N
  refine ⟨(restrictFun f g).obj N, (𝟙 _ : PCell f g ((restrictFun f g).obj N) N), ?_⟩
  intro A' B' f' g' K φ
  have key : ∀ ψ : PCell f' g' K ((restrictFun f g).obj N),
      pvcomp ψ (𝟙 ((restrictFun f g).obj N) : PCell f g ((restrictFun f g).obj N) N) = ψ := by
    intro ψ; simp [pvcomp]; exact Category.comp_id ψ
  exact ⟨φ, key φ, fun ψ hψ => (key ψ).symm.trans hψ⟩

end

end AlgDB.Double.ProfDouble
