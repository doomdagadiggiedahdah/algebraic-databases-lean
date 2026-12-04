import AlgDB.Paper.T8_10_Defs

/-!
# Paper 8.9: the coslice 2-category `Type^op/Cat` and the slice 2-category `Cat/Type-Alg`

`ref/paper.txt` lines 4231-4249:

Paper, Def 8.9 (coslice and slice 2-categories), paraphrased: in the coslice 2-category Type^op/Cat an object is a pair (𝒞, F) with 𝒞 a category and F : Type^op → 𝒞 a functor; a morphism (𝒞, F) → (𝒟, G) is a functor H : 𝒞 → 𝒟 with H ∘ F = G; a 2-cell H → H′ is a natural transformation α : H ⇒ H′ with αF = id_G. Similarly, S-Inst is an object of the slice 2-category Cat/Type-Alg.

Encoding: as in `T8_10_Defs`, the strict equations H ∘ F = G and αF = id are replaced by isomorphisms and compatibility with isomorphisms, so these are Mathlib `Bicategory` structures (pseudo coslice and slice) on bundled objects. The hom-categories are `CosliceHom F G` and `SliceHom P Q`; 1-cell identity and composition, and whiskering of 2-cells, are defined here.
-/

universe v u

namespace AlgDB

open CategoryTheory

variable (𝒜 : Type u) [Category.{v} 𝒜]

/-- Objects of `𝒜/Cat` (pairs `(𝒞, F)` with `F : Typeᵒᵖ → 𝒞` a functor; here `𝒜 = Typeᵒᵖ`). -/
structure CosliceObj where
  /-- the category `𝒞` -/
  C : Type u
  [cat : Category.{v} C]
  /-- the functor `F : 𝒜 ⥤ 𝒞` -/
  F : 𝒜 ⥤ C

/-- Objects of `Cat/𝒜` (paper: slice 2-category over `Type-Alg`, dual of the coslice). -/
structure SliceObj where
  /-- the category `𝒞` -/
  C : Type u
  [cat : Category.{v} C]
  /-- the functor `P : 𝒞 ⥤ 𝒜` -/
  P : C ⥤ 𝒜

attribute [instance] CosliceObj.cat SliceObj.cat

variable {𝒜}

namespace CosliceHom

variable {𝒞 𝒟 ℰ : Type u} [Category.{v} 𝒞] [Category.{v} 𝒟] [Category.{v} ℰ]
  {F : 𝒜 ⥤ 𝒞} {G : 𝒜 ⥤ 𝒟} {K : 𝒜 ⥤ ℰ}

/-- Identity 1-cell of the coslice 2-category. -/
def idCell (F : 𝒜 ⥤ 𝒞) : CosliceHom F F := ⟨𝟭 𝒞, Functor.rightUnitor F⟩

/-- Composition of 1-cells of the coslice 2-category. -/
def compCell (f : CosliceHom F G) (g : CosliceHom G K) : CosliceHom F K :=
  ⟨f.H ⋙ g.H, (Functor.associator F f.H g.H).symm ≪≫ Functor.isoWhiskerRight f.iso g.H ≪≫ g.iso⟩

/-- Left whiskering of a 2-cell `η : g ⟹ h` by a 1-cell `f` (horizontal composition). -/
def whiskerLeftCell (f : CosliceHom F G) {g h : CosliceHom G K} (η : g ⟶ h) :
    compCell f g ⟶ compCell f h :=
  ⟨Functor.whiskerLeft f.H η.τ, by
    ext a
    have := NatTrans.congr_app η.comm a
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, compCell, Iso.trans_hom,
      Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.associator_inv_app,
      Functor.whiskerRight_app, Category.id_comp] at this ⊢
    rw [← this, ← Category.assoc, ← η.τ.naturality, Category.assoc]⟩

/-- Right whiskering of a 2-cell `η : f ⟹ f'` by a 1-cell `h` (horizontal composition). -/
def whiskerRightCell {f f'' : CosliceHom F G} (η : f ⟶ f'') (h : CosliceHom G K) :
    compCell f h ⟶ compCell f'' h :=
  ⟨Functor.whiskerRight η.τ h.H, by
    ext a
    have := NatTrans.congr_app η.comm a
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, compCell, Iso.trans_hom,
      Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.associator_inv_app,
      Functor.whiskerRight_app, Category.id_comp] at this ⊢
    rw [← this]
    simp⟩

end CosliceHom

namespace SliceHom

variable {𝒞 𝒟 ℰ : Type u} [Category.{v} 𝒞] [Category.{v} 𝒟] [Category.{v} ℰ]
  {P : 𝒞 ⥤ 𝒜} {Q : 𝒟 ⥤ 𝒜} {R : ℰ ⥤ 𝒜}

/-- Identity 1-cell of the slice 2-category. -/
def idCell (P : 𝒞 ⥤ 𝒜) : SliceHom P P := ⟨𝟭 𝒞, Functor.leftUnitor P⟩

/-- Composition of 1-cells of the slice 2-category. -/
def compCell (f : SliceHom P Q) (g : SliceHom Q R) : SliceHom P R :=
  ⟨f.H ⋙ g.H, Functor.associator f.H g.H R ≪≫ Functor.isoWhiskerLeft f.H g.iso ≪≫ f.iso⟩

/-- Left whiskering of a 2-cell by a 1-cell. -/
def whiskerLeftCell (f : SliceHom P Q) {g h : SliceHom Q R} (η : g ⟶ h) :
    compCell f g ⟶ compCell f h :=
  ⟨Functor.whiskerLeft f.H η.τ, by
    ext a
    have := NatTrans.congr_app η.comm (f.H.obj a)
    simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.comp_app, compCell,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Category.id_comp] at this ⊢
    rw [← this]
    simp⟩

/-- Right whiskering of a 2-cell by a 1-cell. -/
def whiskerRightCell {f f'' : SliceHom P Q} (η : f ⟶ f'') (h : SliceHom Q R) :
    compCell f h ⟶ compCell f'' h :=
  ⟨Functor.whiskerRight η.τ h.H, by
    ext a
    have := NatTrans.congr_app η.comm a
    simp only [Functor.whiskerRight_app, NatTrans.comp_app, compCell,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Category.id_comp] at this ⊢
    rw [← this, ← Category.assoc]
    have h2 := h.iso.hom.naturality (η.τ.app a)
    simp only [Functor.comp_map] at h2
    simp [h2]⟩

end SliceHom

/-- The coslice 2-category `𝒜/Cat` (paper 8.9, `𝒜 = Typeᵒᵖ`), as a bicategory. -/
instance CosliceObj.bicategory : Bicategory (CosliceObj.{v, u} 𝒜) where
  Hom X Y := CosliceHom X.F Y.F
  id X := CosliceHom.idCell X.F
  comp f g := CosliceHom.compCell f g
  homCategory _ _ := CosliceHom.category
  whiskerLeft f _ _ η := CosliceHom.whiskerLeftCell f η
  whiskerRight η h := CosliceHom.whiskerRightCell η h
  associator f g h := ⟨⟨𝟙 _, by ext a; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]⟩, ⟨𝟙 _, by ext a; simp [CosliceHom.compCell, CosliceHom.idCell]⟩, CosliceHom.Hom.ext (Category.id_comp _), CosliceHom.Hom.ext (Category.id_comp _)⟩
  leftUnitor f := ⟨⟨𝟙 _, by ext a; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]⟩, ⟨𝟙 _, by ext a; simp [CosliceHom.compCell, CosliceHom.idCell]⟩, CosliceHom.Hom.ext (Category.id_comp _), CosliceHom.Hom.ext (Category.id_comp _)⟩
  rightUnitor f := ⟨⟨𝟙 _, by ext a; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]⟩, ⟨𝟙 _, by ext a; simp [CosliceHom.compCell, CosliceHom.idCell]⟩, CosliceHom.Hom.ext (Category.id_comp _), CosliceHom.Hom.ext (Category.id_comp _)⟩
  whiskerLeft_id := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  whiskerLeft_comp := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  id_whiskerLeft := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  comp_whiskerLeft := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  id_whiskerRight := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  comp_whiskerRight := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  whiskerRight_id := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  whiskerRight_comp := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  whisker_assoc := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  whisker_exchange := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  pentagon := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]
  triangle := by intros; apply CosliceHom.Hom.ext; ext; simp [CosliceHom.compCell, CosliceHom.idCell, CosliceHom.whiskerLeftCell, CosliceHom.whiskerRightCell]

/-- The slice 2-category `Cat/𝒜` (paper 8.9, `𝒜 = Type-Alg`), as a bicategory. -/
instance SliceObj.bicategory : Bicategory (SliceObj.{v, u} 𝒜) where
  Hom X Y := SliceHom X.P Y.P
  id X := SliceHom.idCell X.P
  comp f g := SliceHom.compCell f g
  homCategory _ _ := SliceHom.category
  whiskerLeft f _ _ η := SliceHom.whiskerLeftCell f η
  whiskerRight η h := SliceHom.whiskerRightCell η h
  associator f g h := ⟨⟨𝟙 _, by ext a; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]⟩, ⟨𝟙 _, by ext a; simp [SliceHom.compCell, SliceHom.idCell]⟩, SliceHom.Hom.ext (Category.id_comp _), SliceHom.Hom.ext (Category.id_comp _)⟩
  leftUnitor f := ⟨⟨𝟙 _, by ext a; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]⟩, ⟨𝟙 _, by ext a; simp [SliceHom.compCell, SliceHom.idCell]⟩, SliceHom.Hom.ext (Category.id_comp _), SliceHom.Hom.ext (Category.id_comp _)⟩
  rightUnitor f := ⟨⟨𝟙 _, by ext a; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]⟩, ⟨𝟙 _, by ext a; simp [SliceHom.compCell, SliceHom.idCell]⟩, SliceHom.Hom.ext (Category.id_comp _), SliceHom.Hom.ext (Category.id_comp _)⟩
  whiskerLeft_id := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  whiskerLeft_comp := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  id_whiskerLeft := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  comp_whiskerLeft := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  id_whiskerRight := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  comp_whiskerRight := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  whiskerRight_id := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  whiskerRight_comp := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  whisker_assoc := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  whisker_exchange := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  pentagon := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]
  triangle := by intros; apply SliceHom.Hom.ext; ext; simp [SliceHom.compCell, SliceHom.idCell, SliceHom.whiskerLeftCell, SliceHom.whiskerRightCell]

end AlgDB
