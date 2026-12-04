import AlgDB.Paper.R8_4
import AlgDB.Paper.P8_6

/-!
# Theorem 8.10, definitions: coslice and slice hom-categories, `LAdj_Type`, `RAdj_Type`

Paper, Section 8.9 and Theorem 8.10, l.4231-4263 (paraphrased; `ref/paper.txt`). The coslice 2-category
Typeᵒᵖ/Cat has objects (𝒞, F), with F : Typeᵒᵖ → 𝒞 a functor, and morphisms (𝒞, F) → (𝒟, G) the functors
H : 𝒞 → 𝒟 with H ∘ F = G. A 2-cell H → H' is a natural transformation α : H ⇒ H' with αF = id_G. For any
schema S, both S-Inst and S̃ᵒᵖ are objects of Typeᵒᵖ/Cat (via y and i_Tᵒᵖ). S-Inst is also an object of the
slice 2-category Cat/Type-Alg, where S-Inst → Type-Alg restricts an instance along i_T : Type → S̃.
Theorem 8.10 has the following items. (4) LAdj_Type(R-Inst, S-Inst) is the full subcategory of
(Typeᵒᵖ/Cat)(R-Inst, S-Inst) on the left adjoints. (5) RAdj_Type(S-Inst, R-Inst)ᵒᵖ is opposite to
the full subcategory of (Cat/Type-Alg)(S-Inst, R-Inst) on the right adjoints.

Formalisation. Bimodules are the weak ones (DB.5, Erratum B.4), so the (co)slice conditions
`H ∘ F = G` and `αF = id` are taken in their weak form: a morphism of the coslice carries an
iso `F ⋙ H ≅ G` as data, and a 2-cell must be compatible with these isos (exactly as in the
definition of morphisms of weak bimodules). With these definitions, item (2) for `R̃ᵒᵖ` with
`i_Tᵒᵖ` and `S-Inst` with `y ∘ i_Tᵒᵖ` is literally the data of DB.5. The object `R-Inst` of
`Typeᵒᵖ/Cat` is `(R-Inst, y ∘ i_Tᵒᵖ)`; the object `S-Inst` of `Cat/Type-Alg` is
`(S-Inst, restrictAlg S)`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

section CosliceSlice

variable {𝒜 𝒞 𝒟 : Type*} [Category 𝒜] [Category 𝒞] [Category 𝒟]

/-- The hom-category `(𝒜/Cat)((𝒞, F), (𝒟, G))` of the coslice 2-category, weak form: a functor
`H : 𝒞 ⥤ 𝒟` with an iso `F ⋙ H ≅ G` (the paper's `H ∘ F = G`). -/
structure CosliceHom (F : 𝒜 ⥤ 𝒞) (G : 𝒜 ⥤ 𝒟) where
  /-- the underlying functor -/
  H : 𝒞 ⥤ 𝒟
  /-- `H ∘ F ≅ G` -/
  iso : F ⋙ H ≅ G

namespace CosliceHom

variable {F : 𝒜 ⥤ 𝒞} {G : 𝒜 ⥤ 𝒟}

/-- A 2-cell of the coslice 2-category: `τ : H ⇒ H'` with `iso' ∘ τF = iso` (the paper's
`αF = id_G`). -/
@[ext]
structure Hom (X Y : CosliceHom F G) where
  /-- the natural transformation -/
  τ : X.H ⟶ Y.H
  /-- compatibility with the isos -/
  comm : Functor.whiskerLeft F τ ≫ Y.iso.hom = X.iso.hom

instance category : Category (CosliceHom F G) where
  Hom := Hom
  id X := ⟨𝟙 X.H, by simp⟩
  comp f g := ⟨f.τ ≫ g.τ, by
    rw [Functor.whiskerLeft_comp, Category.assoc, g.comm, f.comm]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[ext]
theorem hom_ext {X Y : CosliceHom F G} {f g : X ⟶ Y} (h : f.τ = g.τ) : f = g := Hom.ext h

@[simp] theorem id_τ (X : CosliceHom F G) : (𝟙 X : X ⟶ X).τ = 𝟙 X.H := rfl

@[simp] theorem comp_τ {X Y Z : CosliceHom F G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).τ = f.τ ≫ g.τ := rfl

end CosliceHom

/-- The hom-category `(Cat/𝒜)((𝒞, P), (𝒟, Q))` of the slice 2-category, weak form: a functor
`H : 𝒞 ⥤ 𝒟` with an iso `H ⋙ Q ≅ P` (the paper's `Q ∘ H = P`). -/
structure SliceHom (P : 𝒞 ⥤ 𝒜) (Q : 𝒟 ⥤ 𝒜) where
  /-- the underlying functor -/
  H : 𝒞 ⥤ 𝒟
  /-- `Q ∘ H ≅ P` -/
  iso : H ⋙ Q ≅ P

namespace SliceHom

variable {P : 𝒞 ⥤ 𝒜} {Q : 𝒟 ⥤ 𝒜}

/-- A 2-cell of the slice 2-category: `τ : H ⇒ H'` with `iso' ∘ Qτ = iso` (the paper's
`Qα = id_P`). -/
@[ext]
structure Hom (X Y : SliceHom P Q) where
  /-- the natural transformation -/
  τ : X.H ⟶ Y.H
  /-- compatibility with the isos -/
  comm : Functor.whiskerRight τ Q ≫ Y.iso.hom = X.iso.hom

instance category : Category (SliceHom P Q) where
  Hom := Hom
  id X := ⟨𝟙 X.H, by simp⟩
  comp f g := ⟨f.τ ≫ g.τ, by
    rw [Functor.whiskerRight_comp, Category.assoc, g.comm, f.comm]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[ext]
theorem hom_ext {X Y : SliceHom P Q} {f g : X ⟶ Y} (h : f.τ = g.τ) : f = g := Hom.ext h

@[simp] theorem id_τ (X : SliceHom P Q) : (𝟙 X : X ⟶ X).τ = 𝟙 X.H := rfl

@[simp] theorem comp_τ {X Y Z : SliceHom P Q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).τ = f.τ ≫ g.τ := rfl

end SliceHom

end CosliceSlice

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- Item (2) of Thm 8.10: `(Typeᵒᵖ/Cat)(R̃ᵒᵖ, S-Inst)`, with `R̃ᵒᵖ` pointed by `i_Tᵒᵖ` and
`S-Inst` pointed by `y ∘ i_Tᵒᵖ`. -/
abbrev BimodCoslice (R S : Schema 𝒯) :=
  CosliceHom R.ιT.op (S.ιT.op ⋙ yInst S)

/-- The property "the underlying functor is a left adjoint" on
`(Typeᵒᵖ/Cat)(R-Inst, S-Inst)`. -/
def IsLAdjType (R S : Schema 𝒯) :
    ObjectProperty (CosliceHom (R.ιT.op ⋙ yInst R) (S.ιT.op ⋙ yInst S)) :=
  fun X => X.H.IsLeftAdjoint

/-- Item (4) of Thm 8.10: `LAdj_Type(R-Inst, S-Inst)`, the full subcategory of
`(Typeᵒᵖ/Cat)(R-Inst, S-Inst)` spanned by left adjoint functors. -/
abbrev LAdjType (R S : Schema 𝒯) := (IsLAdjType R S).FullSubcategory

/-- The property "the underlying functor is a right adjoint" on
`(Cat/Type-Alg)(S-Inst, R-Inst)`. -/
def IsRAdjType (S R : Schema 𝒯) :
    ObjectProperty (SliceHom (restrictAlg S) (restrictAlg R)) :=
  fun X => X.H.IsRightAdjoint

/-- `RAdj_Type(S-Inst, R-Inst)`: right adjoints inside `(Cat/Type-Alg)(S-Inst, R-Inst)`, as a full
subcategory. Thm 8.10 (5) uses its opposite. -/
abbrev RAdjType (S R : Schema 𝒯) := (IsRAdjType S R).FullSubcategory

end AlgDB
