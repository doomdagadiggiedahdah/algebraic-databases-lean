import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Definition 2.29 (lax cocones and lax colimits of an arrow)

Paper, Def 2.29, paraphrased: for a 1-cell F : A → B in a bicategory and an object X, FCocone_X is the category of lax cocones from F to X. An object is a pair of 1-cells P_A : A → X and P_B : B → X together with a 2-cell π from P_B ∘ F to P_A; a morphism is a pair of 2-cells α_A, α_B making the evident square commute. Each cocone induces a functor B(X, Y) → FCocone_Y by composition, and X is a lax colimit of the arrow F (see [17]) when this functor is an equivalence of categories. Dually, XCone_F is the category of lax cones from X to F, used for lax limits of arrows.
(`ref/paper.txt`, lines 1546-1566)

Mathlib composes 1-cells diagrammatically: `F ≫ P_B : A ⟶ X`. The 2-cell direction
`π : F ≫ P_B ⟶ P_A` is read off the figure and matches P2.30 (`μ̂ : M ⊙ î_B → î_A`) and, for
cones, R2.32 (`π : P_A ⊙ M → P_B`).
-/

universe w v u

namespace AlgDB

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A lax cocone from `F : A ⟶ B` to `X`: `P_A : A ⟶ X`, `P_B : B ⟶ X`, `π : F ≫ P_B ⟶ P_A`. -/
structure LaxCocone {A B' : B} (F : A ⟶ B') (X : B) where
  /-- `P_A` -/
  PA : A ⟶ X
  /-- `P_B` -/
  PB : B' ⟶ X
  /-- `π` -/
  π : F ≫ PB ⟶ PA

namespace LaxCocone

variable {A B' : B} {F : A ⟶ B'} {X : B}

/-- Morphisms of lax cocones: `α_A`, `α_B` with `π ≫ α_A = (F ◁ α_B) ≫ χ`. -/
@[ext]
structure Hom (P Q : LaxCocone F X) where
  /-- `α_A : P_A ⟶ Q_A` -/
  αA : P.PA ⟶ Q.PA
  /-- `α_B : P_B ⟶ Q_B` -/
  αB : P.PB ⟶ Q.PB
  /-- the evident square -/
  comm : P.π ≫ αA = F ◁ αB ≫ Q.π

attribute [reassoc] Hom.comm

/-- `F Cocone_X` (paper Def 2.29). -/
instance category : Category.{w} (LaxCocone F X) where
  Hom := Hom
  id P := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.αA ≫ g.αA, f.αB ≫ g.αB, by simp [Hom.comm_assoc, Hom.comm]⟩

/-- Composing a cocone with `g : X ⟶ Y`. -/
def whisker (P : LaxCocone F X) {Y : B} (g : X ⟶ Y) : LaxCocone F Y where
  PA := P.PA ≫ g
  PB := P.PB ≫ g
  π := (α_ F P.PB g).inv ≫ P.π ▷ g

/-- The square for `whiskerFunctor` on a 2-cell `θ : g ⟶ h`. -/
theorem whisker_comm (P : LaxCocone F X) {Y : B} {g h : X ⟶ Y} (θ : g ⟶ h) :
    (P.whisker g).π ≫ P.PA ◁ θ = F ◁ (P.PB ◁ θ) ≫ (P.whisker h).π := by
  -- hint: `simp [whisker, whisker_exchange]`
  -- (associator naturality: `associator_inv_naturality_right`)
  dsimp only [LaxCocone.whisker]
  rw [Category.assoc, ← whisker_exchange, comp_whiskerLeft]
  simp

/-- The functor `B(X, Y) ⥤ F Cocone_Y` induced by a cocone (paper Def 2.29). -/
def whiskerFunctor (P : LaxCocone F X) (Y : B) : (X ⟶ Y) ⥤ LaxCocone F Y where
  obj g := P.whisker g
  map θ := ⟨P.PA ◁ θ, P.PB ◁ θ, P.whisker_comm θ⟩
  map_id _ := Hom.ext (whiskerLeft_id _ _) (whiskerLeft_id _ _)
  map_comp _ _ := Hom.ext (whiskerLeft_comp _ _ _) (whiskerLeft_comp _ _ _)

end LaxCocone

/-- `P` exhibits `X` as a lax colimit of the arrow `F` (paper Def 2.29). -/
def IsLaxColimit {A B' : B} {F : A ⟶ B'} {X : B} (P : LaxCocone F X) : Prop :=
  ∀ Y : B, (P.whiskerFunctor Y).IsEquivalence

/-- A lax cone from `X` to `F : A ⟶ B`: `P_A : X ⟶ A`, `P_B : X ⟶ B`, `π : P_A ≫ F ⟶ P_B`. -/
structure LaxCone (X : B) {A B' : B} (F : A ⟶ B') where
  /-- `P_A` -/
  PA : X ⟶ A
  /-- `P_B` -/
  PB : X ⟶ B'
  /-- `π` -/
  π : PA ≫ F ⟶ PB

namespace LaxCone

variable {A B' : B} {F : A ⟶ B'} {X : B}

/-- Morphisms of lax cones: `α_A`, `α_B` with `π ≫ α_B = (α_A ▷ F) ≫ χ`. -/
@[ext]
structure Hom (P Q : LaxCone X F) where
  /-- `α_A : P_A ⟶ Q_A` -/
  αA : P.PA ⟶ Q.PA
  /-- `α_B : P_B ⟶ Q_B` -/
  αB : P.PB ⟶ Q.PB
  /-- the evident square -/
  comm : P.π ≫ αB = αA ▷ F ≫ Q.π

attribute [reassoc] Hom.comm

/-- `X Cone_F` (paper Def 2.29, dual). -/
instance category : Category.{w} (LaxCone X F) where
  Hom := Hom
  id P := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.αA ≫ g.αA, f.αB ≫ g.αB, by simp [Hom.comm_assoc, Hom.comm]⟩

/-- Precomposing a cone with `g : Y ⟶ X`. -/
def whisker (P : LaxCone X F) {Y : B} (g : Y ⟶ X) : LaxCone Y F where
  PA := g ≫ P.PA
  PB := g ≫ P.PB
  π := (α_ g P.PA F).hom ≫ g ◁ P.π

/-- The square for `whiskerFunctor` on a 2-cell `θ : g ⟶ h`. -/
theorem whisker_comm (P : LaxCone X F) {Y : B} {g h : Y ⟶ X} (θ : g ⟶ h) :
    (P.whisker g).π ≫ θ ▷ P.PB = (θ ▷ P.PA) ▷ F ≫ (P.whisker h).π := by
  -- hint: `simp [whisker, whisker_exchange]`
  -- (associator naturality: `associator_naturality_left`)
  dsimp only [LaxCone.whisker]
  rw [Category.assoc, whisker_exchange, whiskerRight_comp]
  simp

/-- The functor `B(Y, X) ⥤ Y Cone_F` induced by a cone. -/
def whiskerFunctor (P : LaxCone X F) (Y : B) : (Y ⟶ X) ⥤ LaxCone Y F where
  obj g := P.whisker g
  map θ := ⟨θ ▷ P.PA, θ ▷ P.PB, P.whisker_comm θ⟩
  map_id _ := Hom.ext (id_whiskerRight _ _) (id_whiskerRight _ _)
  map_comp _ _ := Hom.ext (comp_whiskerRight _ _ _) (comp_whiskerRight _ _ _)

end LaxCone

/-- `P` exhibits `X` as a lax limit of the arrow `F` (paper Def 2.29, dual). -/
def IsLaxLimit {A B' : B} {F : A ⟶ B'} {X : B} (P : LaxCone X F) : Prop :=
  ∀ Y : B, (P.whiskerFunctor Y).IsEquivalence

end AlgDB
