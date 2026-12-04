import AlgDB.Double.Basic

/-!
# (M,N)-simplices (D2.21)

Paper `ref/paper.txt` lines ~870-1014 (2.20-2.21).  Orientation of the paper diagrams
(proarrows left to right, 2-cells top to bottom, `M : A₀ ⇸ A₁`, `N : B₀ ⇸ B₁`):
* `X_{*,k} : M ⊙ X_{1,k} ⇒ X_{0,k}`  (frames `𝟙 A₀`, `𝟙 B_k`),
* `X_{j,*} : X_{j,0} ⊙ N ⇒ X_{j,1}`  (both globular: identity frames),
as forced by the intuition in 2.20 (`m ∈ M(c,c')`, `x ∈ X₁,₀(c',d)` gives `m·x ∈ X₀,₀(c,d)`).
No equipment structure is used, so the definition is over any `PseudoDoubleCat`.
-/

namespace AlgDB.Double

open CategoryTheory Bicategory

universe w v₁ u₁ w₂ v₂ u₂

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [𝔻 : PseudoDoubleCat.{w} V H]

open PseudoDoubleCat

/-- D2.21: an `(M,N)`-simplex, `M : A₀ ⇸ A₁`, `N : B₀ ⇸ B₁`.  Four proarrows `X j k : A_j ⇸ B_k`
and four globular 2-cells (paper lines ~893-906), subject to the equation of lines ~907-915. -/
structure Simplex {A₀ A₁ B₀ B₁ : V} (M : ob A₀ ⟶ ob A₁) (N : ob B₀ ⟶ ob B₁) where
  /-- `X₀,₀ : A₀ ⇸ B₀`. -/
  X00 : ob A₀ ⟶ ob B₀
  /-- `X₀,₁ : A₀ ⇸ B₁`. -/
  X01 : ob A₀ ⟶ ob B₁
  /-- `X₁,₀ : A₁ ⇸ B₀`. -/
  X10 : ob A₁ ⟶ ob B₀
  /-- `X₁,₁ : A₁ ⇸ B₁`. -/
  X11 : ob A₁ ⟶ ob B₁
  /-- `X_{*,0} : M ⊙ X₁,₀ ⇒ X₀,₀`. -/
  cellS0 : Cell (𝟙 A₀) (𝟙 B₀) (M ≫ X10) X00
  /-- `X_{*,1} : M ⊙ X₁,₁ ⇒ X₀,₁`. -/
  cellS1 : Cell (𝟙 A₀) (𝟙 B₁) (M ≫ X11) X01
  /-- `X_{0,*} : X₀,₀ ⊙ N ⇒ X₀,₁`. -/
  cell0S : Cell (𝟙 A₀) (𝟙 B₁) (X00 ≫ N) X01
  /-- `X_{1,*} : X₁,₀ ⊙ N ⇒ X₁,₁`. -/
  cell1S : Cell (𝟙 A₁) (𝟙 B₁) (X10 ≫ N) X11
  /-- The equation of 2.21: both composites `M ⊙ X₁,₀ ⊙ N ⇒ X₀,₁` agree. -/
  eq : (α_ M X10 N).hom ≫ (M ◁ globular cell1S) ≫ globular cellS1 =
    (globular cellS0 ▷ N) ≫ globular cell0S

/-- D2.21: a morphism of `(M,N)`-simplices: components `α j k : X j k ⟶ Y j k`
(2-cells of `H`) satisfying the four evident equations (compatibility with the four cells). -/
structure SimplexHom {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁}
    (X Y : Simplex M N) where
  α00 : X.X00 ⟶ Y.X00
  α01 : X.X01 ⟶ Y.X01
  α10 : X.X10 ⟶ Y.X10
  α11 : X.X11 ⟶ Y.X11
  comm_S0 : (M ◁ α10) ≫ globular Y.cellS0 = globular X.cellS0 ≫ α00
  comm_S1 : (M ◁ α11) ≫ globular Y.cellS1 = globular X.cellS1 ≫ α01
  comm_0S : (α00 ▷ N) ≫ globular Y.cell0S = globular X.cell0S ≫ α01
  comm_1S : (α10 ▷ N) ≫ globular Y.cell1S = globular X.cell1S ≫ α11

namespace SimplexHom

variable {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁}

/-- Extensionality for simplex morphisms. -/
@[ext] theorem ext {X Y : Simplex M N} {f g : SimplexHom X Y}
    (h00 : f.α00 = g.α00) (h01 : f.α01 = g.α01) (h10 : f.α10 = g.α10)
    (h11 : f.α11 = g.α11) : f = g := by
  cases f; cases g; subst h00 h01 h10 h11; rfl

/-- Identity morphism of a simplex. -/
def id (X : Simplex M N) : SimplexHom X X where
  α00 := 𝟙 _
  α01 := 𝟙 _
  α10 := 𝟙 _
  α11 := 𝟙 _
  comm_S0 := by simp
  comm_S1 := by simp
  comm_0S := by simp
  comm_1S := by simp

/-- Componentwise composite of simplex morphisms. -/
def comp {X Y Z : Simplex M N} (f : SimplexHom X Y) (g : SimplexHom Y Z) : SimplexHom X Z where
  α00 := f.α00 ≫ g.α00
  α01 := f.α01 ≫ g.α01
  α10 := f.α10 ≫ g.α10
  α11 := f.α11 ≫ g.α11
  comm_S0 := by
    rw [Bicategory.whiskerLeft_comp, Category.assoc, g.comm_S0, ← Category.assoc, f.comm_S0,
      Category.assoc]
  comm_S1 := by
    rw [Bicategory.whiskerLeft_comp, Category.assoc, g.comm_S1, ← Category.assoc, f.comm_S1,
      Category.assoc]
  comm_0S := by
    rw [Bicategory.comp_whiskerRight, Category.assoc, g.comm_0S, ← Category.assoc, f.comm_0S,
      Category.assoc]
  comm_1S := by
    rw [Bicategory.comp_whiskerRight, Category.assoc, g.comm_1S, ← Category.assoc, f.comm_1S,
      Category.assoc]

end SimplexHom

/-- The category `M Simp N` of `(M,N)`-simplices (paper lines ~917-919). -/
instance {A₀ A₁ B₀ B₁ : V} (M : ob A₀ ⟶ ob A₁) (N : ob B₀ ⟶ ob B₁) :
    Category (Simplex M N) where
  Hom X Y := SimplexHom X Y
  id X := SimplexHom.id X
  comp f g := SimplexHom.comp f g
  id_comp f := by apply SimplexHom.ext <;> simp [SimplexHom.id, SimplexHom.comp]
  comp_id f := by apply SimplexHom.ext <;> simp [SimplexHom.id, SimplexHom.comp]
  assoc f g h := by apply SimplexHom.ext <;> simp [SimplexHom.comp]

end AlgDB.Double
