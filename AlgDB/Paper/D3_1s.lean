import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# D3.1s: strict (multisorted) algebraic theories and the category ATh

Paper `ref/paper.txt` line 1757 (Definition 3.1), summary: an algebraic theory is a strict
cartesian monoidal category 𝒯 plus a set S_𝒯 of base sorts generating the object monoid freely.
ATh has these as objects; its morphisms 𝒯 → 𝒯' are the product-preserving functors mapping base
sorts to base sorts.

Formalisation: the objects of 𝒯 are literally `List Srt` (the free monoid on the sorts), with the
cartesian monoidal structure's tensor product equal to concatenation and the unit equal to `[]`
(propositionally, as in the paper; Mathlib's `tensorObj` is a structure field).
-/

universe u

namespace AlgDB

open CategoryTheory MonoidalCategory Limits CartesianMonoidalCategory

/-- A strict multisorted algebraic theory (paper Def 3.1). -/
structure ATheory where
  /-- base sorts `S_𝒯` -/
  Srt : Type u
  /-- the category `𝒯` with object set the free monoid `List Srt` -/
  [cat : SmallCategory (List Srt)]
  [cartesian : CartesianMonoidalCategory (List Srt)]
  /-- product of objects is concatenation -/
  tensor_eq : ∀ X Y : List Srt, X ⊗ Y = X ++ Y
  /-- the terminal object is the empty list -/
  unit_eq : 𝟙_ (List Srt) = []

attribute [instance] ATheory.cat ATheory.cartesian

/-- Morphisms of `ATh`: product preserving functors sending base sorts to base sorts. -/
structure ATheory.Hom (𝒯 𝒯' : ATheory.{u}) where
  /-- the functor -/
  F : List 𝒯.Srt ⥤ List 𝒯'.Srt
  [preserves : PreservesFiniteProducts F]
  /-- base sorts go to base sorts -/
  base : ∀ s : 𝒯.Srt, ∃ s' : 𝒯'.Srt, F.obj [s] = [s']

/-- The category `ATh` of algebraic theories (paper Def 3.1). -/
instance ATheory.category : Category.{u, u + 1} ATheory.{u} where
  Hom := ATheory.Hom
  id 𝒯 := { F := 𝟭 _, preserves := inferInstance, base := fun s => ⟨s, rfl⟩ }
  comp f g :=
    { F := f.F ⋙ g.F
      preserves := by
        haveI := f.preserves; haveI := g.preserves; infer_instance
      base := fun s => by
        obtain ⟨s', h⟩ := f.base s
        obtain ⟨s'', h'⟩ := g.base s'
        exact ⟨s'', by simp [h, h']⟩ }
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

end AlgDB
