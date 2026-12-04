import AlgDB.Double.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Non-vacuity check for `PseudoDoubleCat`: commutative squares in a category

For a category `C`, the double category `Sq(C)` has vertical and horizontal arrows the morphisms
of `C` (the horizontal bicategory is `LocallyDiscrete C`), and a unique cell
```
A --M--> B
f        g
C --N--> D
```
exactly when the square commutes, `M ≫ g = f ≫ N`. Every law holds by proof irrelevance.
-/

universe v u

namespace AlgDB.Double

open CategoryTheory Bicategory

variable (C : Type u) [Category.{v} C]

/-- The double category of commutative squares in `C`. -/
instance squares : PseudoDoubleCat.{0} C (LocallyDiscrete C) where
  ob A := ⟨A⟩
  Cell f g M N := PLift (M.as ≫ g = f ≫ N.as)
  vid M := ⟨by simp⟩
  vcomp θ θ' := ⟨by
    rw [← Category.assoc, θ.down, Category.assoc, θ'.down, Category.assoc]⟩
  globular :=
    { toFun := fun p => ⟨by simpa using p.down⟩
      invFun := fun h => ⟨by simp [LocallyDiscrete.eq_of_hom h]⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  hU f := ⟨by simp⟩
  hcomp θ φ := ⟨by
    simp only [LocallyDiscrete.comp_as, Category.assoc, φ.down]
    rw [← Category.assoc, θ.down, Category.assoc]⟩
  vid_vcomp _ := Subsingleton.elim _ _
  vcomp_vid _ := Subsingleton.elim _ _
  vcomp_assoc _ _ _ := Subsingleton.elim _ _
  globular_vid _ := Subsingleton.elim _ _
  globular_vcomp _ _ := Subsingleton.elim _ _
  globular_hcomp _ _ := Subsingleton.elim _ _
  hU_id _ := Subsingleton.elim _ _
  hU_comp _ _ := Subsingleton.elim _ _
  hcomp_vid _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _

/-- The cells of `Sq(C)` really are the commutative squares (so the structure is not vacuous:
e.g. in `Type`, non-commuting squares have no cell). -/
theorem squares_cell_iff {A B C' D : C} (f : A ⟶ C') (g : B ⟶ D)
    (M : (⟨A⟩ : LocallyDiscrete C) ⟶ ⟨B⟩) (N : (⟨C'⟩ : LocallyDiscrete C) ⟶ ⟨D⟩) :
    Nonempty (PseudoDoubleCat.Cell (V := C) f g M N) ↔ M.as ≫ g = f ≫ N.as :=
  ⟨fun ⟨p⟩ => p.down, fun h => ⟨⟨h⟩⟩⟩

end AlgDB.Double
