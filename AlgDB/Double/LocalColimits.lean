import AlgDB.Double.Basic
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Local colimits of a double category (phase 2, item 2.13)

Paper `ref/paper.txt`, D2.13 (lines 692-699), summary: for a small category ℐ, a double
category 𝔻 has local colimits of shape ℐ when every hom-category H(𝔻)(A, B) has ℐ-shaped
colimits and horizontal composition on either side preserves them:
L ⊙ (colim M_i) ≅ colim (L ⊙ M_i) and (colim M_i) ⊙ N ≅ colim (M_i ⊙ N). "Local colimits"
means this holds for every small ℐ.

Encoding:
* "preserved" is `PreservesColimitsOfShape`: the canonical comparison map is an iso
  (extract it with `Limits.preservesColimitIso`).
* `L ⊙ M` is `L ≫ M` (diagrammatic), so `L ⊙ -` is `Bicategory.precomp C L` and
  `- ⊙ N` is `Bicategory.postcomp A N`.
* Objects are those of the form `ob A` (objects of 𝔻), as in the paper.
* "Small" is relative to the 2-cell universe `w₂` of `H`: `J : Type w₂`, `Category.{w₂} J`,
  matching the hom-categories, which are `Category.{w₂, v₂}`.
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory Limits PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

variable (V H) in
/-- **Definition 2.13.** `𝔻` has local colimits of shape `J`: every hom-category
`H(𝔻)(A, B)` has colimits of shape `J`, preserved by `L ⊙ -` and `- ⊙ N`. -/
def HasLocalColimitsOfShape (J : Type w₂) [Category.{w₂} J] : Prop :=
  (∀ A B : V, HasColimitsOfShape J (ob A ⟶ ob B)) ∧
  (∀ (A B C : V) (L : ob A ⟶ ob B),
    PreservesColimitsOfShape J (Bicategory.precomp (ob C) L)) ∧
  (∀ (A B C : V) (N : ob B ⟶ ob C),
    PreservesColimitsOfShape J (Bicategory.postcomp (ob A) N))

variable (V H) in
/-- **Definition 2.13.** `𝔻` has local colimits: local colimits of every small shape. -/
def HasLocalColimits : Prop :=
  ∀ (J : Type w₂) [Category.{w₂} J], HasLocalColimitsOfShape.{w} V H J

variable (V H) in
/-- Sanity: local colimits of shape `J` give colimits of shape `J` in each hom-category. -/
theorem HasLocalColimitsOfShape.hasColimitsOfShape {J : Type w₂} [Category.{w₂} J]
    (h : HasLocalColimitsOfShape.{w} V H J) (A B : V) : HasColimitsOfShape J (ob A ⟶ ob B) :=
  h.1 A B

end AlgDB.Double
