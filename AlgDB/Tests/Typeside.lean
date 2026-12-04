import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# A concrete stand-in for the paper's typeside `Type` (Example 4.24)

DEVIATION: the paper's `Type` is *syntactic* (`Cxt` of a presentation with sorts Int, Str, Bool,
ring/monoid/Boolean-algebra operations and equations). We use its *semantic* counterpart: objects
are finite products of the sorts, morphisms are **all** functions between their denotations
(`ℤ`, `String`, `Bool`). This category `Ty` has genuine finite products (proved below, created
by the inclusion `ι : Ty ⥤ Type`), so the product condition on instances is not vacuous.
Every term-definable operation of Example 4.24 is a morphism of `Ty`, but `Ty` has many more.
-/

namespace AlgDB.Tests

open CategoryTheory Limits

/-- Product codes of the base sorts. -/
inductive Code
  | int | str | bool | unit
  | prod (a b : Code)

/-- Denotation of a code. -/
def Code.denote : Code → Type
  | .int => ℤ
  | .str => String
  | .bool => Bool
  | .unit => PUnit
  | .prod a b => a.denote × b.denote

/-- The semantic typeside: codes, with all functions between denotations as morphisms. -/
abbrev Ty := InducedCategory Type Code.denote

/-- The (fully faithful) inclusion of the typeside into `Type`. -/
abbrev ι : Ty ⥤ Type := inducedFunctor Code.denote

/-- `ι` creates binary products: the product code denotes the product of types. -/
noncomputable instance : CreatesLimitsOfShape (Discrete WalkingPair) ι where
  CreatesLimit {K} := createsLimitOfFullyFaithfulOfIso
    (Code.prod (K.obj ⟨.left⟩) (K.obj ⟨.right⟩))
    (Equiv.toIso <| Equiv.trans
      { toFun := fun p => ⟨fun | ⟨.left⟩ => p.1 | ⟨.right⟩ => p.2, by
          rintro ⟨j⟩ ⟨j'⟩ f
          obtain rfl : j = j' := Discrete.eq_of_hom f
          rw [Discrete.functor_map_id]; rfl⟩
        invFun := fun s => (s.1 ⟨.left⟩, s.1 ⟨.right⟩)
        left_inv := fun _ => rfl
        right_inv := fun s => Subtype.ext (funext fun | ⟨.left⟩ => rfl | ⟨.right⟩ => rfl) }
      (Types.limitEquivSections (K ⋙ ι)).symm)

/-- `ι` creates the terminal object: the unit code. -/
noncomputable instance : CreatesLimitsOfShape (Discrete.{0} PEmpty) ι where
  CreatesLimit {K} := createsLimitOfFullyFaithfulOfIso Code.unit
    (Equiv.toIso <| Equiv.trans
      { toFun := fun _ => ⟨fun j => j.as.elim, fun {j} => j.as.elim⟩
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext (funext fun j => j.as.elim) }
      (Types.limitEquivSections (K ⋙ ι)).symm)

instance : HasBinaryProducts Ty :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape ι
instance : HasTerminal Ty :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape ι
instance : HasFiniteProducts Ty := hasFiniteProducts_of_has_binary_and_terminal

instance : PreservesFiniteProducts ι := .of_preserves_binary_and_terminal ι

end AlgDB.Tests
