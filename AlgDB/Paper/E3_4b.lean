import AlgDB.Defs.Instance
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Example 3.4 (initiality of κ)

Paper, Example 3.4, paraphrased: y(1) = 𝒯(1, −) is the initial 𝒯-algebra for any algebraic theory 𝒯. It is called the algebra of constants and denoted κ := y(1).
(`ref/paper.txt`, lines 1772-1776)
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable (𝒯 : Type u) [SmallCategory 𝒯] [HasFiniteProducts 𝒯]

/-- `κ := y(1)` is initial in `𝒯-Alg`. -/
theorem kappa_isInitial : Nonempty (IsInitial ((yAlg 𝒯).obj (op (⊤_ 𝒯)))) := by
  have key : ∀ A : Alg 𝒯, Unique (((yAlg 𝒯).obj (op (⊤_ 𝒯))) ⟶ A) := by
    intro A
    haveI : PreservesFiniteProducts A.obj := A.property
    haveI : PreservesLimitsOfShape (Discrete (Fin 0)) A.obj :=
      PreservesFiniteProducts.preserves 0
    haveI : PreservesLimitsOfShape (Discrete PEmpty.{1}) A.obj :=
      preservesLimitsOfShape_of_equiv
        (Discrete.equivalence (Equiv.equivOfIsEmpty (Fin 0) PEmpty.{1})) A.obj
    haveI : PreservesLimit (Functor.empty.{0} 𝒯) A.obj :=
      PreservesLimitsOfShape.preservesLimit
    have hT : IsTerminal (A.obj.obj (⊤_ 𝒯)) :=
      IsTerminal.isTerminalObj A.obj _ terminalIsTerminal
    letI : Unique (A.obj.obj (⊤_ 𝒯)) := CategoryTheory.Limits.Types.isTerminalEquivUnique _ hT
    exact Equiv.unique
      (((IsAlg 𝒯).fullyFaithfulι.homEquiv).trans
        (coyonedaEquiv (F := A.obj) (X := ⊤_ 𝒯)))
  exact ⟨IsInitial.ofUnique _⟩

end AlgDB
