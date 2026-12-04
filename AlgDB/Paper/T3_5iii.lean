import AlgDB.Paper.X3_a
import Mathlib.CategoryTheory.Monad.Limits

/-!
# T3.5iii: `𝒯-Alg` has all colimits

Paper `ref/paper.txt` line 1778 (Theorem 3.5, third bullet): "𝒯-Alg has all colimits."
Proved via reflectivity (X3.a). No `[HasFiniteProducts 𝒯]` is assumed (holds for any small `𝒯`).
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable (𝒯 : Type u) [SmallCategory 𝒯]

/-- **Theorem 3.5 (third bullet).** `𝒯-Alg` has all small colimits. -/
theorem alg_hasColimits : HasColimits (Alg 𝒯) := by
  have := isRightAdjoint_algι 𝒯
  have : Reflective (IsAlg 𝒯).ι :=
    { L := (IsAlg 𝒯).ι.leftAdjoint, adj := Adjunction.ofIsRightAdjoint _ }
  exact hasColimits_of_reflective (IsAlg 𝒯).ι

end AlgDB
