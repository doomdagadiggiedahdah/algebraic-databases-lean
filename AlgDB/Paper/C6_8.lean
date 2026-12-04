import AlgDB.Paper.P7_4
import Mathlib.CategoryTheory.Monad.Limits

/-!
# C6.8: `S-Inst` has all small colimits

Paper `ref/paper.txt` line 3006 (Cor 6.8): S-Inst is cocomplete for every schema S. The paper
derives this from Prop 6.6 and Thm 3.5; we use reflectivity (X6.a) instead.
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- **Corollary 6.8.** `S-Inst` has all small colimits. -/
theorem instance_hasColimits (S : Schema 𝒯) : HasColimits (Instance S) := by
  have : Reflective (IsInstance S).ι := { L := instReflector S, adj := instReflectorAdj S }
  exact hasColimits_of_reflective (IsInstance S).ι

end AlgDB
