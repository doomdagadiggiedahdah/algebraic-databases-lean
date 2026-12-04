import AlgDB.Defs.Instance
import AlgDB.Paper.LocalReflective

/-!
# X3.a: `𝒯-Alg` is reflective in `[𝒯, Set]`

Paper `ref/paper.txt` line 1769 (Def 3.3: `𝒯-Alg` is the full subcategory of `[𝒯, Set]` on the
finite-product-preserving functors) and line 1778 (Theorem 3.5, third bullet: `𝒯-Alg` has all
colimits, cited to [2, Thm. 4.5]). The paper does not state reflectivity explicitly; it is the
standard fact behind Theorem 3.5(iii) (blueprint row X3.a, used by T3.5iii).

Formal form: the inclusion `(IsAlg 𝒯).ι : Alg 𝒯 ⥤ (𝒯 ⥤ Type u)` is a right adjoint. No
`[HasFiniteProducts 𝒯]` is assumed: the statement holds for every small `𝒯`.
-/

universe u

namespace AlgDB

open CategoryTheory

variable (𝒯 : Type u) [SmallCategory 𝒯]

/-- **X3.a.** The inclusion `𝒯-Alg ⥤ [𝒯, Set]` has a left adjoint, i.e. `𝒯-Alg` is a
reflective subcategory of `[𝒯, Set]` (paper Def 3.3, Theorem 3.5). -/
theorem isRightAdjoint_algι : (IsAlg 𝒯).ι.IsRightAdjoint := by
  have h : IsAlg 𝒯 = SendsToLimits (fpCone (𝟭 𝒯)) := by
    ext M
    rw [← preservesFiniteProducts_comp_iff, Functor.id_comp]
    rfl
  rw [h]
  exact isRightAdjoint_ι_sendsToLimits _

end AlgDB
