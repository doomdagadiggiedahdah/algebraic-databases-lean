import AlgDB.Defs.Instance
import AlgDB.Paper.LocalReflective

/-!
# X6.a: `S-Inst` is reflective in `[Ŝ, Set]`

Paper `ref/paper.txt` line 2935 (Def 6.2: `S-Inst` is the full subcategory of `[Ŝ, Set]` on the
functors `I` whose type side `I ∘ i_T` preserves finite products) and line 3006 (Cor 6.8:
`S-Inst` has all small colimits). The paper does not state reflectivity explicitly; it is the
fact the pilot uses in place of Prop 6.6 to get Cor 6.8 and the left adjoint Σ_F of Prop 7.4
(blueprint row X6.a).

Formal form: the inclusion `(IsInstance S).ι : Instance S ⥤ (S.Collage ⥤ Type u)` is a right
adjoint.
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- **X6.a.** The inclusion `S-Inst ⥤ [Ŝ, Set]` has a left adjoint, i.e. `S-Inst` is a
reflective subcategory of `[Ŝ, Set]` (paper Def 6.2, Cor 6.8). -/
theorem isRightAdjoint_instanceι (S : Schema 𝒯) : (IsInstance S).ι.IsRightAdjoint := by
  have h : IsInstance S = SendsToLimits (fpCone S.ιT) := by
    ext I
    exact preservesFiniteProducts_comp_iff S.ιT I
  rw [h]
  exact isRightAdjoint_ι_sendsToLimits _

end AlgDB
