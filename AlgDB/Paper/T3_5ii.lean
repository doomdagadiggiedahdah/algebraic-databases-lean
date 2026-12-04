import AlgDB.Defs.Instance
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape

/-!
# Theorem 3.5 (ii)

Paper, Theorem 3.5, l.1781 (paraphrased; `ref/paper.txt`). Sifted colimits in [𝒯, Set] of 𝒯-algebras stay 𝒯-algebras, for any algebraic theory 𝒯
([2, Prop. 2.5]).
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable (𝒯 : Type u) [SmallCategory 𝒯]

/-- `𝒯-Alg` is closed in `[𝒯, Set]` under colimits of any small sifted shape. -/
theorem isAlg_isClosedUnderColimitsOfShape_of_isSifted
    (J : Type u) [SmallCategory J] [IsSifted J] :
    (IsAlg 𝒯).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun X ⟨h⟩ => ?_⟩
  let F : 𝒯 ⥤ (J ⥤ Type u) := h.diag.flip
  have hF : PreservesFiniteProducts F := ⟨fun n =>
    preservesLimitsOfShape_of_evaluation F _ fun j =>
      (show PreservesFiniteProducts (h.diag.obj j) from h.prop_diag_obj j).preserves n⟩
  have : PreservesFiniteProducts (F ⋙ colim) := inferInstance
  let e : X ≅ F ⋙ colim :=
    (h.isColimit.coconePointUniqueUpToIso (colimit.isColimit _)) ≪≫
      NatIso.ofComponents (fun t => colimitObjIsoColimitCompEvaluation h.diag t) (by
        intro t t' f
        ext j
        simp [F]
        rfl)
  exact preservesFiniteProducts_of_iso e.symm
end AlgDB
