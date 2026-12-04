import AlgDB.Defs.Instance
import AlgDB.Paper.E3_4b

/-!
# Warning 3.6

Paper, Warning 3.6, l.1788 (paraphrased; `ref/paper.txt`). The forgetful functor 𝒯-Alg → [𝒯, Set] need not
preserve colimits, so colimits in 𝒯-Alg are not computed pointwise.

Concretely: for every theory `𝒯` (small category with finite products) the inclusion does not
preserve the initial object (empty colimit), since `κ(1) = 𝒯(1,1)` is nonempty while the initial
functor in `[𝒯, Set]` is constantly empty.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable (𝒯 : Type u) [SmallCategory 𝒯] [HasFiniteProducts 𝒯]

/-- The inclusion `𝒯-Alg ⥤ [𝒯, Set]` does not preserve the empty colimit. -/
theorem inclusion_not_preservesInitial :
    ¬ PreservesColimit (Functor.empty.{0} (Alg 𝒯)) (IsAlg 𝒯).ι := by
  intro h
  obtain ⟨hκ⟩ := kappa_isInitial 𝒯
  have hI := IsInitial.isInitialObj (IsAlg 𝒯).ι _ hκ
  let E : 𝒯 ⥤ Type u := (Functor.const 𝒯).obj PEmpty
  have f := hI.to E
  exact PEmpty.elim ((f.app (⊤_ 𝒯)) (𝟙 (⊤_ 𝒯)))

end AlgDB
