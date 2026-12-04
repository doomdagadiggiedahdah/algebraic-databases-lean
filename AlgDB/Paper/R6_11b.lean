import AlgDB.Paper.R6_11a
import AlgDB.Warmup.YonedaDense

/-!
# Remark 6.11 (second part): `y : S̃ᵒᵖ → S-Inst` is dense

Paper, Remark 6.11, l.3045-3047 (paraphrased; `ref/paper.txt`). Since the functor S-Inst → [S̃, Set]
is fully faithful, the embedding y : S̃ᵒᵖ → S-Inst is dense (see Remark 3.7). In particular, every
instance I ∈ S-Inst is canonically isomorphic to the coend ∫^{s∈S̃} I(s) · y(s).

Only the density claim is stated here; the coend formula is R6.11c.
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯] (S : Schema 𝒯)

/-- `y : S̃ᵒᵖ → S-Inst` is dense (paper Remark 6.11). -/
theorem yInst_isDense : (yInst S).IsDense := by
  haveI : (yInst S ⋙ (IsInstance S).ι).IsDense :=
    (inferInstance : (coyoneda (C := S.Collage)).IsDense)
  haveI : (yInst S ⋙ (IsInstance S).ι).IsDense := this
  exact AlgDB.Warmup.YonedaDense.isDense_of_comp_fullyFaithful (yInst S) (IsInstance S).ι

end AlgDB
