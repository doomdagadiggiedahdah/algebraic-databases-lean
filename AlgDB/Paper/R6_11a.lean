import AlgDB.Defs.Instance

/-!
# Remark 6.11 (first part): representables are instances; `y : S̃ᵒᵖ → S-Inst` is fully faithful

Paper, Remark 6.11, l.3034-3038 (paraphrased; `ref/paper.txt`). For any schema S, the Yoneda
embedding y : S̃ᵒᵖ → [S̃, Set] preserves products, so it factors through the forgetful functor
S-Inst → [S̃, Set]. The resulting factor S̃ᵒᵖ → S-Inst, also written y, is fully faithful. In particular,
each object s of S̃ gives a representable functor y(s) : S̃ → Set, y(s)(x) = S̃(s, x), which is an
instance: the S-instance represented by s.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] (S : Schema 𝒯)

/-- Representables `S̃(s, –)` are `S`-instances (paper Remark 6.11). -/
theorem isInstance_coyoneda (s : S.Collageᵒᵖ) : IsInstance S (coyoneda.obj s) := by
  obtain ⟨x⟩ := s
  cases x with
  | ent c => exact S.alg (Opposite.op c)
  | ty t => exact (inferInstance : PreservesFiniteProducts (coyoneda.obj (Opposite.op t)))

/-- The Yoneda embedding `y : S̃ᵒᵖ ⥤ S-Inst` (paper Remark 6.11). -/
def yInst : S.Collageᵒᵖ ⥤ Instance S :=
  (IsInstance S).lift coyoneda (isInstance_coyoneda S)

/-- `y : S̃ᵒᵖ → S-Inst` is fully faithful (paper Remark 6.11). -/
theorem yInst_fullyFaithful : Nonempty (yInst S).FullyFaithful :=
  ⟨Functor.FullyFaithful.ofCompFaithful (G := (IsInstance S).ι)
    (Coyoneda.fullyFaithful (C := S.Collage))⟩

end AlgDB
