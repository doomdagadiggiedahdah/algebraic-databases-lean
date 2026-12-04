import AlgDB.Paper.R6_11b

/-!
# Remark 6.11 (third part, R6.11c): `I ≅ ∫^{s∈S̃} I(s) · y(s)` in `S-Inst`

Paper, Remark 6.11, l.3045-3050 (paraphrased; `ref/paper.txt`). The embedding y : S̃ᵒᵖ → S-Inst is
dense (see Remark 3.7). In particular, every instance I ∈ S-Inst is canonically isomorphic to the
coend I ≅ ∫^{s∈S̃} I(s) · y(s).

Colimit form (R6.11c): the canonical cocone over `CostructuredArrow (yInst S) I`
(vertex `I`, leg at `(s, f : y s ⟶ I)` equal to `f`) is a colimit cocone in `S-Inst`. This is
the density of `y` at `I`, which is the coend formula written as a colimit over elements.
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯] (S : Schema 𝒯)

/-- **Remark 6.11 (canonical form).** Every instance `I` is the colimit of the canonical
diagram `CostructuredArrow (yInst S) I ⥤ S-Inst` of representables over `I`. -/
theorem instance_isColimit_canonical (I : Instance S) :
    Nonempty (IsColimit
      ((Functor.LeftExtension.mk (𝟭 (Instance S)) (yInst S).rightUnitor.inv).coconeAt I)) := by
  haveI := yInst_isDense S
  exact ⟨((yInst S).denseAtEquiv I) ((yInst S).denseAt I)⟩

end AlgDB
