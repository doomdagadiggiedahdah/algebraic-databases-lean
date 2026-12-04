import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# P8.20, generic step: transporting `StructuredArrow` along an equivalence (sub-lemma)
-/

namespace AlgDB

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- **Sub-lemma P8_20_arrow (easy).** If `e : C ≌ D` and `e.functor ⋙ Q ≅ P`, then
`StructuredArrow A P ≌ StructuredArrow A Q`, over `e`. Mathlib: `StructuredArrow.mapNatIso`,
`StructuredArrow.pre` with instance `StructuredArrow.isEquivalence_pre`. -/
theorem structuredArrow_transport {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {X : Type u₃} [Category.{v₃} X] (A : X) {P : C ⥤ X} {Q : D ⥤ X}
    (e : C ≌ D) (h : e.functor ⋙ Q ≅ P) :
    ∃ e' : StructuredArrow A P ≌ StructuredArrow A Q,
      Nonempty (e'.functor ⋙ StructuredArrow.proj A Q ≅ StructuredArrow.proj A P ⋙ e.functor) := by
  haveI : (StructuredArrow.pre A e.functor Q).IsEquivalence := inferInstance
  refine ⟨(StructuredArrow.mapNatIso h.symm).trans (StructuredArrow.pre A e.functor Q).asEquivalence,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun f => ?_)⟩⟩
  simp

end AlgDB
