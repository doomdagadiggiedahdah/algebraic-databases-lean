import AlgDB.Paper.P4_22

/-!
# [PRES] models of a presentation as algebras

* `Interp.descend M hM : Cxt_Σ/E ⥤ Set` : a model of `(Σ, E)` (P4.22) as a functor on the theory,
  and it is a `Cxt_Σ/E`-algebra. Used to compare presented schemas with semantic twins.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits

variable {S : Signature.{u}}

/-- A model of `(Σ, E)` (an interpretation satisfying `E`, P4.22) as a functor on `Cxt_Σ/E`. -/
def Interp.descend (M : Interp S) {E : Set (Equation S)} (hM : M.Sat E) : CxtE E ⥤ Type u :=
  CategoryTheory.Quotient.lift (homRel E) M.toFunctor
    (fun _ _ σ τ h => (Interp.sat_iff_descends M E).1 hM σ τ h)

/-- The descended model preserves finite products, so it is a `Cxt_Σ/E`-algebra. -/
theorem Interp.descend_preservesFiniteProducts (M : Interp S) {E : Set (Equation S)}
    (hM : M.Sat E) : PreservesFiniteProducts (M.descend hM) := by
  have := M.toFunctor_preservesFiniteProducts
  exact _root_.AlgDB.Syntax.descend_preservesFiniteProducts E _
    (preservesFiniteProducts_of_iso (Quotient.lift.isLift (homRel E) M.toFunctor
      (fun _ _ σ τ h => (Interp.sat_iff_descends M E).1 hM σ τ h)).symm)

end AlgDB.Syntax
