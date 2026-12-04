import AlgDB.Paper.R4_21b
import AlgDB.Paper.D4_20_paper

namespace AlgDB.Syntax

open CategoryTheory

/-- Paper Erratum B.1 (`ref/paper.txt` l.6165-6168): `Cxt : APr ⥤ ATheory` is not faithful. -/
theorem cxtFunctorATh_not_faithful : ¬ (AlgDB.Syntax.cxtFunctorATh.{0}).Faithful := by
  intro hf
  have key : cxtMapL R4_21b.F = cxtMapL R4_21b.G := by
    have h := R4_21b.cxtMap_F_eq_G
    refine CategoryTheory.Functor.hext (fun X => rfl) (fun X Y f => ?_)
    show HEq ((cxtMap R4_21b.F).map f) ((cxtMap R4_21b.G).map f)
    rw [h]
  have h2 : cxtFunctorATh.map R4_21b.F = cxtFunctorATh.map R4_21b.G :=
    atHom_ext key
  exact R4_21b.F_ne_G (hf.map_injective h2)

end AlgDB.Syntax
