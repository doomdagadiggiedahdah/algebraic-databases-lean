import AlgDB.Pres.Schema_R6_7
import AlgDB.Pres.Schema_R6_7_es

/-!
# R6_7 closure: Remark 6.7 assembled sorry-free

`R6_7_paper_closed` is Remark 6.7 (the single declaration for that row), proved
from `R6_7_faithful`, `R6_7_full` (Schema_R6_7.lean) and `R6_7_essSurj''` (Schema_R6_7_es.lean).
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

namespace SchemaPres

variable {S : Signature.{u}} (ES : Set (Equation S)) (P : SchemaPres S)

/-- (b) Remark 6.7: `S`-instances are `Cxt_Ξ̃/Etot`-algebras, via restriction along the collage. -/
theorem R6_7_paper_closed : ∃ e : Alg (CxtE (P.Etot ES)) ≌ Instance (P.schema ES),
    ∀ A : Alg (CxtE (P.Etot ES)), Nonempty ((e.functor.obj A).obj ≅ P.collageIncl ES ⋙ A.obj) := by
  have := P.R6_7_faithful ES
  have := P.R6_7_full ES
  have := P.R6_7_essSurj'' ES
  have : (P.R6_7_restr ES).IsEquivalence := {}
  exact ⟨(P.R6_7_restr ES).asEquivalence, fun A => ⟨Iso.refl _⟩⟩

end SchemaPres

end AlgDB.Syntax
