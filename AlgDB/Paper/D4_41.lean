import AlgDB.Paper.D4_36
import AlgDB.Paper.D4_40
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient

/-!
# Definition 4.41 (category presentations)

Paper, Def 4.41, paraphrased: a category presentation is a pair (G, E), where G is a graph and E is a set of unary equations over G. The category presented by (G, E), written Fr(G)/E, is the full subcategory of Cxt_G/E spanned by the singleton contexts.
(`ref/paper.txt`, lines 2326-2328)

Two versions:
* `CatPresentation` / `CatPresentation.Presented` is the Mathlib-native project definition:
  `E` is a relation on paths and `Fr(G)/E := Quotient E` over `Paths G` (Mathlib takes the
  congruence closure). This is the one later rows should use.
* `CatPresentationSyn` / `CatPresentationSyn.Presented` is the paper's literal definition, the
  full subcategory of `Cxt_G/E` on singleton contexts. Comparing the two is P4.38 + quotient.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

/-- A category presentation `(G, E)`, Mathlib-native: `E` relates parallel paths of `G`. -/
structure CatPresentation where
  /-- nodes of the graph -/
  V : Type u
  /-- edges of the graph -/
  [quiver : Quiver.{u} V]
  /-- the equations, as a relation on parallel paths -/
  rel : HomRel (Paths V)

attribute [instance] CatPresentation.quiver

/-- The category `Fr(G)/E` presented by `(G, E)` (Mathlib-native). -/
abbrev CatPresentation.Presented (P : CatPresentation.{u}) : Type u :=
  CategoryTheory.Quotient P.rel

/-- The equations of `E` hold in `Fr(G)/E`. -/
theorem CatPresentation.map_eq_of_rel (P : CatPresentation.{u}) {a b : Paths P.V}
    {p q : a ⟶ b} (h : P.rel p q) :
    (Quotient.functor P.rel).map p = (Quotient.functor P.rel).map q := by
  -- hint: `Quotient.sound _ h`
  exact CategoryTheory.Quotient.sound P.rel h

/-- A category presentation `(G, E)` as in the paper: `E` a unary set of equations over the
unary signature of `G`. -/
structure CatPresentationSyn where
  /-- nodes of the graph -/
  V : Type u
  /-- edges of the graph -/
  [quiver : Quiver.{u} V]
  /-- the equations over the unary signature `G` -/
  eqns : Set (Equation (Signature.ofQuiver V))
  /-- the equations are unary (Def 4.40) -/
  unary : Equation.SetIsUnary eqns

attribute [instance] CatPresentationSyn.quiver

/-- The paper's `Fr(G)/E`: the full subcategory of `Cxt_G/E` on singleton contexts. -/
abbrev CatPresentationSyn.Presented (P : CatPresentationSyn.{u}) : Type u :=
  ObjectProperty.FullSubcategory (C := CxtE P.eqns) fun Γ => ∃ a, Γ.as.ctx = [a]

end AlgDB.Syntax
