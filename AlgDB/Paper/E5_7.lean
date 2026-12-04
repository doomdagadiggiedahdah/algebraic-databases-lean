import AlgDB.Tests.Examples

/-!
# Example 5.7: the unit schema is presented by one vertex, no edges, no attributes

Paper, Example 5.7, summary: the unit schema U = ({∗}, κ) (Example 5.4) is presented by a one-vertex edgeless graph, an empty profunctor signature and no equations. It has no attributes; its observables are ground terms ∅ ⊢ c : τ, i.e. constants c ∈ κ(τ) = Type(1, τ).
(`ref/paper.txt`, lines 2567-2570)

Semantic stand-in (`AlgDB/Tests/Presented.lean`): the presentation with entity category
`Discrete PUnit` and no attributes. Its space of observations is a point, so observables of
type `τ` are the constants, i.e. elements of `τ`. (There are no tables; the CQL oracle has nothing
to count here.)
-/

namespace AlgDB.Paper.E5_7

open CategoryTheory Opposite AlgDB.Tests

/-- The presentation of `U`: one vertex, no attributes, no equations. -/
def U : Pres (Discrete PUnit) where
  Att _ := PEmpty
  srt a := a.elim
  Q _ _ := True

/-- **Example 5.7**: the observation space is a point, so `U_o(∗, τ) ≃ Type(1, τ) ≃ τ`. -/
theorem unit_presented :
    Nonempty (Unique (U.V.obj ⟨⟨⟩⟩)) ∧
      ∀ t : Code, Nonempty ((U.schema.O.obj (op ⟨⟨⟩⟩)).obj t ≃ t.denote) := by
  let u : Unique (U.V.obj ⟨⟨⟩⟩) :=
    { default := ⟨fun _ _ a => a.elim, fun _ _ => trivial⟩
      uniq := fun w => Subtype.ext (funext fun _ => funext fun _ => funext fun a => a.elim) }
  refine ⟨⟨u⟩, fun t => ⟨?_⟩⟩
  exact
    { toFun := fun f => f.hom u.default
      invFun := fun x => TypeCat.ofHom fun _ => x
      left_inv := fun f => by
        apply ConcreteCategory.hom_ext; intro w
        have : w = u.default := u.uniq w
        subst this; rfl
      right_inv := fun x => rfl }

end AlgDB.Paper.E5_7
