import AlgDB.Defs.Instance
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Example 5.4 (algebras as one-entity schemas; the unit schema `U`)

Paper, Example 5.4, paraphrased: any Type-algebra X : Type → Set can be regarded as a schema ({∗}, X) whose entity category is terminal. In particular, the initial Type-algebra κ can be viewed as a schema U = ({∗}, κ), called the unit schema.
(`ref/paper.txt`, lines 2511-2513)

`{∗}` is `Discrete PUnit` (a terminal category in `Type u`); the profunctor is constant at `X`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- The schema `({∗}, X)` of a `𝒯`-algebra `X`. -/
def Schema.ofAlg (X : Alg 𝒯) : Schema 𝒯 where
  E := Discrete PUnit.{u + 1}
  O := (Functor.const _).obj X.obj
  alg _ := X.property

variable (𝒯) in
/-- The unit schema `U = ({∗}, κ)`, with `κ = y(1)` the initial algebra. -/
noncomputable def unitSchema [HasFiniteProducts 𝒯] : Schema 𝒯 :=
  Schema.ofAlg ((yAlg 𝒯).obj (op (⊤_ 𝒯)))

/-- **Example 5.4**: the entity category of `({∗}, X)` is terminal (one object, one arrow
between any two objects), its observables are `X` at every entity, and for the unit schema
that algebra is `κ = 𝒯(1, -)`. -/
theorem E5_4 [HasFiniteProducts 𝒯] (X : Alg 𝒯) :
    (Nonempty (Unique (Schema.ofAlg X).E) ∧
      ∀ a b : (Schema.ofAlg X).E, Nonempty (Unique (a ⟶ b))) ∧
    (∀ c, (Schema.ofAlg X).O.obj c = X.obj) ∧
    (∀ c, (unitSchema 𝒯).O.obj c = coyoneda.obj (op (⊤_ 𝒯))) := by
  refine ⟨⟨⟨⟨⟨Discrete.mk PUnit.unit⟩, fun a => ?_⟩⟩, fun a b => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · exact Discrete.ext (Subsingleton.elim _ _)
  · have : Inhabited (a ⟶ b) := ⟨⟨Subsingleton.elim _ _⟩⟩
    have : Subsingleton (a ⟶ b) := Discrete.instSubsingletonDiscreteHom (α := PUnit.{u + 1}) a b
    exact ⟨Unique.mk' _⟩

end AlgDB
