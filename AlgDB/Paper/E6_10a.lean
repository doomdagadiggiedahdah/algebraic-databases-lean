import AlgDB.Defs.Schema

/-!
# E6.10a: the empty schema is initial

Paper `ref/paper.txt` line 3025 (Example 6.10): the initial schema ∅ is the one whose entity
category is empty.
Maps are `SchemaMapping`s. Initiality: for every `S` there is exactly one mapping `∅ → S`.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable (𝒯 : Type u) [SmallCategory 𝒯]

/-- The schema with empty entity category. -/
def emptySchema : Schema 𝒯 where
  E := Discrete PEmpty
  O :=
    { obj := fun c => PEmpty.elim c.unop.as
      map := fun {c} => PEmpty.elim c.unop.as
      map_id := fun c => PEmpty.elim c.unop.as
      map_comp := fun {c} => PEmpty.elim c.unop.as }
  alg := fun c => PEmpty.elim c.unop.as

variable {𝒯}

/-- The empty schema is initial: exactly one schema mapping `∅ → S` for each `S`. -/
theorem emptySchema_initial (S : Schema 𝒯) :
    Nonempty (Unique (SchemaMapping (emptySchema 𝒯) S)) := by
  let d : SchemaMapping (emptySchema 𝒯) S :=
    { E := Discrete.functor fun x => PEmpty.elim x
      O := { app := fun c => PEmpty.elim c.unop.as
             naturality := fun {c} => PEmpty.elim c.unop.as } }
  refine ⟨⟨⟨d⟩, fun f => ?_⟩⟩
  obtain ⟨E, O⟩ := f
  have hE : E = d.E := CategoryTheory.Functor.ext (fun x => PEmpty.elim x.as) (fun x => PEmpty.elim x.as)
  subst hE
  have hO : O = d.O := NatTrans.ext (funext fun c => PEmpty.elim c.unop.as)
  subst hO
  rfl

end AlgDB
