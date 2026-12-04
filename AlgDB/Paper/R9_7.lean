import AlgDB.Paper.C6_8
import AlgDB.Paper.R6_11a

/-!
# R9.7: domain independence (semantic form)

Paper `ref/paper.txt` line 5720 (Remark 9.7), summary: to make `Γ_Q(J)` finite for finite `J`,
require that `Q_f` mention only entities, no types. This also gives domain independence of the
query: no type's elements need enumerating to evaluate it.

Semantic form (blueprint row R9.7): the rows of `Γ_Q(J)` are `S-Inst(F, J)` for the frozen
instance `F`. "Only entity variables" means `F` is a quotient (epimorphic image) of a finite
coproduct of *entity* representables `∐ᵢ y(ent cᵢ)`. Then `S-Inst(F, J)` is finite as soon as
the entity sets `J(ent cᵢ)` are finite; no type set `J(ty t)` needs to be finite.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S : Schema 𝒯}

attribute [local instance] instance_hasColimits

/-- **Remark 9.7 (semantic form).** If `F` is a quotient of a finite coproduct of entity
representables `y(ent cᵢ)`, then `S-Inst(F, J)` is finite whenever every `J(ent cᵢ)` is. -/
theorem finite_hom_of_entity_presentation {ι : Type u} [Finite ι] (c : ι → S.E)
    {F : Instance S} (p : ∐ (fun i => (yInst S).obj (op (.ent (c i)))) ⟶ F) [Epi p]
    (J : Instance S) (hJ : ∀ i, Finite (J.obj.obj (.ent (c i)))) : Finite (F ⟶ J) := by
  -- A map `F ⟶ J` is determined by the images of the generators `cᵢ`, i.e. by an element
  -- of the finite product `∏ᵢ J(ent cᵢ)`.
  have := hJ
  let φ : (F ⟶ J) → ∀ i, J.obj.obj (.ent (c i)) := fun f i =>
    coyonedaEquiv (F := J.obj) (X := .ent (c i))
      ((IsInstance S).ι.map (Sigma.ι (fun i => (yInst S).obj (op (.ent (c i)))) i ≫ p ≫ f))
  refine Finite.of_injective φ fun f g h => ?_
  rw [← cancel_epi p]
  refine Sigma.hom_ext _ _ fun i => ?_
  exact (IsInstance S).ι.map_injective (coyonedaEquiv.injective (congrFun h i))

end AlgDB
