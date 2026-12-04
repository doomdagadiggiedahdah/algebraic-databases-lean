import AlgDB.Defs.Schema

/-!
# D3.10: algebraic profunctors

Paper `ref/paper.txt` line 1822 (Definition 3.10): a profunctor meeting any one of the equivalent
conditions of Lemma 3.9 is called algebraic (it "preserves products on the right"); the category
Prof× is then defined as a full subcategory of a pullback.

Here the predicate is `IsAlgebraicProfunctor` (first bullet of Lemma 3.9: each `M(c, -)` is a
`𝒯`-algebra); it is exactly the field `Schema.alg`, so schemas' observables are algebraic by
construction. DEVIATION: the category `Prof×` is not built; the blueprint marks it as only used to
state functoriality of ⊗ (not needed for any later item).
-/

universe u v

namespace AlgDB

open CategoryTheory Limits

variable {𝒞 : Type v} [Category.{u} 𝒞] {𝒯 : Type u} [SmallCategory 𝒯]

/-- A profunctor `M : 𝒞 ⇸ 𝒯`, as `𝒞ᵒᵖ ⥤ 𝒯 ⥤ Set`, is algebraic if it preserves finite products
on the right. -/
def IsAlgebraicProfunctor (M : 𝒞ᵒᵖ ⥤ 𝒯 ⥤ Type u) : Prop :=
  ∀ c, PreservesFiniteProducts (M.obj c)

/-- The observables profunctor of a schema is algebraic. -/
theorem Schema.isAlgebraicProfunctor_O (S : Schema 𝒯) : IsAlgebraicProfunctor S.O :=
  S.alg

end AlgDB
