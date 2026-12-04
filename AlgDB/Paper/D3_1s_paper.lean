import AlgDB.Paper.D3_1s

/-!
# D3.1s (paper-faithful additions): strictness

Paper `ref/paper.txt` line 1757 (Definition 3.1): the monoidal structure of a theory 𝒯 is
cartesian and STRICT, and the objects of 𝒯 form a free monoid on the base sorts S_𝒯.
The locked `ATheory` only records `X ⊗ Y = X ++ Y` and `𝟙_ = []` on objects, not that the
associator and unitors are identities. `IsStrict` adds exactly that (as `eqToHom`s), and
`StrictATheory` is the paper's notion.
-/

universe u

namespace AlgDB

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace ATheory

variable (𝒯 : ATheory.{u})

theorem assoc_obj (X Y Z : List 𝒯.Srt) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) := by
  rw [𝒯.tensor_eq, 𝒯.tensor_eq, 𝒯.tensor_eq, 𝒯.tensor_eq, List.append_assoc]

theorem leftUnitor_obj (X : List 𝒯.Srt) : 𝟙_ (List 𝒯.Srt) ⊗ X = X := by
  rw [𝒯.tensor_eq, 𝒯.unit_eq, List.nil_append]

theorem rightUnitor_obj (X : List 𝒯.Srt) : X ⊗ 𝟙_ (List 𝒯.Srt) = X := by
  rw [𝒯.tensor_eq, 𝒯.unit_eq, List.append_nil]

/-- Strict monoidal: the associator and unitors are identities (`eqToHom`). -/
structure IsStrict : Prop where
  assoc : ∀ X Y Z, (α_ X Y Z).hom = eqToHom (𝒯.assoc_obj X Y Z)
  leftUnitor : ∀ X, (λ_ X).hom = eqToHom (𝒯.leftUnitor_obj X)
  rightUnitor : ∀ X, (ρ_ X).hom = eqToHom (𝒯.rightUnitor_obj X)

end ATheory

/-- A strict (multisorted) algebraic theory, as in paper Def 3.1. -/
structure StrictATheory extends ATheory.{u} where
  strict : toATheory.IsStrict

/-- In a strict theory the structural isomorphisms are identities once objects are identified. -/
theorem StrictATheory.assoc_hom_comp_inv (𝒯 : StrictATheory.{u}) (X Y Z : List 𝒯.Srt) :
    (α_ X Y Z).hom ≫ (α_ X Y Z).inv = 𝟙 _ ∧
      (α_ X Y Z).hom = eqToHom (𝒯.toATheory.assoc_obj X Y Z) :=
  ⟨(α_ X Y Z).hom_inv_id, 𝒯.strict.assoc X Y Z⟩

/-- Paper Def 3.1: `ATh` is the category of (strict) algebraic theories. Its objects are only
`StrictATheory`, and morphisms are the `ATheory` morphisms between the underlying theories
(full subcategory of `ATheory` on the strict ones).
`ATheory.category` is a generalising encoding; this is the paper's ATh. -/
def ATh_paper : Type (u + 1) := InducedCategory ATheory.{u} StrictATheory.toATheory

instance : Category.{u, u + 1} ATh_paper.{u} :=
  inferInstanceAs (Category (InducedCategory ATheory.{u} StrictATheory.toATheory))

/-- The inclusion `ATh_paper ⥤ ATheory` of strict theories into all theories. -/
def ATh_paper.inclusion : ATh_paper.{u} ⥤ ATheory.{u} :=
  inducedFunctor StrictATheory.toATheory

instance : ATh_paper.inclusion.{u}.Full :=
  inferInstanceAs (inducedFunctor StrictATheory.toATheory).Full

instance : ATh_paper.inclusion.{u}.Faithful :=
  inferInstanceAs (inducedFunctor StrictATheory.toATheory).Faithful

end AlgDB
