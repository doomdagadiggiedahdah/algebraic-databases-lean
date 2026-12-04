import AlgDB.Paper.D3_11
import AlgDB.Paper.LB_6

/-!
# P8.20 (definitions used in the statement): bimodules as tuples `(M_e, M_t, M_o, M_r)`

`ref/paper.txt` lines 4746-4760 (Prop 8.20, diagram (43)):

Proposition 8.20. A bimodule M : R ⇸ S is equivalent to a tuple (M_e, M_t, M_o, M_r), where M_e : R_e ⇸ S_e is a profunctor, M_t : R_e ⇸ Type is an algebraic profunctor, and M_o : M_e ⊗ S_o ⇒ M_t and M_r : R_o ⇒ M_t are profunctor morphisms.

Encoding (as in D3.11 / Lemma 3.9): a profunctor `R_e ⇸ S_e` is `R_eᵒᵖ ⥤ S_e ⥤ Set`; an
algebraic profunctor `R_e ⇸ Type` is `R_eᵒᵖ ⥤ 𝒯-Alg`; `S_o` as an algebraic profunctor is
`S.OAlg : S_eᵒᵖ ⥤ 𝒯-Alg`; `M_e ⊗ S_o` is `leftTensor` (D3.11).

Morphisms of tuples are pairs `(θ_e, θ_t)` satisfying the two equations of (45) (paper P8.22,
restricted to globular 2-cells): `θ_t ∘ M_o = M'_o ∘ (θ_e ⊗ S_o)` and `θ_t ∘ M_r = M'_r`.
The paper's 8.20 gives the equivalence without spelling out the morphisms; these are the ones forced by
the equivalence (a bimodule morphism restricted to the four components).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- `S_o : S_e ⇸ Type` as an algebraic profunctor `S_eᵒᵖ ⥤ 𝒯-Alg` (Lemma 3.9). -/
def Schema.OAlg (S : Schema 𝒯) : S.Eᵒᵖ ⥤ Alg 𝒯 := (IsAlg 𝒯).lift S.O S.alg

/-- `θ ⊗ N : M₁ ⊗ N ⟶ M₂ ⊗ N`, functoriality of the left tensor in its first argument. -/
noncomputable def leftTensorMapL {𝒞 𝒟 : Type u} [SmallCategory 𝒞] [SmallCategory 𝒟]
    {M₁ M₂ : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u} (θ : M₁ ⟶ M₂) (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) :
    leftTensor M₁ N ⟶ leftTensor M₂ N :=
  Functor.whiskerRight θ (lambdaTimes N)

/-- The tuple `(M_e, M_t, M_o, M_r)` of Proposition 8.20. -/
structure BimTuple (R S : Schema 𝒯) where
  /-- `M_e : R_e ⇸ S_e` -/
  Me : R.Eᵒᵖ ⥤ S.E ⥤ Type u
  /-- `M_t : R_e ⇸ Type`, algebraic -/
  Mt : R.Eᵒᵖ ⥤ Alg 𝒯
  /-- `M_o : M_e ⊗ S_o ⇒ M_t` -/
  Mo : leftTensor Me S.OAlg ⟶ Mt
  /-- `M_r : R_o ⇒ M_t` -/
  Mr : R.O ⟶ Mt ⋙ (IsAlg 𝒯).ι

namespace BimTuple

variable {R S : Schema 𝒯}

/-- A morphism of tuples `(θ_e, θ_t)` satisfying the two equations (45). -/
@[ext]
structure Hom (X Y : BimTuple R S) where
  θe : X.Me ⟶ Y.Me
  θt : X.Mt ⟶ Y.Mt
  commo : X.Mo ≫ θt = leftTensorMapL θe S.OAlg ≫ Y.Mo
  commr : X.Mr ≫ Functor.whiskerRight θt (IsAlg 𝒯).ι = Y.Mr

noncomputable instance : Category (BimTuple R S) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, by
    simp only [leftTensorMapL, Functor.whiskerRight_id', Category.comp_id]
    exact (Category.id_comp _).symm, by
    rw [Functor.whiskerRight_id', Category.comp_id]⟩
  comp f g := ⟨f.θe ≫ g.θe, f.θt ≫ g.θt, by
      rw [← Category.assoc, f.commo, Category.assoc, g.commo, ← Category.assoc]
      congr 1
      exact (Functor.whiskerRight_comp _ _ _).symm,
    by rw [Functor.whiskerRight_comp, ← Category.assoc, f.commr, g.commr]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The `M_e` component. -/
def projMe : BimTuple R S ⥤ (R.Eᵒᵖ ⥤ S.E ⥤ Type u) where
  obj X := X.Me
  map f := f.θe

/-- The `M_t` component. -/
def projMt : BimTuple R S ⥤ (R.Eᵒᵖ ⥤ Alg 𝒯) where
  obj X := X.Mt
  map f := f.θt

end BimTuple

end AlgDB
