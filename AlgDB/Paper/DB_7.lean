import AlgDB.Paper.LB_6

/-!
# Definition B.7: strictification of a weak bimodule (DB.7)

`ref/paper.txt` lines 6263-6280:

Paper, Def B.7 (uses Proposition 8.24), paraphrased: for a weak bimodule M, its strictification M̃ is the strict bimodule with M̃_o := M_o, and M̃_r obtained from M_r by transporting it along α_M (precomposition with α_M⁻¹), so that M̃_r is the composite R_o ⟹ S-Inst(M_t, M_o) ⟹ S-Inst(y ∘ i_Tᵒᵖ, M_o) ≅ M_o(–, i_T).

Formalised through Lemma B.6 (`BimTriple`): replace `M_t` by `y ∘ i_Tᵒᵖ` (with `α = id`) and
transport `M_r` along `α`. That the result is strict is part of Lemma B.8 (LB.8), not stated here.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace BimTriple

variable {R S : Schema 𝒯}

/-- Replace `M_t` by `y ∘ i_Tᵒᵖ` and transport `M_r` along `α`. -/
def strictify (X : BimTriple R S) : BimTriple R S where
  Mo := X.Mo
  Mt := S.ιT.op ⋙ yInst S
  α := Iso.refl _
  Mr := fun e t o => X.α.hom.app (op t) ≫ X.Mr e t o
  hE := fun {e e'} f t o => by
    rw [X.hE f t o, Category.assoc]
  hT := fun e {t t'} g o => by
    rw [X.hT e g o, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (X.α.hom.naturality g.op).symm

end BimTriple

namespace Bimodule

variable {R S : Schema 𝒯}

/-- **Definition B.7.** The strictification of a weak bimodule. -/
def strictification (M : Bimodule R S) : Bimodule R S :=
  (BimTriple.ofBimodule.obj M).strictify.toBimodule

end Bimodule

end AlgDB
