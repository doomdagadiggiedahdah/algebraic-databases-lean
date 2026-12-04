import AlgDB.Paper.S8_25
import AlgDB.Paper.L8_18

/-!
# Proposition 8.26: data migration functors in terms of bimodules (S8.26)

Paper, Proposition 8.26, l.5050-5058 (paraphrased; `ref/paper.txt`). The fundamental data migration functors
can also be recovered from the structure of 𝔻ata, using Lemma 8.18 and (46). Viewing instances as bimodules
I : U ⇸ R and J : U ⇸ S, composing and exponentiating with the companions and conjoints of F : R → S gives
Σ_F(I) ≅ I ⊙ F̂, Δ_F(J) ≅ J ⊙ F̌ ≅ F̂ ▷ J and Π_F(I) ≅ F̌ ▷ I.

Formalisation, with the bimodule/instance identification `e` of S8.25 taken as a hypothesis
(`hΛ` is the `Λ` clause of S8.25, the only part used):
* `Σ_F(I) ≅ I ⊙ F̂` and `Δ_F(J) ≅ J ⊙ F̌` are stated below.
* **Not stated:** the two `▷` clauses `Δ_F(J) ≅ F̂ ▷ J` and `Π_F(I) ≅ F̌ ▷ I`.
  `▷` is the right closure, which is PA.4 (hard, not built; P8.16's formula is false, Erratum B.9).
  They are missing conjuncts, not weakened ones. Add them once PA.4 exists.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

/-- **8.26** (the `⊙` clauses). Given the equivalence `e : Bimod(U, S) ≌ S-Inst` of 8.25 and its
`Λ` clause `hΛ`, for every schema mapping `F : S → T`:
`Σ_F(I) ≅ I ⊙ F̂` and `Δ_F(J) ≅ J ⊙ F̌`. -/
theorem prop_8_26 [HasFiniteProducts 𝒯]
    (e : ∀ S : Schema 𝒯, Bimodule (unitSchema 𝒯) S ≌ Instance S)
    (hΛ : ∀ (S T : Schema 𝒯) (N : Bimodule S T) (J : Bimodule (unitSchema 𝒯) S),
      Nonempty ((e T).functor.obj (J.comp N) ≅ N.Lambda.obj ((e S).functor.obj J)))
    {S T : Schema 𝒯} (F : SchemaMapping S T) :
    (∀ I : Bimodule (unitSchema 𝒯) S,
      Nonempty ((Sigma F).obj ((e S).functor.obj I) ≅
        (e T).functor.obj (I.comp F.companion))) ∧
    (∀ J : Bimodule (unitSchema 𝒯) T,
      Nonempty ((delta F).obj ((e T).functor.obj J) ≅
        (e S).functor.obj (J.comp F.conjoint))) := by
  refine ⟨fun I => ?_, fun J => ?_⟩
  · obtain ⟨φ⟩ := SchemaMapping.lambda_companion F
    obtain ⟨ψ⟩ := hΛ S T F.companion I
    exact ⟨φ.symm.app _ ≪≫ ψ.symm⟩
  · obtain ⟨φ⟩ := SchemaMapping.lambda_conjoint F
    obtain ⟨ψ⟩ := hΛ T S F.conjoint J
    exact ⟨φ.symm.app _ ≪≫ ψ.symm⟩

end AlgDB
