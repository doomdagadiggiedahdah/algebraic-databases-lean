import AlgDB.Paper.P8_6

/-!
# Remark 8.8: `Λ_M ⊣ Γ_M` is a geometric realisation / nerve adjunction

Paper, Remark 8.8, l.4225-4229 (paraphrased; `ref/paper.txt`). The adjunction Λ_M ⊣ Γ_M is an instance of
the general geometric realisation/nerve adjunction Set^𝒮 ⇆ 𝒞 induced by a functor F : 𝒮 → 𝒞 into a
cocomplete category 𝒞 (see e.g. [20, pp. 244–245] or [26]). Here F is the functor M : R̃ᵒᵖ → S-Inst.
The conditions of Definition 8.3 ensure that the nerve lands in the full subcategory R-Inst ⊆ [R̃, Set].

Reading of the remark, formalised below:
* the realisation is `Λ_M = Lan_y M`, the left Kan extension of `M` along the Yoneda embedding
  `y : R̃ᵒᵖ ⥤ R-Inst` (paper (34)): `M.Lambda` with unit `M.lambdaUnit` (S8.5);
* the nerve of `F = M` is `J ↦ S-Inst(M(-), J) : R̃ ⥤ Set`, i.e. `yoneda ⋙ (whiskeringLeft).obj M.rightOp`
  (paper (37)); the remark's claim is that its values lie in `R-Inst`, and that `Γ_M` is this
  nerve corestricted to `R-Inst`;
* the adjunction is `Λ_M ⊣ Γ_M` (P8.6, `lambda_adj_gamma`).

Formalisation note: bimodules are the weak ones of DB.5 (the project's notion), so "the conditions
of Definition 8.3" are carried by the natural isomorphism `α` of `Bimodule`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace Bimodule

variable {R S : Schema 𝒯} (M : Bimodule R S)

/-- **Remark 8.8.** For a bimodule `M : R ⇸ S` (viewed as `F = M : R̃ᵒᵖ ⥤ S-Inst`):
1. the realisation `Λ_M` is the left Kan extension of `M` along the Yoneda embedding, with unit `M ⟶ Λ_M ∘ y`;
2. the nerve `J ↦ S-Inst(M(-), J)` lands in the full subcategory `R-Inst ⊆ [R̃, Set]` for every `J`;
3. `Λ_M ⊣ Γ_M` is an adjunction, and `Γ_M` is the nerve corestricted to `R-Inst`. -/
theorem remark_8_8 :
    M.Lambda.IsLeftKanExtension M.lambdaUnit ∧
    (∀ J : Instance S,
      IsInstance R ((yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj M.M.rightOp).obj J)) ∧
    Nonempty (M.Lambda ⊣ M.Gamma) ∧
    M.Gamma ⋙ (IsInstance R).ι = yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj M.M.rightOp :=
  ⟨M.lambda_isLeftKanExtension, fun J => M.isInstance_gammaFun J,
    lambda_adj_gamma M, rfl⟩

end Bimodule

end AlgDB
