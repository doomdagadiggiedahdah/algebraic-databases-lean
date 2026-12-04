import AlgDB.Paper.P8_6
import AlgDB.Paper.R6_11b
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Functor.KanExtension.Dense

/-!
# Lemma 8.7: properties of `Λ`

`ref/paper.txt` lines 4204-4224:

Lemma 8.7, three facts about Λ. (1) Λ_y ≅ id_{S-Inst} for every schema S. (2) For a bimodule M : R̃ᵒᵖ → S-Inst and a left adjoint L : S-Inst → T-Inst, Λ_{L∘M} ≅ L ∘ Λ_M. (3) For bimodules M : R ⇸ S, N : S ⇸ T, Λ_{Λ_N ∘ M} ≅ Λ_N ∘ Λ_M.

Formalisation (weak bimodules, DB.5). In (2), `L ∘ M` must again be a bimodule for `Λ_{L∘M}` to
be our `Lambda`; so `L` comes with a type-preservation iso `β : L ∘ y ∘ i_Tᵒᵖ ≅ y ∘ i_Tᵒᵖ`
(`postcomp`). In (3), `Λ_N ∘ M` is the bimodule composite `M ⊙ N` of Def 8.13 (`comp`), whose
type iso uses `Λ_N ∘ y ≅ N` (S8.5) and `α_N`. `Λ_N ∘ Λ_M` (apply `Λ_M` first) is
`M.Lambda ⋙ N.Lambda`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace Bimodule

variable {R S T : Schema 𝒯}

/-- `L ∘ M` as a bimodule, for `L : S-Inst ⥤ T-Inst` preserving types via `β`. -/
def postcomp (M : Bimodule R S) (L : Instance S ⥤ Instance T)
    (β : S.ιT.op ⋙ yInst S ⋙ L ≅ T.ιT.op ⋙ yInst T) : Bimodule R T :=
  ⟨M.M ⋙ L, (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight M.α L ≪≫
    Functor.associator _ _ _ ≪≫ β⟩

/-- `Λ_N` preserves types (paper (36)), as data: `Λ_N ∘ y ∘ i_Tᵒᵖ ≅ N ∘ i_Tᵒᵖ ≅ y ∘ i_Tᵒᵖ`. -/
noncomputable def lambdaTypeIso (N : Bimodule S T) :
    S.ιT.op ⋙ yInst S ⋙ N.Lambda ≅ T.ιT.op ⋙ yInst T :=
  haveI := N.isIso_lambdaUnit
  Functor.isoWhiskerLeft S.ιT.op (asIso N.lambdaUnit).symm ≪≫ N.α

/-- Bimodule composite `M ⊙ N := Λ_N ∘ M` (paper Def 8.13, weak form per Erratum B.4). -/
noncomputable def comp (M : Bimodule R S) (N : Bimodule S T) : Bimodule R T :=
  M.postcomp N.Lambda N.lambdaTypeIso

/-- **Lemma 8.7.1.** `Λ_y ≅ id_{S-Inst}`. -/
theorem lambda_unit (S : Schema 𝒯) : Nonempty ((unit S).Lambda ≅ 𝟭 (Instance S)) := by
  haveI := yInst_isDense S
  have h1 : (𝟭 (Instance S)).IsLeftKanExtension (yInst S).rightUnitor.inv := inferInstance
  have h2 : (unit S).Lambda.IsLeftKanExtension (F := yInst S) (L := yInst S) (unit S).lambdaUnit :=
    (unit S).lambda_isLeftKanExtension
  exact ⟨Functor.leftKanExtensionUnique (F := yInst S) (L := yInst S) _ (unit S).lambdaUnit _
    (yInst S).rightUnitor.inv⟩

/-- **Lemma 8.7.2.** `Λ_{L∘M} ≅ L ∘ Λ_M` for a left adjoint `L`.

Restricted to the case where `M` is a bimodule and `L` preserves
types via `β`, so that `L ∘ M` is again a bimodule and `Λ_{L∘M}` is our `Lambda`. -/
theorem lambda_postcomp (M : Bimodule R S) (L : Instance S ⥤ Instance T) [L.IsLeftAdjoint]
    (β : S.ιT.op ⋙ yInst S ⋙ L ≅ T.ιT.op ⋙ yInst T) :
    Nonempty ((M.postcomp L β).Lambda ≅ M.Lambda ⋙ L) :=
  ⟨(Functor.pointwiseLeftKanExtensionCompIsoOfPreserves L M.M (yInst R)).symm⟩

/-- **Lemma 8.7.2 (general form).** For any functor `G : R̃ᵒᵖ ⥤ S-Inst` (not necessarily a
bimodule) and any left adjoint `L : S-Inst ⥤ T-Inst`, `Λ_{L∘G} ≅ L ∘ Λ_G`, with `Λ` the pointwise
left Kan extension along `y` (the coend (35)). No type preservation of `L` is assumed. -/
theorem lemma_8_7_2_general (G : R.Collageᵒᵖ ⥤ Instance S) (L : Instance S ⥤ Instance T)
    [L.IsLeftAdjoint] :
    Nonempty ((yInst R).pointwiseLeftKanExtension (G ⋙ L) ≅
      (yInst R).pointwiseLeftKanExtension G ⋙ L) :=
  ⟨(Functor.pointwiseLeftKanExtensionCompIsoOfPreserves L G (yInst R)).symm⟩

/-- **Lemma 8.7.2** for a bimodule `M` and any left adjoint `L` (corollary of the general form):
`Λ_{L∘M} ≅ L ∘ Λ_M`, with `Λ_{L∘M}` the pointwise left Kan extension of the bare functor. -/
theorem lemma_8_7_2_bimodule (M : Bimodule R S) (L : Instance S ⥤ Instance T) [L.IsLeftAdjoint] :
    Nonempty ((yInst R).pointwiseLeftKanExtension (M.M ⋙ L) ≅ M.Lambda ⋙ L) :=
  lemma_8_7_2_general M.M L

/-- **Lemma 8.7.3.** `Λ_{Λ_N ∘ M} ≅ Λ_N ∘ Λ_M`. -/
theorem lambda_comp (M : Bimodule R S) (N : Bimodule S T) :
    Nonempty ((M.comp N).Lambda ≅ M.Lambda ⋙ N.Lambda) := by
  have : N.Lambda.IsLeftAdjoint := (N.lambda_adj_gamma.some).isLeftAdjoint
  exact lambda_postcomp M N.Lambda N.lambdaTypeIso

end Bimodule

end AlgDB
