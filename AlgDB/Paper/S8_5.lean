import AlgDB.Paper.DB_5
import AlgDB.Paper.C6_8
import AlgDB.Paper.E6_10b
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# 8.5: the adjoints `Λ_M` and `Γ_M` of a bimodule

Paper, Section 8.5, l.4083-4165 (paraphrased; `ref/paper.txt`). Viewing a bimodule M : R ⇸ S as a functor
R̃ᵒᵖ → S-Inst, one takes its left Kan extension along the Yoneda embedding R̃ᵒᵖ → R-Inst (Remark 6.11),
written Λ_M := Lan_y(M) (34). Since S-Inst is cocomplete (Corollary 6.8), this is the coend formula (35).
The Yoneda embedding is fully faithful, so the Kan extension is an extension and (34) commutes. Also Λ_M
preserves types: (36), Λ_M ∘ y ∘ i_Tᵒᵖ = y ∘ i_Tᵒᵖ. Conversely, M determines Γ_M : S-Inst → R-Inst,
J ↦ S-Inst(M(–), J) (37). The condition (33) on M gives, for τ ∈ Type, (Γ_M J)(τ) = S-Inst(M(τ), J) =
S-Inst(y(τ), J) = J(τ) (38). So Γ_M(J) preserves products of types and is an object of R-Inst; that is,
Γ preserves type-algebras.

Formalisation: bimodules are the weak ones of DB.5, so "commutes" becomes "commutes up to a
natural isomorphism". `Λ_M` is Mathlib's *pointwise* left Kan extension along `yInst R`, whose
value at `I` is the colimit over the category of elements `y(r) → I` of `M(r)`; this is (35)
in its category-of-elements form. Its existence uses cocompleteness of `S-Inst` (Cor 6.8),
imported from C6.8.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace Bimodule

variable {R S : Schema 𝒯} (M : Bimodule R S)

/-- `Λ_M := Lan_y M : R-Inst ⥤ S-Inst` (paper (34)/(35)), the pointwise left Kan extension of
`M` along `y : R̃ᵒᵖ ⥤ R-Inst`. -/
noncomputable def Lambda : Instance R ⥤ Instance S :=
  (yInst R).pointwiseLeftKanExtension M.M

/-- The unit `M ⟶ Λ_M ∘ y` of the Kan extension (34). -/
noncomputable def lambdaUnit : M.M ⟶ yInst R ⋙ M.Lambda :=
  (yInst R).pointwiseLeftKanExtensionUnit M.M

/-- `Λ_M` is a left Kan extension of `M` along `y` (paper (34)). -/
theorem lambda_isLeftKanExtension : M.Lambda.IsLeftKanExtension M.lambdaUnit := by
  unfold Lambda lambdaUnit; infer_instance

/-- The Kan extension is an extension: `Λ_M ∘ y ≅ M` (paper (34) commutes), because
`y` is fully faithful. -/
theorem isIso_lambdaUnit : IsIso M.lambdaUnit := by
  haveI := (yInst_fullyFaithful R).some.full
  haveI := (yInst_fullyFaithful R).some.faithful
  exact ((yInst R).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension M.M).isIso_hom

/-- `Λ_M` preserves types (paper (36)): `Λ_M ∘ y ∘ i_Tᵒᵖ ≅ y ∘ i_Tᵒᵖ`. -/
theorem lambda_preserves_types :
    Nonempty (R.ιT.op ⋙ yInst R ⋙ M.Lambda ≅ S.ιT.op ⋙ yInst S) := by
  haveI := M.isIso_lambdaUnit
  exact ⟨Functor.isoWhiskerLeft R.ιT.op (asIso M.lambdaUnit).symm ≪≫ M.α⟩

/-- The underlying presheaf-valued functor of `Γ_M`: `J ↦ S-Inst(M(–), J) : R̃ ⥤ Set`
(paper (37)). -/
def gammaFun : Instance S ⥤ (R.Collage ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj M.M.rightOp

variable (S) in
/-- Yoneda for `y : S̃ᵒᵖ ⥤ S-Inst`: `S-Inst(y(s), J) ≅ J(s)`, naturally in `s` and `J`. -/
noncomputable def yInstYoneda :
    yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (yInst S).rightOp ≅ (IsInstance S).ι :=
  NatIso.ofComponents
    (fun J => NatIso.ofComponents
      (fun s => Equiv.toIso (((IsInstance S).fullyFaithfulι.homEquiv).trans coyonedaEquiv))
      (by
        intro X Y f; ext x
        change ((yInst S).map f.op ≫ x).hom.app Y (𝟙 Y) = J.obj.map f (x.hom.app X (𝟙 X))
        refine Eq.trans ?_ (NatTrans.naturality_apply x.hom f (𝟙 X))
        change x.hom.app Y (f ≫ 𝟙 Y) = x.hom.app Y (𝟙 X ≫ f)
        rw [Category.comp_id, Category.id_comp]))
    (by
      intro X Y f; ext s x
      change (x ≫ f).hom.app s (𝟙 s) = f.hom.app s (x.hom.app s (𝟙 s))
      rfl)

/-- `i_T ⋙ M.rightOp ≅ i_T ⋙ y.rightOp`, from `α_M`. -/
def alphaRightOp : R.ιT ⋙ M.M.rightOp ≅ S.ιT ⋙ (yInst S).rightOp :=
  NatIso.ofComponents (fun t => (M.α.app (op t)).op.symm)
    (fun f => Quiver.Hom.unop_inj (M.α.inv.naturality f.op).symm)

/-- Paper (38), natural in `J`: `(Γ_M J) ∘ i_T ≅ J ∘ i_T`. -/
noncomputable def gammaTypeIso :
    M.gammaFun ⋙ (Functor.whiskeringLeft _ _ _).obj R.ιT ≅ restrictT S :=
  Functor.isoWhiskerLeft yoneda ((Functor.whiskeringLeft _ _ _).mapIso M.alphaRightOp) ≪≫
    Functor.isoWhiskerRight (yInstYoneda S) ((Functor.whiskeringLeft _ _ _).obj S.ιT)

/-- `Γ_M(J)` is an `R`-instance: its type side is `J(τ)` by (38). -/
theorem isInstance_gammaFun (J : Instance S) : IsInstance R (M.gammaFun.obj J) := by
  haveI : PreservesFiniteProducts ((restrictT S).obj J) := J.property
  exact preservesFiniteProducts_of_iso (M.gammaTypeIso.app J).symm

/-- `Γ_M : S-Inst ⥤ R-Inst`, `J ↦ S-Inst(M(–), J)` (paper (37)). -/
def Gamma : Instance S ⥤ Instance R :=
  (IsInstance R).lift M.gammaFun M.isInstance_gammaFun

/-- `(Γ_M J)(r) = S-Inst(M(r), J)` (paper (37)), definitionally. -/
theorem gamma_obj_obj (J : Instance S) (r : R.Collage) :
    (M.Gamma.obj J).obj.obj r = (M.M.obj (op r) ⟶ J) := rfl

/-- `Γ_M` preserves type-algebras (paper (38)): `U ∘ Γ_M ≅ U`, where `U = restrictAlg`
is `I ↦ I_t`. -/
theorem gamma_preserves_types : Nonempty (M.Gamma ⋙ restrictAlg R ≅ restrictAlg S) :=
  ⟨Functor.fullyFaithfulCancelRight (IsAlg 𝒯).ι M.gammaTypeIso⟩

end Bimodule

end AlgDB
