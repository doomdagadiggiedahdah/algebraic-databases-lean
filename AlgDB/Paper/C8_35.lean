import AlgDB.Paper.L8_18
import AlgDB.Paper.T8_10_Defs
import AlgDB.Paper.T8_10
import AlgDB.Paper.C8_34

/-!
# Corollary 8.35: every (left/right) adjoint between instance categories is a migration

`ref/paper.txt` lines 5431-5437:

Paper, Cor 8.35 (ref/paper.txt lines 5431-5437), summary: for schemas R, S, the full subcategory ℒ ⊆ LAdj_Type(R-Inst, S-Inst) on the functors Δ_G ∘ Σ_F, and dually ℛ ⊆ RAdj_Type(S-Inst, R-Inst) on the functors Π_G ∘ Δ_F, include as equivalences. Proof: full faithfulness is by definition; essential surjectivity is Cor 8.34 with Thm 8.10.

`∘` is applicative. ℒ: functors `Σ_F ⋙ Δ_G` for a cospan `R --F--> X <--G-- S`.
ℛ: the printed "Π_G ∘ Δ_F" (`Δ_F` first) is a span form `S <--F-- X --G--> R`, which contradicts
the proof (C8.34 gives `Γ_M ≅ Δ_{i_R} ∘ Π_{i_S}`, pushforward *then* pullback along a cospan) and
Remark 8.36: each right adjoint is a right pushforward followed by a pullback, Δ ∘ Π.
* `C8_35_left`: the inclusion `ℒ ↪ LAdj_Type(R-Inst, S-Inst)` is an equivalence.
* `C8_35_right`: the corrected ℛ (`Π_F ⋙ Δ_G` for a cospan `S --F--> X <--G-- R`) is equivalent
  to `RAdj_Type(S-Inst, R-Inst)` by inclusion (what the proof establishes).
* `C8_35_right_paper`: the printed span form, as a `Prop` (not claimed; likely a typo for the
  corrected form, truth not settled here).
-/

universe u

namespace AlgDB

open CategoryTheory Bimodule Opposite

attribute [local instance] instance_hasColimits

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- ℒ: objects of `LAdj_Type(R-Inst, S-Inst)` of the form `Δ_G ∘ Σ_F`. -/
def C8_35_L (R S : Schema 𝒯) : ObjectProperty (LAdjType R S) :=
  fun X => ∃ (Y : Schema 𝒯) (F : SchemaMapping R Y) (G : SchemaMapping S Y),
    X.obj.H = Sigma F ⋙ delta G

/-- ℛ (corrected): objects of `RAdj_Type(S-Inst, R-Inst)` of the form `Δ_G ∘ Π_F`. -/
def C8_35_R (S R : Schema 𝒯) : ObjectProperty (RAdjType S R) :=
  fun X => ∃ (Y : Schema 𝒯) (F : SchemaMapping S Y) (G : SchemaMapping R Y),
    X.obj.H = Pi F ⋙ delta G

/-- ℛ as printed: objects of `RAdj_Type(S-Inst, R-Inst)` of the form `Π_G ∘ Δ_F`. -/
def C8_35_R_paper (S R : Schema 𝒯) : ObjectProperty (RAdjType S R) :=
  fun X => ∃ (Y : Schema 𝒯) (F : SchemaMapping Y S) (G : SchemaMapping Y R),
    X.obj.H = delta F ⋙ Pi G

/-- **Corollary 8.35 (ℒ).** The inclusion `ℒ ↪ LAdj_Type(R-Inst, S-Inst)` is an equivalence. -/
theorem C8_35_left (R S : Schema 𝒯) : (C8_35_L R S).ι.IsEquivalence := by
  haveI : (C8_35_L R S).ι.EssSurj := by
    refine ⟨fun X => ?_⟩
    haveI : X.obj.H.IsLeftAdjoint := X.property
    haveI := T8_10_isLeftKanExtension_of_isLeftAdjoint R X.obj.H
    let M : Bimodule R S := ⟨yInst R ⋙ X.obj.H, X.obj.iso⟩
    have hL : M.Lambda.IsLeftKanExtension M.lambdaUnit := M.lambda_isLeftKanExtension
    let e : X.obj.H ≅ Sigma (iR M) ⋙ delta (iS M) :=
      Functor.leftKanExtensionUnique (F := M.M) (L := yInst R) X.obj.H (𝟙 _)
        M.Lambda M.lambdaUnit ≪≫ (C8_34_lambda M).some
    let Y : CosliceHom (R.ιT.op ⋙ yInst R) (S.ιT.op ⋙ yInst S) :=
      ⟨Sigma (iR M) ⋙ delta (iS M),
        Functor.isoWhiskerLeft (R.ιT.op ⋙ yInst R) e.symm ≪≫ X.obj.iso⟩
    have hY : Y.H.IsLeftAdjoint := ((adjSigma (iR M)).comp (adjPi (iS M))).isLeftAdjoint
    refine ⟨⟨⟨Y, hY⟩, colSchema M, iR M, iS M, rfl⟩, ⟨?_⟩⟩
    refine ObjectProperty.isoMk _ ?_
    exact
      { hom := ⟨e.inv, by
          change Functor.whiskerLeft _ e.inv ≫ X.obj.iso.hom = _
          rfl⟩
        inv := ⟨e.hom, by
          change Functor.whiskerLeft _ e.hom ≫ (Functor.isoWhiskerLeft _ e.symm ≪≫ X.obj.iso).hom
            = X.obj.iso.hom
          ext; simp⟩
        hom_inv_id := CosliceHom.hom_ext e.inv_hom_id
        inv_hom_id := CosliceHom.hom_ext e.hom_inv_id }
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Corollary 8.35 (ℛ, corrected form).** The inclusion `ℛ ↪ RAdj_Type(S-Inst, R-Inst)` is
an equivalence. -/
theorem C8_35_right (S R : Schema 𝒯) : (C8_35_R S R).ι.IsEquivalence := by
  haveI := RAdjType.gammaFunctor_essSurj R S
  haveI : (C8_35_R S R).ι.EssSurj := by
    refine ⟨fun X => ?_⟩
    obtain ⟨M, ⟨j⟩⟩ : ∃ M : Bimodule R S, Nonempty ((RAdjType.gammaFunctor R S).obj M ≅ op X) :=
      ⟨_, ⟨(RAdjType.gammaFunctor R S).objObjPreimageIso (op X)⟩⟩
    let k := j.unop
    let e0 : X.obj.H ≅ M.Gamma :=
      { hom := k.hom.hom.τ
        inv := k.inv.hom.τ
        hom_inv_id := congrArg (fun f : X ⟶ X => f.hom.τ) k.hom_inv_id
        inv_hom_id := congrArg (fun f : (unop ((RAdjType.gammaFunctor R S).obj M)) ⟶ _ => f.hom.τ) k.inv_hom_id }
    let e : X.obj.H ≅ Pi (iS M) ⋙ delta (iR M) := e0 ≪≫ (C8_34_gamma M).some
    let Y : SliceHom (restrictAlg S) (restrictAlg R) :=
      ⟨Pi (iS M) ⋙ delta (iR M),
        Functor.isoWhiskerRight e.symm (restrictAlg R) ≪≫ X.obj.iso⟩
    have hY : Y.H.IsRightAdjoint := ((adjSigma (iR M)).comp (adjPi (iS M))).isRightAdjoint
    refine ⟨⟨⟨Y, hY⟩, colSchema M, iS M, iR M, rfl⟩, ⟨?_⟩⟩
    refine ObjectProperty.isoMk _ ?_
    exact
      { hom := ⟨e.inv, by
          change Functor.whiskerRight e.inv _ ≫ X.obj.iso.hom = _
          rfl⟩
        inv := ⟨e.hom, by
          change Functor.whiskerRight e.hom _ ≫
            (Functor.isoWhiskerRight e.symm (restrictAlg R) ≪≫ X.obj.iso).hom = X.obj.iso.hom
          ext; simp⟩
        hom_inv_id := SliceHom.hom_ext e.inv_hom_id
        inv_hom_id := SliceHom.hom_ext e.hom_inv_id }
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Corollary 8.35 (ℛ, as printed).** Statement only; see the header. -/
def C8_35_right_paper (S R : Schema 𝒯) : Prop := (C8_35_R_paper S R).ι.IsEquivalence

end AlgDB
