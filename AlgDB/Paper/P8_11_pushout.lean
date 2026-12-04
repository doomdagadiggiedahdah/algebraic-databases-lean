import AlgDB.Paper.C6_8
import AlgDB.Paper.DB_5
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# P8.11, part 2: pushouts of bimodules are pointwise (sub-lemmas)

Paper `ref/paper.txt` lines 4336-4342: "... `R Bimod S` is closed under the induced chosen
pointwise pushouts in `Cat(R̃ᵒᵖ, S-Inst)`, and these are in fact pushouts in the subcategory."

The paper fixes a strict choice of pushouts; with weak bimodules (Def B.5) no choice is needed:
the pushout `P` of `M ← L → N` is computed in `R̃ᵒᵖ ⥤ S-Inst`, and `α_P` is transported along
`inl`, which is an iso on the type side (pushout of a span of isos).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace Bimodule

variable {R S : Schema 𝒯}

/-- **Sub-lemma P8_11_pushout.restrictIso (easy).** A bimodule morphism is an iso on the type
side: `φ ∘ i_Tᵒᵖ = α_N⁻¹ ∘ α_M` by `comm`. -/
theorem hom_restrict_isIso {M N : Bimodule R S} (f : M ⟶ N) :
    IsIso (Functor.whiskerLeft R.ιT.op f.φ) := by
  have h : Functor.whiskerLeft R.ιT.op f.φ = M.α.hom ≫ N.α.inv := by
    rw [← f.comm]; simp
  rw [h]; infer_instance

/-- **Sub-lemma P8_11_pushout.inlIso (medium).** In `R̃ᵒᵖ ⥤ S-Inst` (pushouts pointwise),
if `g` is an iso on the type side then so is `pushout.inl f g`. -/
theorem pushout_inl_restrict_isIso {L M N : R.Collageᵒᵖ ⥤ Instance S} (f : L ⟶ M) (g : L ⟶ N)
    [IsIso (Functor.whiskerLeft R.ιT.op g)] :
    IsIso (Functor.whiskerLeft R.ιT.op (pushout.inl f g)) := by
  haveI : ∀ t, IsIso ((Functor.whiskerLeft R.ιT.op (pushout.inl f g)).app t) := fun t => by
    show IsIso ((pushout.inl f g).app (R.ιT.op.obj t))
    haveI : IsIso (g.app (R.ιT.op.obj t)) :=
      (inferInstance : IsIso ((Functor.whiskerLeft R.ιT.op g).app t))
    rw [← inl_comp_pushoutObjIso_inv]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

variable {L M N : Bimodule R S} (f : L ⟶ M) (g : L ⟶ N)

/-- The pointwise pushout bimodule `M ⊔_L N`. -/
noncomputable def pushoutBimod : Bimodule R S :=
  haveI := hom_restrict_isIso g
  haveI := pushout_inl_restrict_isIso f.φ g.φ
  { M := pushout f.φ g.φ
    α := (asIso (Functor.whiskerLeft R.ιT.op (pushout.inl f.φ g.φ))).symm ≪≫ M.α }

/-- **Sub-lemma P8_11_pushout.inlComm (easy).** -/
theorem pushoutBimod_inl_comm :
    Functor.whiskerLeft R.ιT.op (pushout.inl f.φ g.φ) ≫ (pushoutBimod f g).α.hom = M.α.hom := by
  have := hom_restrict_isIso g
  have := pushout_inl_restrict_isIso f.φ g.φ
  show _ ≫ ((asIso (Functor.whiskerLeft R.ιT.op (pushout.inl f.φ g.φ))).symm ≪≫ M.α).hom = _
  rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc]

/-- **Sub-lemma P8_11_pushout.inrComm (easy-medium).** Uses `pushout.condition`, `f.comm`,
`g.comm`. -/
theorem pushoutBimod_inr_comm :
    Functor.whiskerLeft R.ιT.op (pushout.inr f.φ g.φ) ≫ (pushoutBimod f g).α.hom = N.α.hom := by
  have := hom_restrict_isIso g
  have := pushout_inl_restrict_isIso f.φ g.φ
  show _ ≫ ((asIso (Functor.whiskerLeft R.ιT.op (pushout.inl f.φ g.φ))).symm ≪≫ M.α).hom = _
  rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, ← cancel_epi (Functor.whiskerLeft R.ιT.op g.φ),
    ← Category.assoc, ← Functor.whiskerLeft_comp, ← pushout.condition, Functor.whiskerLeft_comp,
    Category.assoc, IsIso.hom_inv_id_assoc, f.comm, g.comm]

/-- The pushout cocone in `R Bimod S`. -/
noncomputable def pushoutBimodCocone : PushoutCocone f g :=
  PushoutCocone.mk (W := pushoutBimod f g)
    ⟨pushout.inl f.φ g.φ, pushoutBimod_inl_comm f g⟩
    ⟨pushout.inr f.φ g.φ, pushoutBimod_inr_comm f g⟩
    (hom_ext pushout.condition)

/-- **Sub-lemma P8_11_pushout.isColimit (medium).** The pointwise pushout is a pushout of
bimodules. `desc` is `pushout.desc` on underlying functors; its `comm` follows by precomposing
with the iso `whiskerLeft i_Tᵒᵖ inl`. -/
theorem pushoutBimodCocone_isColimit : Nonempty (IsColimit (pushoutBimodCocone f g)) := by
  have := hom_restrict_isIso g
  have := pushout_inl_restrict_isIso f.φ g.φ
  refine ⟨PushoutCocone.IsColimit.mk _
    (fun s => ⟨pushout.desc s.inl.φ s.inr.φ (congrArg Hom.φ s.condition), ?_⟩)
    (fun s => hom_ext (pushout.inl_desc _ _ _))
    (fun s => hom_ext (pushout.inr_desc _ _ _))
    (fun s m h₁ h₂ => hom_ext (pushout.hom_ext ?_ ?_))⟩
  · show _ ≫ _ = ((asIso (Functor.whiskerLeft R.ιT.op (pushout.inl f.φ g.φ))).symm ≪≫ M.α).hom
    rw [Iso.trans_hom, Iso.symm_hom, asIso_inv,
      ← cancel_epi (Functor.whiskerLeft R.ιT.op (pushout.inl f.φ g.φ)),
      IsIso.hom_inv_id_assoc, ← s.inl.comm]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.pt.α.hom)
      (congrArg (Functor.whiskerLeft R.ιT.op) (pushout.inl_desc s.inl.φ s.inr.φ _)))
  · exact (congrArg Hom.φ h₁).trans (pushout.inl_desc _ _ _).symm
  · exact (congrArg Hom.φ h₂).trans (pushout.inr_desc _ _ _).symm

end Bimodule

end AlgDB
