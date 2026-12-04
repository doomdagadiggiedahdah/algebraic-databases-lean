import AlgDB.Statements
import AlgDB.Paper.E6_10b
import AlgDB.Paper.R6_11a
import AlgDB.Paper.X7_a

/-!
# Proposition 7.4, square (32)

The square (32) commutes: Σ_F ∘ y_S ≅ y_T ∘ F̃ᵒᵖ
(`ref/paper.txt`, line 3531-3545)
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- Pointwise equivalence `Hom(Σ_F y s, J) ≃ Hom(y F̃s, J)`. -/
noncomputable def sigE (F : SchemaMapping S T) (s : S.Collageᵒᵖ) (J : Instance T) :
    ((Sigma F).obj ((yInst S).obj s) ⟶ J) ≃ ((yInst T).obj (F.collage.op.obj s) ⟶ J) :=
  ((adjSigma F).homEquiv ((yInst S).obj s) J).trans
    (((IsInstance S).fullyFaithfulι.homEquiv (X := (yInst S).obj s) (Y := (delta F).obj J)).trans
      ((coyonedaEquiv (X := s.unop) (F := ((delta F).obj J).obj)).trans
        ((coyonedaEquiv (X := F.collage.obj s.unop) (F := J.obj)).symm.trans
          ((IsInstance T).fullyFaithfulι.homEquiv (X := (yInst T).obj (F.collage.op.obj s))
            (Y := J)).symm)))

theorem sigE_map_J (F : SchemaMapping S T) (s : S.Collageᵒᵖ) {J J' : Instance T} (ψ : J ⟶ J')
    (a : (Sigma F).obj ((yInst S).obj s) ⟶ J) :
    sigE F s J' (a ≫ ψ) = sigE F s J a ≫ ψ := by
  simp only [sigE]
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply]
  rw [(adjSigma F).homEquiv_naturality_right]
  have h : ∀ (X : T.Collage) (u : J.obj.obj X),
      coyonedaEquiv.symm (ψ.hom.app X u) = coyonedaEquiv.symm u ≫ ψ.hom := by
    intro X u
    apply coyonedaEquiv.injective
    rw [Equiv.apply_symm_apply, coyonedaEquiv_comp, Equiv.apply_symm_apply]
  erw [coyonedaEquiv_comp, h, homEquiv_symm_comp_map (IsInstance T).fullyFaithfulι]
  rfl

theorem sigE_map_s (F : SchemaMapping S T) {s s' : S.Collageᵒᵖ} (h : s ⟶ s') (J : Instance T)
    (a : (Sigma F).obj ((yInst S).obj s') ⟶ J) :
    sigE F s J ((Sigma F).map ((yInst S).map h) ≫ a) =
      (yInst T).map (F.collage.op.map h) ≫ sigE F s' J a := by
  simp only [sigE]
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.trans_apply]
  rw [(adjSigma F).homEquiv_naturality_left]
  have e1 : ∀ (c : (yInst S).obj s' ⟶ (delta F).obj J),
      (IsInstance S).fullyFaithfulι.homEquiv ((yInst S).map h ≫ c) =
        coyoneda.map h.unop.op ≫ (IsInstance S).fullyFaithfulι.homEquiv c := by
    intro c
    simp
    rfl
  erw [e1, ← coyonedaEquiv_naturality, coyonedaEquiv_symm_map]
  erw [homEquiv_symm_map_comp (IsInstance T).fullyFaithfulι ((yInst T).map (F.collage.op.map h))]
  rfl

/-- `Σ_F` sends representables to representables: `Σ_F(y s) ≅ y(F̃ s)`, naturally in `s`. -/
theorem sigma_yInst (F : SchemaMapping S T) :
    Nonempty (yInst S ⋙ Sigma F ≅ F.collage.op ⋙ yInst T) := by
  let iso1 : (yInst S ⋙ Sigma F).op ⋙ coyoneda ≅ (F.collage.op ⋙ yInst T).op ⋙ coyoneda :=
    NatIso.ofComponents
      (fun s => NatIso.ofComponents (fun J => Equiv.toIso (sigE F s.unop J))
        (fun {J J'} ψ => by
          ext a
          exact sigE_map_J F s.unop ψ a))
      (fun {s s'} h => by
        ext J a
        exact sigE_map_s F h.unop J a)
  exact ⟨NatIso.removeOp ((Coyoneda.fullyFaithful.whiskeringRight _).preimageIso iso1.symm)⟩

end AlgDB
