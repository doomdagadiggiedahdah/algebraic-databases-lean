import AlgDB.Statements
import AlgDB.Paper.E6_10b
import AlgDB.Paper.R6_11a
import AlgDB.Paper.R6_11b
import AlgDB.Paper.E7_2

/-!
# P7.12, part A: reduction to representables (the "both sides preserve colimits" step)

The paper's sketch says: `Δ_!^S η` is iso iff its components at the representables are iso,
because "both sides preserve colimits" and `y` is dense. This is TRUE, no patch needed:
`Δ_!^S = restrictAlg S` is a *left adjoint* (it has the right adjoint `Π_!` by Prop 7.3, via E7.2),
so it preserves all colimits of `S-Inst`; and `Σ_F` is a left adjoint. (The blueprint worry that
`Δ_!` only preserves sifted colimits is mistaken: that would hold of the forgetful functor into
`[𝒯, Set]`, not of `Δ_! : S-Inst → 𝒯-Alg`.)
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- `I ↦ I_t`, valued in `𝒯-Alg`, preserves all colimits (it is `Δ_!`, a left adjoint by P7.3). -/
theorem restrictAlg_preservesColimits (S : Schema 𝒯) :
    PreservesColimitsOfSize.{u, u} (restrictAlg S) := by
  obtain ⟨⟨⟨bang⟩, _⟩⟩ := emptySchema_initial (𝒯 := 𝒯) S
  obtain ⟨e⟩ := delta_bang_iso bang
  haveI := emptySchema_restrictAlg_isEquivalence (𝒯 := 𝒯)
  haveI : (delta bang).IsLeftAdjoint := (adjPi bang).isLeftAdjoint
  haveI : PreservesColimitsOfSize.{u, u} (delta bang ⋙ restrictAlg (emptySchema 𝒯)) :=
    inferInstance
  exact ⟨fun {_ _} => preservesColimitsOfShape_of_natIso e⟩

/-- A natural transformation between colimit-preserving functors out of `S-Inst` is an iso as
soon as it is an iso at every representable (density of `y`). -/
theorem isIso_of_isIso_yInst {D : Type*} [Category D] (G H : Instance S ⥤ D)
    [PreservesColimitsOfSize.{u, u} G] [PreservesColimitsOfSize.{u, u} H] (φ : G ⟶ H)
    (h : ∀ s : S.Collageᵒᵖ, IsIso (φ.app ((yInst S).obj s))) : IsIso φ := by
  haveI := yInst_isDense S
  haveI : ∀ I, IsIso (φ.app I) := fun I => by
    have hG := isColimitOfPreserves G ((yInst S).denseAt I)
    have hH := isColimitOfPreserves H ((yInst S).denseAt I)
    let α : (CostructuredArrow.proj (yInst S) I ⋙ yInst S) ⋙ G ≅
        (CostructuredArrow.proj (yInst S) I ⋙ yInst S) ⋙ H :=
      NatIso.ofComponents (fun j => @asIso _ _ _ _ (φ.app _) (h j.left)) (fun f => φ.naturality _)
    have e : φ.app I = (IsColimit.coconePointsIsoOfNatIso hG hH α).hom := by
      refine hG.hom_ext fun j => ?_
      rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
      simp [α]
    rw [e]
    infer_instance
  exact NatIso.isIso_of_isIso_app φ

end AlgDB
