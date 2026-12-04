import AlgDB.Paper.P7_12_dense
import AlgDB.Paper.P7_12_unit
import AlgDB.Paper.E6_10b

/-!
# Proposition 7.12

Proposition 7.12. The left pushforward Σ_F along a schema mapping F = (F_e, F_o) : S → T preserves type-algebras exactly when F_o is cartesian.
(`ref/paper.txt`, line 3951)

Formalisation. Cartesianness of F_o is the 2-cell `F_o : S_o ⇒ T_o ∘ F_e^op` of `Prof` (identity on
the type side) being a cartesian 2-cell, i.e. `S_o ≅ T_o(F_e -, -)`: `F.O` is an isomorphism of
functors. Preservation of type-algebras by Σ_F is read as the paper's proof reads it (Example 7.2,
`Δ_!^S η`): the type-side component of the unit `η : I → Δ_F Σ_F I` is an isomorphism for every
instance `I`, i.e. the canonical comparison `I_t ≅ (Σ_F I)_t`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- The type-side unit as a natural transformation `Δ_!^S ⟹ Δ_!^T Σ_F` into `𝒯-Alg`. -/
noncomputable def unitTNat (F : SchemaMapping S T) :
    restrictAlg S ⟶ Sigma F ⋙ restrictAlg T where
  app I := ObjectProperty.homMk (unitT F I)
  naturality {I J} f := by
    apply ObjectProperty.hom_ext
    ext X x
    have := congr_arg (fun k => (ConcreteCategory.hom (k.hom.app (S.ιT.obj X))) x)
      ((adjSigma F).unit.naturality f)
    exact this

/-- **Proposition 7.12.** -/
theorem sigma_preserves_typeAlgebras_iff (F : SchemaMapping S T) :
    (∀ I : Instance S, IsIso (unitT F I)) ↔ IsIso F.O := by
  constructor
  · intro h
    haveI : ∀ c, IsIso (F.O.app c) := fun c => by
      obtain ⟨c⟩ := c
      exact (unitT_ent F c).1 (h _)
    exact NatIso.isIso_of_isIso_app _
  · intro h
    haveI := restrictAlg_preservesColimits S
    haveI := restrictAlg_preservesColimits T
    haveI : (Sigma F).IsLeftAdjoint := (adjSigma F).isLeftAdjoint
    haveI : PreservesColimitsOfSize.{u, u} (Sigma F ⋙ restrictAlg T) := inferInstance
    haveI : IsIso (unitTNat F) := by
      refine isIso_of_isIso_yInst _ _ (unitTNat F) fun s => ?_
      haveI : IsIso ((IsAlg 𝒯).ι.map ((unitTNat F).app ((yInst S).obj s))) := by
        obtain ⟨x⟩ := s
        cases x with
        | ty τ => exact unitT_ty F τ
        | ent c => exact (unitT_ent F c).2 (inferInstance : IsIso (F.O.app (op c)))
      exact isIso_of_reflects_iso _ (IsAlg 𝒯).ι
    intro I
    have : IsIso ((unitTNat F).app I) := inferInstance
    exact (inferInstance : IsIso ((IsAlg 𝒯).ι.map ((unitTNat F).app I)))

end AlgDB
