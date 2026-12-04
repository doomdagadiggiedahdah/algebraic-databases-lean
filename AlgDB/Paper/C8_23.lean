import AlgDB.Paper.P8_22

/-!
# Corollary 8.23: cartesian 2-cells of 𝔻ata, componentwise

`ref/paper.txt` lines 4974-4975:

Paper, Cor 8.23, summary: a 2-cell θ of 𝔻ata is cartesian exactly when both of its components θ_e and θ_t (Prop 8.22) are cartesian in ℙrof.

Phase-1 encoding. The double category 𝔻ata is not built yet (only `H(𝔻ata)`, the Wood-style
equipment structure in `AlgDB/Bicat/Equipment.lean`, and D8.13's vertical composition `vcomp`).
`IsCartesian` is *defined by characterisation*: in a fibration, a morphism is cartesian iff its
vertical factor through the chosen lift is invertible. Here a 2-cell with frames `(F, G)` and
bottom `N` is a bimodule morphism `θ : M ⟶ F N G`, the chosen lift is `𝟙_{F N G}`, and the
vertical factor of `θ` through it is `θ` itself, so `IsCartesian θ := IsIso θ`. The general D2.10
definition (unique factorisation of cells through θ) needs vertical cell composition and its laws
(not yet formalised here); defining `IsCartesianD2_10 θ` via `HData.vcomp` and proving it equivalent to `IsIso θ` is still to be done.
(P8.14's `F N G ≅ F̂ ⊙ N ⊙ Ǧ` is about the filler object only and does not justify this.)
Likewise a cell `θ_e : M_e ⇒ N_e` of ℙrof with frames `(F_e, G_e)` is cartesian iff
`M_e ⟶ N_e(F_e -, G_e -)` is invertible, i.e. componentwise bijective.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

variable {R S R' S' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
  {M : Bimodule R S} {N : Bimodule R' S'}

/-- A 2-cell `θ : M ⟶ F N G` of 𝔻ata is cartesian (D2.10, by characterisation in the frame
fibration) iff it is invertible. -/
def IsCartesian (θ : DataCell F G M N) : Prop := IsIso θ

/-- **Corollary 8.23.** `θ` is cartesian iff `θ_e` and `θ_t` are cartesian in ℙrof
(componentwise bijective). -/
theorem C8_23 (θ : DataCell F G M N) :
    IsCartesian θ ↔
      (∀ (r : R.E) (s : S.E), Function.Bijective (((thetaE θ).app (op r)).app s)) ∧
      (∀ (r : R.E) (t : 𝒯), Function.Bijective (((thetaT θ).app (op r)).app t)) := by
  let θ' : M ⟶ Bimodule.restrict N F G := θ
  change IsIso θ' ↔ _
  constructor
  · intro h
    have hφ : IsIso θ'.φ := (Bimodule.forget R S).map_isIso θ'
    have key : ∀ (r : R.E) (c : S.Collage),
        Function.Bijective ((θ'.φ.app (op (Schema.Collage.ent r))).hom.app c) := by
      intro r c
      have h1 : IsIso (θ'.φ.app (op (Schema.Collage.ent r))) :=
        NatIso.isIso_app_of_isIso θ'.φ _
      have h2 : IsIso (θ'.φ.app (op (Schema.Collage.ent r))).hom :=
        (ObjectProperty.ι (IsInstance S)).map_isIso (θ'.φ.app (op (Schema.Collage.ent r)))
      have h3 : IsIso ((θ'.φ.app (op (Schema.Collage.ent r))).hom.app c) :=
        NatIso.isIso_app_of_isIso _ c
      exact (isIso_iff_bijective _).1 h3
    exact ⟨fun r s => key r (Schema.Collage.ent s), fun r t => key r (Schema.Collage.ty t)⟩
  · rintro ⟨hE, hT⟩
    have hall : ∀ X, IsIso (θ'.φ.app X) := by
      rintro ⟨X⟩
      cases X with
      | ent r =>
        have hc : ∀ c, IsIso ((θ'.φ.app (op (Schema.Collage.ent r))).hom.app c) := by
          intro c
          rcases c with s | t
          · exact (isIso_iff_bijective _).2 (hE r s)
          · exact (isIso_iff_bijective _).2 (hT r t)
        have : IsIso (θ'.φ.app (op (Schema.Collage.ent r))).hom :=
          NatIso.isIso_of_isIso_app _
        have h' : IsIso ((ObjectProperty.ι (IsInstance S)).map
            (θ'.φ.app (op (Schema.Collage.ent r)))) := this
        exact isIso_of_reflects_iso (θ'.φ.app (op (Schema.Collage.ent r)))
          (ObjectProperty.ι (IsInstance S))
      | ty t =>
        rw [cell_ty θ' t]
        have : IsIso (aHom M t) := inferInstanceAs (IsIso (M.α.hom.app (op t)))
        infer_instance
    have : IsIso θ'.φ := NatIso.isIso_of_isIso_app _
    exact (Bimodule.isoMk (asIso θ'.φ) θ'.comm).isIso_hom

end HData

end AlgDB
