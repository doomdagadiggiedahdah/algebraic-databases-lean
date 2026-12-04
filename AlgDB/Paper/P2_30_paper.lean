import AlgDB.Paper.D2_29
import AlgDB.Paper.P2_25

/-!
# Proposition 2.30: collages as lax (co)limits

Proposition 2.30. Let 𝔻 be an equipment with extensive collages and local finite colimits, and let M : A ⇸ B be a proarrow with collage i_A : A → M̃ ← B : i_B. The left triangle [M ⊙ î_B ⇒ î_A, 2-cell μ̂] exhibits M̃ as a lax colimit of the 1-cell M in H(𝔻). The right triangle [ǐ_A ⊙ M ⇒ ǐ_B, 2-cell μ̌] exhibits M̃ as a lax limit of M.

(`ref/paper.txt` lines 1567-1572; proof to l.1599; Remark 2.31 is context only.)

## Encoding
* 𝔻: `[PseudoDoubleCat V H]` with `HasExtensiveCollages V H` (which includes `IsEquipment`) and
  `HasLocalFiniteColimits V H` (P2_25).
* `M̃`, `i_A`, `i_B`, `μ` and the companions/conjoints are a `ChosenCollage M`; the statement is
  for every chosen collage (as in D2.24 / P2.25).
* `μ̂ : M ⊙ î_B ⇒ î_A` is `cM.resL`, `μ̌ : ǐ_A ⊙ M ⇒ ǐ_B` is `cM.resR` (SimplexRes), the 2-cells of
  H(𝔻) corresponding to the cartesian `μ` (Section 2.11).
* "lax colimit / lax limit of the 1-cell M in H(𝔻)" is `IsLaxColimit` / `IsLaxLimit` (D2.29) on the
  lax cocone `(î_A, î_B, μ̂)` / lax cone `(ǐ_A, ǐ_B, μ̌)`, with `M̃` the object `ob cM.X` of H(𝔻).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- The lax cocone `(î_A, î_B, μ̂)` from `M` to `M̃` in `H(𝔻)`. -/
noncomputable def P2_30_cocone {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) :
    AlgDB.LaxCocone M (ob cM.X) where
  PA := cM.c0.hat
  PB := cM.c1.hat
  π := cM.resL

/-- The lax cone `(ǐ_A, ǐ_B, μ̌)` from `M̃` to `M` in `H(𝔻)`. -/
noncomputable def P2_30_cone {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) :
    AlgDB.LaxCone (ob cM.X) M where
  PA := cM.j0.check
  PB := cM.j1.check
  π := cM.resR

section P2_30_helpers

theorem P2_30_left_equiv (hE : HasExtensiveCollages V H) (hF : HasLocalFiniteColimits.{w} V H)
    {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) (Y : V) :
    ((P2_30_cocone cM).whiskerFunctor (ob Y)).IsEquivalence := by
  have h2 : Cond2.{w} V H (E2_25_hasLocalInitial hF) := hE.cond223
  have h3 : Cond3'.{w} V H := E2_25_three' hF h2 hE.res_equiv
  haveI := E2_25_muIso hF h2 cM
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro P P' g g' h
    have h1 : cM.c1.hat ◁ g = cM.c1.hat ◁ g' := congrArg AlgDB.LaxCocone.Hom.αB h
    have h0 : cM.c0.hat ◁ g = cM.c0.hat ◁ g' := congrArg AlgDB.LaxCocone.Hom.αA h
    exact E2_25_leftFaithful hF h3 cM g g' h1 h0
  · intro P P' f
    obtain ⟨g, hg1, hg0⟩ := E2_25_leftFull hF h3 cM f.αB f.αA f.comm.symm
    exact ⟨g, AlgDB.LaxCocone.Hom.ext hg0 hg1⟩
  · intro Q
    obtain ⟨P, φ₁, φ₀, i1, i0, hφ⟩ := E2_25_leftEssSurj hF h3 h2 cM Q.PB Q.PA Q.π
    refine ⟨P, ⟨?_⟩⟩
    let I₀ := asIso φ₀
    let I₁ := asIso φ₁
    have hc : ((P2_30_cocone cM).whisker P).π ≫ I₀.inv = M ◁ I₁.inv ≫ Q.π := by
      refine (Iso.comp_inv_eq I₀).2 ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      change _ = M ◁ I₁.inv ≫ Q.π ≫ φ₀
      rw [← hφ, ← Category.assoc, ← whiskerLeft_comp]
      simp [I₁]
      rfl
    exact
      { hom := ⟨I₀.inv, I₁.inv, hc⟩
        inv := ⟨φ₀, φ₁, hφ.symm⟩
        hom_inv_id := AlgDB.LaxCocone.Hom.ext I₀.inv_hom_id I₁.inv_hom_id
        inv_hom_id := AlgDB.LaxCocone.Hom.ext I₀.hom_inv_id I₁.hom_inv_id }

theorem P2_30_right_equiv (hE : HasExtensiveCollages V H) (hF : HasLocalFiniteColimits.{w} V H)
    {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) (Y : V) :
    ((P2_30_cone cM).whiskerFunctor (ob Y)).IsEquivalence := by
  have h2 : Cond2.{w} V H (E2_25_hasLocalInitial hF) := hE.cond223
  have h3 : Cond3'.{w} V H := E2_25_three' hF h2 hE.res_equiv
  haveI := E2_25_muIso hF h2 cM
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro P P' g g' h
    have h1 : g ▷ cM.j0.check = g' ▷ cM.j0.check := congrArg AlgDB.LaxCone.Hom.αA h
    have h0 : g ▷ cM.j1.check = g' ▷ cM.j1.check := congrArg AlgDB.LaxCone.Hom.αB h
    exact E2_25_rightFaithful hF h3 cM g g' h1 h0
  · intro P P' f
    obtain ⟨g, hg1, hg0⟩ := E2_25_rightFull hF h3 cM f.αA f.αB f.comm.symm
    exact ⟨g, AlgDB.LaxCone.Hom.ext hg1 hg0⟩
  · intro Q
    obtain ⟨P, φ₁, φ₀, i1, i0, hφ⟩ := E2_25_rightEssSurj hF h3 h2 cM Q.PA Q.PB Q.π
    refine ⟨P, ⟨?_⟩⟩
    let I₀ := asIso φ₀
    let I₁ := asIso φ₁
    have hc : ((P2_30_cone cM).whisker P).π ≫ I₀.inv = I₁.inv ▷ M ≫ Q.π := by
      refine (Iso.comp_inv_eq I₀).2 ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      change _ = I₁.inv ▷ M ≫ Q.π ≫ φ₀
      rw [← hφ, ← Category.assoc, ← comp_whiskerRight]
      simp [I₁]
      rfl
    exact
      { hom := ⟨I₁.inv, I₀.inv, hc⟩
        inv := ⟨φ₁, φ₀, hφ.symm⟩
        hom_inv_id := AlgDB.LaxCone.Hom.ext I₁.inv_hom_id I₀.inv_hom_id
        inv_hom_id := AlgDB.LaxCone.Hom.ext I₁.hom_inv_id I₀.hom_inv_id }

/-- **Proposition 2.30** (the paper's reading: every object of `H(𝔻)` is an object of `𝔻`). -/
theorem P2_30_of_ob_surj (hE : HasExtensiveCollages V H) (hF : HasLocalFiniteColimits.{w} V H)
    (hS : ∀ Y : H, ∃ Y' : V, ob Y' = Y)
    {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M) :
    AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM) := by
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · obtain ⟨Y', rfl⟩ := hS Y; exact P2_30_left_equiv hE hF cM Y'
  · obtain ⟨Y', rfl⟩ := hS Y; exact P2_30_right_equiv hE hF cM Y'

end P2_30_helpers

end AlgDB.Double
