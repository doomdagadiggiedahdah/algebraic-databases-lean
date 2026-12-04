import AlgDB.Double.Simplex
import AlgDB.Double.EquipmentAdj

/-!
# The functor `M Res N` (D2.22)

Paper `ref/paper.txt` lines 1015-1026 (2.22).  For `M : A₀ ⇸ A₁`, `N : B₀ ⇸ B₁` with collages
`(M̃, i_{A_j}, μ_M)`, `(Ñ, i_{B_k}, μ_N)`, there is a functor
`H(𝔻)(M̃, Ñ) → M Simp N`, `P ↦ (X_{j,k} = î_{A_j} ⊙ P ⊙ ǐ_{B_k})`, the four 2-cells being
horizontal composition with `μ_M`, `μ_N`; on 2-cells `P ⇒ P'` it whiskers.

Encoding (phase A): the chosen collage is explicit data (`ChosenCollage`: object, two inclusions,
the universal cell `μ`, the proof `IsCollage`, and a companion and conjoint of each inclusion).
No `Classical.choice` on existence.  The 2-cells `M ⊙ î_{A₁} ⇒ î_{A₀}` and
`ǐ_{B₀} ⊙ N ⇒ ǐ_{B₁}` are `cellHat μ_M` / `cellCheck μ_N` (EquipmentAdj) up to unitors.
Phase B: all proofs filled.
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- A chosen collage `(M̃, i_{A₀}, i_{A₁}, μ)` of `M : A₀ ⇸ A₁` (D2.16), together with chosen
companions `î_{A_j}` and conjoints `ǐ_{A_j}` of the two inclusions (paper 2.22 uses the
companions for `M` and the conjoints for `N`). -/
structure ChosenCollage {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) where
  /-- The collage object `M̃`. -/
  X : V
  i0 : A₀ ⟶ X
  i1 : A₁ ⟶ X
  /-- The universal cell `μ : M ⇒ U_{M̃}`. -/
  μ : Cell i0 i1 M (𝟙 (ob X))
  isCollage : IsCollage M i0 i1 μ
  c0 : Companion i0
  c1 : Companion i1
  j0 : Conjoint i0
  j1 : Conjoint i1

namespace ChosenCollage

variable {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M)

/-- `M ⊙ î_{A₁} ⇒ î_{A₀}` induced by `μ_M` (paper 2.22 / 2.17). -/
noncomputable def resL : M ≫ cM.c1.hat ⟶ cM.c0.hat :=
  cellHat cM.c0 cM.c1 cM.j1 cM.μ ≫ (ρ_ cM.c0.hat).hom

/-- `ǐ_{A₀} ⊙ M ⇒ ǐ_{A₁}` induced by `μ_M` (paper 2.22). -/
noncomputable def resR : cM.j0.check ≫ M ⟶ cM.j1.check :=
  cellCheck cM.c0 cM.j0 cM.j1 cM.μ ≫ (λ_ cM.j1.check).hom

end ChosenCollage

section Helpers
variable {C : Type*} [Bicategory C] {a b c d e : C}

theorem E2_22_resL_nat (M : a ⟶ b) (h1 : b ⟶ c) (h0 : a ⟶ c) (r : M ≫ h1 ⟶ h0) {Q Q' : c ⟶ d} (g : Q ⟶ Q') :
    M ◁ (h1 ◁ g) ≫ ((α_ M h1 Q').inv ≫ r ▷ Q') = ((α_ M h1 Q).inv ≫ r ▷ Q) ≫ h0 ◁ g := by
  rw [← Category.assoc, associator_inv_naturality_right]
  simp only [Category.assoc]
  rw [whisker_exchange]

theorem E2_22_resR_nat (h : a ⟶ b) {P P' : b ⟶ c} (f : P ⟶ P') (k0 : c ⟶ d) (k1 : c ⟶ e) (N : d ⟶ e)
    (r : k0 ≫ N ⟶ k1) :
    (h ◁ (f ▷ k0)) ▷ N ≫ ((α_ h (P' ≫ k0) N).hom ≫ h ◁ ((α_ P' k0 N).hom ≫ P' ◁ r)) =
    ((α_ h (P ≫ k0) N).hom ≫ h ◁ ((α_ P k0 N).hom ≫ P ◁ r)) ≫ h ◁ (f ▷ k1) := by
  rw [← Category.assoc, associator_naturality_middle, Category.assoc, Category.assoc,
    ← whiskerLeft_comp, ← whiskerLeft_comp]
  congr 2
  rw [← Category.assoc, associator_naturality_left]
  simp only [Category.assoc]
  rw [whisker_exchange]
theorem E2_22_eq_aux (M : a ⟶ b) (h1 : b ⟶ c) (h0 : a ⟶ c) (L : M ≫ h1 ⟶ h0)
    (Q : c ⟶ d) (N : d ⟶ e) (Q' : c ⟶ e) (R : Q ≫ N ⟶ Q') :
    (α_ M (h1 ≫ Q) N).hom ≫ M ◁ ((α_ h1 Q N).hom ≫ h1 ◁ R) ≫ (α_ M h1 Q').inv ≫ L ▷ Q' =
    ((α_ M h1 Q).inv ≫ L ▷ Q) ▷ N ≫ (α_ h0 Q N).hom ≫ h0 ◁ R := by
  have h := whisker_exchange L R
  have h2 : (α_ M (h1 ≫ Q) N).hom ≫ M ◁ ((α_ h1 Q N).hom ≫ h1 ◁ R) ≫ (α_ M h1 Q').inv =
      ((α_ M h1 Q).inv ▷ N) ≫ (α_ (M ≫ h1) Q N).hom ≫ (M ≫ h1) ◁ R := by
    bicategory
  have h2' := congrArg (· ≫ L ▷ Q') h2
  simp only [Category.assoc] at h2'
  rw [h2']
  simp only [Category.assoc, comp_whiskerRight]
  rw [h, associator_naturality_left_assoc]

end Helpers

variable {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁}

/-- The `(M,N)`-simplex `î_{A_j} ⊙ P ⊙ ǐ_{B_k}` attached to `P : M̃ ⇸ Ñ` (paper 2.22). -/
noncomputable def resSimplex (cM : ChosenCollage M) (cN : ChosenCollage N)
    (P : ob cM.X ⟶ ob cN.X) : Simplex M N where
  X00 := cM.c0.hat ≫ (P ≫ cN.j0.check)
  X01 := cM.c0.hat ≫ (P ≫ cN.j1.check)
  X10 := cM.c1.hat ≫ (P ≫ cN.j0.check)
  X11 := cM.c1.hat ≫ (P ≫ cN.j1.check)
  cellS0 := globular.symm ((α_ M cM.c1.hat _).inv ≫ (cM.resL ▷ (P ≫ cN.j0.check)))
  cellS1 := globular.symm ((α_ M cM.c1.hat _).inv ≫ (cM.resL ▷ (P ≫ cN.j1.check)))
  cell0S := globular.symm ((α_ cM.c0.hat _ N).hom ≫ cM.c0.hat ◁
    ((α_ P cN.j0.check N).hom ≫ P ◁ cN.resR))
  cell1S := globular.symm ((α_ cM.c1.hat _ N).hom ≫ cM.c1.hat ◁
    ((α_ P cN.j0.check N).hom ≫ P ◁ cN.resR))
  eq := by
    have := E2_22_eq_aux M cM.c1.hat cM.c0.hat cM.resL (P ≫ cN.j0.check) N (P ≫ cN.j1.check)
      ((α_ P cN.j0.check N).hom ≫ P ◁ cN.resR)
    erw [globular.apply_symm_apply, globular.apply_symm_apply, globular.apply_symm_apply,
      globular.apply_symm_apply]
    exact this

/-- **D2.22.** The functor `M Res N : H(𝔻)(M̃, Ñ) ⥤ M Simp N`. -/
noncomputable def simplexRes (cM : ChosenCollage M) (cN : ChosenCollage N) :
    (ob cM.X ⟶ ob cN.X) ⥤ Simplex M N where
  obj P := resSimplex cM cN P
  map {P P'} f :=
    { α00 := cM.c0.hat ◁ (f ▷ cN.j0.check)
      α01 := cM.c0.hat ◁ (f ▷ cN.j1.check)
      α10 := cM.c1.hat ◁ (f ▷ cN.j0.check)
      α11 := cM.c1.hat ◁ (f ▷ cN.j1.check)
      comm_S0 := by
        show _ ≫ globular (globular.symm _) = globular (globular.symm _) ≫ _
        exact (congrArg _ (globular.apply_symm_apply _)).trans
          ((E2_22_resL_nat M cM.c1.hat cM.c0.hat cM.resL (f ▷ cN.j0.check)).trans (congrArg (· ≫ _) (globular.apply_symm_apply _)).symm)
      comm_S1 := by
        show _ ≫ globular (globular.symm _) = globular (globular.symm _) ≫ _
        exact (congrArg _ (globular.apply_symm_apply _)).trans
          ((E2_22_resL_nat M cM.c1.hat cM.c0.hat cM.resL (f ▷ cN.j1.check)).trans (congrArg (· ≫ _) (globular.apply_symm_apply _)).symm)
      comm_0S := by
        show _ ≫ globular (globular.symm _) = globular (globular.symm _) ≫ _
        exact (congrArg _ (globular.apply_symm_apply _)).trans
          ((E2_22_resR_nat cM.c0.hat f cN.j0.check cN.j1.check N cN.resR).trans (congrArg (· ≫ _) (globular.apply_symm_apply _)).symm)
      comm_1S := by
        show _ ≫ globular (globular.symm _) = globular (globular.symm _) ≫ _
        exact (congrArg _ (globular.apply_symm_apply _)).trans
          ((E2_22_resR_nat cM.c1.hat f cN.j0.check cN.j1.check N cN.resR).trans (congrArg (· ≫ _) (globular.apply_symm_apply _)).symm) }
  map_id := by
    intro P
    apply SimplexHom.ext <;> simp [CategoryStruct.id, SimplexHom.id] <;> rfl
  map_comp := by
    intro P P' P'' f g
    apply SimplexHom.ext <;> simp [CategoryStruct.comp, SimplexHom.comp] <;> rfl

end AlgDB.Double
