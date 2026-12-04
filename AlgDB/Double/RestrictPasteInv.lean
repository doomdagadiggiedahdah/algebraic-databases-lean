import AlgDB.Double.RestrictPaste
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Restriction as a companion-conjoint sandwich: the other composite (D2.10)

`ψ ; restrictPasteInv θ = 1` for any `ψ` with `ψ ; θ = restrictPaste`. No cartesianness is
needed: push `ψ` through the unitors into the middle of `p₂ ⊙ θ ⊙ q₁` (unitor naturality,
interchange), replace `ψ ; θ` by `restrictPaste`, reassociate, and collapse `p₂ ⊙ p₁` and
`q₂ ⊙ q₁` with `cf.horiz` and `cg.horiz`.
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-! ### Helpers for `factor_gcomp_restrictPasteInv` -/

section RestrictPasteInvHelpers

/-- `vcomp_heq_congr` with the frame equalities discharged by `simp`. -/
theorem rpi_vc {A B C D E F : V} {f₁ f₂ : A ⟶ C} {g₁ g₂ : B ⟶ D} {k₁ k₂ : C ⟶ E}
    {l₁ l₂ : D ⟶ F} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} {P : ob E ⟶ ob F}
    {θ₁ : Cell f₁ g₁ M N} {θ₂ : Cell f₂ g₂ M N} {φ₁ : Cell k₁ l₁ N P} {φ₂ : Cell k₂ l₂ N P}
    (h₁ : HEq θ₁ θ₂) (h₂ : HEq φ₁ φ₂) (hf : f₁ = f₂ := by simp) (hg : g₁ = g₂ := by simp)
    (hk : k₁ = k₂ := by simp) (hl : l₁ = l₂ := by simp) : HEq (vcomp θ₁ φ₁) (vcomp θ₂ φ₂) :=
  vcomp_heq_congr hf hg hk hl h₁ h₂

/-- `hcomp_heq_congr` with the frame equalities discharged by `simp`. -/
theorem rpi_hc {A B E C D F : V} {f₁ f₂ : A ⟶ C} {g₁ g₂ : B ⟶ D} {h₁ h₂ : E ⟶ F}
    {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F}
    {θ₁ : Cell f₁ g₁ M N} {θ₂ : Cell f₂ g₂ M N} {φ₁ : Cell g₁ h₁ M' N'} {φ₂ : Cell g₂ h₂ M' N'}
    (e₁ : HEq θ₁ θ₂) (e₂ : HEq φ₁ φ₂) (hf : f₁ = f₂ := by simp) (hg : g₁ = g₂ := by simp)
    (hh : h₁ = h₂ := by simp) : HEq (hcomp θ₁ φ₁) (hcomp θ₂ φ₂) :=
  hcomp_heq_congr hf hg hh e₁ e₂

theorem rpi_hcomp_vid_gsymm {A B E : V} (L : ob A ⟶ ob B) {M' N' : ob B ⟶ ob E}
    (a : M' ⟶ N') :
    hcomp (vid L) (globular.symm a : Cell (𝟙 B) (𝟙 E) M' N') = globular.symm (L ◁ a) := by
  apply globular.injective
  rw [globular_hcomp_vid_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem rpi_hcomp_gsymm_vid {A B E : V} {M N : ob A ⟶ ob B} (a : M ⟶ N) (L : ob B ⟶ ob E) :
    hcomp (globular.symm a : Cell (𝟙 A) (𝟙 B) M N) (vid L) = globular.symm (a ▷ L) := by
  apply globular.injective
  rw [globular_hcomp_vid_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Associativity of `⊙` on framed cells, as a conjugation by associator cells. -/
theorem rpi_hcomp_assoc_heq {A B E G C D F K : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {k : G ⟶ K} {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {M'' : ob E ⟶ ob G}
    {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F} {N'' : ob F ⟶ ob K}
    (θ : Cell f g M N) (φ : Cell g h M' N') (ψ : Cell h k M'' N'') :
    HEq (hcomp (hcomp θ φ) ψ)
      (vcomp (vcomp (globular.symm (α_ M M' M'').hom) (hcomp θ (hcomp φ ψ)))
        (globular.symm (α_ N N' N'').inv)) := by
  refine HEq.symm ((rpi_vc (associator_naturality_heq θ φ ψ).symm HEq.rfl).trans ?_)
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (rpi_vc HEq.rfl (vcomp_globular_symm_heq _ _)).trans ?_
  rw [Iso.hom_inv_id, gsymm_id]
  exact vcomp_vid_heq _

/-- The inverse reassociation. -/
theorem rpi_hcomp_assoc_inv_heq {A B E G C D F K : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {k : G ⟶ K} {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {M'' : ob E ⟶ ob G}
    {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F} {N'' : ob F ⟶ ob K}
    (θ : Cell f g M N) (φ : Cell g h M' N') (ψ : Cell h k M'' N'') :
    HEq (hcomp θ (hcomp φ ψ))
      (vcomp (vcomp (globular.symm (α_ M M' M'').inv) (hcomp (hcomp θ φ) ψ))
        (globular.symm (α_ N N' N'').hom)) := by
  refine HEq.symm ((rpi_vc (associator_inv_naturality_heq θ φ ψ) HEq.rfl).trans ?_)
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (rpi_vc HEq.rfl (vcomp_globular_symm_heq _ _)).trans ?_
  rw [Iso.inv_hom_id, gsymm_id]
  exact vcomp_vid_heq _

/-- Pull a globular cell on the right of `θ ⊙ -` (left frame of the globular part trivial)
out as a whiskered globular cell on top. -/
theorem rpi_hcomp_gsymm_right_heq {A B C E : V} {f : A ⟶ C} {M : ob A ⟶ ob B}
    {N : ob C ⟶ ob B} {M' N' : ob B ⟶ ob E} (θ : Cell f (𝟙 B) M N) (a : M' ⟶ N') :
    HEq (hcomp θ (globular.symm a : Cell (𝟙 B) (𝟙 E) M' N'))
      (vcomp (globular.symm (M ◁ a) : Cell (𝟙 A) (𝟙 E) _ _) (hcomp θ (vid N'))) := by
  have e := interchange (vid M) θ (globular.symm a : Cell (𝟙 B) (𝟙 E) M' N') (vid N')
  rw [rpi_hcomp_vid_gsymm] at e
  rw [← e]
  exact rpi_hc (vid_vcomp_heq θ).symm (vcomp_vid_heq _).symm

theorem rpi_hcomp_vcomp_gsymm_vid {A B E C D F : V} {f : A ⟶ C} {k : B ⟶ D} {h : E ⟶ F}
    {M : ob A ⟶ ob B} {N₀ N₁ : ob C ⟶ ob D} {M' : ob B ⟶ ob E} {N' : ob D ⟶ ob F}
    (θ : Cell f k M N₀) (b : N₀ ⟶ N₁) (φ : Cell k h M' N') :
    hcomp (vcomp θ (globular.symm b : Cell (𝟙 C) (𝟙 D) N₀ N₁)) (vcomp φ (vid N')) =
      vcomp (hcomp θ φ) (globular.symm (b ▷ N')) := by
  rw [interchange, rpi_hcomp_gsymm_vid]

theorem rpi_hcomp_vid_vcomp_gsymm {A B E C D F : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} {M' : ob B ⟶ ob E} {Q N' : ob D ⟶ ob F}
    (θ : Cell f g M N) (φ : Cell g h M' Q) (b : Q ⟶ N') :
    hcomp (vcomp θ (vid N)) (vcomp φ (globular.symm b : Cell (𝟙 D) (𝟙 F) Q N')) =
      vcomp (hcomp θ φ) (globular.symm (N ◁ b)) := by
  rw [interchange, rpi_hcomp_vid_gsymm]

theorem rpi_hcomp_whisker_both {A B E C D F : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} {M' P : ob B ⟶ ob E} {Q N' : ob D ⟶ ob F}
    (θ : Cell f g M N) (a : M' ⟶ P) (φ : Cell g h P Q) (b : Q ⟶ N') :
    hcomp (vcomp (vid M) (vcomp θ (vid N)))
        (vcomp (globular.symm a : Cell (𝟙 B) (𝟙 E) M' P)
          (vcomp φ (globular.symm b : Cell (𝟙 D) (𝟙 F) Q N'))) =
      vcomp (globular.symm (M ◁ a)) (vcomp (hcomp θ φ) (globular.symm (N ◁ b))) := by
  rw [interchange, interchange, rpi_hcomp_vid_gsymm, rpi_hcomp_vid_gsymm]

/-- Slide a globular `ψ` through the unitors `M ≅ U ⊙ M ⊙ U`. -/
theorem rpi_slide {A B : V} {X M : ob A ⟶ ob B} (ψ : Cell (𝟙 A) (𝟙 B) X M) :
    vcomp ψ (globular.symm ((ρ_ M).inv ≫ (λ_ (M ≫ 𝟙 (ob B))).inv) :
        Cell (𝟙 A) (𝟙 B) _ _) =
      vcomp (globular.symm ((ρ_ X).inv ≫ (λ_ (X ≫ 𝟙 (ob B))).inv) : Cell (𝟙 A) (𝟙 B) _ _)
        (hcomp (vid (𝟙 (ob A))) (hcomp ψ (vid (𝟙 (ob B))))) := by
  obtain ⟨a, rfl⟩ := globular.symm.surjective ψ
  rw [rpi_hcomp_gsymm_vid, rpi_hcomp_vid_gsymm]
  apply eq_of_heq
  refine (vcomp_globular_symm_heq _ _).trans (HEq.trans ?_ (vcomp_globular_symm_heq _ _).symm)
  apply heq_of_eq
  congr 1
  rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality, Category.assoc]

/-- The conjoint half: `(U_N ⊙ q₂) ⊙ q₁` is a coherence cell. -/
theorem rpi_Yq {B C D : V} {g : B ⟶ D} (N : ob C ⟶ ob D) (cg : Conjoint g) :
    hcomp (hcomp (vid N) cg.q₂) cg.q₁ =
      globular.symm ((α_ N cg.check (𝟙 (ob B))).hom ≫
        N ◁ ((ρ_ cg.check).hom ≫ (λ_ cg.check).inv) ≫ (α_ N (𝟙 (ob D)) cg.check).inv) := by
  apply eq_of_heq
  refine (rpi_hcomp_assoc_heq _ _ _).trans ?_
  rw [cg.horiz, rpi_hcomp_vid_gsymm]
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  refine (vcomp_globular_symm_heq _ _).trans ?_
  rw [Category.assoc]

/-- The companion half: `p₂ ⊙ (p₁ ⊙ U_L)` is a coherence cell. -/
theorem rpi_pp {A C E : V} {f : A ⟶ C} (cf : Companion f) (L : ob C ⟶ ob E) :
    hcomp cf.p₂ (hcomp cf.p₁ (vid L)) =
      globular.symm ((α_ (𝟙 (ob A)) cf.hat L).inv ≫
        ((λ_ cf.hat).hom ≫ (ρ_ cf.hat).inv) ▷ L ≫ (α_ cf.hat (𝟙 (ob C)) L).hom) := by
  apply eq_of_heq
  refine (rpi_hcomp_assoc_inv_heq _ _ _).trans ?_
  rw [cf.horiz, rpi_hcomp_gsymm_vid]
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  refine (vcomp_globular_symm_heq _ _).trans ?_
  rw [Category.assoc]

/-- `p₂ ⊙ (p₁ ⊙ U_N ⊙ q₂) ⊙ q₁` is a coherence cell. -/
theorem rpi_Q {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} (N : ob C ⟶ ob D)
    (cf : Companion f) (cg : Conjoint g) :
    hcomp cf.p₂ (hcomp (hcomp cf.p₁ (hcomp (vid N) cg.q₂)) cg.q₁) =
      globular.symm (
        𝟙 (ob A) ◁ ((α_ cf.hat (N ≫ cg.check) (𝟙 (ob B))).hom ≫
          cf.hat ◁ ((α_ N cg.check (𝟙 (ob B))).hom ≫
            N ◁ ((ρ_ cg.check).hom ≫ (λ_ cg.check).inv) ≫
              (α_ N (𝟙 (ob D)) cg.check).inv)) ≫
        ((α_ (𝟙 (ob A)) cf.hat ((N ≫ 𝟙 (ob D)) ≫ cg.check)).inv ≫
          ((λ_ cf.hat).hom ≫ (ρ_ cf.hat).inv) ▷ ((N ≫ 𝟙 (ob D)) ≫ cg.check) ≫
            (α_ cf.hat (𝟙 (ob C)) ((N ≫ 𝟙 (ob D)) ≫ cg.check)).hom) ≫
        cf.hat ◁ (α_ (𝟙 (ob C)) (N ≫ 𝟙 (ob D)) cg.check).inv) := by
  -- the inner composite `I = (p₁ ⊙ (U_N ⊙ q₂)) ⊙ q₁`
  have hI : HEq (hcomp (hcomp cf.p₁ (hcomp (vid N) cg.q₂)) cg.q₁)
      (vcomp (globular.symm ((α_ cf.hat (N ≫ cg.check) (𝟙 (ob B))).hom ≫
          cf.hat ◁ ((α_ N cg.check (𝟙 (ob B))).hom ≫
            N ◁ ((ρ_ cg.check).hom ≫ (λ_ cg.check).inv) ≫
              (α_ N (𝟙 (ob D)) cg.check).inv)) : Cell (𝟙 A) (𝟙 B) _ _)
        (vcomp (hcomp cf.p₁ (vid ((N ≫ 𝟙 (ob D)) ≫ cg.check)))
          (globular.symm (α_ (𝟙 (ob C)) (N ≫ 𝟙 (ob D)) cg.check).inv :
            Cell (𝟙 C) (𝟙 B) _ _))) := by
    refine (rpi_hcomp_assoc_heq _ _ _).trans ?_
    rw [rpi_Yq]
    refine (rpi_vc (rpi_vc HEq.rfl (rpi_hcomp_gsymm_right_heq _ _)) HEq.rfl).trans ?_
    refine (rpi_vc (vcomp_assoc_heq _ _ _).symm HEq.rfl).trans ?_
    refine (rpi_vc (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl) HEq.rfl).trans ?_
    exact vcomp_assoc_heq _ _ _
  apply eq_of_heq
  refine (rpi_hc ((vid_vcomp_heq _).trans (vcomp_vid_heq cf.p₂)).symm hI).trans ?_
  rw [rpi_hcomp_whisker_both, rpi_pp]
  refine (rpi_vc HEq.rfl (vcomp_globular_symm_heq _ _)).trans ?_
  exact vcomp_globular_symm_heq _ _

end RestrictPasteInvHelpers

/-- **L2b** (`ψ ; ψ' = 1_{f̂ ⊙ N ⊙ ǧ}`). -/
theorem factor_gcomp_restrictPasteInv {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}
    {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} (θ : Cell f g M N)
    (cf : Companion f) (cg : Conjoint g) (ψ : Cell (𝟙 A) (𝟙 B) (cf.hat ≫ N ≫ cg.check) M)
    (hψ : vcomp ψ θ =
      reframe (Category.id_comp f).symm (Category.id_comp g).symm (restrictPaste cf N cg)) :
    gcomp ψ (restrictPasteInv θ cf cg) = vid (cf.hat ≫ N ≫ cg.check) := by
  -- `W ; T` is `(U ; p₂) ⊙ ((ψ ; θ) ⊙ (U ; q₁))` by interchange
  have e1 : vcomp (hcomp (vid (𝟙 (ob A))) (hcomp ψ (vid (𝟙 (ob B)))))
      (hcomp cf.p₂ (hcomp θ cg.q₁)) =
      hcomp (vcomp (vid (𝟙 (ob A))) cf.p₂)
        (hcomp (vcomp ψ θ) (vcomp (vid (𝟙 (ob B))) cg.q₁)) := by
    rw [interchange, interchange]
  -- `restrictPaste` unfolded
  have hRP : HEq (restrictPaste cf N cg)
      (vcomp (hcomp cf.p₁ (hcomp (vid N) cg.q₂))
        (globular.symm ((λ_ (N ≫ 𝟙 (ob D))).hom ≫ (ρ_ N).hom) : Cell (𝟙 C) (𝟙 D) _ _)) := by
    unfold restrictPaste; exact heq_reframe _ _ _
  unfold gcomp restrictPasteInv
  apply eq_of_heq
  refine (heq_reframe _ _ _).trans ?_
  refine (rpi_vc HEq.rfl (heq_reframe _ _ _)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  rw [rpi_slide]
  refine (vcomp_assoc_heq _ _ _).trans ?_
  rw [e1, hψ]
  refine (rpi_vc HEq.rfl (rpi_hc ((vid_vcomp_heq _).trans (vcomp_vid_heq cf.p₂).symm)
    ((rpi_hc ((heq_reframe _ _ _).trans hRP)
      ((vid_vcomp_heq _).trans (vcomp_vid_heq cg.q₁).symm)).trans
      (heq_of_eq (rpi_hcomp_vcomp_gsymm_vid _ _ _))))).trans ?_
  rw [rpi_hcomp_vid_vcomp_gsymm, rpi_Q]
  refine (rpi_vc HEq.rfl (vcomp_globular_symm_heq _ _)).trans ?_
  refine (vcomp_globular_symm_heq _ _).trans ?_
  rw [← gsymm_id]
  apply heq_of_eq
  congr 1
  bicategory

end AlgDB.Double
