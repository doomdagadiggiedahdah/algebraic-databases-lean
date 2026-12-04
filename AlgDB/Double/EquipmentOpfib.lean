import AlgDB.Double.EquipmentAdj
import AlgDB.Double.CollageAdj
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Item 2.11, closing claim: in an equipment the frame functor is an opfibration

Paper `ref/paper.txt` lines 532-533 (after the bijections (8), l.507-531):
"The last bijection shows that in an equipment, the frame functor (L, R) : 𝔻₁ → 𝔻₀ × 𝔻₀
turns out to also be an opfibration."

Encodings:
* `𝔻₁` is `D1Obj V H` with `D1Cat` (CollageAdj.lean, D2.8): objects are proarrows, morphisms are
  cells with arbitrary frames. `frameFunctor` is `(L, R) : 𝔻₁ ⥤ 𝔻₀ × 𝔻₀`.
* "opfibration" (Grothendieck): every object `M` of `𝔻₁` and every morphism `u : (L, R)(M) ⟶ X`
  of `𝔻₀ × 𝔻₀` has a strongly co-Cartesian lift (Mathlib `Functor.IsStronglyCocartesian`).
  `frameFunctor_isOpfibration` states this with Mathlib's API.
* `IsOpcartesian` is the same notion spelled out in the project's cell language, dual to
  `IsCartesian` (D2.10, Equipment.lean): `θ : M ⇒ N` over `(f, g)` is opcartesian if every cell
  `M ⇒ K` over `(f ≫ h, g ≫ k)` factors uniquely as `θ` followed by a cell `N ⇒ K` over `(h, k)`.
* "The last bijection shows": the opcartesian lift of `M` along `(f, g)` is
  `f̌ ⊙ M ⊙ ĝ` with the cell `opLift` corresponding to the identity under the composite
  bijection (8) `cellEquivChain : 𝔻(f,g)(M,N) ≃ H(𝔻)(f̌ ⊙ M ⊙ ĝ, N)` (`opLift_isOpcartesian`).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- A cell `θ : M ⇒ N` over `(f, g)` is **opcartesian** (dual of D2.10's `IsCartesian`). -/
def IsOpcartesian {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D}
    (θ : Cell f g M N) : Prop :=
  ∀ {C' D' : V} (h : C ⟶ C') (k : D ⟶ D') (K : ob C' ⟶ ob D')
    (φ : Cell (f ≫ h) (g ≫ k) M K), ∃! ψ : Cell h k N K, vcomp θ ψ = φ


section Helpers

variable {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}

/-- The explicit opcartesian cell `M ⇒ f̌ ⊙ M ⊙ ĝ` over `(f, g)`: `q₁ ⊙ 1_M ⊙ p₂`, after the
unitors `M ≅ U ⊙ M ⊙ U`. -/
noncomputable def opTheta (jf : Conjoint f) (M : ob A ⟶ ob B) (cg : Companion g) :
    Cell f g M (jf.check ≫ M ≫ cg.hat) :=
  reframe (Category.id_comp f) (Category.id_comp g)
    (vcomp (globular.symm ((ρ_ M).inv ≫ (λ_ (M ≫ 𝟙 (ob B))).inv) : Cell (𝟙 A) (𝟙 B) _ _)
      (hcomp jf.q₁ (hcomp (vid M) cg.p₂)))

/-- The factorisation `f̌ ⊙ M ⊙ ĝ ⇒ K` over `(h, k)` of a cell over `(f ≫ h, g ≫ k)`. -/
noncomputable def opWrap (jf : Conjoint f) (cg : Companion g) {M : ob A ⟶ ob B}
    {C' D' : V} (h : C ⟶ C') (k : D ⟶ D') {K : ob C' ⟶ ob D'}
    (φ : Cell (f ≫ h) (g ≫ k) M K) : Cell h k (jf.check ≫ M ≫ cg.hat) K :=
  reframe (by simp) (by simp)
    (vcomp (hcomp (vcomp jf.q₂ (hU h)) (hcomp φ (vcomp cg.p₁ (hU k))))
      (globular.symm ((λ_ (K ≫ 𝟙 (ob D'))).hom ≫ (ρ_ K).hom) : Cell (𝟙 C') (𝟙 D') _ _))


/-- The companion half: `(U_M ⊙ p₂) ⊙ p₁` is a coherence cell. -/
theorem E2_11o_Yp {A B D : V} {g : B ⟶ D} (M : ob A ⟶ ob B) (cg : Companion g) :
    hcomp (hcomp (vid M) cg.p₂) cg.p₁ =
      globular.symm ((α_ M (𝟙 (ob B)) cg.hat).hom ≫
        M ◁ ((λ_ cg.hat).hom ≫ (ρ_ cg.hat).inv) ≫ (α_ M cg.hat (𝟙 (ob D))).inv) := by
  apply eq_of_heq
  refine (rpi_hcomp_assoc_heq _ _ _).trans ?_
  rw [cg.horiz, rpi_hcomp_vid_gsymm]
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  refine (vcomp_globular_symm_heq _ _).trans ?_
  rw [Category.assoc]

/-- The conjoint half: `q₂ ⊙ (q₁ ⊙ U_L)` is a coherence cell. -/
theorem E2_11o_Zq {A C E : V} {f : A ⟶ C} (jf : Conjoint f) (L : ob A ⟶ ob E) :
    hcomp jf.q₂ (hcomp jf.q₁ (vid L)) =
      globular.symm ((α_ jf.check (𝟙 (ob A)) L).inv ≫
        ((ρ_ jf.check).hom ≫ (λ_ jf.check).inv) ▷ L ≫ (α_ (𝟙 (ob C)) jf.check L).hom) := by
  apply eq_of_heq
  refine (rpi_hcomp_assoc_inv_heq _ _ _).trans ?_
  rw [jf.horiz, rpi_hcomp_gsymm_vid]
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  refine (vcomp_globular_symm_heq _ _).trans ?_
  rw [Category.assoc]


/-- Interchange with a globular cell on the left. -/
theorem E2_11o_P1 {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} (jf : Conjoint f) (cg : Companion g)
    (M : ob A ⟶ ob B) :
    HEq (hcomp (opTheta jf M cg) cg.p₁)
      (vcomp (globular.symm (((ρ_ M).inv ≫ (λ_ (M ≫ 𝟙 (ob B))).inv) ▷ cg.hat) :
        Cell (𝟙 A) (𝟙 D) _ _)
        (hcomp (hcomp jf.q₁ (hcomp (vid M) cg.p₂)) cg.p₁)) := by
  unfold opTheta
  refine (rpi_hc (heq_reframe _ _ _) (vid_vcomp_heq cg.p₁).symm).trans ?_
  refine (heq_of_eq (interchange _ _ _ _)).trans ?_
  rw [rpi_hcomp_gsymm_vid]

/-- `(q₁ ⊙ (1_M ⊙ p₂)) ⊙ p₁` is a coherence conjugate of `q₁ ⊙ U`. -/
theorem E2_11o_P2 {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} (jf : Conjoint f) (cg : Companion g)
    (M : ob A ⟶ ob B) :
    HEq (hcomp (hcomp jf.q₁ (hcomp (vid M) cg.p₂)) cg.p₁)
      (vcomp (vcomp (globular.symm (α_ (𝟙 (ob A)) (M ≫ 𝟙 (ob B)) cg.hat).hom : Cell (𝟙 A) (𝟙 D) _ _)
        (vcomp (globular.symm (𝟙 (ob A) ◁ ((α_ M (𝟙 (ob B)) cg.hat).hom ≫
            M ◁ ((λ_ cg.hat).hom ≫ (ρ_ cg.hat).inv) ≫ (α_ M cg.hat (𝟙 (ob D))).inv)) :
              Cell (𝟙 A) (𝟙 D) _ _)
          (hcomp jf.q₁ (vid ((M ≫ cg.hat) ≫ 𝟙 (ob D))))))
        (globular.symm (α_ jf.check (M ≫ cg.hat) (𝟙 (ob D))).inv : Cell (𝟙 C) (𝟙 D) _ _)) := by
  refine (rpi_hcomp_assoc_heq _ _ _).trans ?_
  rw [E2_11o_Yp]
  refine (rpi_vc (rpi_vc HEq.rfl (rpi_hcomp_gsymm_right_heq _ _)) HEq.rfl).trans ?_
  exact HEq.rfl


/-- `Θ ⊙ p₁` is a coherence conjugate of `q₁ ⊙ U`. -/
theorem E2_11o_P3 {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} (jf : Conjoint f) (cg : Companion g)
    (M : ob A ⟶ ob B) :
    HEq (hcomp (opTheta jf M cg) cg.p₁)
      (vcomp (globular.symm (((ρ_ M).inv ≫ (λ_ (M ≫ 𝟙 (ob B))).inv) ▷ cg.hat ≫
          ((α_ (𝟙 (ob A)) (M ≫ 𝟙 (ob B)) cg.hat).hom ≫ 𝟙 (ob A) ◁ ((α_ M (𝟙 (ob B)) cg.hat).hom ≫
            M ◁ ((λ_ cg.hat).hom ≫ (ρ_ cg.hat).inv) ≫ (α_ M cg.hat (𝟙 (ob D))).inv))) :
              Cell (𝟙 A) (𝟙 D) _ _)
        (vcomp (hcomp jf.q₁ (vid ((M ≫ cg.hat) ≫ 𝟙 (ob D))))
          (globular.symm (α_ jf.check (M ≫ cg.hat) (𝟙 (ob D))).inv : Cell (𝟙 C) (𝟙 D) _ _))) := by
  refine (E2_11o_P1 jf cg M).trans ?_
  refine (rpi_vc HEq.rfl (E2_11o_P2 jf cg M)).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc (vcomp_assoc_heq _ _ _).symm HEq.rfl)).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl) HEq.rfl)).trans ?_
  refine (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  exact rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl

/-- **Key lemma**: the retraction applied to `Θ` is the identity. -/
theorem E2_11o_key {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} (jf : Conjoint f) (cg : Companion g)
    (M : ob A ⟶ ob B) :
    HEq (vcomp (hcomp jf.q₂ (hcomp (opTheta jf M cg) cg.p₁))
      (globular.symm ((λ_ ((jf.check ≫ M ≫ cg.hat) ≫ 𝟙 (ob D))).hom ≫
        (ρ_ (jf.check ≫ M ≫ cg.hat)).hom) : Cell (𝟙 C) (𝟙 D) _ _))
      (vid (jf.check ≫ M ≫ cg.hat)) := by
  refine (rpi_vc (rpi_hc ((vid_vcomp_heq _).trans (vcomp_vid_heq jf.q₂)).symm
    (E2_11o_P3 jf cg M)) HEq.rfl).trans ?_
  rw [rpi_hcomp_whisker_both, E2_11o_Zq]
  refine (rpi_vc (rpi_vc HEq.rfl (vcomp_globular_symm_heq _ _)) HEq.rfl).trans ?_
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  refine (vcomp_globular_symm_heq _ _).trans ?_
  rw [← gsymm_id]
  apply heq_of_eq
  congr 1
  bicategory

/-- The unitor sandwich around `U ⊙ φ ⊙ U`. -/
theorem E2_11o_sandwich {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} (φ : Cell f g M N) :
    HEq (vcomp (globular.symm ((ρ_ M).inv ≫ (λ_ (M ≫ 𝟙 (ob B))).inv) : Cell (𝟙 A) (𝟙 B) _ _)
      (vcomp (hcomp (hU f) (hcomp φ (hU g)))
        (globular.symm ((λ_ (N ≫ 𝟙 (ob D))).hom ≫ (ρ_ N).hom) : Cell (𝟙 C) (𝟙 D) _ _))) φ := by
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
      (vcomp_globular_symm_heq _ _).symm)).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _).symm).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) (leftUnitor_naturality_heq _)
      HEq.rfl)).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _)).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
      (rightUnitor_naturality_heq φ))).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp)
    (vcomp_globular_symm_heq _ _).symm HEq.rfl).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (gsymm_inv_hom_vcomp_heq (λ_ (M ≫ 𝟙 (ob B))) _)).trans ?_
  exact gsymm_inv_hom_vcomp_heq (ρ_ M) φ

/-- Existence half: `opTheta ; opWrap φ = φ`. -/
theorem opTheta_vcomp_opWrap (jf : Conjoint f) (cg : Companion g) {M : ob A ⟶ ob B}
    {C' D' : V} (h : C ⟶ C') (k : D ⟶ D') {K : ob C' ⟶ ob D'}
    (φ : Cell (f ≫ h) (g ≫ k) M K) :
    vcomp (opTheta jf M cg) (opWrap jf cg h k φ) = φ := by
  apply eq_of_heq
  unfold opTheta opWrap
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp)
    (heq_reframe _ _ _) (heq_reframe _ _ _)).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _).symm).trans ?_
  have hXY : HEq (vcomp (hcomp jf.q₁ (hcomp (vid M) cg.p₂))
      (hcomp (vcomp jf.q₂ (hU h)) (hcomp φ (vcomp cg.p₁ (hU k)))))
      (hcomp (hU (f ≫ h)) (hcomp φ (hU (g ≫ k)))) := by
    rw [← interchange, ← interchange]
    refine hcomp_heq_congr (by simp) (by simp) (by simp) ?_ ?_
    · refine (vcomp_assoc_heq _ _ _).symm.trans ?_
      rw [jf.vert, hU_comp]
      exact vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) (heq_reframe _ _ _) HEq.rfl
    · refine hcomp_heq_congr (by simp) (by simp) (by simp) (vid_vcomp_heq φ) ?_
      refine (vcomp_assoc_heq _ _ _).symm.trans ?_
      rw [cg.vert, hU_comp]
      exact vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) (heq_reframe _ _ _) HEq.rfl
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) hXY HEq.rfl)).trans ?_
  exact E2_11o_sandwich φ


/-- Naturality of the unitor sandwich. -/
theorem E2_11o_natτ {C' D' : V} {h : C ⟶ C'} {k : D ⟶ D'} {N : ob C ⟶ ob D} {K : ob C' ⟶ ob D'}
    (ψ : Cell h k N K) :
    HEq (vcomp (hcomp (hU h) (hcomp ψ (hU k)))
        (globular.symm ((λ_ (K ≫ 𝟙 (ob D'))).hom ≫ (ρ_ K).hom) : Cell (𝟙 C') (𝟙 D') _ _))
      (vcomp (globular.symm ((λ_ (N ≫ 𝟙 (ob D))).hom ≫ (ρ_ N).hom) : Cell (𝟙 C) (𝟙 D) _ _) ψ) := by
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (vcomp_globular_symm_heq _ _).symm).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp)
    (leftUnitor_naturality_heq _) HEq.rfl).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (rightUnitor_naturality_heq ψ)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  exact vcomp_heq_congr (by simp) (by simp) (by simp) (by simp)
    (vcomp_globular_symm_heq _ _) HEq.rfl

/-- Uniqueness half: `opWrap` recovers any factorisation. -/
theorem opWrap_vcomp_opTheta (jf : Conjoint f) (cg : Companion g) {M : ob A ⟶ ob B}
    {C' D' : V} {h : C ⟶ C'} {k : D ⟶ D'} {K : ob C' ⟶ ob D'}
    (ψ : Cell h k (jf.check ≫ M ≫ cg.hat) K) :
    opWrap jf cg h k (vcomp (opTheta jf M cg) ψ) = ψ := by
  apply eq_of_heq
  have e : hcomp (vcomp jf.q₂ (hU h)) (hcomp (vcomp (opTheta jf M cg) ψ) (vcomp cg.p₁ (hU k)))
      = vcomp (hcomp jf.q₂ (hcomp (opTheta jf M cg) cg.p₁)) (hcomp (hU h) (hcomp ψ (hU k))) := by
    rw [interchange, interchange]
  unfold opWrap
  refine (heq_reframe _ _ _).trans ?_
  rw [e]
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
    (E2_11o_natτ ψ)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp)
    (E2_11o_key jf cg M) HEq.rfl).trans ?_
  exact vid_vcomp_heq ψ

end Helpers


section Nat

theorem E2_11o_globular_vcomp_gsymm {A B : V} {P Q R : ob A ⟶ ob B}
    (Z : Cell (𝟙 A) (𝟙 B) P Q) (d : Q ⟶ R) :
    globular (reframe (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
      (vcomp Z (globular.symm d : Cell (𝟙 A) (𝟙 B) Q R))) = globular Z ≫ d := by
  apply globular.symm.injective
  rw [Equiv.symm_apply_apply]
  obtain ⟨a, rfl⟩ := globular.symm.surjective Z
  rw [Equiv.apply_symm_apply]
  exact eq_of_heq ((heq_reframe _ _ _).trans (vcomp_globular_symm_heq a d))

theorem E2_11o_homEquiv₁_nat {B' : Type*} [Bicategory B'] {b c d : B'} {l : b ⟶ c} {r : c ⟶ b}
    (adj : l ⊣ r) {g : b ⟶ d} {h h' : c ⟶ d} (γ : g ⟶ l ≫ h) (β : h ⟶ h') :
    adj.homEquiv₁ (γ ≫ l ◁ β) = adj.homEquiv₁ γ ≫ β := by
  simp only [Adjunction.homEquiv₁_apply]
  calc _ = r ◁ γ ⊗≫ ((r ≫ l) ◁ β ≫ adj.counit ▷ h') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

theorem E2_11o_homEquiv₂_symm_nat {B' : Type*} [Bicategory B'] {a b c : B'} {l : b ⟶ c} {r : c ⟶ b}
    (adj : l ⊣ r) {g : a ⟶ b} {h h' : a ⟶ c} (γ : g ⟶ h ≫ r) (β : h ⟶ h') :
    adj.homEquiv₂.symm (γ ≫ β ▷ r) = adj.homEquiv₂.symm γ ≫ β := by
  simp only [Adjunction.homEquiv₂_symm_apply]
  calc _ = γ ▷ l ⊗≫ (β ▷ (r ≫ l) ≫ h' ◁ adj.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B} {N N' : ob C ⟶ ob D}
  (cf : Companion f) (jf : Conjoint f) (cg : Companion g) (jg : Conjoint g)

theorem E2_11o_nat1 (φ : Cell f g M N) (b : N ⟶ N') :
    cellEquiv₁ cf jg (reframe (Category.comp_id f) (Category.comp_id g)
      (vcomp φ (globular.symm b : Cell (𝟙 C) (𝟙 D) N N'))) =
    cellEquiv₁ cf jg φ ≫ cf.hat ◁ (b ▷ jg.check) := by
  have hc : reframe (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
      (vcomp (hcomp (hcomp cf.p₂ φ) jg.q₁)
        (globular.symm ((cf.hat ◁ b) ▷ jg.check) : Cell (𝟙 A) (𝟙 B) _ _)) =
      hcomp (hcomp cf.p₂ (reframe (Category.comp_id f) (Category.comp_id g)
        (vcomp φ (globular.symm b : Cell (𝟙 C) (𝟙 D) N N')))) jg.q₁ := by
    apply eq_of_heq
    refine (heq_reframe _ _ _).trans ?_
    refine HEq.symm ?_
    refine (hcomp_heq_congr (by simp) (by simp) (by simp)
      (hcomp_heq_congr (by simp) (by simp) (by simp) (vcomp_vid_heq cf.p₂).symm
        (heq_reframe (Category.comp_id f) (Category.comp_id g)
          (vcomp φ (globular.symm b : Cell (𝟙 C) (𝟙 D) N N'))))
      (vcomp_vid_heq jg.q₁).symm).trans ?_
    rw [rpi_hcomp_vid_vcomp_gsymm cf.p₂ φ b, rpi_hcomp_vcomp_gsymm_vid]
  simp only [cellEquiv₁, Equiv.coe_fn_mk]
  rw [← hc, E2_11o_globular_vcomp_gsymm]
  bicategory

theorem E2_11o_chain_nat (φ : Cell f g M N) (b : N ⟶ N') :
    cellEquivChain cf jf cg jg (reframe (Category.comp_id f) (Category.comp_id g)
      (vcomp φ (globular.symm b : Cell (𝟙 C) (𝟙 D) N N'))) = cellEquivChain cf jf cg jg φ ≫ b := by
  unfold cellEquivChain
  simp only [Equiv.trans_apply]
  rw [E2_11o_nat1]
  unfold cellEquiv₂ cellEquiv₄
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
    Category.id_comp]
  have : (cellEquiv₁ cf jg φ ≫ cf.hat ◁ (b ▷ jg.check)) ≫ (α_ cf.hat N' jg.check).inv =
      (cellEquiv₁ cf jg φ ≫ (α_ cf.hat N jg.check).inv) ≫ (cf.hat ◁ b) ▷ jg.check := by
    bicategory
  rw [this, E2_11o_homEquiv₂_symm_nat (companionAdjConjoint cg jg),
    E2_11o_homEquiv₁_nat (companionAdjConjoint cf jf)]

end Nat

section Transport

variable {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B}

theorem E2_11o_opTheta_isOpcartesian (jf : Conjoint f) (cg : Companion g) :
    IsOpcartesian (opTheta jf M cg) := by
  intro C' D' h k K φ
  refine ⟨opWrap jf cg h k φ, opTheta_vcomp_opWrap jf cg h k φ, ?_⟩
  intro y hy
  rw [← hy]
  exact (opWrap_vcomp_opTheta jf cg y).symm

theorem E2_11o_transport {N N' : ob C ⟶ ob D} {θ : Cell f g M N} (hθ : IsOpcartesian θ)
    (e : N ≅ N') {L : Cell f g M N'}
    (hL : HEq L (vcomp θ (globular.symm e.hom : Cell (𝟙 C) (𝟙 D) N N'))) : IsOpcartesian L := by
  intro C' D' h k K φ
  obtain ⟨ψ', hψ', huniq⟩ := hθ h k K φ
  refine ⟨reframe (Category.id_comp h) (Category.id_comp k)
    (vcomp (globular.symm e.inv : Cell (𝟙 C) (𝟙 D) N' N) ψ'), ?_, ?_⟩
  · apply eq_of_heq
    refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) hL
      (heq_reframe _ _ _)).trans ?_
    refine (vcomp_assoc_heq _ _ _).trans ?_
    refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
      (gsymm_inv_hom_vcomp_heq e.symm ψ')).trans ?_
    exact heq_of_eq hψ'
  · intro y hy
    have h1 : vcomp θ (reframe (Category.id_comp h) (Category.id_comp k)
        (vcomp (globular.symm e.hom : Cell (𝟙 C) (𝟙 D) N N') y)) = φ := by
      rw [← hy]
      apply eq_of_heq
      refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl
        (heq_reframe _ _ _)).trans ?_
      refine (vcomp_assoc_heq _ _ _).symm.trans ?_
      exact (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) hL.symm HEq.rfl)
    have h2 := huniq _ h1
    apply eq_of_heq
    refine (gsymm_inv_hom_vcomp_heq e y).symm.trans ?_
    refine HEq.trans ?_ (heq_reframe _ _ _).symm
    refine vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl ?_
    exact (heq_reframe _ _ _).symm.trans (heq_of_eq h2)

end Transport

section Lift

variable {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} (M : ob A ⟶ ob B)
  (cf : Companion f) (jf : Conjoint f) (cg : Companion g) (jg : Conjoint g)

/-- The cell `M ⇒ f̌ ⊙ M ⊙ ĝ` over `(f, g)` corresponding to the identity of `f̌ ⊙ M ⊙ ĝ` under
the bijections (8). -/
noncomputable def opLift : Cell f g M (jf.check ≫ M ≫ cg.hat) :=
  (cellEquivChain cf jf cg jg).symm (𝟙 (jf.check ≫ M ≫ cg.hat))

theorem E2_11o_opLift_eq :
    ∃ e : (jf.check ≫ M ≫ cg.hat) ≅ (jf.check ≫ M ≫ cg.hat),
      HEq (opLift M cf jf cg jg)
        (vcomp (opTheta jf M cg) (globular.symm e.hom : Cell (𝟙 C) (𝟙 D) _ _)) := by
  have hΘ : IsOpcartesian (opTheta jf M cg) := E2_11o_opTheta_isOpcartesian jf cg
  set Θ := opTheta jf M cg with hΘdef
  set L := opLift M cf jf cg jg with hLdef
  obtain ⟨ψ, hψ, -⟩ := hΘ (𝟙 C) (𝟙 D) _
    (reframe (Category.comp_id f).symm (Category.comp_id g).symm L)
  obtain ⟨t, rfl⟩ := globular.symm.surjective ψ
  have hL : HEq L (vcomp Θ (globular.symm t : Cell (𝟙 C) (𝟙 D) _ _)) :=
    (heq_reframe (Category.comp_id f).symm (Category.comp_id g).symm L).symm.trans
      (heq_of_eq hψ.symm)
  have hLe : L = reframe (Category.comp_id f) (Category.comp_id g)
      (vcomp Θ (globular.symm t : Cell (𝟙 C) (𝟙 D) _ _)) :=
    eq_of_heq (hL.trans (heq_reframe _ _ _).symm)
  have hs : cellEquivChain cf jf cg jg Θ ≫ t = 𝟙 _ := by
    rw [← E2_11o_chain_nat cf jf cg jg Θ t, ← hLe]
    exact Equiv.apply_symm_apply _ _
  set s := cellEquivChain cf jf cg jg Θ with hsdef
  have ht : t ≫ s = 𝟙 _ := by
    have hE : cellEquivChain cf jf cg jg (reframe (Category.comp_id f) (Category.comp_id g)
        (vcomp Θ (globular.symm (t ≫ s) : Cell (𝟙 C) (𝟙 D) _ _))) = s := by
      rw [E2_11o_chain_nat cf jf cg jg Θ (t ≫ s), ← Category.assoc, hs, Category.id_comp]
    have hΘ' : reframe (Category.comp_id f) (Category.comp_id g)
        (vcomp Θ (globular.symm (t ≫ s) : Cell (𝟙 C) (𝟙 D) _ _)) = Θ :=
      (cellEquivChain cf jf cg jg).injective hE
    obtain ⟨ψ0, -, hu⟩ := hΘ (𝟙 C) (𝟙 D) _ (reframe (Category.comp_id f).symm
      (Category.comp_id g).symm Θ)
    have e1 : globular.symm (t ≫ s) = ψ0 := hu _ (eq_of_heq
      ((heq_reframe _ _ _).symm.trans ((heq_of_eq hΘ').trans (heq_reframe _ _ _).symm)))
    have e2 : vid (jf.check ≫ M ≫ cg.hat) = ψ0 := hu _ (eq_of_heq
      ((vcomp_vid_heq Θ).trans (heq_reframe _ _ _).symm))
    have : globular.symm (t ≫ s) = globular.symm (𝟙 _) := by rw [gsymm_id]; exact e1.trans e2.symm
    exact globular.symm.injective this
  exact ⟨⟨t, s, ht, hs⟩, hL⟩


/-- **2.11, closing claim (cell form).** The cell given by the last bijection of (8) is
opcartesian. -/
theorem opLift_isOpcartesian : IsOpcartesian (opLift M cf jf cg jg) := by
  obtain ⟨e, he⟩ := E2_11o_opLift_eq M cf jf cg jg
  exact E2_11o_transport (E2_11o_opTheta_isOpcartesian jf cg) e he

end Lift

/-- **2.11, closing claim (cell form, in an equipment).** Every proarrow `M : A ⇸ B` and frame
`(f, g)` out of `(A, B)` have an opcartesian cell `M ⇒ N` over `(f, g)`. -/
theorem equipment_exists_opcartesian (hE : IsEquipment V H) {A B C D : V} (f : A ⟶ C)
    (g : B ⟶ D) (M : ob A ⟶ ob B) :
    ∃ (N : ob C ⟶ ob D) (θ : Cell f g M N), IsOpcartesian θ :=
  ⟨_, opTheta (equipConjoint hE f) M (equipCompanion hE g),
    E2_11o_opTheta_isOpcartesian (equipConjoint hE f) (equipCompanion hE g)⟩

variable (V H) in
/-- The frame functor `(L, R) : 𝔻₁ ⥤ 𝔻₀ × 𝔻₀`, `(M : A ⇸ B) ↦ (A, B)`, `θ ↦ (f, g)`. -/
def frameFunctor : D1Obj.{w} V H ⥤ V × V where
  obj M := (M.A, M.B)
  map θ := (θ.f, θ.g)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **2.11, closing claim.** In an equipment the frame functor `(L, R) : 𝔻₁ → 𝔻₀ × 𝔻₀` is an
opfibration: every morphism `u : (L, R)(M) ⟶ X` of `𝔻₀ × 𝔻₀` has a strongly co-Cartesian lift
with domain `M`. -/
theorem frameFunctor_isOpfibration (hE : IsEquipment V H) {M : D1Obj.{w} V H} {X : V × V}
    (u : (frameFunctor V H).obj M ⟶ X) :
    ∃ (N : D1Obj.{w} V H) (θ : M ⟶ N), (frameFunctor V H).IsStronglyCocartesian u θ := by
  have hop : IsOpcartesian (opTheta (equipConjoint hE u.1) M.M (equipCompanion hE u.2)) :=
    E2_11o_opTheta_isOpcartesian _ _
  let N : D1Obj.{w} V H := ⟨X.1, X.2,
    (equipConjoint hE u.1).check ≫ M.M ≫ (equipCompanion hE u.2).hat⟩
  let θ : M ⟶ N := ⟨u.1, u.2, opTheta (equipConjoint hE u.1) M.M (equipCompanion hE u.2)⟩
  refine ⟨N, θ, ?_⟩
  haveI : (frameFunctor V H).IsHomLift u θ := Functor.IsHomLift.map (p := frameFunctor V H) θ
  refine { universal_property' := ?_ }
  intro Z g φ' hφ'
  have h1 : u ≫ g = (frameFunctor V H).map φ' :=
    IsHomLift.eq_of_isHomLift (frameFunctor V H) (u ≫ g) φ'
  have hf' : φ'.f = u.1 ≫ g.1 := (congrArg Prod.fst h1).symm
  have hg' : φ'.g = u.2 ≫ g.2 := (congrArg Prod.snd h1).symm
  obtain ⟨ψ, hψ, huniq⟩ := hop g.1 g.2 Z.M (reframe hf' hg' φ'.cell)
  refine ⟨⟨g.1, g.2, ψ⟩, ⟨Functor.IsHomLift.map (p := frameFunctor V H)
    (⟨g.1, g.2, ψ⟩ : N ⟶ Z), ?_⟩, ?_⟩
  · exact D1Hom.ext' hf'.symm hg'.symm ((heq_of_eq hψ).trans (heq_reframe _ _ _))
  · rintro χ' ⟨hlift, hcomp⟩
    haveI hl2 : (frameFunctor V H).IsHomLift
        (g : (frameFunctor V H).obj N ⟶ (frameFunctor V H).obj Z) χ' := hlift
    have h2 : g = (frameFunctor V H).map χ' :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (frameFunctor V H) N Z g χ' hl2
    have hf2 : χ'.f = g.1 := (congrArg Prod.fst h2).symm
    have hg2 : χ'.g = g.2 := (congrArg Prod.snd h2).symm
    have hh : HEq (θ ≫ χ').cell φ'.cell := congr_arg_heq (fun x : M ⟶ Z => x.cell) hcomp
    have hy : vcomp (opTheta (equipConjoint hE u.1) M.M (equipCompanion hE u.2))
        (reframe hf2 hg2 χ'.cell) = reframe hf' hg' φ'.cell := by
      apply eq_of_heq
      refine (vcomp_heq_congr rfl rfl hf2.symm hg2.symm HEq.rfl
        (heq_reframe hf2 hg2 χ'.cell)).trans ?_
      exact hh.trans (heq_reframe hf' hg' φ'.cell).symm
    have := huniq _ hy
    exact D1Hom.ext' hf2 hg2 ((heq_reframe _ _ _).symm.trans (heq_of_eq this))


end AlgDB.Double
