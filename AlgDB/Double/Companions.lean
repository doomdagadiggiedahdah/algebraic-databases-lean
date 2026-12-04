import AlgDB.Double.Equipment
import AlgDB.Double.Laws

/-!
# Generic phase-2 lemmas: companions, conjoints, collages (stage 1: statements)

Paper `ref/paper.txt` D2.10 (lines ~464-520), D2.16-2.18 (~717-800).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- `hU` at an identity is the vertical identity cell. -/
theorem hU_id_eq_vid (A : V) : hU (𝟙 A) = vid (𝟙 (ob A)) := by
  rw [hU_id]
  exact (globular.eq_symm_apply.2 (globular_vid _)).symm

/-- The comparison map `ĥ₁ ⟶ ĥ₂` between two companions of `f`. -/
noncomputable def compMap {A B : V} {f : A ⟶ B} (c₁ c₂ : Companion f) : c₁.hat ⟶ c₂.hat :=
  (λ_ c₁.hat).inv ≫ globular (hcomp c₂.p₂ c₁.p₁) ≫ (ρ_ c₂.hat).hom

theorem gsymm_id {A B : V} (M : ob A ⟶ ob B) : globular.symm (𝟙 M) = vid M :=
  (globular.eq_symm_apply.2 (globular_vid _)).symm

/-- `globular.symm` of a composite of three, as a `vcomp` of the pieces (`HEq`). -/
theorem gsymm_comp3_heq {A B : V} {M N P Q : ob A ⟶ ob B} (a : M ⟶ N) (φ : Cell (𝟙 A) (𝟙 B) N P)
    (c : P ⟶ Q) :
    HEq (globular.symm (a ≫ globular φ ≫ c))
      (vcomp (globular.symm a) (vcomp φ (globular.symm c))) := by
  have h1 := (vcomp_globular_symm_heq a (globular φ ≫ c)).symm
  have h2 := (vcomp_globular_symm_heq (globular φ) c).symm
  rw [Equiv.symm_apply_apply] at h2
  exact h1.trans (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp) HEq.rfl h2)

theorem compMap_p₁ {A B : V} {f : A ⟶ B} (c₁ c₂ : Companion f) :
    HEq (vcomp (globular.symm (compMap c₁ c₂)) c₂.p₁) c₁.p₁ := by
  have hrl : globular.symm (ρ_ (𝟙 (ob B))).hom = globular.symm (λ_ (𝟙 (ob B))).hom := by
    rw [← unitors_equal]
  have hU1 : hU (𝟙 B) = vid (𝟙 (ob B)) := hU_id_eq_vid B
  have hv : HEq (vcomp c₂.p₂ c₂.p₁) (hU f) := by rw [c₂.vert]; exact heq_reframe _ _ _
  -- the interchange step
  have hint : vcomp (hcomp c₂.p₂ c₁.p₁) (hcomp c₂.p₁ (hU (𝟙 B))) ≍ hcomp (hU f) c₁.p₁ := by
    rw [← interchange]
    exact hcomp_heq_congr (by simp) (by simp) (by simp) hv (by rw [hU1]; exact vcomp_vid_heq _)
  refine HEq.trans (vcomp_heq_congr (by simp) (by simp) rfl rfl
    (gsymm_comp3_heq _ _ _) HEq.rfl) ?_
  -- assoc and move through
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (vcomp_assoc_heq _ _ _)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
      (rightUnitor_naturality_heq c₂.p₁).symm)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _).symm).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) rfl rfl hint HEq.rfl)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq hrl))).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (leftUnitor_naturality_heq c₁.p₁)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  have hx : HEq (vcomp (globular.symm (λ_ c₁.hat).inv) (globular.symm (λ_ c₁.hat).hom))
      (vid c₁.hat) := by
    refine (vcomp_globular_symm_heq _ _).trans ?_
    rw [Iso.inv_hom_id, gsymm_id]
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl hx HEq.rfl).trans ?_
  exact vid_vcomp_heq _

theorem compMap_p₂ {A B : V} {f : A ⟶ B} (c₁ c₂ : Companion f) :
    HEq (vcomp c₁.p₂ (globular.symm (compMap c₁ c₂))) c₂.p₂ := by
  have hrl : globular.symm (ρ_ (𝟙 (ob A))).hom = globular.symm (λ_ (𝟙 (ob A))).hom := by
    rw [← unitors_equal]
  have hU1 : hU (𝟙 A) = vid (𝟙 (ob A)) := hU_id_eq_vid A
  have hv : HEq (vcomp c₁.p₂ c₁.p₁) (hU f) := by rw [c₁.vert]; exact heq_reframe _ _ _
  have hint : vcomp (hcomp (hU (𝟙 A)) c₁.p₂) (hcomp c₂.p₂ c₁.p₁) ≍ hcomp c₂.p₂ (hU f) := by
    rw [← interchange]
    exact hcomp_heq_congr (by simp) (by simp) (by simp) (by rw [hU1]; exact vid_vcomp_heq _) hv
  refine HEq.trans (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (gsymm_comp3_heq _ _ _)) ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
    (leftUnitor_inv_naturality_heq c₁.p₂).symm HEq.rfl).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _).symm).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) rfl rfl hint HEq.rfl)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (rightUnitor_naturality_heq c₂.p₂)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  have hx : HEq (vcomp (globular.symm (λ_ (𝟙 (ob A))).inv) (globular.symm (ρ_ (𝟙 (ob A))).hom))
      (vid (𝟙 (ob A))) := by
    rw [hrl]
    refine (vcomp_globular_symm_heq _ _).trans ?_
    rw [Iso.inv_hom_id, gsymm_id]
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl hx HEq.rfl).trans ?_
  exact vid_vcomp_heq _

theorem compMap_self {A B : V} {f : A ⟶ B} (c : Companion f) : compMap c c = 𝟙 c.hat := by
  have h : globular (hcomp c.p₂ c.p₁) = (λ_ c.hat).hom ≫ (ρ_ c.hat).inv := by
    rw [c.horiz]; exact globular.apply_symm_apply _
  unfold compMap
  rw [h]
  simp

/-- A globular endo-cell fixing the binding cell `p₁` is the identity. -/
theorem companion_endo_unique {A B : V} {f : A ⟶ B} (c : Companion f) (x : c.hat ⟶ c.hat)
    (hx : HEq (vcomp (globular.symm x) c.p₁) c.p₁) : x = 𝟙 c.hat := by
  have hΦ : (𝟙 (ob A) ◁ x) ≫ globular (hcomp c.p₂ c.p₁) = globular (hcomp c.p₂ c.p₁) := by
    have e1 : (𝟙 (ob A) ◁ x) = globular (hcomp (vid (𝟙 (ob A))) (globular.symm x)) := by
      rw [globular_hcomp_vid_left, Equiv.apply_symm_apply]
    rw [e1, ← globular_gcomp]
    congr 1
    apply eq_of_heq
    unfold gcomp
    refine (heq_reframe _ _ _).trans ?_
    rw [← interchange]
    exact hcomp_heq_congr (by simp) (by simp) (by simp) (vid_vcomp_heq _) hx
  have hc := compMap_self c
  unfold compMap at hc
  calc x = x ≫ ((λ_ c.hat).inv ≫ globular (hcomp c.p₂ c.p₁) ≫ (ρ_ c.hat).hom) := by
        rw [hc, Category.comp_id]
    _ = (λ_ c.hat).inv ≫ ((𝟙 (ob A) ◁ x) ≫ globular (hcomp c.p₂ c.p₁)) ≫ (ρ_ c.hat).hom := by
        rw [← Category.assoc, leftUnitor_inv_naturality]; simp
    _ = 𝟙 c.hat := by rw [hΦ, hc]

/-- Cartesian `p₁` plus the vertical law forces the horizontal law of a companion. -/
theorem companion_horiz_of_cartesian {A B : V} {f : A ⟶ B} {hat : ob A ⟶ ob B}
    {p₁ : Cell f (𝟙 B) hat (𝟙 (ob B))} (hp : IsCartesian p₁)
    {p₂ : Cell (𝟙 A) f (𝟙 (ob A)) hat}
    (hv : vcomp p₂ p₁ = reframe (Category.id_comp f).symm (Category.comp_id f).symm (hU f)) :
    hcomp p₂ p₁ = globular.symm ((λ_ hat).hom ≫ (ρ_ hat).inv) := by
  have hrl : globular.symm (ρ_ (𝟙 (ob B))).hom = globular.symm (λ_ (𝟙 (ob B))).hom := by
    rw [← unitors_equal]
  have hU1 : hU (𝟙 B) = vid (𝟙 (ob B)) := hU_id_eq_vid B
  have hvv : HEq (vcomp p₂ p₁) (hU f) := by rw [hv]; exact (heq_reframe _ _ _).symm.symm
  obtain ⟨ψ, _, huniq⟩ := hp (𝟙 A) (𝟙 B) (𝟙 (ob A) ≫ hat)
    (vcomp (globular.symm (λ_ hat).hom) p₁)
  have e1 := huniq (globular.symm (λ_ hat).hom) rfl
  have hint : vcomp (hcomp p₂ p₁) (hcomp p₁ (hU (𝟙 B))) ≍ hcomp (hU f) p₁ := by
    rw [← interchange]
    exact hcomp_heq_congr (by simp) (by simp) (by simp) hvv
      (by rw [hU1]; exact vcomp_vid_heq _)
  have e2 := huniq (globular.symm (globular (hcomp p₂ p₁) ≫ (ρ_ hat).hom)) (by
    apply eq_of_heq
    refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
      (vcomp_globular_symm_heq _ _).symm HEq.rfl).trans ?_
    rw [Equiv.symm_apply_apply]
    refine (vcomp_assoc_heq _ _ _).trans ?_
    refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
      (rightUnitor_naturality_heq p₁).symm).trans ?_
    refine (vcomp_assoc_heq _ _ _).symm.trans ?_
    refine (vcomp_heq_congr (by simp) (by simp) rfl rfl hint HEq.rfl).trans ?_
    refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq hrl)).trans ?_
    exact leftUnitor_naturality_heq p₁)
  have e3 : globular (hcomp p₂ p₁) ≫ (ρ_ hat).hom = (λ_ hat).hom :=
    globular.symm.injective (e2.trans e1.symm)
  have e4 : globular (hcomp p₂ p₁) = (λ_ hat).hom ≫ (ρ_ hat).inv := by
    rw [← e3]; simp
  rw [← e4, Equiv.symm_apply_apply]

/-- Cartesian `q₂` plus the vertical law forces the horizontal law of a conjoint. -/
theorem conjoint_horiz_of_cartesian {A B : V} {f : A ⟶ B} {check : ob B ⟶ ob A}
    {q₂ : Cell (𝟙 B) f check (𝟙 (ob B))} (hp : IsCartesian q₂)
    {q₁ : Cell f (𝟙 A) (𝟙 (ob A)) check}
    (hv : vcomp q₁ q₂ = reframe (Category.comp_id f).symm (Category.id_comp f).symm (hU f)) :
    hcomp q₂ q₁ = globular.symm ((ρ_ check).hom ≫ (λ_ check).inv) := by
  have hrl : globular.symm (ρ_ (𝟙 (ob B))).hom = globular.symm (λ_ (𝟙 (ob B))).hom := by
    rw [← unitors_equal]
  have hU1 : hU (𝟙 B) = vid (𝟙 (ob B)) := hU_id_eq_vid B
  have hvv : HEq (vcomp q₁ q₂) (hU f) := by rw [hv]; exact (heq_reframe _ _ _).symm.symm
  obtain ⟨ψ, _, huniq⟩ := hp (𝟙 B) (𝟙 A) (check ≫ 𝟙 (ob A))
    (vcomp (globular.symm (ρ_ check).hom) q₂)
  have e1 := huniq (globular.symm (ρ_ check).hom) rfl
  have hint : vcomp (hcomp q₂ q₁) (hcomp (hU (𝟙 B)) q₂) ≍ hcomp q₂ (hU f) := by
    rw [← interchange]
    exact hcomp_heq_congr (by simp) (by simp) (by simp)
      (by rw [hU1]; exact vcomp_vid_heq _) hvv
  have e2 := huniq (globular.symm (globular (hcomp q₂ q₁) ≫ (λ_ check).hom)) (by
    apply eq_of_heq
    refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
      (vcomp_globular_symm_heq _ _).symm HEq.rfl).trans ?_
    rw [Equiv.symm_apply_apply]
    refine (vcomp_assoc_heq _ _ _).trans ?_
    refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
      (leftUnitor_naturality_heq q₂).symm).trans ?_
    refine (vcomp_assoc_heq _ _ _).symm.trans ?_
    refine (vcomp_heq_congr (by simp) (by simp) rfl rfl hint HEq.rfl).trans ?_
    refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq hrl.symm)).trans ?_
    exact rightUnitor_naturality_heq q₂)
  have e3 : globular (hcomp q₂ q₁) ≫ (λ_ check).hom = (ρ_ check).hom :=
    globular.symm.injective (e2.trans e1.symm)
  have e4 : globular (hcomp q₂ q₁) = (ρ_ check).hom ≫ (λ_ check).inv := by
    rw [← e3]; simp
  rw [← e4, Equiv.symm_apply_apply]

/-- **D2.10 ("equivalently", fibration ⇒ companions).** In an equipment every vertical arrow has
a companion. -/
theorem companion_of_equipment (hE : IsEquipment V H) {A B : V} (f : A ⟶ B) :
    Nonempty (Companion f) := by
  obtain ⟨hat, p₁, hp⟩ := hE f (𝟙 B) (𝟙 (ob B))
  obtain ⟨p₂, hp₂, _⟩ := hp (𝟙 A) f (𝟙 (ob A))
    (reframe (Category.id_comp f).symm (Category.comp_id f).symm (hU f))
  exact ⟨⟨hat, p₁, p₂, hp₂, companion_horiz_of_cartesian hp hp₂⟩⟩

/-- **D2.10 ("equivalently", fibration ⇒ conjoints).** In an equipment every vertical arrow has
a conjoint. -/
theorem conjoint_of_equipment (hE : IsEquipment V H) {A B : V} (f : A ⟶ B) :
    Nonempty (Conjoint f) := by
  obtain ⟨check, q₂, hp⟩ := hE (𝟙 B) f (𝟙 (ob B))
  obtain ⟨q₁, hq₁, _⟩ := hp f (𝟙 A) (𝟙 (ob A))
    (reframe (Category.comp_id f).symm (Category.id_comp f).symm (hU f))
  exact ⟨⟨check, q₁, q₂, hq₁, conjoint_horiz_of_cartesian hp hq₁⟩⟩

/-- **Companions are unique up to a globular iso**, compatible with the binding cells. -/
theorem companion_unique {A B : V} {f : A ⟶ B} (c₁ c₂ : Companion f) :
    ∃ e : c₁.hat ≅ c₂.hat,
      reframe (Category.id_comp f) (Category.id_comp (𝟙 B))
        (vcomp (globular.symm e.hom) c₂.p₁) = c₁.p₁ ∧
      reframe (Category.id_comp (𝟙 A)) (Category.comp_id f)
        (vcomp c₁.p₂ (globular.symm e.hom)) = c₂.p₂ := by
  have key : ∀ (c₁ c₂ : Companion f), compMap c₁ c₂ ≫ compMap c₂ c₁ = 𝟙 c₁.hat := by
    intro c₁ c₂
    apply companion_endo_unique
    refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
      (vcomp_globular_symm_heq _ _).symm HEq.rfl).trans ?_
    refine (vcomp_assoc_heq _ _ _).trans ?_
    refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (compMap_p₁ c₂ c₁)).trans ?_
    exact compMap_p₁ c₁ c₂
  refine ⟨⟨compMap c₁ c₂, compMap c₂ c₁, key c₁ c₂, key c₂ c₁⟩, ?_, ?_⟩
  · exact (reframe_eq_iff_heq _ _ _ _).2 (compMap_p₁ c₁ c₂)
  · exact (reframe_eq_iff_heq _ _ _ _).2 (compMap_p₂ c₁ c₂)

/-- The comparison map `ˇc₁ ⟶ ˇc₂` between two conjoints of `f`. -/
noncomputable def conjMap {A B : V} {f : A ⟶ B} (c₁ c₂ : Conjoint f) : c₁.check ⟶ c₂.check :=
  (ρ_ c₁.check).inv ≫ globular (hcomp c₁.q₂ c₂.q₁) ≫ (λ_ c₂.check).hom

theorem conjMap_q₁ {A B : V} {f : A ⟶ B} (c₁ c₂ : Conjoint f) :
    HEq (vcomp c₁.q₁ (globular.symm (conjMap c₁ c₂))) c₂.q₁ := by
  have hrl : globular.symm (ρ_ (𝟙 (ob A))).hom = globular.symm (λ_ (𝟙 (ob A))).hom := by
    rw [← unitors_equal]
  have hU1 : hU (𝟙 A) = vid (𝟙 (ob A)) := hU_id_eq_vid A
  have hv : HEq (vcomp c₁.q₁ c₁.q₂) (hU f) := by rw [c₁.vert]; exact heq_reframe _ _ _
  have hint : vcomp (hcomp c₁.q₁ (hU (𝟙 A))) (hcomp c₁.q₂ c₂.q₁) ≍ hcomp (hU f) c₂.q₁ := by
    rw [← interchange]
    exact hcomp_heq_congr (by simp) (by simp) (by simp) hv (by rw [hU1]; exact vid_vcomp_heq _)
  refine HEq.trans (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (gsymm_comp3_heq _ _ _)) ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
    (rightUnitor_inv_naturality_heq c₁.q₁).symm HEq.rfl).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _).symm).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) rfl rfl hint HEq.rfl)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (leftUnitor_naturality_heq c₂.q₁)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  have hx : HEq (vcomp (globular.symm (ρ_ (𝟙 (ob A))).inv) (globular.symm (λ_ (𝟙 (ob A))).hom))
      (vid (𝟙 (ob A))) := by
    rw [← hrl]
    refine (vcomp_globular_symm_heq _ _).trans ?_
    rw [Iso.inv_hom_id, gsymm_id]
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl hx HEq.rfl).trans ?_
  exact vid_vcomp_heq _

theorem conjMap_q₂ {A B : V} {f : A ⟶ B} (c₁ c₂ : Conjoint f) :
    HEq (vcomp (globular.symm (conjMap c₁ c₂)) c₂.q₂) c₁.q₂ := by
  have hrl : globular.symm (ρ_ (𝟙 (ob B))).hom = globular.symm (λ_ (𝟙 (ob B))).hom := by
    rw [← unitors_equal]
  have hU1 : hU (𝟙 B) = vid (𝟙 (ob B)) := hU_id_eq_vid B
  have hv : HEq (vcomp c₂.q₁ c₂.q₂) (hU f) := by rw [c₂.vert]; exact heq_reframe _ _ _
  have hint : vcomp (hcomp c₁.q₂ c₂.q₁) (hcomp (hU (𝟙 B)) c₂.q₂) ≍ hcomp c₁.q₂ (hU f) := by
    rw [← interchange]
    exact hcomp_heq_congr (by simp) (by simp) (by simp) (by rw [hU1]; exact vcomp_vid_heq _) hv
  refine HEq.trans (vcomp_heq_congr (by simp) (by simp) rfl rfl
    (gsymm_comp3_heq _ _ _) HEq.rfl) ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (vcomp_assoc_heq _ _ _)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
      (leftUnitor_naturality_heq c₂.q₂).symm)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _).symm).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) rfl rfl hint HEq.rfl)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq hrl.symm))).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (rightUnitor_naturality_heq c₁.q₂)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  have hx : HEq (vcomp (globular.symm (ρ_ c₁.check).inv) (globular.symm (ρ_ c₁.check).hom))
      (vid c₁.check) := by
    refine (vcomp_globular_symm_heq _ _).trans ?_
    rw [Iso.inv_hom_id, gsymm_id]
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl hx HEq.rfl).trans ?_
  exact vid_vcomp_heq _

theorem conjMap_self {A B : V} {f : A ⟶ B} (c : Conjoint f) : conjMap c c = 𝟙 c.check := by
  have h : globular (hcomp c.q₂ c.q₁) = (ρ_ c.check).hom ≫ (λ_ c.check).inv := by
    rw [c.horiz]; exact globular.apply_symm_apply _
  unfold conjMap
  rw [h]
  simp

/-- A globular endo-cell fixing the binding cell `q₂` is the identity. -/
theorem conjoint_endo_unique {A B : V} {f : A ⟶ B} (c : Conjoint f) (x : c.check ⟶ c.check)
    (hx : HEq (vcomp (globular.symm x) c.q₂) c.q₂) : x = 𝟙 c.check := by
  have hΦ : (x ▷ 𝟙 (ob A)) ≫ globular (hcomp c.q₂ c.q₁) = globular (hcomp c.q₂ c.q₁) := by
    have e1 : (x ▷ 𝟙 (ob A)) = globular (hcomp (globular.symm x) (vid (𝟙 (ob A)))) := by
      rw [globular_hcomp_vid_right, Equiv.apply_symm_apply]
    rw [e1, ← globular_gcomp]
    congr 1
    apply eq_of_heq
    unfold gcomp
    refine (heq_reframe _ _ _).trans ?_
    rw [← interchange]
    exact hcomp_heq_congr (by simp) (by simp) (by simp) hx (vid_vcomp_heq _)
  have hc := conjMap_self c
  unfold conjMap at hc
  calc x = x ≫ ((ρ_ c.check).inv ≫ globular (hcomp c.q₂ c.q₁) ≫ (λ_ c.check).hom) := by
        rw [hc, Category.comp_id]
    _ = (ρ_ c.check).inv ≫ ((x ▷ 𝟙 (ob A)) ≫ globular (hcomp c.q₂ c.q₁)) ≫ (λ_ c.check).hom := by
        rw [← Category.assoc, rightUnitor_inv_naturality]; simp
    _ = 𝟙 c.check := by rw [hΦ, hc]

/-- **Conjoints are unique up to a globular iso**, compatible with the binding cells. -/
theorem conjoint_unique {A B : V} {f : A ⟶ B} (c₁ c₂ : Conjoint f) :
    ∃ e : c₁.check ≅ c₂.check,
      reframe (Category.comp_id f) (Category.id_comp (𝟙 A))
        (vcomp c₁.q₁ (globular.symm e.hom)) = c₂.q₁ ∧
      reframe (Category.id_comp (𝟙 B)) (Category.id_comp f)
        (vcomp (globular.symm e.hom) c₂.q₂) = c₁.q₂ := by
  have key : ∀ (c₁ c₂ : Conjoint f), conjMap c₁ c₂ ≫ conjMap c₂ c₁ = 𝟙 c₁.check := by
    intro c₁ c₂
    apply conjoint_endo_unique
    refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
      (vcomp_globular_symm_heq _ _).symm HEq.rfl).trans ?_
    refine (vcomp_assoc_heq _ _ _).trans ?_
    refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (conjMap_q₂ c₂ c₁)).trans ?_
    exact conjMap_q₂ c₁ c₂
  refine ⟨⟨conjMap c₁ c₂, conjMap c₂ c₁, key c₁ c₂, key c₂ c₁⟩, ?_, ?_⟩
  · exact (reframe_eq_iff_heq _ _ _ _).2 (conjMap_q₁ c₁ c₂)
  · exact (reframe_eq_iff_heq _ _ _ _).2 (conjMap_q₂ c₁ c₂)

/-- Extract the factorization of a collage as an `HEq`. -/
theorem IsCollage.exists_heq {A B X : V} {M : ob A ⟶ ob B} {iA : A ⟶ X} {iB : B ⟶ X}
    {μ : Cell iA iB M (𝟙 (ob X))} (h : IsCollage M iA iB μ) {Y : V} (fA : A ⟶ Y) (fB : B ⟶ Y)
    (φ : Cell fA fB M (𝟙 (ob Y))) :
    ∃ k : X ⟶ Y, ∃ (_ : iA ≫ k = fA) (_ : iB ≫ k = fB), HEq (vcomp μ (hU k)) φ := by
  obtain ⟨k, ⟨h₁, h₂, e⟩, -⟩ := h fA fB φ
  exact ⟨k, h₁, h₂, (reframe_eq_iff_heq h₁ h₂ _ _).1 e⟩

/-- Uniqueness half of a collage, in `HEq` form. -/
theorem IsCollage.unique_heq {A B X : V} {M : ob A ⟶ ob B} {iA : A ⟶ X} {iB : B ⟶ X}
    {μ : Cell iA iB M (𝟙 (ob X))} (h : IsCollage M iA iB μ) {Y : V} {fA : A ⟶ Y} {fB : B ⟶ Y}
    {φ : Cell fA fB M (𝟙 (ob Y))} {k k' : X ⟶ Y} (h₁ : iA ≫ k = fA) (h₂ : iB ≫ k = fB)
    (e : HEq (vcomp μ (hU k)) φ) (h₁' : iA ≫ k' = fA) (h₂' : iB ≫ k' = fB)
    (e' : HEq (vcomp μ (hU k')) φ) : k = k' := by
  obtain ⟨k₀, _, hk₀⟩ := h fA fB φ
  have a := hk₀ k ⟨h₁, h₂, (reframe_eq_iff_heq h₁ h₂ _ _).2 e⟩
  have b := hk₀ k' ⟨h₁', h₂', (reframe_eq_iff_heq h₁' h₂' _ _).2 e'⟩
  exact a.trans b.symm

/-- **Collages are unique up to iso**, commuting with the inclusions and the universal cells. -/
theorem collage_unique {A B X X' : V} {M : ob A ⟶ ob B} {iA : A ⟶ X} {iB : B ⟶ X}
    {μ : Cell iA iB M (𝟙 (ob X))} {iA' : A ⟶ X'} {iB' : B ⟶ X'}
    {μ' : Cell iA' iB' M (𝟙 (ob X'))} (h : IsCollage M iA iB μ) (h' : IsCollage M iA' iB' μ') :
    ∃ (e : X ≅ X') (h₁ : iA ≫ e.hom = iA') (h₂ : iB ≫ e.hom = iB'),
      reframe h₁ h₂ (vcomp μ (hU e.hom)) = μ' := by
  obtain ⟨k, k1, k2, ek⟩ := h.exists_heq iA' iB' μ'
  obtain ⟨l, l1, l2, el⟩ := h'.exists_heq iA iB μ
  have hkl : k ≫ l = 𝟙 X := by
    refine h.unique_heq (φ := μ) (by rw [← Category.assoc, k1, l1]) (by rw [← Category.assoc, k2, l2])
      ?_ (Category.comp_id _) (Category.comp_id _) ?_
    · rw [hU_comp]
      refine (vcomp_assoc_heq μ (hU k) (hU l)).symm.trans ?_
      exact (vcomp_heq_congr k1 k2 rfl rfl ek HEq.rfl).trans el
    · rw [hU_id, ← (show vid (𝟙 (ob X)) = globular.symm (𝟙 (𝟙 (ob X))) from
        (globular.eq_symm_apply.2 (globular_vid _)))]
      exact vcomp_vid_heq μ
  have hlk : l ≫ k = 𝟙 X' := by
    refine h'.unique_heq (φ := μ') (by rw [← Category.assoc, l1, k1]) (by rw [← Category.assoc, l2, k2])
      ?_ (Category.comp_id _) (Category.comp_id _) ?_
    · rw [hU_comp]
      refine (vcomp_assoc_heq μ' (hU l) (hU k)).symm.trans ?_
      exact (vcomp_heq_congr l1 l2 rfl rfl el HEq.rfl).trans ek
    · rw [hU_id, ← (show vid (𝟙 (ob X')) = globular.symm (𝟙 (𝟙 (ob X'))) from
        (globular.eq_symm_apply.2 (globular_vid _)))]
      exact vcomp_vid_heq μ'
  exact ⟨⟨k, l, hkl, hlk⟩, k1, k2, (reframe_eq_iff_heq k1 k2 _ _).2 ek⟩

end AlgDB.Double
