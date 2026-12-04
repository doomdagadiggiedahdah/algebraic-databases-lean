import AlgDB.Double.Companions
import AlgDB.Double.CompanionsRestrict

/-!
# D2.10(b): the converse (companions and conjoints ⇒ equipment)  [phase A: statements]

Paper `ref/paper.txt` lines 470-476 (Definition 2.10):
"Equivalently, an equipment is a double category in which every vertical arrow `f : A → B` has a
companion `f̂ : A ⇸ B` and a conjoint `f̌ : B ⇸ A`, with 2-cells subject to some equations
(see [34]); on that reading the cartesian lifting of a proarrow `N` along `(f, g)` is
`N(f, g) ≅ f̂ ⊙ N ⊙ ǧ`."

Symbol mapping: "equipment" = `IsEquipment V H`; "has a companion" = `Nonempty (Companion f)`;
"has a conjoint" = `Nonempty (Conjoint f)`. The "2-cells satisfying certain equations" are the
fields `p₁ p₂ vert horiz` / `q₁ q₂ vert horiz` of those structures. `Nonempty` (not data) is right
for a Prop-level iff, since the paper only asserts existence.

Non-vacuity: `AlgDB.HData.P8_14_dataDouble : IsEquipment (Schema 𝒯) (HData 𝒯)` is a double
category known to be an equipment, so both directions of the iff have an inhabited instance.

Proof sketch (phase B). Given a niche `(f, g, N)` with `f : A ⟶ C`, `g : B ⟶ D`, `N : C ⇸ D`,
take `M := f̂ ⊙ N ⊙ ǧ`, where `f̂ : A ⇸ C` is the companion of `f` and `ǧ : D ⇸ B` the conjoint of
`g` (in `H`: `f̂ ⊙ N ⊙ ǧ : A ⇸ B`). The cartesian cell `M ⇒ N` over `(f, g)` is the horizontal
composite of `f̂`'s cell `p₁ : f̂ ⇒ U_C` (over `(f, 1)`), `N` (identity cell), and `ǧ`'s cell
`q₂ : ǧ ⇒ U_D` (over `(1, g)`), followed by the unit-unitor identifications `U_C ⊙ N ⊙ U_D ≅ N`.
Given `φ : K ⇒ N` over `(f' ≫ f, g' ≫ g)`, the factorisation `ψ : K ⇒ M` over `(f', g')` is
`φ` sandwiched between `U_{f'} ; p₂ : U_{A'} ⇒ f̂` (over `(f', f' ≫ f)`) and
`U_{g'} ; q₁ : U_{B'} ⇒ ǧ` (over `(g' ≫ g, g')`), after the unit-unitor identifications
`K ≅ U ⊙ K ⊙ U`. The equations `vert` and `hU_comp` give `ψ ; θ = φ`; for uniqueness, the
globular case `restrictPasteInv θ = 1` (`cf.horiz`, `cg.horiz`) reduces any factorisation
`ψ' ; θ = φ` to `ψ' = ψ` by sliding `ψ'` through the unitors and interchange.
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- Wrapping a cell `φ` over `(f' ≫ f, g' ≫ g)` into a cell `K ⇒ f̂ ⊙ N ⊙ ǧ` over `(f', g')`:
unitors `K ≅ U ⊙ K ⊙ U`, then `(U_{f'} ; p₂) ⊙ φ ⊙ (U_{g'} ; q₁)`. -/
noncomputable def wrapF {A' B' A B C D : V} {f' : A' ⟶ A} {g' : B' ⟶ B} {f : A ⟶ C} {g : B ⟶ D}
    (cf : Companion f) (cg : Conjoint g) {K : ob A' ⟶ ob B'} {N : ob C ⟶ ob D}
    (φ : Cell (f' ≫ f) (g' ≫ g) K N) : Cell f' g' K (cf.hat ≫ N ≫ cg.check) :=
  reframe (Category.id_comp f') (Category.id_comp g')
    (vcomp (globular.symm ((ρ_ K).inv ≫ (λ_ (K ≫ 𝟙 (ob B'))).inv) : Cell (𝟙 A') (𝟙 B') _ _)
      (reframe (Category.comp_id f') (Category.comp_id g')
        (hcomp (vcomp (hU f') cf.p₂) (hcomp φ (vcomp (hU g') cg.q₁)))))

/-- `restrictPasteInv` of `restrictPaste` is the identity (case `ψ = 1` of L2b). -/
theorem rpi_rp {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} (N : ob C ⟶ ob D)
    (cf : Companion f) (cg : Conjoint g) :
    restrictPasteInv (restrictPaste cf N cg) cf cg = vid (cf.hat ≫ N ≫ cg.check) := by
  have hψ : vcomp (vid (cf.hat ≫ N ≫ cg.check)) (restrictPaste cf N cg) =
      reframe (Category.id_comp f).symm (Category.id_comp g).symm (restrictPaste cf N cg) :=
    eq_of_heq ((vid_vcomp_heq _).trans (heq_reframe _ _ _).symm)
  have h := factor_gcomp_restrictPasteInv (restrictPaste cf N cg) cf cg (vid _) hψ
  have e : gcomp (vid (cf.hat ≫ N ≫ cg.check)) (restrictPasteInv (restrictPaste cf N cg) cf cg) =
      restrictPasteInv (restrictPaste cf N cg) cf cg :=
    eq_of_heq ((heq_reframe _ _ _).trans (vid_vcomp_heq _))
  exact e.symm.trans h

/-- Framed version of `rpi_slide`: slide `ψ` through the unitors. -/
theorem rpi_slide_framed {A' B' A B : V} {f' : A' ⟶ A} {g' : B' ⟶ B} {K : ob A' ⟶ ob B'}
    {X : ob A ⟶ ob B} (ψ : Cell f' g' K X) :
    HEq (vcomp ψ (globular.symm ((ρ_ X).inv ≫ (λ_ (X ≫ 𝟙 (ob B))).inv) : Cell (𝟙 A) (𝟙 B) _ _))
      (vcomp (globular.symm ((ρ_ K).inv ≫ (λ_ (K ≫ 𝟙 (ob B'))).inv) : Cell (𝟙 A') (𝟙 B') _ _)
        (hcomp (hU f') (hcomp ψ (hU g')))) := by
  refine (rpi_vc HEq.rfl (vcomp_globular_symm_heq _ _).symm).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (rpi_vc (rightUnitor_inv_naturality_heq ψ).symm HEq.rfl).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (rpi_vc HEq.rfl (leftUnitor_inv_naturality_heq (hcomp ψ (hU g'))).symm).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  exact rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl

/-- Uniqueness half: `wrapF` recovers any factorisation. -/
theorem wrapF_vcomp_unique {A' B' A B C D : V} {f' : A' ⟶ A} {g' : B' ⟶ B} {f : A ⟶ C}
    {g : B ⟶ D} (cf : Companion f) (cg : Conjoint g) {K : ob A' ⟶ ob B'} {N : ob C ⟶ ob D}
    (ψ : Cell f' g' K (cf.hat ≫ N ≫ cg.check)) :
    wrapF cf cg (vcomp ψ (restrictPaste cf N cg)) = ψ := by
  apply eq_of_heq
  have hk : HEq (vcomp (globular.symm ((ρ_ (cf.hat ≫ N ≫ cg.check)).inv ≫
        (λ_ ((cf.hat ≫ N ≫ cg.check) ≫ 𝟙 (ob B))).inv) : Cell (𝟙 A) (𝟙 B) _ _)
      (hcomp cf.p₂ (hcomp (restrictPaste cf N cg) cg.q₁))) (vid (cf.hat ≫ N ≫ cg.check)) := by
    have h := rpi_rp N cf cg
    unfold restrictPasteInv gcomp at h
    exact (heq_reframe _ _ _).symm.trans (heq_of_eq h)
  have e : vcomp (hcomp (hU f') (hcomp ψ (hU g'))) (hcomp cf.p₂ (hcomp (restrictPaste cf N cg) cg.q₁))
      = hcomp (vcomp (hU f') cf.p₂) (hcomp (vcomp ψ (restrictPaste cf N cg))
          (vcomp (hU g') cg.q₁)) := by
    rw [interchange, interchange]
  have chain : HEq ψ (vcomp (globular.symm ((ρ_ K).inv ≫ (λ_ (K ≫ 𝟙 (ob B'))).inv) :
      Cell (𝟙 A') (𝟙 B') _ _) (hcomp (vcomp (hU f') cf.p₂)
        (hcomp (vcomp ψ (restrictPaste cf N cg)) (vcomp (hU g') cg.q₁)))) := by
    refine (vcomp_vid_heq ψ).symm.trans ?_
    refine (rpi_vc HEq.rfl hk.symm).trans ?_
    refine (vcomp_assoc_heq _ _ _).symm.trans ?_
    refine (rpi_vc (rpi_slide_framed ψ) HEq.rfl).trans ?_
    refine (vcomp_assoc_heq _ _ _).trans ?_
    exact rpi_vc HEq.rfl (heq_of_eq e)
  unfold wrapF
  refine (heq_reframe _ _ _).trans ?_
  refine (rpi_vc HEq.rfl (heq_reframe _ _ _)).trans ?_
  exact chain.symm

/-- Existence half: `wrapF φ ; restrictPaste = φ`. -/
theorem wrapF_vcomp_rp {A' B' A B C D : V} {f' : A' ⟶ A} {g' : B' ⟶ B} {f : A ⟶ C}
    {g : B ⟶ D} (cf : Companion f) (cg : Conjoint g) {K : ob A' ⟶ ob B'} {N : ob C ⟶ ob D}
    (φ : Cell (f' ≫ f) (g' ≫ g) K N) :
    vcomp (wrapF cf cg φ) (restrictPaste cf N cg) = φ := by
  apply eq_of_heq
  unfold wrapF restrictPaste
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp)
    (heq_reframe _ _ _) (heq_reframe _ _ _)).trans ?_
  refine (rpi_vc (rpi_vc HEq.rfl (heq_reframe _ _ _)) HEq.rfl).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _).symm).trans ?_
  have hXY : HEq (vcomp (hcomp (vcomp (hU f') cf.p₂) (hcomp φ (vcomp (hU g') cg.q₁)))
      (hcomp cf.p₁ (hcomp (vid N) cg.q₂)))
      (hcomp (hU (f' ≫ f)) (hcomp φ (hU (g' ≫ g)))) := by
    rw [← interchange, ← interchange]
    refine hcomp_heq_congr (by simp) (by simp) (by simp) ?_ ?_
    · refine (vcomp_assoc_heq _ _ _).trans ?_
      rw [cf.vert, hU_comp]
      exact vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (heq_reframe _ _ _)
    · refine hcomp_heq_congr (by simp) (by simp) (by simp) (vcomp_vid_heq φ) ?_
      refine (vcomp_assoc_heq _ _ _).trans ?_
      rw [cg.vert, hU_comp]
      exact vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (heq_reframe _ _ _)
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) rfl rfl hXY HEq.rfl)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
      (vcomp_globular_symm_heq _ _).symm)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _).symm).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) rfl rfl (leftUnitor_naturality_heq _)
      HEq.rfl)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
      (rightUnitor_naturality_heq φ))).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
    (vcomp_globular_symm_heq _ _).symm HEq.rfl).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (gsymm_inv_hom_vcomp_heq (λ_ (K ≫ 𝟙 (ob B'))) _)).trans ?_
  exact gsymm_inv_hom_vcomp_heq (ρ_ K) φ

/-- **D2.10 (converse, "equivalently").** If every vertical arrow has a companion and a conjoint,
the pseudo double category is an equipment (every niche has a cartesian filler). -/
theorem equipment_of_companions_conjoints
    (hc : ∀ {A B : V} (f : A ⟶ B), Nonempty (Companion f))
    (hj : ∀ {A B : V} (f : A ⟶ B), Nonempty (Conjoint f)) :
    IsEquipment V H := by
  intro A B C D f g N
  obtain cf := (hc f).some
  obtain cg := (hj g).some
  refine ⟨cf.hat ≫ N ≫ cg.check, restrictPaste cf N cg, ?_⟩
  intro A' B' f' g' K φ
  refine ⟨wrapF cf cg φ, wrapF_vcomp_rp cf cg φ, fun ψ hψ => ?_⟩
  subst hψ
  exact (wrapF_vcomp_unique cf cg ψ).symm

/-- **D2.10(b).** A pseudo double category is an equipment iff every vertical arrow has a
companion and a conjoint. Packages `companion_of_equipment`, `conjoint_of_equipment` and
`equipment_of_companions_conjoints`. -/
theorem isEquipment_iff_companions_conjoints :
    IsEquipment V H ↔
      ((∀ {A B : V} (f : A ⟶ B), Nonempty (Companion f)) ∧
        (∀ {A B : V} (f : A ⟶ B), Nonempty (Conjoint f))) := by
  refine ⟨fun h => ⟨fun f => companion_of_equipment h f, fun f => conjoint_of_equipment h f⟩, ?_⟩
  rintro ⟨hc, hj⟩
  exact equipment_of_companions_conjoints hc hj

end AlgDB.Double
