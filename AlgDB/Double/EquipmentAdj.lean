import AlgDB.Double.EquipmentConverse
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Item 2.11: the adjunction `f̂ ⊣ f̌` in `H(𝔻)` and the bijections (8)  (phase A: statements)

Paper `ref/paper.txt` lines 505-607 (PDF extraction garbled; reconstructed):

* l.505-507: "2.11. Adjunction between representable ... an equipment 𝔻 induces an adjunction
  `f̂ ⊣ f̌` in the horizontal bicategory H(𝔻), with unit denoted `η_f` and counit denoted `ε_f`."
* l.507-519 "Moreover, the following bijective correspondences hold for any vertical morphisms
  `f : A → C`, `g : B → D` and proarrows `M : A ⇸ B`, `N : C ⇸ D`" (the paper types them
  `f : A → B`, `g : C → D`, `M : A ⇸ B`, `N : C ⇸ D`, which does not match its own figure;
  the figure and the types force `f : A → C`, `g : B → D`):
  `𝔻(f,g)(M,N) ≅ H(𝔻)(M, f̂ ⊙ N ⊙ ǧ) ≅ H(𝔻)(M ⊙ ĝ, f̂ ⊙ N) ≅ H(𝔻)(f̌ ⊙ M, N ⊙ ǧ)
   ≅ H(𝔻)(f̌ ⊙ M ⊙ ĝ, N)`   (8)
* l.520-521: "The last bijection shows that in an equipment the frame functor (L,R) is also an
  opfibration."  (remark; not formalised, see RESUME.md)
* l.522-607: notation: for `φ ∈ 𝔻(f,g)(M,N)`, `φ̂ ∈ H(𝔻)(M ⊙ ĝ, f̂ ⊙ N)` and
  `φ̌ ∈ H(𝔻)(f̌ ⊙ M, N ⊙ ǧ)` are the images under the bijections (pictures).

Encodings (all recorded here):
* "in an equipment" = data `Companion f`, `Conjoint f` (and for `g`) supplied as arguments; the
  `IsEquipment` versions at the end choose them via `Classical.choice` on
  `isEquipment_iff_companions_conjoints`.
* `H` composition `⊙` is `≫`; the paper strictly associates, so associators/unitors are inserted.
* `η_f`, `ε_f` are defined explicitly from the binding cells (`η = (λ)⁻¹ ≫ ⌜p₂ ⊙ q₁⌝`,
  `ε = ⌜q₂ ⊙ p₁⌝ ≫ λ`); these definitions are part of the statement.
* The first bijection `cellEquiv₁` has an explicit forward map `φ ↦ p₂ ⊙ φ ⊙ q₁` (the paper
  does not say what the bijection is); the other three are the mates of it under `f̂ ⊣ f̌` and
  `ĝ ⊣ ǧ` (Mathlib `homEquiv₁/₂`), hence defined, not sorried. No naturality is stated (paper
  states none).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- Unit `η_f : 1_A ⟶ f̂ ⊙ f̌` of `f̂ ⊣ f̌`: the globular cell `p₂ ⊙ q₁` (frames `(1,f)`,`(f,1)`),
precomposed with the unitor. -/
noncomputable def adjUnit {A B : V} {f : A ⟶ B} (cf : Companion f) (cj : Conjoint f) :
    𝟙 (ob A) ⟶ cf.hat ≫ cj.check :=
  (λ_ (𝟙 (ob A))).inv ≫ globular (hcomp cf.p₂ cj.q₁)

/-- Counit `ε_f : f̌ ⊙ f̂ ⟶ 1_B`: the globular cell `q₂ ⊙ p₁` (frames `(1,f)`,`(f,1)`),
postcomposed with the unitor. -/
noncomputable def adjCounit {A B : V} {f : A ⟶ B} (cf : Companion f) (cj : Conjoint f) :
    cj.check ≫ cf.hat ⟶ 𝟙 (ob B) :=
  globular (hcomp cj.q₂ cf.p₁) ≫ (λ_ (𝟙 (ob B))).hom

private theorem E2_11_left_tri_aux {A B : V} {f : A ⟶ B} (cf : Companion f) (cj : Conjoint f) :
    globular.symm (adjUnit cf cj ▷ cf.hat ≫ (α_ _ _ _).hom ≫ cf.hat ◁ adjCounit cf cj) =
      hcomp cf.p₂ cf.p₁ := by
  unfold adjUnit adjCounit
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← globular_hcomp_vid_right, ← globular_hcomp_vid_left]
  apply eq_of_heq
  refine (gsymm_comp3_heq (V := V) (H := H) _ _ _).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (gsymm_comp3_heq (V := V) (H := H) _ _ _))).trans ?_
  -- reassociate the first horizontal composite
  refine (rpi_vc HEq.rfl (rpi_vc (rpi_hcomp_assoc_heq _ _ _) HEq.rfl)).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc (vcomp_assoc_heq _ _ _) HEq.rfl)).trans ?_
  refine (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _)).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _))).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (rpi_vc HEq.rfl
    (gsymm_inv_hom_vcomp_heq (α_ cf.hat cj.check cf.hat) _)))).trans ?_
  -- slide `gy` : combine `P ; (B' ; gy)` as `(P ; B') ; gy`
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _).symm)).trans ?_
  have e : vcomp (hcomp cf.p₂ (hcomp cj.q₁ (vid cf.hat))) (hcomp (vid cf.hat) (hcomp cj.q₂ cf.p₁)) =
      hcomp (vcomp cf.p₂ (vid cf.hat)) (hcomp (vcomp cj.q₁ cj.q₂) (vcomp (vid cf.hat) cf.p₁)) := by
    rw [interchange, interchange]
  rw [e]
  have hq : HEq (hcomp (vcomp cf.p₂ (vid cf.hat)) (hcomp (vcomp cj.q₁ cj.q₂) (vcomp (vid cf.hat) cf.p₁)))
      (hcomp cf.p₂ (hcomp (hU f) cf.p₁)) := by
    refine rpi_hc (vcomp_vid_heq _) (rpi_hc ?_ (vid_vcomp_heq _))
    rw [cj.vert]; exact heq_reframe _ _ _
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (rpi_vc hq HEq.rfl))).trans ?_
  rw [← rpi_hcomp_vid_vcomp_gsymm]
  have e2 : hcomp (vcomp (vid (𝟙 (ob A))) cf.p₂)
      (vcomp (globular.symm (λ_ cf.hat).hom : Cell (𝟙 A) (𝟙 B) _ _) cf.p₁) =
      vcomp (globular.symm (𝟙 (ob A) ◁ (λ_ cf.hat).hom)) (hcomp cf.p₂ cf.p₁) := by
    rw [interchange, rpi_hcomp_vid_gsymm]
  have hv : HEq (hcomp (vcomp cf.p₂ (vid cf.hat))
        (vcomp (hcomp (hU f) cf.p₁) (globular.symm (λ_ (𝟙 (ob B))).hom)))
      (hcomp (vcomp (vid (𝟙 (ob A))) cf.p₂)
        (vcomp (globular.symm (λ_ cf.hat).hom : Cell (𝟙 A) (𝟙 B) _ _) cf.p₁)) := by
    refine hcomp_heq_congr ?_ ?_ ?_ ((vcomp_vid_heq _).trans (vid_vcomp_heq _).symm)
      (leftUnitor_naturality_heq cf.p₁) <;> simp
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl hv)).trans ?_
  rw [e2]
  refine (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _).symm).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (rpi_vc (rpi_vc HEq.rfl (vcomp_globular_symm_heq _ _)) HEq.rfl).trans ?_
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  have e3 : (λ_ (𝟙 (ob A))).inv ▷ cf.hat ≫ ((α_ (𝟙 (ob A)) (𝟙 (ob A)) cf.hat).hom ≫
      𝟙 (ob A) ◁ (λ_ cf.hat).hom) = 𝟙 _ := by bicategory
  rw [e3, gsymm_id]
  exact vid_vcomp_heq _

private theorem E2_11_hcomp_vcomp_gsymm_vid {A B E C D F : V} {f : A ⟶ C} {g : B ⟶ D}
    {h : E ⟶ F} {M : ob A ⟶ ob B} {Q N : ob C ⟶ ob D} {M' : ob B ⟶ ob E} {N' : ob D ⟶ ob F}
    (θ : Cell f g M Q) (φ : Cell g h M' N') (b : Q ⟶ N) :
    hcomp (vcomp θ (globular.symm b : Cell (𝟙 C) (𝟙 D) Q N)) (vcomp φ (vid N')) =
      vcomp (hcomp θ φ) (globular.symm (b ▷ N')) := by
  rw [interchange, rpi_hcomp_gsymm_vid]

private theorem E2_11_right_tri_aux {A B : V} {f : A ⟶ B} (cf : Companion f) (cj : Conjoint f) :
    globular.symm (cj.check ◁ adjUnit cf cj ≫ (α_ _ _ _).inv ≫ adjCounit cf cj ▷ cj.check) =
      hcomp cj.q₂ cj.q₁ := by
  unfold adjUnit adjCounit
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    Bicategory.unitors_equal]
  rw [← globular_hcomp_vid_right, ← globular_hcomp_vid_left]
  apply eq_of_heq
  refine (gsymm_comp3_heq (V := V) (H := H) _ _ _).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (gsymm_comp3_heq (V := V) (H := H) _ _ _))).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc (rpi_hcomp_assoc_inv_heq _ _ _) HEq.rfl)).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc (vcomp_assoc_heq _ _ _) HEq.rfl)).trans ?_
  refine (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _)).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _))).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (rpi_vc HEq.rfl
    (gsymm_inv_hom_vcomp_heq (α_ cj.check cf.hat cj.check).symm _)))).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _).symm)).trans ?_
  have e : vcomp (hcomp (hcomp (vid cj.check) cf.p₂) cj.q₁)
      (hcomp (hcomp cj.q₂ cf.p₁) (vid cj.check)) =
      hcomp (hcomp (vcomp (vid cj.check) cj.q₂) (vcomp cf.p₂ cf.p₁)) (vcomp cj.q₁ (vid cj.check)) := by
    rw [interchange, interchange]
  rw [e]
  have hq : HEq (hcomp (hcomp (vcomp (vid cj.check) cj.q₂) (vcomp cf.p₂ cf.p₁))
      (vcomp cj.q₁ (vid cj.check))) (hcomp (hcomp cj.q₂ (hU f)) cj.q₁) := by
    refine rpi_hc (rpi_hc (vid_vcomp_heq _) ?_) (vcomp_vid_heq _)
    rw [cf.vert]; exact heq_reframe _ _ _
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (rpi_vc hq HEq.rfl))).trans ?_
  rw [← E2_11_hcomp_vcomp_gsymm_vid]
  have hv : HEq (hcomp (vcomp (hcomp cj.q₂ (hU f)) (globular.symm (ρ_ (𝟙 (ob B))).hom))
        (vcomp cj.q₁ (vid cj.check)))
      (hcomp (vcomp (globular.symm (ρ_ cj.check).hom : Cell (𝟙 B) (𝟙 A) _ _) cj.q₂)
        (vcomp (vid (𝟙 (ob A))) cj.q₁)) := by
    refine hcomp_heq_congr ?_ ?_ ?_ (rightUnitor_naturality_heq cj.q₂)
      ((vcomp_vid_heq _).trans (vid_vcomp_heq _).symm) <;> simp
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl hv)).trans ?_
  have e2 : hcomp (vcomp (globular.symm (ρ_ cj.check).hom : Cell (𝟙 B) (𝟙 A) _ _) cj.q₂)
      (vcomp (vid (𝟙 (ob A))) cj.q₁) =
      vcomp (globular.symm ((ρ_ cj.check).hom ▷ 𝟙 (ob A))) (hcomp cj.q₂ cj.q₁) := by
    rw [interchange, rpi_hcomp_gsymm_vid]
  rw [e2]
  refine (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _).symm).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (rpi_vc (rpi_vc HEq.rfl (vcomp_globular_symm_heq _ _)) HEq.rfl).trans ?_
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  have e3 : cj.check ◁ (λ_ (𝟙 (ob A))).inv ≫ ((α_ cj.check (𝟙 (ob A)) (𝟙 (ob A))).inv ≫
      (ρ_ cj.check).hom ▷ 𝟙 (ob A)) = 𝟙 _ := by bicategory
  rw [e3, gsymm_id]
  exact vid_vcomp_heq _

/-- **2.11 (first claim).** `f̂ ⊣ f̌` in `H(𝔻)` with unit `adjUnit` and counit `adjCounit`. -/
noncomputable def companionAdjConjoint {A B : V} {f : A ⟶ B} (cf : Companion f)
    (cj : Conjoint f) : Bicategory.Adjunction cf.hat cj.check where
  unit := adjUnit cf cj
  counit := adjCounit cf cj
  left_triangle := by
    apply globular.symm.injective
    rw [← cf.horiz, ← E2_11_left_tri_aux cf cj]
    congr 1
    simp only [Bicategory.leftZigzag]
    bicategory
  right_triangle := by
    apply globular.symm.injective
    rw [← cj.horiz, ← E2_11_right_tri_aux cf cj]
    congr 1
    simp only [Bicategory.rightZigzag]
    bicategory

section Bijections

variable {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D}
  (cf : Companion f) (jf : Conjoint f) (cg : Companion g) (jg : Conjoint g)

/-- Helper: the forward map of `cellEquiv₁` is `wrapF` at the identity frames. -/
private theorem E2_11_toFun_eq_wrapF (φ : Cell f g M N) :
    globular.symm ((λ_ M).inv ≫ (ρ_ (𝟙 (ob A) ≫ M)).inv ≫
      globular (hcomp (hcomp cf.p₂ φ) jg.q₁) ≫ (α_ _ _ _).hom) =
    wrapF cf jg (reframe (Category.id_comp f).symm (Category.id_comp g).symm φ) := by
  apply eq_of_heq
  rw [← Category.assoc ((λ_ M).inv)]
  refine (gsymm_comp3_heq (V := V) (H := H) _ _ _).trans ?_
  unfold wrapF
  refine HEq.trans ?_ (heq_reframe _ _ _).symm
  have h1 : HEq (hcomp (vcomp (hU (𝟙 A)) cf.p₂)
      (hcomp (reframe (Category.id_comp f).symm (Category.id_comp g).symm φ)
        (vcomp (hU (𝟙 B)) jg.q₁))) (hcomp cf.p₂ (hcomp φ jg.q₁)) := by
    rw [hU_id_eq_vid (V := V) (H := H) A, hU_id_eq_vid (V := V) (H := H) B]
    exact rpi_hc (vid_vcomp_heq _) (rpi_hc (heq_reframe _ _ _) (vid_vcomp_heq _))
  have h2 := rpi_hcomp_assoc_inv_heq cf.p₂ φ jg.q₁
  refine HEq.symm ?_
  refine (rpi_vc HEq.rfl ((heq_reframe _ _ _).trans h1)).trans ?_
  refine (rpi_vc HEq.rfl h2).trans ?_
  refine (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  have e : ((ρ_ M).inv ≫ (λ_ (M ≫ 𝟙 (ob B))).inv) ≫ (α_ (𝟙 (ob A)) M (𝟙 (ob B))).inv =
      (λ_ M).inv ≫ (ρ_ (𝟙 (ob A) ≫ M)).inv := by bicategory
  rw [e]

/-- **(8), first bijection**: `𝔻(f,g)(M,N) ≃ H(𝔻)(M, f̂ ⊙ N ⊙ ǧ)`. Forward map is
`φ ↦ p₂ ⊙ φ ⊙ q₁` (up to unitors/associator); the inverse is the proof obligation. -/
noncomputable def cellEquiv₁ : Cell f g M N ≃ (M ⟶ cf.hat ≫ N ≫ jg.check) where
  toFun φ := (λ_ M).inv ≫ (ρ_ (𝟙 (ob A) ≫ M)).inv ≫
    globular (hcomp (hcomp cf.p₂ φ) jg.q₁) ≫ (α_ _ _ _).hom
  invFun γ := reframe (Category.id_comp f) (Category.id_comp g)
    (vcomp (globular.symm γ) (restrictPaste cf N jg))
  left_inv φ := by
    have h := E2_11_toFun_eq_wrapF cf jg φ
    simp only []
    rw [h, wrapF_vcomp_rp]
    simp
  right_inv γ := by
    apply globular.symm.injective
    simp only []
    rw [E2_11_toFun_eq_wrapF]
    simp [wrapF_vcomp_unique]

/-- **(8), second bijection**: `H(𝔻)(M, f̂ ⊙ N ⊙ ǧ) ≃ H(𝔻)(M ⊙ ĝ, f̂ ⊙ N)` (mate under
`ĝ ⊣ ǧ`, with a reassociation). -/
noncomputable def cellEquiv₂ :
    (M ⟶ cf.hat ≫ N ≫ jg.check) ≃ (M ≫ cg.hat ⟶ cf.hat ≫ N) :=
  (Iso.homCongr (Iso.refl M) (α_ cf.hat N jg.check).symm).trans
    (companionAdjConjoint cg jg).homEquiv₂.symm

/-- **(8), third bijection**: `H(𝔻)(M, f̂ ⊙ N ⊙ ǧ) ≃ H(𝔻)(f̌ ⊙ M, N ⊙ ǧ)` (mate under `f̂ ⊣ f̌`). -/
noncomputable def cellEquiv₃ :
    (M ⟶ cf.hat ≫ N ≫ jg.check) ≃ (jf.check ≫ M ⟶ N ≫ jg.check) :=
  (companionAdjConjoint cf jf).homEquiv₁

/-- **(8), fourth bijection**: `H(𝔻)(M ⊙ ĝ, f̂ ⊙ N) ≃ H(𝔻)(f̌ ⊙ M ⊙ ĝ, N)`
(mate under `f̂ ⊣ f̌`; no reassociation needed). -/
noncomputable def cellEquiv₄ :
    (M ≫ cg.hat ⟶ cf.hat ≫ N) ≃ (jf.check ≫ M ≫ cg.hat ⟶ N) :=
  (companionAdjConjoint cf jf).homEquiv₁ (g := M ≫ cg.hat) (h := N)

/-- **(8), whole chain**: `𝔻(f,g)(M,N) ≃ H(𝔻)(f̌ ⊙ M ⊙ ĝ, N)`. -/
noncomputable def cellEquivChain : Cell f g M N ≃ (jf.check ≫ M ≫ cg.hat ⟶ N) :=
  ((cellEquiv₁ cf jg).trans (cellEquiv₂ cf cg jg)).trans (cellEquiv₄ cf jf cg)

/-- **Notation** `φ̂ ∈ H(𝔻)(M ⊙ ĝ, f̂ ⊙ N)`: image of `φ` under the first two bijections. -/
noncomputable def cellHat (φ : Cell f g M N) : M ≫ cg.hat ⟶ cf.hat ≫ N :=
  cellEquiv₂ cf cg jg (cellEquiv₁ cf jg φ)

/-- **Notation** `φ̌ ∈ H(𝔻)(f̌ ⊙ M, N ⊙ ǧ)`: image of `φ` under the first and third bijections. -/
noncomputable def cellCheck (φ : Cell f g M N) : jf.check ≫ M ⟶ N ≫ jg.check :=
  cellEquiv₃ cf jf jg (cellEquiv₁ cf jg φ)

end Bijections

section InEquipment

variable (hE : IsEquipment V H)

/-- Chosen companion in an equipment (encoding of "in an equipment": `Classical.choice`). -/
noncomputable def equipCompanion {A B : V} (f : A ⟶ B) : Companion f :=
  (((isEquipment_iff_companions_conjoints (V := V) (H := H)).1 hE).1 f).some

/-- Chosen conjoint in an equipment. -/
noncomputable def equipConjoint {A B : V} (f : A ⟶ B) : Conjoint f :=
  (((isEquipment_iff_companions_conjoints (V := V) (H := H)).1 hE).2 f).some

/-- **2.11 in an equipment**: `f̂ ⊣ f̌` for the chosen companion and conjoint. -/
noncomputable def equipAdj {A B : V} (f : A ⟶ B) :
    Bicategory.Adjunction (equipCompanion hE f).hat (equipConjoint hE f).check :=
  companionAdjConjoint (equipCompanion hE f) (equipConjoint hE f)

/-- **(8) in an equipment**: `𝔻(f,g)(M,N) ≃ H(𝔻)(f̌ ⊙ M ⊙ ĝ, N)` with chosen companions/conjoints;
the intermediate stages are `cellEquiv₁..₄` at the chosen data. -/
noncomputable def equipCellEquiv {A B C D : V} (f : A ⟶ C) (g : B ⟶ D)
    (M : ob A ⟶ ob B) (N : ob C ⟶ ob D) :
    Cell f g M N ≃ ((equipConjoint hE f).check ≫ M ≫ (equipCompanion hE g).hat ⟶ N) :=
  cellEquivChain (equipCompanion hE f) (equipConjoint hE f) (equipCompanion hE g)
    (equipConjoint hE g)

end InEquipment

end AlgDB.Double
