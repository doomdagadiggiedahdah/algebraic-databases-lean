import AlgDB.Double.Companions

/-!
# Restriction as a companion-conjoint sandwich: the pasted cells (D2.10)

Paper `ref/paper.txt` D2.10 (lines ~464-480). Given a companion `f̂` of `f`, a conjoint `ǧ`
of `g` and a proarrow `N`, the pasted cell `restrictPaste : f̂ ⊙ N ⊙ ǧ ⇒ N` over `(f, g)`.
Given a cell `θ : M ⇒ N` over `(f, g)`, the pasted globular cell
`restrictPasteInv θ : M ⇒ f̂ ⊙ N ⊙ ǧ`. If `ψ` is the factor of `restrictPaste` through a
cartesian `θ`, then `restrictPasteInv θ` and `ψ` are mutually inverse
(this file: `ψ' ; ψ = 1`; `RestrictPasteInv.lean`: `ψ ; ψ' = 1`).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- `f̂ ⊙ N ⊙ ǧ ⇒ N` over `(f, g)`: `p₁ ⊙ 1_N ⊙ q₂`, then the unitors `U ⊙ N ⊙ U ≅ N`. -/
noncomputable def restrictPaste {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}
    (cf : Companion f) (N : ob C ⟶ ob D) (cg : Conjoint g) :
    Cell f g (cf.hat ≫ N ≫ cg.check) N :=
  reframe (Category.comp_id f) (Category.comp_id g)
    (vcomp (hcomp cf.p₁ (hcomp (vid N) cg.q₂))
      (globular.symm ((λ_ (N ≫ 𝟙 (ob D))).hom ≫ (ρ_ N).hom)))

/-- `M ⇒ f̂ ⊙ N ⊙ ǧ` (globular): the unitors `M ≅ U ⊙ M ⊙ U`, then `p₂ ⊙ θ ⊙ q₁`. -/
noncomputable def restrictPasteInv {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}
    {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} (θ : Cell f g M N)
    (cf : Companion f) (cg : Conjoint g) :
    Cell (𝟙 A) (𝟙 B) M (cf.hat ≫ N ≫ cg.check) :=
  gcomp (globular.symm ((ρ_ M).inv ≫ (λ_ (M ≫ 𝟙 (ob B))).inv))
    (hcomp cf.p₂ (hcomp θ cg.q₁))

/-- Cancel `e⁻¹ ; e` in front of a cell (`HEq`). -/
theorem gsymm_inv_hom_vcomp_heq {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}
    {M M' : ob A ⟶ ob B} {N : ob C ⟶ ob D} (e : M ≅ M') (θ : Cell f g M' N) :
    HEq (vcomp (globular.symm e.inv) (vcomp (globular.symm e.hom) θ)) θ := by
  refine (vcomp_assoc_heq _ _ θ).symm.trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
    (vcomp_globular_symm_heq e.inv e.hom) HEq.rfl).trans ?_
  refine (vcomp_heq_congr rfl rfl rfl rfl (heq_of_eq (by rw [Iso.inv_hom_id, gsymm_id]))
    HEq.rfl).trans ?_
  exact vid_vcomp_heq θ

/-- `restrictPasteInv θ ; restrictPaste = θ` (`HEq`): interchange, `cf.vert`, `cg.vert`,
unitor naturality. -/
theorem restrictPasteInv_vcomp_restrictPaste_heq {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}
    {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} (θ : Cell f g M N)
    (cf : Companion f) (cg : Conjoint g) :
    HEq (vcomp (restrictPasteInv θ cf cg) (restrictPaste cf N cg)) θ := by
  unfold restrictPasteInv restrictPaste gcomp
  refine (vcomp_heq_congr (by simp) (by simp) (by simp) (by simp)
    (heq_reframe _ _ _) (heq_reframe _ _ _)).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_assoc_heq _ _ _).symm).trans ?_
  have hXY : HEq (vcomp (hcomp cf.p₂ (hcomp θ cg.q₁)) (hcomp cf.p₁ (hcomp (vid N) cg.q₂)))
      (hcomp (hU f) (hcomp θ (hU g))) := by
    rw [← interchange, ← interchange]
    refine hcomp_heq_congr (by simp) (by simp) (by simp) ?_ ?_
    · rw [cf.vert]; exact heq_reframe _ _ _
    · refine hcomp_heq_congr (by simp) (by simp) (by simp) (vcomp_vid_heq θ) ?_
      rw [cg.vert]; exact heq_reframe _ _ _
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
      (rightUnitor_naturality_heq θ))).trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
    (vcomp_globular_symm_heq _ _).symm HEq.rfl).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (gsymm_inv_hom_vcomp_heq (λ_ (M ≫ 𝟙 (ob B))) _)).trans ?_
  exact gsymm_inv_hom_vcomp_heq (ρ_ M) θ

/-- **L2a** (`ψ' ; ψ = 1_M`). If `ψ` factors `restrictPaste` through the cartesian `θ`, then
`restrictPasteInv θ ; ψ` is the identity. Route: by uniqueness of factorizations through `θ`,
it suffices that `restrictPasteInv θ ; restrictPaste = θ` (interchange, `cf.vert`, `cg.vert`,
unitor naturality). -/
theorem restrictPasteInv_gcomp_factor {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}
    {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} {θ : Cell f g M N} (hθ : IsCartesian θ)
    (cf : Companion f) (cg : Conjoint g) (ψ : Cell (𝟙 A) (𝟙 B) (cf.hat ≫ N ≫ cg.check) M)
    (hψ : vcomp ψ θ =
      reframe (Category.id_comp f).symm (Category.id_comp g).symm (restrictPaste cf N cg)) :
    gcomp (restrictPasteInv θ cf cg) ψ = vid M := by
  have p1 : vcomp (gcomp (restrictPasteInv θ cf cg) ψ) θ =
      reframe (Category.id_comp f).symm (Category.id_comp g).symm θ := by
    apply eq_of_heq
    refine HEq.trans ?_ (heq_reframe _ _ θ).symm
    refine (vcomp_heq_congr (by simp) (by simp) rfl rfl (heq_reframe _ _ _) HEq.rfl).trans ?_
    refine (vcomp_assoc_heq _ ψ θ).trans ?_
    refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl ?_).trans
      (restrictPasteInv_vcomp_restrictPaste_heq θ cf cg)
    rw [hψ]; exact heq_reframe _ _ _
  have p2 : vcomp (vid M) θ = reframe (Category.id_comp f).symm (Category.id_comp g).symm θ :=
    eq_of_heq ((vid_vcomp_heq θ).trans (heq_reframe _ _ θ).symm)
  exact (hθ (𝟙 A) (𝟙 B) M _).unique p1 p2

end AlgDB.Double
