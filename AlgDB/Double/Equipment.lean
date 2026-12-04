import AlgDB.Double.Basic

/-!
# Equipments, companions, conjoints, collages in a pseudo double category (phase 2, item 2)

Paper `ref/paper.txt`:
* D2.10 (lines 464-480): an equipment is a double category whose frame functor
  `(L, R) : 𝔻₁ → 𝔻₀ × 𝔻₀` is a fibration, i.e. every niche `(f, g, N)` has a cartesian filler
  `N(f, g) ⇒ N`; equivalently every vertical arrow has a companion and a conjoint.
* D2.16 / R2.17 / D2.18 (lines 717-800): collages `μ : M ⇒ U_{M̃}` universal among cells into
  units; *normal* collages when `μ` is moreover cartesian.

Cartesianness is the Grothendieck one for the
frame functor: `θ` over `(f, g)` is cartesian if every cell over `(f' ≫ f, g' ≫ g)` with bottom
`N` factors uniquely through `θ` by a cell over `(f', g')`.
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- A cell `θ : M ⇒ N` over `(f, g)` is **cartesian** (D2.10). -/
def IsCartesian {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D}
    (θ : Cell f g M N) : Prop :=
  ∀ {A' B' : V} (f' : A' ⟶ A) (g' : B' ⟶ B) (K : ob A' ⟶ ob B')
    (φ : Cell (f' ≫ f) (g' ≫ g) K N), ∃! ψ : Cell f' g' K M, vcomp ψ θ = φ

variable (V H) in
/-- **Definition 2.10.** A pseudo double category is an **equipment** when every niche has a
cartesian filler (the frame functor is a fibration). -/
def IsEquipment : Prop :=
  ∀ {A B C D : V} (f : A ⟶ C) (g : B ⟶ D) (N : ob C ⟶ ob D),
    ∃ (M : ob A ⟶ ob B) (θ : Cell f g M N), IsCartesian θ

/-- A **companion** `f̂ : A ⇸ B` of `f : A ⟶ B` with its two binding cells (D2.10, [Shulman]). -/
structure Companion {A B : V} (f : A ⟶ B) where
  /-- The companion proarrow. -/
  hat : ob A ⟶ ob B
  /-- `f̂ ⇒ U_B` over `(f, 1)`. -/
  p₁ : Cell f (𝟙 B) hat (𝟙 (ob B))
  /-- `U_A ⇒ f̂` over `(1, f)`. -/
  p₂ : Cell (𝟙 A) f (𝟙 (ob A)) hat
  vert : vcomp p₂ p₁ = reframe (Category.id_comp f).symm (Category.comp_id f).symm (hU f)
  horiz : hcomp p₂ p₁ = globular.symm ((λ_ hat).hom ≫ (ρ_ hat).inv)

/-- A **conjoint** `f̌ : B ⇸ A` of `f : A ⟶ B` with its two binding cells. -/
structure Conjoint {A B : V} (f : A ⟶ B) where
  /-- The conjoint proarrow. -/
  check : ob B ⟶ ob A
  /-- `U_A ⇒ f̌` over `(f, 1)`. -/
  q₁ : Cell f (𝟙 A) (𝟙 (ob A)) check
  /-- `f̌ ⇒ U_B` over `(1, f)`. -/
  q₂ : Cell (𝟙 B) f check (𝟙 (ob B))
  vert : vcomp q₁ q₂ = reframe (Category.comp_id f).symm (Category.id_comp f).symm (hU f)
  horiz : hcomp q₂ q₁ = globular.symm ((ρ_ check).hom ≫ (λ_ check).inv)

/-- **Definition 2.16.** `μ : M ⇒ U_X` over `(i_A, i_B)` exhibits `X` as the collage of `M`:
every cell `φ : M ⇒ U_Y` over `(f_A, f_B)` is `μ ; U_{f̄}` for a unique `f̄ : X ⟶ Y` (11). -/
def IsCollage {A B X : V} (M : ob A ⟶ ob B) (iA : A ⟶ X) (iB : B ⟶ X)
    (μ : Cell iA iB M (𝟙 (ob X))) : Prop :=
  ∀ {Y : V} (fA : A ⟶ Y) (fB : B ⟶ Y) (φ : Cell fA fB M (𝟙 (ob Y))),
    ∃! fbar : X ⟶ Y, ∃ (h₁ : iA ≫ fbar = fA) (h₂ : iB ≫ fbar = fB),
      reframe h₁ h₂ (vcomp μ (hU fbar)) = φ

variable (V H) in
/-- **Definition 2.18.** Every proarrow has a collage. -/
def HasCollages : Prop :=
  ∀ {A B : V} (M : ob A ⟶ ob B), ∃ (X : V) (iA : A ⟶ X) (iB : B ⟶ X)
    (μ : Cell iA iB M (𝟙 (ob X))), IsCollage M iA iB μ

variable (V H) in
/-- **Definition 2.18.** Normal collages: the universal cell `μ` is moreover cartesian. -/
def HasNormalCollages : Prop :=
  ∀ {A B : V} (M : ob A ⟶ ob B), ∃ (X : V) (iA : A ⟶ X) (iB : B ⟶ X)
    (μ : Cell iA iB M (𝟙 (ob X))), IsCollage M iA iB μ ∧ IsCartesian μ

/-- Vertical composition respects `HEq` of both factors, given equalities of the frames. -/
theorem vcomp_heq_congr {A B C D E F : V} {f₁ f₂ : A ⟶ C} {g₁ g₂ : B ⟶ D} {k₁ k₂ : C ⟶ E}
    {l₁ l₂ : D ⟶ F} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} {P : ob E ⟶ ob F}
    {θ₁ : Cell f₁ g₁ M N} {θ₂ : Cell f₂ g₂ M N} {φ₁ : Cell k₁ l₁ N P} {φ₂ : Cell k₂ l₂ N P}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hk : k₁ = k₂) (hl : l₁ = l₂) (h₁ : HEq θ₁ θ₂)
    (h₂ : HEq φ₁ φ₂) : HEq (vcomp θ₁ φ₁) (vcomp θ₂ φ₂) := by
  subst hf hg hk hl
  cases eq_of_heq h₁
  cases eq_of_heq h₂
  rfl

/-- Phase-2 item 12 (generic part): given a cartesian `θ` and another cell `θ'` over the same
frames and bottom, factoring as `θ' = ψ ; θ` with `ψ` globular, `θ'` is cartesian iff the
2-cell `globular ψ` of `H(𝔻)` is invertible. -/
theorem isCartesian_iff_isIso_globular {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}
    {M M' : ob A ⟶ ob B} {N : ob C ⟶ ob D} {θ : Cell f g M N} (hθ : IsCartesian θ)
    (θ' : Cell f g M' N) (ψ : Cell (𝟙 A) (𝟙 B) M' M)
    (hψ : vcomp ψ θ = reframe (Category.id_comp f).symm (Category.id_comp g).symm θ') :
    IsCartesian θ' ↔ IsIso (globular ψ) := by
  have e : HEq (vcomp ψ θ) θ' := by rw [hψ]; exact heq_reframe _ _ _
  constructor
  · intro hc
    -- factor `θ` through `θ'`
    obtain ⟨ρ, hρ, -⟩ := hc (𝟙 A) (𝟙 B) M
      (reframe (Category.id_comp f).symm (Category.id_comp g).symm θ)
    have hρ' : HEq (vcomp ρ θ') θ := by rw [hρ]; exact heq_reframe _ _ _
    -- `ρ ; ψ = 1` by uniqueness of factorizations through `θ`
    have h1 : gcomp ρ ψ = vid M := by
      have p1 : vcomp (gcomp ρ ψ) θ =
          reframe (Category.id_comp f).symm (Category.id_comp g).symm θ := by
        apply eq_of_heq
        refine HEq.trans ?_ (heq_reframe _ _ θ).symm
        refine (vcomp_heq_congr (by simp) (by simp) rfl rfl (heq_reframe _ _ _) HEq.rfl).trans ?_
        refine (vcomp_assoc_heq ρ ψ θ).trans ?_
        exact (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl e).trans hρ'
      have p2 : vcomp (vid M) θ =
          reframe (Category.id_comp f).symm (Category.id_comp g).symm θ :=
        eq_of_heq ((vid_vcomp_heq θ).trans (heq_reframe _ _ θ).symm)
      exact (hθ (𝟙 A) (𝟙 B) M _).unique p1 p2
    -- `ψ ; ρ = 1` by uniqueness of factorizations through `θ'`
    have h2 : gcomp ψ ρ = vid M' := by
      have p1 : vcomp (gcomp ψ ρ) θ' =
          reframe (Category.id_comp f).symm (Category.id_comp g).symm θ' := by
        apply eq_of_heq
        refine HEq.trans ?_ (heq_reframe _ _ θ').symm
        refine (vcomp_heq_congr (by simp) (by simp) rfl rfl (heq_reframe _ _ _) HEq.rfl).trans ?_
        refine (vcomp_assoc_heq ψ ρ θ').trans ?_
        exact (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl hρ').trans e
      have p2 : vcomp (vid M') θ' =
          reframe (Category.id_comp f).symm (Category.id_comp g).symm θ' :=
        eq_of_heq ((vid_vcomp_heq θ').trans (heq_reframe _ _ θ').symm)
      exact (hc (𝟙 A) (𝟙 B) M' _).unique p1 p2
    refine ⟨⟨globular ρ, ?_, ?_⟩⟩
    · rw [← globular_gcomp, h2, globular_vid]
    · rw [← globular_gcomp, h1, globular_vid]
  · intro hiso
    obtain ⟨ψi, hψi⟩ : ∃ x : Cell (𝟙 A) (𝟙 B) M M', globular x = inv (globular ψ) :=
      ⟨_, globular.apply_symm_apply _⟩
    have k1 : HEq (vcomp ψ ψi) (vid M') := by
      have : gcomp ψ ψi = vid M' :=
        globular.injective (by rw [globular_gcomp, hψi, globular_vid, IsIso.hom_inv_id])
      exact (heq_reframe (Category.id_comp _) (Category.id_comp _) (vcomp ψ ψi)).symm.trans
        (heq_of_eq this)
    have k2 : HEq (vcomp ψi ψ) (vid M) := by
      have : gcomp ψi ψ = vid M :=
        globular.injective (by rw [globular_gcomp, hψi, globular_vid, IsIso.inv_hom_id])
      exact (heq_reframe (Category.id_comp _) (Category.id_comp _) (vcomp ψi ψ)).symm.trans
        (heq_of_eq this)
    intro A' B' f' g' K φ
    obtain ⟨χ, hχ, huniq⟩ := hθ f' g' K φ
    refine ⟨reframe (Category.comp_id f') (Category.comp_id g') (vcomp χ ψi), ?_, ?_⟩
    · apply eq_of_heq
      refine (vcomp_heq_congr (by simp) (by simp) rfl rfl (heq_reframe _ _ _) HEq.rfl).trans ?_
      refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl e.symm).trans ?_
      refine (vcomp_assoc_heq χ ψi (vcomp ψ θ)).trans ?_
      refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
        (vcomp_assoc_heq ψi ψ θ).symm).trans ?_
      refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
        (vcomp_heq_congr (by simp) (by simp) rfl rfl k2 HEq.rfl)).trans ?_
      refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (vid_vcomp_heq θ)).trans ?_
      exact heq_of_eq hχ
    · intro ψ'' h''
      have hr : reframe (Category.comp_id f') (Category.comp_id g') (vcomp ψ'' ψ) = χ := by
        apply huniq
        apply eq_of_heq
        refine (vcomp_heq_congr (by simp) (by simp) rfl rfl (heq_reframe _ _ _) HEq.rfl).trans ?_
        refine (vcomp_assoc_heq ψ'' ψ θ).trans ?_
        refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl e).trans ?_
        exact heq_of_eq h''
      apply eq_of_heq
      refine (vcomp_vid_heq ψ'').symm.trans ?_
      refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl k1.symm).trans ?_
      refine (vcomp_assoc_heq ψ'' ψ ψi).symm.trans ?_
      refine (vcomp_heq_congr (by simp) (by simp) rfl rfl
        ((heq_reframe (Category.comp_id f') (Category.comp_id g') (vcomp ψ'' ψ)).symm.trans
          (heq_of_eq hr)) HEq.rfl).trans ?_
      exact (heq_reframe _ _ _).symm

end AlgDB.Double
