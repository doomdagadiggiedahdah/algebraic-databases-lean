import AlgDB.Double.LawsH

/-!
# Derived laws, part Nat (framed associator/unitor naturality) (phase 2, scaffolding for items 6-8)

Consequences of the `PseudoDoubleCat` axioms (`AlgDB/Double/Basic.lean`) that the horizontal
side of the 𝔻ata instance and its consumers will use:

* congruence and `reframe`-commutation for `hcomp` (the `hcomp` analogue of `vcomp_heq_congr`);
* interchange consequences: globular interchange (`hcomp_gcomp`), whiskering of globular cells
  by identity cells (`globular_hcomp_vid_left/right`), vertical composites of globular cells;
* the framed associator/unitor naturality in `HEq` form, its inverse forms (conjugation by the
  inverse globular isos), and the special cases with unit cells `hU` in two of the three slots
  (naturality in one variable at a time: the "whiskering pieces").
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-! ### Inverse forms from the forward naturality -/

theorem gsymm_id_nat {A B : V} (M : ob A ⟶ ob B) : globular.symm (𝟙 M) = vid M :=
  (globular.eq_symm_apply.2 (globular_vid _)).symm

/-- If `X ; b = a ; Y` (globular isos `a`, `b`) then `a⁻¹ ; X = Y ; b⁻¹`. -/
theorem inv_conj_heq {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}
    {P P' : ob A ⟶ ob B} {Q Q' : ob C ⟶ ob D}
    (X : Cell f g P Q) (Y : Cell f g P' Q') (a : P ≅ P') (b : Q ≅ Q')
    (h : HEq (vcomp X (globular.symm b.hom)) (vcomp (globular.symm a.hom) Y)) :
    HEq (vcomp (globular.symm a.inv) X) (vcomp Y (globular.symm b.inv)) := by
  have hb : HEq (vcomp (globular.symm b.hom) (globular.symm b.inv)) (vid Q) :=
    (vcomp_globular_symm_heq_core _ _).trans (by rw [b.hom_inv_id, gsymm_id_nat])
  have ha : HEq (vcomp (globular.symm a.inv) (globular.symm a.hom)) (vid P') :=
    (vcomp_globular_symm_heq_core _ _).trans (by rw [a.inv_hom_id, gsymm_id_nat])
  -- X = X ; b ; b⁻¹
  have h1 : HEq (vcomp (globular.symm a.inv) X)
      (vcomp (globular.symm a.inv) (vcomp (vcomp X (globular.symm b.hom)) (globular.symm b.inv))) := by
    refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (vcomp_vid_heq X).symm).trans ?_
    refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
      (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl hb.symm)).trans ?_
    exact vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (vcomp_assoc_heq _ _ _).symm
  refine h1.trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl
    (vcomp_heq_congr (by simp) (by simp) rfl rfl h HEq.rfl)).trans ?_
  refine (vcomp_heq_congr rfl rfl (by simp) (by simp) HEq.rfl (vcomp_assoc_heq _ _ _)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (vcomp_heq_congr (by simp) (by simp) rfl rfl ha HEq.rfl).trans ?_
  exact vid_vcomp_heq _

/-! ### Framed associator and unitor naturality, `HEq` and inverse forms -/

section Assoc

variable {A B E G C D F K : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F} {k : G ⟶ K}
  {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {M'' : ob E ⟶ ob G}
  {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F} {N'' : ob F ⟶ ob K}

theorem associator_naturality_heq_core (θ : Cell f g M N) (φ : Cell g h M' N')
    (ψ : Cell h k M'' N'') :
    HEq (vcomp (hcomp (hcomp θ φ) ψ) (globular.symm (α_ N N' N'').hom))
      (vcomp (globular.symm (α_ M M' M'').hom) (hcomp θ (hcomp φ ψ))) := by
  have h : reframe (Category.comp_id f) (Category.comp_id k)
      (vcomp (hcomp (hcomp θ φ) ψ) (globular.symm (α_ N N' N'').hom)) =
      reframe (Category.id_comp f) (Category.id_comp k)
      (vcomp (globular.symm (α_ M M' M'').hom) (hcomp θ (hcomp φ ψ))) :=
    associator_naturality θ φ ψ
  exact ((heq_reframe _ _ _).symm.trans (heq_of_eq h)).trans (heq_reframe _ _ _)

/-- Conjugating by the inverse associator. -/
theorem associator_inv_naturality_heq_core (θ : Cell f g M N) (φ : Cell g h M' N')
    (ψ : Cell h k M'' N'') :
    HEq (vcomp (globular.symm (α_ M M' M'').inv) (hcomp (hcomp θ φ) ψ))
      (vcomp (hcomp θ (hcomp φ ψ)) (globular.symm (α_ N N' N'').inv)) := by
  exact inv_conj_heq _ _ (α_ M M' M'') (α_ N N' N'') (associator_naturality_heq_core θ φ ψ)

/-- Whiskering piece, first slot: associator naturality for `θ ⊙ U_g ⊙ U_g`. -/
theorem associator_naturality_hU_hU_core (θ : Cell f g M N) :
    HEq (vcomp (hcomp (hcomp θ (hU g)) (hU g)) (globular.symm (α_ N (𝟙 _) (𝟙 _)).hom))
      (vcomp (globular.symm (α_ M (𝟙 _) (𝟙 _)).hom) (hcomp θ (hcomp (hU g) (hU g)))) := by
  exact associator_naturality_heq_core θ (hU g) (hU g)

/-- Whiskering piece, middle slot: associator naturality for `U_g ⊙ φ ⊙ U_h`. -/
theorem associator_naturality_hU_mid_core (φ : Cell g h M' N') :
    HEq (vcomp (hcomp (hcomp (hU g) φ) (hU h)) (globular.symm (α_ (𝟙 _) N' (𝟙 _)).hom))
      (vcomp (globular.symm (α_ (𝟙 _) M' (𝟙 _)).hom) (hcomp (hU g) (hcomp φ (hU h)))) := by
  exact associator_naturality_heq_core (hU g) φ (hU h)

/-- Whiskering piece, last slot: associator naturality for `U_h ⊙ U_h ⊙ ψ`. -/
theorem associator_naturality_hU_last_core (ψ : Cell h k M'' N'') :
    HEq (vcomp (hcomp (hcomp (hU h) (hU h)) ψ) (globular.symm (α_ (𝟙 _) (𝟙 _) N'').hom))
      (vcomp (globular.symm (α_ (𝟙 _) (𝟙 _) M'').hom) (hcomp (hU h) (hcomp (hU h) ψ))) := by
  exact associator_naturality_heq_core (hU h) (hU h) ψ

end Assoc

section Unitors

variable {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D}

theorem leftUnitor_naturality_heq_core (θ : Cell f g M N) :
    HEq (vcomp (hcomp (hU f) θ) (globular.symm (λ_ N).hom))
      (vcomp (globular.symm (λ_ M).hom) θ) := by
  have h : reframe (Category.comp_id f) (Category.comp_id g)
      (vcomp (hcomp (hU f) θ) (globular.symm (λ_ N).hom)) =
      reframe (Category.id_comp f) (Category.id_comp g)
      (vcomp (globular.symm (λ_ M).hom) θ) := leftUnitor_naturality θ
  exact ((heq_reframe _ _ _).symm.trans (heq_of_eq h)).trans (heq_reframe _ _ _)

theorem rightUnitor_naturality_heq_core (θ : Cell f g M N) :
    HEq (vcomp (hcomp θ (hU g)) (globular.symm (ρ_ N).hom))
      (vcomp (globular.symm (ρ_ M).hom) θ) := by
  have h : reframe (Category.comp_id f) (Category.comp_id g)
      (vcomp (hcomp θ (hU g)) (globular.symm (ρ_ N).hom)) =
      reframe (Category.id_comp f) (Category.id_comp g)
      (vcomp (globular.symm (ρ_ M).hom) θ) := rightUnitor_naturality θ
  exact ((heq_reframe _ _ _).symm.trans (heq_of_eq h)).trans (heq_reframe _ _ _)

/-- Conjugating by the inverse left unitor: `U_f ⊙ θ` is `θ` conjugated by `λ`. -/
theorem leftUnitor_inv_naturality_heq_core (θ : Cell f g M N) :
    HEq (vcomp (globular.symm (λ_ M).inv) (hcomp (hU f) θ))
      (vcomp θ (globular.symm (λ_ N).inv)) := by
  exact inv_conj_heq _ _ (λ_ M) (λ_ N) (leftUnitor_naturality_heq_core θ)

/-- Conjugating by the inverse right unitor: `θ ⊙ U_g` is `θ` conjugated by `ρ`. -/
theorem rightUnitor_inv_naturality_heq_core (θ : Cell f g M N) :
    HEq (vcomp (globular.symm (ρ_ M).inv) (hcomp θ (hU g)))
      (vcomp θ (globular.symm (ρ_ N).inv)) := by
  exact inv_conj_heq _ _ (ρ_ M) (ρ_ N) (rightUnitor_naturality_heq_core θ)

end Unitors

end AlgDB.Double
