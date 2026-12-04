import AlgDB.Double.LawsNat

/-!
# Derived laws of a pseudo double category (phase 2, scaffolding for items 6-8)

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

/-! ### `hcomp`: congruence and frames -/

/-- Horizontal composition respects `HEq` of both factors, given equalities of the frames. -/
theorem hcomp_heq_congr {A B E C D F : V} {f₁ f₂ : A ⟶ C} {g₁ g₂ : B ⟶ D} {h₁ h₂ : E ⟶ F}
    {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F}
    {θ₁ : Cell f₁ g₁ M N} {θ₂ : Cell f₂ g₂ M N} {φ₁ : Cell g₁ h₁ M' N'} {φ₂ : Cell g₂ h₂ M' N'}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂) (e₁ : HEq θ₁ θ₂) (e₂ : HEq φ₁ φ₂) :
    HEq (hcomp θ₁ φ₁) (hcomp θ₂ φ₂) := by
  apply hcomp_heq_congr_core <;> assumption

/-- `reframe` commutes with horizontal composition (the shared frame is reframed once). -/
theorem hcomp_reframe {A B E C D F : V} {f f' : A ⟶ C} {g g' : B ⟶ D} {h h' : E ⟶ F}
    {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F}
    (e₁ : f = f') (e₂ : g = g') (e₃ : h = h') (θ : Cell f g M N) (φ : Cell g h M' N') :
    hcomp (reframe e₁ e₂ θ) (reframe e₂ e₃ φ) = reframe e₁ e₃ (hcomp θ φ) := by
  apply hcomp_reframe_core <;> assumption

/-! ### Interchange consequences for globular cells -/

/-- Left whiskering: `vid L ⊙ β` is `L ◁ β`. -/
theorem globular_hcomp_vid_left {A B E : V} (L : ob A ⟶ ob B) {M' N' : ob B ⟶ ob E}
    (β : Cell (𝟙 B) (𝟙 E) M' N') : globular (hcomp (vid L) β) = L ◁ globular β := by
  apply globular_hcomp_vid_left_core <;> assumption

/-- Right whiskering: `α ⊙ vid L` is `α ▷ L`. -/
theorem globular_hcomp_vid_right {A B E : V} {M N : ob A ⟶ ob B} (α : Cell (𝟙 A) (𝟙 B) M N)
    (L : ob B ⟶ ob E) : globular (hcomp α (vid L)) = globular α ▷ L := by
  apply globular_hcomp_vid_right_core <;> assumption

/-- Interchange for globular cells (identity frames reframed away). -/
theorem hcomp_gcomp {A B E : V} {M N P : ob A ⟶ ob B} {M' N' P' : ob B ⟶ ob E}
    (α : Cell (𝟙 A) (𝟙 B) M N) (β : Cell (𝟙 A) (𝟙 B) N P) (α' : Cell (𝟙 B) (𝟙 E) M' N')
    (β' : Cell (𝟙 B) (𝟙 E) N' P') :
    hcomp (gcomp α β) (gcomp α' β') = gcomp (hcomp α α') (hcomp β β') := by
  apply hcomp_gcomp_core <;> assumption

/-- Vertical composites of globular cells are composites in `H`. -/
theorem vcomp_globular_symm_heq {A B : V} {M N P : ob A ⟶ ob B} (a : M ⟶ N) (b : N ⟶ P) :
    HEq (vcomp (globular.symm a) (globular.symm b))
      (globular.symm (a ≫ b) : Cell (𝟙 A) (𝟙 B) M P) := by
  apply vcomp_globular_symm_heq_core <;> assumption

/-! ### Framed associator and unitor naturality, `HEq` and inverse forms -/

section Assoc

variable {A B E G C D F K : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F} {k : G ⟶ K}
  {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {M'' : ob E ⟶ ob G}
  {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F} {N'' : ob F ⟶ ob K}

theorem associator_naturality_heq (θ : Cell f g M N) (φ : Cell g h M' N')
    (ψ : Cell h k M'' N'') :
    HEq (vcomp (hcomp (hcomp θ φ) ψ) (globular.symm (α_ N N' N'').hom))
      (vcomp (globular.symm (α_ M M' M'').hom) (hcomp θ (hcomp φ ψ))) := by
  apply associator_naturality_heq_core <;> assumption

/-- Conjugating by the inverse associator. -/
theorem associator_inv_naturality_heq (θ : Cell f g M N) (φ : Cell g h M' N')
    (ψ : Cell h k M'' N'') :
    HEq (vcomp (globular.symm (α_ M M' M'').inv) (hcomp (hcomp θ φ) ψ))
      (vcomp (hcomp θ (hcomp φ ψ)) (globular.symm (α_ N N' N'').inv)) := by
  apply associator_inv_naturality_heq_core <;> assumption

/-- Whiskering piece, first slot: associator naturality for `θ ⊙ U_g ⊙ U_g`. -/
theorem associator_naturality_hU_hU (θ : Cell f g M N) :
    HEq (vcomp (hcomp (hcomp θ (hU g)) (hU g)) (globular.symm (α_ N (𝟙 _) (𝟙 _)).hom))
      (vcomp (globular.symm (α_ M (𝟙 _) (𝟙 _)).hom) (hcomp θ (hcomp (hU g) (hU g)))) := by
  apply associator_naturality_hU_hU_core <;> assumption

/-- Whiskering piece, middle slot: associator naturality for `U_g ⊙ φ ⊙ U_h`. -/
theorem associator_naturality_hU_mid (φ : Cell g h M' N') :
    HEq (vcomp (hcomp (hcomp (hU g) φ) (hU h)) (globular.symm (α_ (𝟙 _) N' (𝟙 _)).hom))
      (vcomp (globular.symm (α_ (𝟙 _) M' (𝟙 _)).hom) (hcomp (hU g) (hcomp φ (hU h)))) := by
  apply associator_naturality_hU_mid_core <;> assumption

/-- Whiskering piece, last slot: associator naturality for `U_h ⊙ U_h ⊙ ψ`. -/
theorem associator_naturality_hU_last (ψ : Cell h k M'' N'') :
    HEq (vcomp (hcomp (hcomp (hU h) (hU h)) ψ) (globular.symm (α_ (𝟙 _) (𝟙 _) N'').hom))
      (vcomp (globular.symm (α_ (𝟙 _) (𝟙 _) M'').hom) (hcomp (hU h) (hcomp (hU h) ψ))) := by
  apply associator_naturality_hU_last_core <;> assumption

end Assoc

section Unitors

variable {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D}

theorem leftUnitor_naturality_heq (θ : Cell f g M N) :
    HEq (vcomp (hcomp (hU f) θ) (globular.symm (λ_ N).hom))
      (vcomp (globular.symm (λ_ M).hom) θ) := by
  apply leftUnitor_naturality_heq_core <;> assumption

theorem rightUnitor_naturality_heq (θ : Cell f g M N) :
    HEq (vcomp (hcomp θ (hU g)) (globular.symm (ρ_ N).hom))
      (vcomp (globular.symm (ρ_ M).hom) θ) := by
  apply rightUnitor_naturality_heq_core <;> assumption

/-- Conjugating by the inverse left unitor: `U_f ⊙ θ` is `θ` conjugated by `λ`. -/
theorem leftUnitor_inv_naturality_heq (θ : Cell f g M N) :
    HEq (vcomp (globular.symm (λ_ M).inv) (hcomp (hU f) θ))
      (vcomp θ (globular.symm (λ_ N).inv)) := by
  apply leftUnitor_inv_naturality_heq_core <;> assumption

/-- Conjugating by the inverse right unitor: `θ ⊙ U_g` is `θ` conjugated by `ρ`. -/
theorem rightUnitor_inv_naturality_heq (θ : Cell f g M N) :
    HEq (vcomp (globular.symm (ρ_ M).inv) (hcomp θ (hU g)))
      (vcomp θ (globular.symm (ρ_ N).inv)) := by
  apply rightUnitor_inv_naturality_heq_core <;> assumption

end Unitors

end AlgDB.Double
