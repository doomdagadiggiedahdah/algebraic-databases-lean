import AlgDB.Double.Equipment

/-!
# Derived laws, part H (hcomp congruence, globular interchange) (phase 2, scaffolding for items 6-8)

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
theorem hcomp_heq_congr_core {A B E C D F : V} {f₁ f₂ : A ⟶ C} {g₁ g₂ : B ⟶ D} {h₁ h₂ : E ⟶ F}
    {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F}
    {θ₁ : Cell f₁ g₁ M N} {θ₂ : Cell f₂ g₂ M N} {φ₁ : Cell g₁ h₁ M' N'} {φ₂ : Cell g₂ h₂ M' N'}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂) (e₁ : HEq θ₁ θ₂) (e₂ : HEq φ₁ φ₂) :
    HEq (hcomp θ₁ φ₁) (hcomp θ₂ φ₂) := by
  subst hf hg hh
  cases eq_of_heq e₁; cases eq_of_heq e₂; rfl

/-- `reframe` commutes with horizontal composition (the shared frame is reframed once). -/
theorem hcomp_reframe_core {A B E C D F : V} {f f' : A ⟶ C} {g g' : B ⟶ D} {h h' : E ⟶ F}
    {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F}
    (e₁ : f = f') (e₂ : g = g') (e₃ : h = h') (θ : Cell f g M N) (φ : Cell g h M' N') :
    hcomp (reframe e₁ e₂ θ) (reframe e₂ e₃ φ) = reframe e₁ e₃ (hcomp θ φ) := by
  subst e₁ e₂ e₃; rfl

/-! ### Interchange consequences for globular cells -/

/-- Left whiskering: `vid L ⊙ β` is `L ◁ β`. -/
theorem globular_hcomp_vid_left_core {A B E : V} (L : ob A ⟶ ob B) {M' N' : ob B ⟶ ob E}
    (β : Cell (𝟙 B) (𝟙 E) M' N') : globular (hcomp (vid L) β) = L ◁ globular β := by
  rw [globular_hcomp, globular_vid, id_whiskerRight, Category.id_comp]

/-- Right whiskering: `α ⊙ vid L` is `α ▷ L`. -/
theorem globular_hcomp_vid_right_core {A B E : V} {M N : ob A ⟶ ob B} (α : Cell (𝟙 A) (𝟙 B) M N)
    (L : ob B ⟶ ob E) : globular (hcomp α (vid L)) = globular α ▷ L := by
  rw [globular_hcomp, globular_vid, whiskerLeft_id, Category.comp_id]

/-- Interchange for globular cells (identity frames reframed away). -/
theorem hcomp_gcomp_core {A B E : V} {M N P : ob A ⟶ ob B} {M' N' P' : ob B ⟶ ob E}
    (α : Cell (𝟙 A) (𝟙 B) M N) (β : Cell (𝟙 A) (𝟙 B) N P) (α' : Cell (𝟙 B) (𝟙 E) M' N')
    (β' : Cell (𝟙 B) (𝟙 E) N' P') :
    hcomp (gcomp α β) (gcomp α' β') = gcomp (hcomp α α') (hcomp β β') := by
  rw [gcomp, gcomp, hcomp_reframe_core, interchange]; rfl

/-- Vertical composites of globular cells are composites in `H`. -/
theorem vcomp_globular_symm_heq_core {A B : V} {M N P : ob A ⟶ ob B} (a : M ⟶ N) (b : N ⟶ P) :
    HEq (vcomp (globular.symm a) (globular.symm b))
      (globular.symm (a ≫ b) : Cell (𝟙 A) (𝟙 B) M P) := by
  have h : gcomp (globular.symm a) (globular.symm b) = (globular.symm (a ≫ b) :
      Cell (𝟙 A) (𝟙 B) M P) := by
    rw [Equiv.eq_symm_apply, globular_gcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (heq_reframe (Category.id_comp _) (Category.id_comp _) _).symm.trans (heq_of_eq h)

end AlgDB.Double
