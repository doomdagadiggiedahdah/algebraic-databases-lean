import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Pseudo double categories (phase 2, item 1)

Paper `ref/paper.txt` D2.8 (lines 400-430). Mathlib has no double categories, so this is a
minimal, cell-indexed encoding:

* the vertical category `𝔻₀` is a `Category V`;
* the horizontal bicategory `H(𝔻)` is a `Bicategory H`, with objects `ob : V → H` (kept on a
  separate type so the two `Quiver` instances never clash; for 𝔻ata, `V = Schema 𝒯`,
  `H = HData 𝒯`, `ob = HData.of`);
* 2-cells `Cell f g M N` are indexed by their frames `f : A ⟶ C`, `g : B ⟶ D`, top `M` and bottom
  `N`; globular cells are identified with 2-cells of `H` (`globular`), so the associator, unitors,
  pentagon and triangle are inherited from the bicategory.

Since vertical composition is unital/associative only propositionally, laws that change frames
are stated with `reframe` (transport along frame equalities) rather than `HEq`; `reframe_eq_iff_heq`
bridges to `HEq`-form statements (as in `D8_13`).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory

/-- A pseudo double category with vertical category `V` and horizontal bicategory `H` (D2.8). -/
class PseudoDoubleCat (V : Type u₁) [Category.{v₁} V] (H : outParam (Type u₂))
    [outParam (Bicategory.{w₂, v₂} H)] where
  /-- The objects of `V`, seen as objects of the horizontal bicategory. -/
  ob : V → H
  /-- 2-cells with frames `f`, `g`, top proarrow `M` and bottom proarrow `N` (diagram (7)). -/
  Cell : {A B C D : V} → (A ⟶ C) → (B ⟶ D) → (ob A ⟶ ob B) → (ob C ⟶ ob D) → Type w
  /-- Vertical identity cell. -/
  vid : {A B : V} → (M : ob A ⟶ ob B) → Cell (𝟙 A) (𝟙 B) M M
  /-- Vertical composition of cells. -/
  vcomp : {A B C D E F : V} → {f : A ⟶ C} → {g : B ⟶ D} → {f' : C ⟶ E} → {g' : D ⟶ F} →
    {M : ob A ⟶ ob B} → {N : ob C ⟶ ob D} → {P : ob E ⟶ ob F} →
    Cell f g M N → Cell f' g' N P → Cell (f ≫ f') (g ≫ g') M P
  /-- Globular cells are the 2-cells of the horizontal bicategory. -/
  globular : {A B : V} → {M N : ob A ⟶ ob B} → Cell (𝟙 A) (𝟙 B) M N ≃ (M ⟶ N)
  /-- The unit functor `U` on vertical arrows: `U_f : U_A ⇒ U_C`. -/
  hU : {A C : V} → (f : A ⟶ C) → Cell f f (𝟙 (ob A)) (𝟙 (ob C))
  /-- Horizontal composition `⊙` of cells. -/
  hcomp : {A B E C D F : V} → {f : A ⟶ C} → {g : B ⟶ D} → {h : E ⟶ F} →
    {M : ob A ⟶ ob B} → {M' : ob B ⟶ ob E} → {N : ob C ⟶ ob D} → {N' : ob D ⟶ ob F} →
    Cell f g M N → Cell g h M' N' → Cell f h (M ≫ M') (N ≫ N')
  -- vertical category laws
  vid_vcomp : ∀ {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D}
    (θ : Cell f g M N),
    vcomp (vid M) θ = (Category.id_comp f).symm ▸ (Category.id_comp g).symm ▸ θ
  vcomp_vid : ∀ {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D}
    (θ : Cell f g M N),
    vcomp θ (vid N) = (Category.comp_id f).symm ▸ (Category.comp_id g).symm ▸ θ
  vcomp_assoc : ∀ {A B C D E F X Y : V} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F}
    {f'' : E ⟶ X} {g'' : F ⟶ Y} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} {P : ob E ⟶ ob F}
    {Q : ob X ⟶ ob Y} (θ : Cell f g M N) (θ' : Cell f' g' N P) (θ'' : Cell f'' g'' P Q),
    vcomp (vcomp θ θ') θ'' =
      (Category.assoc f f' f'').symm ▸ (Category.assoc g g' g'').symm ▸ vcomp θ (vcomp θ' θ'')
  -- globular cells are bicategory 2-cells
  globular_vid : ∀ {A B : V} (M : ob A ⟶ ob B), globular (vid M) = 𝟙 M
  globular_vcomp : ∀ {A B : V} {M N P : ob A ⟶ ob B} (α : Cell (𝟙 A) (𝟙 B) M N)
    (β : Cell (𝟙 A) (𝟙 B) N P),
    globular ((Category.id_comp (𝟙 A)) ▸ (Category.id_comp (𝟙 B)) ▸ vcomp α β) =
      globular α ≫ globular β
  globular_hcomp : ∀ {A B E : V} {M N : ob A ⟶ ob B} {M' N' : ob B ⟶ ob E}
    (α : Cell (𝟙 A) (𝟙 B) M N) (β : Cell (𝟙 B) (𝟙 E) M' N'),
    globular (hcomp α β) = globular α ▷ M' ≫ N ◁ globular β
  -- the unit functor
  hU_id : ∀ (A : V), hU (𝟙 A) = globular.symm (𝟙 (𝟙 (ob A)))
  hU_comp : ∀ {A C E : V} (f : A ⟶ C) (f' : C ⟶ E), hU (f ≫ f') = vcomp (hU f) (hU f')
  -- functoriality of `⊙`
  hcomp_vid : ∀ {A B E : V} (M : ob A ⟶ ob B) (M' : ob B ⟶ ob E),
    hcomp (vid M) (vid M') = vid (M ≫ M')
  interchange : ∀ {A B E C D F X Y Z : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {f' : C ⟶ X} {g' : D ⟶ Y} {h' : F ⟶ Z}
    {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F}
    {P : ob X ⟶ ob Y} {P' : ob Y ⟶ ob Z}
    (θ : Cell f g M N) (θ' : Cell f' g' N P) (φ : Cell g h M' N') (φ' : Cell g' h' N' P'),
    hcomp (vcomp θ θ') (vcomp φ φ') = vcomp (hcomp θ φ) (hcomp θ' φ')
  -- naturality of the associator and unitors w.r.t. framed cells
  associator_naturality : ∀ {A B E G C D F K : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {k : G ⟶ K} {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {M'' : ob E ⟶ ob G}
    {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F} {N'' : ob F ⟶ ob K}
    (θ : Cell f g M N) (φ : Cell g h M' N') (ψ : Cell h k M'' N''),
    (Category.comp_id f) ▸ (Category.comp_id k) ▸
        vcomp (hcomp (hcomp θ φ) ψ) (globular.symm (α_ N N' N'').hom) =
      (Category.id_comp f) ▸ (Category.id_comp k) ▸
        vcomp (globular.symm (α_ M M' M'').hom) (hcomp θ (hcomp φ ψ))
  leftUnitor_naturality : ∀ {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B}
    {N : ob C ⟶ ob D} (θ : Cell f g M N),
    (Category.comp_id f) ▸ (Category.comp_id g) ▸
        vcomp (hcomp (hU f) θ) (globular.symm (λ_ N).hom) =
      (Category.id_comp f) ▸ (Category.id_comp g) ▸ vcomp (globular.symm (λ_ M).hom) θ
  rightUnitor_naturality : ∀ {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B}
    {N : ob C ⟶ ob D} (θ : Cell f g M N),
    (Category.comp_id f) ▸ (Category.comp_id g) ▸
        vcomp (hcomp θ (hU g)) (globular.symm (ρ_ N).hom) =
      (Category.id_comp f) ▸ (Category.id_comp g) ▸ vcomp (globular.symm (ρ_ M).hom) θ

namespace PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [𝔻 : PseudoDoubleCat.{w} V H]

/-! ### `reframe`: transport of cells along equalities of frames -/

/-- Transport a cell along equalities of its vertical frames. -/
def reframe {A B C D : V} {f f' : A ⟶ C} {g g' : B ⟶ D} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D}
    (h₁ : f = f') (h₂ : g = g') (θ : Cell f g M N) : Cell f' g' M N :=
  h₁ ▸ h₂ ▸ θ

variable {A B C D : V} {f f' f'' : A ⟶ C} {g g' g'' : B ⟶ D} {M : ob A ⟶ ob B}
  {N : ob C ⟶ ob D}

@[simp] theorem reframe_rfl (θ : Cell f g M N) : reframe rfl rfl θ = θ := rfl

@[simp] theorem reframe_reframe (h₁ : f = f') (h₂ : g = g') (h₁' : f' = f'') (h₂' : g' = g'')
    (θ : Cell f g M N) : reframe h₁' h₂' (reframe h₁ h₂ θ) = reframe (h₁.trans h₁') (h₂.trans h₂') θ := by
  subst h₁ h₂ h₁' h₂'; rfl

theorem reframe_eq_subst (h₁ : f = f') (h₂ : g = g') (θ : Cell f g M N) :
    reframe h₁ h₂ θ = h₁ ▸ h₂ ▸ θ := rfl

theorem reframe_injective (h₁ : f = f') (h₂ : g = g') :
    Function.Injective (reframe (M := M) (N := N) h₁ h₂) := by
  subst h₁ h₂; exact fun _ _ h => h

theorem reframe_eq_iff (h₁ : f = f') (h₂ : g = g') (θ : Cell f g M N) (θ' : Cell f' g' M N) :
    reframe h₁ h₂ θ = θ' ↔ θ = reframe h₁.symm h₂.symm θ' := by
  subst h₁ h₂; exact Iff.rfl

/-! ### `HEq` bridges -/

theorem heq_reframe (h₁ : f = f') (h₂ : g = g') (θ : Cell f g M N) :
    HEq (reframe h₁ h₂ θ) θ := by
  subst h₁ h₂; rfl

/-- An equation up to `reframe` is the same as an `HEq` of cells (frames being equal). -/
theorem reframe_eq_iff_heq (h₁ : f = f') (h₂ : g = g') (θ : Cell f g M N)
    (θ' : Cell f' g' M N) : reframe h₁ h₂ θ = θ' ↔ HEq θ θ' := by
  subst h₁ h₂; exact ⟨fun h => h ▸ HEq.rfl, eq_of_heq⟩

theorem eq_of_heq_of_frames (θ θ' : Cell f g M N) (h : HEq θ θ') : θ = θ' := eq_of_heq h

/-! ### Vertical category laws in `reframe` and `HEq` form -/

theorem vid_vcomp' (θ : Cell f g M N) :
    vcomp (vid M) θ = reframe (Category.id_comp f).symm (Category.id_comp g).symm θ :=
  vid_vcomp θ

theorem vcomp_vid' (θ : Cell f g M N) :
    vcomp θ (vid N) = reframe (Category.comp_id f).symm (Category.comp_id g).symm θ :=
  vcomp_vid θ

theorem vid_vcomp_heq (θ : Cell f g M N) : HEq (vcomp (vid M) θ) θ := by
  rw [vid_vcomp']; exact heq_reframe _ _ θ

theorem vcomp_vid_heq (θ : Cell f g M N) : HEq (vcomp θ (vid N)) θ := by
  rw [vcomp_vid']; exact heq_reframe _ _ θ

theorem vcomp_assoc_heq {E F X Y : V} {k : C ⟶ E} {l : D ⟶ F} {k' : E ⟶ X} {l' : F ⟶ Y}
    {P : ob E ⟶ ob F} {Q : ob X ⟶ ob Y} (θ : Cell f g M N) (θ' : Cell k l N P)
    (θ'' : Cell k' l' P Q) : HEq (vcomp (vcomp θ θ') θ'') (vcomp θ (vcomp θ' θ'')) := by
  rw [vcomp_assoc]
  exact heq_reframe (Category.assoc f k k').symm (Category.assoc g l l').symm _

/-- `reframe` commutes with vertical composition (left factor). -/
theorem reframe_vcomp_left {E F : V} {k : C ⟶ E} {l : D ⟶ F} {P : ob E ⟶ ob F}
    (h₁ : f = f') (h₂ : g = g') (θ : Cell f g M N) (θ' : Cell k l N P) :
    vcomp (reframe h₁ h₂ θ) θ' = reframe (h₁ ▸ rfl) (h₂ ▸ rfl) (vcomp θ θ') := by
  subst h₁ h₂; rfl

/-- `reframe` commutes with vertical composition (right factor). -/
theorem reframe_vcomp_right {E F : V} {k k' : C ⟶ E} {l l' : D ⟶ F} {P : ob E ⟶ ob F}
    (h₁ : k = k') (h₂ : l = l') (θ : Cell f g M N) (θ' : Cell k l N P) :
    vcomp θ (reframe h₁ h₂ θ') = reframe (h₁ ▸ rfl) (h₂ ▸ rfl) (vcomp θ θ') := by
  subst h₁ h₂; rfl

/-- Globular vertical composite, reframed to identity frames. -/
def gcomp {M N' P : ob A ⟶ ob B} (α : Cell (𝟙 A) (𝟙 B) M N') (β : Cell (𝟙 A) (𝟙 B) N' P) :
    Cell (𝟙 A) (𝟙 B) M P :=
  reframe (Category.id_comp _) (Category.id_comp _) (vcomp α β)

theorem globular_gcomp {M N' P : ob A ⟶ ob B} (α : Cell (𝟙 A) (𝟙 B) M N')
    (β : Cell (𝟙 A) (𝟙 B) N' P) : globular (gcomp α β) = globular α ≫ globular β :=
  globular_vcomp α β

end PseudoDoubleCat

end AlgDB.Double
