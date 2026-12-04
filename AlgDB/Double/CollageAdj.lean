import AlgDB.Double.Equipment
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Collages as a left adjoint to the unit functor (items 2.17, 2.18(b))

Paper `ref/paper.txt` R2.17 / D2.18 (lines 780-800). The paper has `U : 𝔻₀ → 𝔻₁` (D2.8); the
repo has no `𝔻₁`, so it is built here (`D1Obj`, `D1Hom`): objects are proarrows, morphisms are
cells with arbitrary frames.  `HasCollages` is equivalent to `U` having a left adjoint `(−)~`,
with unit `μ`.  The iff does not need `IsEquipment` (the paper states it for equipments, but the
proof uses only the universal property).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat Limits

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- Objects of `𝔻₁`: proarrows `M : A ⇸ B`. -/
structure D1Obj (V : Type u₁) [Category.{v₁} V] (H : Type u₂) [Bicategory.{w₂, v₂} H]
    [PseudoDoubleCat.{w} V H] where
  A : V
  B : V
  M : ob A ⟶ ob B

/-- Morphisms of `𝔻₁`: 2-cells with arbitrary frames `f`, `g`. -/
structure D1Hom (M N : D1Obj.{w} V H) where
  f : M.A ⟶ N.A
  g : M.B ⟶ N.B
  cell : Cell f g M.M N.M

theorem D1Hom.ext' {M N : D1Obj.{w} V H} {x y : D1Hom M N} (hf : x.f = y.f) (hg : x.g = y.g)
    (h : HEq x.cell y.cell) : x = y := by
  cases x; cases y; simp only at hf hg h; subst hf hg; cases eq_of_heq h; rfl

/-- **`𝔻₁`** (D2.8), the category of proarrows and 2-cells; `id = vid`, `comp = vcomp`. -/
instance D1Cat : Category (D1Obj.{w} V H) where
  Hom M N := D1Hom M N
  id M := ⟨𝟙 _, 𝟙 _, vid M.M⟩
  comp x y := ⟨x.f ≫ y.f, x.g ≫ y.g, vcomp x.cell y.cell⟩
  id_comp x := D1Hom.ext' (Category.id_comp _) (Category.id_comp _) (vid_vcomp_heq _)
  comp_id x := D1Hom.ext' (Category.comp_id _) (Category.comp_id _) (vcomp_vid_heq _)
  assoc x y z := D1Hom.ext' (Category.assoc _ _ _) (Category.assoc _ _ _)
    (vcomp_assoc_heq _ _ _)

/-- The unit functor `U : 𝔻₀ ⥤ 𝔻₁` (D2.8): `A ↦ U_A : A ⇸ A`, `f ↦ U_f`. -/
def unitFunctor : V ⥤ D1Obj.{w} V H where
  obj A := ⟨A, A, 𝟙 (ob A)⟩
  map f := ⟨f, f, hU f⟩
  map_id A := by
    refine D1Hom.ext' rfl rfl ?_
    show HEq (hU (𝟙 A)) (vid (𝟙 (ob A)))
    rw [hU_id]
    have : globular.symm (𝟙 (𝟙 (ob A))) = vid (𝟙 (ob A)) :=
      (Equiv.symm_apply_eq _).2 (globular_vid _).symm
    rw [this]
  map_comp f g := D1Hom.ext' rfl rfl (by
    show HEq (hU (f ≫ g)) (vcomp (hU f) (hU g)); rw [hU_comp])

/-- The structured arrow `M ⟶ U X` given by a cell `μ` over `(iA, iB)`. -/
def cellToUnit {A B X : V} {M : ob A ⟶ ob B} {iA : A ⟶ X} {iB : B ⟶ X}
    (μ : Cell iA iB M (𝟙 (ob X))) :
    StructuredArrow (⟨A, B, M⟩ : D1Obj.{w} V H) (unitFunctor (V := V) (H := H)) :=
  StructuredArrow.mk (Y := X)
    (show (⟨A, B, M⟩ : D1Obj.{w} V H) ⟶ unitFunctor.obj X from ⟨iA, iB, μ⟩)

/-- Helper: the morphism `μ ≫ U h` equals `ψ` iff the cell equation of `IsCollage` holds. -/
theorem comp_eq_iff {A B X Y : V} {M : ob A ⟶ ob B} {iA : A ⟶ X} {iB : B ⟶ X}
    (μ : Cell iA iB M (𝟙 (ob X))) (h : X ⟶ Y)
    (ψ : (⟨A, B, M⟩ : D1Obj.{w} V H) ⟶ unitFunctor.obj Y) :
    (⟨iA, iB, μ⟩ : (⟨A, B, M⟩ : D1Obj.{w} V H) ⟶ unitFunctor.obj X) ≫ unitFunctor.map h = ψ ↔
      ∃ (h₁ : iA ≫ h = ψ.f) (h₂ : iB ≫ h = ψ.g), reframe h₁ h₂ (vcomp μ (hU h)) = ψ.cell := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, e⟩
    exact D1Hom.ext' h₁ h₂ ((reframe_eq_iff_heq h₁ h₂ _ _).1 e)

/-- Helper: `IsCollage` as unique factorisation of morphisms `M ⟶ U Y` in `𝔻₁`. -/
theorem isCollage_iff_existsUnique {A B X : V} (M : ob A ⟶ ob B) (iA : A ⟶ X) (iB : B ⟶ X)
    (μ : Cell iA iB M (𝟙 (ob X))) :
    IsCollage M iA iB μ ↔ ∀ (Y : V) (ψ : (⟨A, B, M⟩ : D1Obj.{w} V H) ⟶ unitFunctor.obj Y),
      ∃! h : X ⟶ Y,
        (⟨iA, iB, μ⟩ : (⟨A, B, M⟩ : D1Obj.{w} V H) ⟶ unitFunctor.obj X) ≫
          unitFunctor.map h = ψ := by
  constructor
  · intro hC Y ψ
    obtain ⟨h, hh, hu⟩ := hC ψ.f ψ.g ψ.cell
    exact ⟨h, (comp_eq_iff μ h ψ).2 hh, fun h' e => hu h' ((comp_eq_iff μ h' ψ).1 e)⟩
  · intro hK Y fA fB φ
    obtain ⟨h, hh, hu⟩ := hK Y ⟨fA, fB, φ⟩
    exact ⟨h, (comp_eq_iff μ h _).1 hh, fun h' e => hu h' ((comp_eq_iff μ h' _).2 e)⟩

/-- **R2.17 (hom-bijection form).** `μ` is a collage iff precomposition with `μ`,
`𝔻₀(X, Y) → 𝔻₁(M, U Y)`, `h ↦ μ ≫ U h`, is bijective for every `Y`. -/
theorem isCollage_iff_bijective {A B X : V} (M : ob A ⟶ ob B) (iA : A ⟶ X) (iB : B ⟶ X)
    (μ : Cell iA iB M (𝟙 (ob X))) :
    IsCollage M iA iB μ ↔ ∀ Y : V, Function.Bijective
      (fun h : X ⟶ Y =>
        (show (⟨A, B, M⟩ : D1Obj.{w} V H) ⟶ unitFunctor.obj Y from
          (⟨iA, iB, μ⟩ : (⟨A, B, M⟩ : D1Obj.{w} V H) ⟶ unitFunctor.obj X) ≫
            unitFunctor.map h)) := by
  rw [isCollage_iff_existsUnique]
  exact forall_congr' fun Y => (Function.bijective_iff_existsUnique _).symm

/-- **R2.17 (universal-arrow form).** `μ` is a collage iff `μ : M ⟶ U X` is a universal arrow
from `M` to `U` (an initial object of the structured-arrow category). -/
theorem isCollage_iff_universal {A B X : V} (M : ob A ⟶ ob B) (iA : A ⟶ X) (iB : B ⟶ X)
    (μ : Cell iA iB M (𝟙 (ob X))) :
    IsCollage M iA iB μ ↔ Nonempty (cellToUnit μ).IsUniversal := by
  rw [isCollage_iff_existsUnique]
  constructor
  · intro hK
    refine ⟨IsInitial.ofUniqueHom
      (fun g => StructuredArrow.homMk (hK g.right g.hom).choose (hK g.right g.hom).choose_spec.1)
      ?_⟩
    intro g m
    apply StructuredArrow.ext
    exact (hK g.right g.hom).choose_spec.2 m.right (StructuredArrow.w m)
  · rintro ⟨hI⟩ Y ψ
    exact hI.existsUnique (StructuredArrow.mk (Y := Y) ψ)

/-- Helper: the hom-set equivalence `𝔻₀(X M, Y) ≃ 𝔻₁(M, U Y)` from universal arrows. -/
noncomputable def univEquiv
    (X : D1Obj.{w} V H → V) (μ : ∀ M : D1Obj.{w} V H, M ⟶ unitFunctor.obj (X M))
    (hμ : ∀ M Y, Function.Bijective (fun h : X M ⟶ Y => μ M ≫ unitFunctor.map h))
    (M : D1Obj.{w} V H) (Y : V) : (X M ⟶ Y) ≃ (M ⟶ unitFunctor.obj Y) :=
  Equiv.ofBijective _ (hμ M Y)

theorem univEquiv_nat
    (X : D1Obj.{w} V H → V) (μ : ∀ M : D1Obj.{w} V H, M ⟶ unitFunctor.obj (X M))
    (hμ : ∀ M Y, Function.Bijective (fun h : X M ⟶ Y => μ M ≫ unitFunctor.map h))
    (M : D1Obj.{w} V H) (Y Y' : V) (g : Y ⟶ Y') (h : X M ⟶ Y) :
    univEquiv X μ hμ M Y' (h ≫ g) = univEquiv X μ hμ M Y h ≫ unitFunctor.map g := by
  simp [univEquiv, Equiv.ofBijective]

/-- Helper: a family of universal arrows gives a left adjoint. -/
noncomputable def adjOfUniversal
    (X : D1Obj.{w} V H → V) (μ : ∀ M : D1Obj.{w} V H, M ⟶ unitFunctor.obj (X M))
    (hμ : ∀ M Y, Function.Bijective (fun h : X M ⟶ Y => μ M ≫ unitFunctor.map h)) :
    Adjunction.leftAdjointOfEquiv (G := unitFunctor (V := V) (H := H)) (F_obj := X)
      (univEquiv X μ hμ) (univEquiv_nat X μ hμ) ⊣ unitFunctor :=
  Adjunction.adjunctionOfEquivLeft _ _

theorem adjOfUniversal_unit
    (X : D1Obj.{w} V H → V) (μ : ∀ M : D1Obj.{w} V H, M ⟶ unitFunctor.obj (X M))
    (hμ : ∀ M Y, Function.Bijective (fun h : X M ⟶ Y => μ M ≫ unitFunctor.map h))
    (M : D1Obj.{w} V H) :
    (adjOfUniversal X μ hμ).unit.app M = μ M := by
  simp [adjOfUniversal, univEquiv, Equiv.ofBijective]

/-- **D2.18(b).** `𝔻` has collages iff the unit functor `U : 𝔻₀ ⥤ 𝔻₁` has a left adjoint
`(−)~ : 𝔻₁ ⥤ 𝔻₀` (no `IsEquipment` hypothesis). -/
theorem hasCollages_iff_isRightAdjoint :
    HasCollages V H ↔ (unitFunctor (V := V) (H := H)).IsRightAdjoint := by
  constructor
  · intro hC
    have : ∀ M : D1Obj.{w} V H, HasInitial (StructuredArrow M (unitFunctor (V := V) (H := H))) := by
      intro M
      obtain ⟨X, iA, iB, μ, hμ⟩ := hC M.M
      exact (((isCollage_iff_universal _ _ _ μ).1 hμ).some).hasInitial
    exact isRightAdjointOfStructuredArrowInitials _
  · intro hR A B M
    let adj := Adjunction.ofIsRightAdjoint (unitFunctor (V := V) (H := H))
    exact ⟨_, _, _, _, (isCollage_iff_universal _ _ _
      (adj.unit.app (⟨A, B, M⟩ : D1Obj.{w} V H)).cell).2
      ⟨mkInitialOfLeftAdjoint _ adj (⟨A, B, M⟩ : D1Obj.{w} V H)⟩⟩

/-- **D2.18, normal collages.** `𝔻` has normal collages iff `U` has a left adjoint whose unit
is cartesian at every proarrow. -/
theorem hasNormalCollages_iff :
    HasNormalCollages V H ↔ ∃ (L : D1Obj.{w} V H ⥤ V) (adj : L ⊣ unitFunctor),
      ∀ M : D1Obj.{w} V H, IsCartesian (adj.unit.app M).cell := by
  constructor
  · intro hN
    choose X iA iB μ hμ using fun M : D1Obj.{w} V H => hN M.M
    let μ' : ∀ M : D1Obj.{w} V H, M ⟶ unitFunctor.obj (X M) :=
      fun M => ⟨iA M, iB M, μ M⟩
    have hb := fun M => (isCollage_iff_bijective _ _ _ _).1 (hμ M).1
    refine ⟨_, adjOfUniversal X μ' hb, fun M => ?_⟩
    rw [adjOfUniversal_unit]
    exact (hμ M).2
  · rintro ⟨L, adj, hc⟩ A B M
    exact ⟨_, _, _, _, (isCollage_iff_universal _ _ _
      (adj.unit.app (⟨A, B, M⟩ : D1Obj.{w} V H)).cell).2
      ⟨mkInitialOfLeftAdjoint _ adj (⟨A, B, M⟩ : D1Obj.{w} V H)⟩,
      hc (⟨A, B, M⟩ : D1Obj.{w} V H)⟩

end AlgDB.Double
