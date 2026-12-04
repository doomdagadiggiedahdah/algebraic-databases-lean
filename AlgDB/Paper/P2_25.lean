import AlgDB.Double.Extensive
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Proposition 2.25: condition 3 of Definition 2.24 versus the pushout condition 3'

Proposition 2.25. Let 𝔻 be an equipment with collages that satisfies condition 2 of Definition 2.24 and has local finite colimits, so that it also satisfies condition 1. Then condition 3 is equivalent to condition 3′: for every proarrow M : A ⇸ B, the square below is a pushout in H(𝔻)(M̃, M̃).
    ǐ_A ⊙ î_A ⊙ ǐ_B ⊙ î_B ---(ε_{i_A} ⊙ ǐ_B ⊙ î_B)---> ǐ_B ⊙ î_B
           | (ǐ_A ⊙ î_A ⊙ ε_{i_B})                          | ε_{i_B}
           v                                                 v
       ǐ_A ⊙ î_A ------------ ε_{i_A} ----------------->   U_M̃          (17)

(`ref/paper.txt` lines 1156-1180 with square (17) on PDF p. 15; proof, for context, to line 1463.)

## Symbol mapping
* `H(𝔻)(M̃, M̃)` is `ob cM.X ⟶ ob cM.X`; `⊙` is `≫` (diagrammatic order, so `ǐ_A ⊙ î_A : M̃ ⇸ M̃`).
* `M : A ⇸ B` with chosen collage `cM : ChosenCollage M`: `i_A, i_B` are `cM.i0, cM.i1`;
  `î_A = cM.c0.hat`, `î_B = cM.c1.hat` (companions); `ǐ_A = cM.j0.check`, `ǐ_B = cM.j1.check`.
* `ε_{i_A} : ǐ_A ⊙ î_A ⇒ U_M̃` is `adjCounit cM.c0 cM.j0`, likewise `ε_{i_B}` (`adjCounit cM.c1 cM.j1`).
* `U_M̃` is `𝟙 (ob cM.X)`.
* The top-left object is bracketed `(ǐ_A ⊙ î_A) ⊙ (ǐ_B ⊙ î_B)`; the top arrow is
  `ε_{i_A} ⊙ (ǐ_B ⊙ î_B)` followed by the left unitor, the left arrow `(ǐ_A ⊙ î_A) ⊙ ε_{i_B}`
  followed by the right unitor.
* "pushout" is Mathlib's `IsPushout` (includes commutativity of (17)).
* Condition 3 is the statement `Cond3` (identical to `HasExtensiveCollages.res_equiv`), for all
  proarrows and, as in D2.24, all chosen collages.  Likewise `Cond3'` quantifies over all chosen
  collages.
* Condition 2 is `Cond2` (identical to `HasExtensiveCollages.cond223`), with the local initial
  object supplied by `E2_25_hasLocalInitial` (the condition-1 case).
* "local finite colimits": `HasLocalFiniteColimits` = local colimits (D2.13) of every shape with
  finitely many objects and finitely many morphisms (`J : Type w₂`, `Category.{w₂} J`).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat Limits

variable (V : Type u₁) [Category.{v₁} V] (H : Type u₂) [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- `𝔻` has **local finite colimits**: local colimits (D2.13) of shape `J` for every `J` with
finitely many objects and finitely many morphisms.  (Not literally in the paper, which says
"local finite colimits" after D2.13; this is the finite-shape instance of
`HasLocalColimitsOfShape`.) -/
def HasLocalFiniteColimits : Prop :=
  ∀ (J : Type w₂) [Category.{w₂} J] [Finite J] [∀ a b : J, Finite (a ⟶ b)],
    HasLocalColimitsOfShape.{w} V H J

variable {V H}

/-- Local finite colimits give local initial objects (the empty shape is finite); this is the condition-1 remark of 2.25. -/
theorem E2_25_hasLocalInitial (h : HasLocalFiniteColimits.{w} V H) : HasLocalInitial.{w} V H :=
  h (Discrete PEmpty.{w₂ + 1})

variable (V H)

/-- **Condition 2** of Definition 2.24 (paper lines 1153-1154), with local initial objects `hz`:
`u_M` is an isomorphism in `M Simp M` for every proarrow and every chosen collage. -/
def Cond2 (hz : HasLocalInitial.{w} V H) : Prop :=
  ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M), IsIso (E2_23_u hz cM)

/-- **Condition 3** of Definition 2.24 (paper lines 1155-1156): for all proarrows `M`, `N`
(with chosen collages) the functor `M Res N : H(𝔻)(M̃, Ñ) ⥤ M Simp N` is an equivalence. -/
def Cond3 : Prop :=
  ∀ {A₀ A₁ B₀ B₁ : V} (M : ob A₀ ⟶ ob A₁) (N : ob B₀ ⟶ ob B₁)
    (cM : ChosenCollage M) (cN : ChosenCollage N), (simplexRes cM cN).IsEquivalence

/-- **Condition 3'** of Proposition 2.25 (paper lines 1167-1180, square (17)): for any proarrow
`M : A ⇸ B` with collage `M̃`, the square
`ǐ_A⊙î_A⊙ǐ_B⊙î_B ⇉ ǐ_B⊙î_B, ǐ_A⊙î_A ⇉ U_M̃` of counits is a pushout in `H(𝔻)(M̃, M̃)`. -/
def Cond3' : Prop :=
  ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
    IsPushout
      -- top: ε_{i_A} ⊙ ǐ_B ⊙ î_B
      ((adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) ≫ (λ_ (cM.j1.check ≫ cM.c1.hat)).hom)
      -- left: ǐ_A ⊙ î_A ⊙ ε_{i_B}
      (((cM.j0.check ≫ cM.c0.hat) ◁ adjCounit cM.c1 cM.j1) ≫ (ρ_ (cM.j0.check ≫ cM.c0.hat)).hom)
      -- right: ε_{i_B}
      (adjCounit cM.c1 cM.j1)
      -- bottom: ε_{i_A}
      (adjCounit cM.c0 cM.j0)

/-! ### Part G: a generic gluing lemma (pure category theory)

`C` is glued from `C₀`, `C₁` along adjunctions `R_j ⊣ L_j` with invertible units, a functor
`F : C₁ ⥤ C₀` with `F ≅ R₁ ⋙ L₀`, and the pushout condition (17) (whiskered by `P`).  Then
`P ↦ (L₁ P, L₀ P, θ_P)` is fully faithful and essentially surjective onto triples
`(q₁, q₀, c : F q₁ ⟶ q₀)`.  This is the core of the 3′ ⇒ 3 direction (paper lines 1180-1463), used once
on each side of the collage. -/

section Glue

theorem E2_25_isIso_inl_of_isIso {C : Type*} [Category C] {Z X Y P : C} {f : Z ⟶ X} {g : Z ⟶ Y}
    {inl : X ⟶ P} {inr : Y ⟶ P} (h : IsPushout f g inl inr) [IsIso g] : IsIso inl := by
  refine ⟨⟨h.desc (𝟙 X) (inv g ≫ f) (by simp), by simp, ?_⟩⟩
  apply h.hom_ext
  · simp
  · simp [h.w]

theorem E2_25_isIso_inr_of_isIso {C : Type*} [Category C] {Z X Y P : C} {f : Z ⟶ X} {g : Z ⟶ Y}
    {inl : X ⟶ P} {inr : Y ⟶ P} (h : IsPushout f g inl inr) [IsIso f] : IsIso inr :=
  E2_25_isIso_inl_of_isIso h.flip

variable {C C₀ C₁ : Type*} [Category C] [Category C₀] [Category C₁]
  {L₀ : C ⥤ C₀} {L₁ : C ⥤ C₁} {R₀ : C₀ ⥤ C} {R₁ : C₁ ⥤ C}

/-- `θ_P = ν_{L₁P} ≫ L₀ ε₁_P : F (L₁ P) ⟶ L₀ P`. -/
def E2_25_glueθ (adj₁ : R₁ ⊣ L₁) {F : C₁ ⥤ C₀} (ν : F ≅ R₁ ⋙ L₀) (P : C) :
    F.obj (L₁.obj P) ⟶ L₀.obj P :=
  ν.hom.app (L₁.obj P) ≫ L₀.map (adj₁.counit.app P)

/-- The pushout hypothesis: (17) whiskered by `P`. -/
abbrev E2_25_gluePO (adj₀ : R₀ ⊣ L₀) (adj₁ : R₁ ⊣ L₁) : Prop :=
  ∀ P : C, IsPushout (adj₀.counit.app (R₁.obj (L₁.obj P))) (R₀.map (L₀.map (adj₁.counit.app P)))
    (adj₁.counit.app P) (adj₀.counit.app P)

theorem E2_25_glue_faithful {adj₀ : R₀ ⊣ L₀} {adj₁ : R₁ ⊣ L₁} (hpo : E2_25_gluePO adj₀ adj₁)
    {P P' : C} (g g' : P ⟶ P') (h₁ : L₁.map g = L₁.map g') (h₀ : L₀.map g = L₀.map g') :
    g = g' := by
  apply (hpo P).hom_ext
  · have a := adj₁.counit.naturality g
    have b := adj₁.counit.naturality g'
    simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at a b
    rw [← a, ← b, h₁]
  · have a := adj₀.counit.naturality g
    have b := adj₀.counit.naturality g'
    simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at a b
    rw [← a, ← b, h₀]

theorem E2_25_glue_full {adj₀ : R₀ ⊣ L₀} {adj₁ : R₁ ⊣ L₁} (hpo : E2_25_gluePO adj₀ adj₁)
    {F : C₁ ⥤ C₀} (ν : F ≅ R₁ ⋙ L₀)
    {P P' : C} (f₁ : L₁.obj P ⟶ L₁.obj P') (f₀ : L₀.obj P ⟶ L₀.obj P')
    (hc : F.map f₁ ≫ E2_25_glueθ adj₁ ν P' = E2_25_glueθ adj₁ ν P ≫ f₀) :
    ∃ g : P ⟶ P', L₁.map g = f₁ ∧ L₀.map g = f₀ := by
  have key : L₀.map (R₁.map f₁) ≫ L₀.map (adj₁.counit.app P') =
      L₀.map (adj₁.counit.app P) ≫ f₀ := by
    rw [← cancel_epi (ν.hom.app (L₁.obj P))]
    have n := ν.hom.naturality f₁
    simp only [Functor.comp_map] at n
    rw [← Category.assoc, ← n, Category.assoc]
    simpa only [E2_25_glueθ, Category.assoc] using hc
  have w : adj₀.counit.app (R₁.obj (L₁.obj P)) ≫ (R₁.map f₁ ≫ adj₁.counit.app P') =
      R₀.map (L₀.map (adj₁.counit.app P)) ≫ (R₀.map f₀ ≫ adj₀.counit.app P') := by
    have n := adj₀.counit.naturality (R₁.map f₁ ≫ adj₁.counit.app P')
    simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at n
    rw [← n, Functor.map_comp L₀, key, Functor.map_comp, Category.assoc]
  refine ⟨(hpo P).desc _ _ w, ?_, ?_⟩
  · apply (adj₁.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit]
    have a := adj₁.counit.naturality ((hpo P).desc _ _ w)
    simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at a
    rw [a, (hpo P).inl_desc]
  · apply (adj₀.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit]
    have a := adj₀.counit.naturality ((hpo P).desc _ _ w)
    simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at a
    rw [a, (hpo P).inr_desc]

theorem E2_25_glue_essSurj {adj₀ : R₀ ⊣ L₀} {adj₁ : R₁ ⊣ L₁}
    [∀ x, IsIso (adj₀.unit.app x)] [∀ x, IsIso (adj₁.unit.app x)]
    [HasPushouts C] [PreservesColimitsOfShape WalkingSpan L₀]
    [PreservesColimitsOfShape WalkingSpan L₁]
    (hinit : ∀ {x y : C₀} (u : x ⟶ y), IsIso (L₁.map (R₀.map u)))
    {F : C₁ ⥤ C₀} (ν : F ≅ R₁ ⋙ L₀) (q₁ : C₁) (q₀ : C₀) (c : F.obj q₁ ⟶ q₀) :
    ∃ (P : C) (φ₁ : q₁ ⟶ L₁.obj P) (φ₀ : q₀ ⟶ L₀.obj P), IsIso φ₁ ∧ IsIso φ₀ ∧
      F.map φ₁ ≫ E2_25_glueθ adj₁ ν P = c ≫ φ₀ := by
  let s : R₀.obj (F.obj q₁) ⟶ R₁.obj q₁ :=
    R₀.map (ν.hom.app q₁) ≫ adj₀.counit.app (R₁.obj q₁)
  have hP := IsPushout.of_hasPushout (R₀.map c) s
  refine ⟨pushout (R₀.map c) s, adj₁.unit.app q₁ ≫ L₁.map (pushout.inr _ _),
    adj₀.unit.app q₀ ≫ L₀.map (pushout.inl _ _), ?_, ?_, ?_⟩
  · have h1 := hP.map L₁
    haveI : IsIso (L₁.map (R₀.map c)) := hinit c
    have := E2_25_isIso_inr_of_isIso h1
    infer_instance
  · have h0 := hP.map L₀
    haveI : IsIso (L₀.map (adj₀.counit.app (R₁.obj q₁))) := by
      rw [IsIso.eq_inv_of_hom_inv_id (adj₀.right_triangle_components (R₁.obj q₁))]
      infer_instance
    haveI : IsIso (L₀.map s) := by
      simp only [s, Functor.map_comp]
      infer_instance
    haveI := E2_25_isIso_inl_of_isIso h0
    infer_instance
  · have nν := ν.hom.naturality (adj₁.unit.app q₁ ≫ L₁.map (pushout.inr (R₀.map c) s))
    have tri1 := adj₁.left_triangle_components q₁
    have nε1 := adj₁.counit.naturality (pushout.inr (R₀.map c) s)
    have nη0 := adj₀.unit.naturality c
    have tri0 := adj₀.right_triangle_components (R₁.obj q₁)
    have nη0' := adj₀.unit.naturality (ν.hom.app q₁)
    have pw := hP.w
    simp only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj] at nν nε1 nη0 nη0'
    calc F.map (adj₁.unit.app q₁ ≫ L₁.map (pushout.inr (R₀.map c) s)) ≫
          E2_25_glueθ adj₁ ν (pushout (R₀.map c) s)
        = ν.hom.app q₁ ≫ L₀.map (R₁.map (adj₁.unit.app q₁ ≫ L₁.map (pushout.inr (R₀.map c) s)) ≫
            adj₁.counit.app _) := by
          rw [E2_25_glueθ, ← Category.assoc, nν, Category.assoc, Functor.map_comp L₀]
      _ = ν.hom.app q₁ ≫ L₀.map (pushout.inr (R₀.map c) s) := by
          rw [Functor.map_comp R₁, Category.assoc, nε1, ← Category.assoc, tri1, Category.id_comp]
      _ = (ν.hom.app q₁ ≫ adj₀.unit.app (L₀.obj (R₁.obj q₁)) ≫
            L₀.map (adj₀.counit.app (R₁.obj q₁))) ≫ L₀.map (pushout.inr (R₀.map c) s) := by
          rw [tri0]; erw [Category.comp_id]
      _ = adj₀.unit.app (F.obj q₁) ≫ L₀.map (s ≫ pushout.inr (R₀.map c) s) := by
          rw [← Category.assoc, nη0', Category.assoc, Category.assoc]
          simp only [s, Functor.map_comp, Category.assoc]
      _ = c ≫ adj₀.unit.app q₀ ≫ L₀.map (pushout.inl (R₀.map c) s) := by
          rw [← pw, Functor.map_comp, ← Category.assoc, ← nη0, Category.assoc]

end Glue

/-! ### Hom-category adjunctions from a bicategorical adjunction `l ⊣ r` -/

section BicatAdj
variable {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

theorem E2_25_tri1 (adj : Bicategory.Adjunction l r) {c : B} (Q : a ⟶ c) :
    r ◁ ((λ_ Q).inv ≫ adj.unit ▷ Q ≫ (α_ l r Q).hom) ≫ (α_ r l (r ≫ Q)).inv ≫
      adj.counit ▷ (r ≫ Q) ≫ (λ_ (r ≫ Q)).hom = 𝟙 _ := by
  have h := congrArg (fun t => (ρ_ r).inv ▷ Q ≫ t ▷ Q ≫ (λ_ r).hom ▷ Q) adj.right_triangle
  simp only [Bicategory.rightZigzag] at h
  calc _ = (ρ_ r).inv ▷ Q ≫ (r ◁ adj.unit ⊗≫ adj.counit ▷ r) ▷ Q ≫ (λ_ r).hom ▷ Q := by
        bicategory
    _ = _ := by rw [h]; bicategory

theorem E2_25_tri2 (adj : Bicategory.Adjunction l r) {c : B} (P : b ⟶ c) :
    ((λ_ (l ≫ P)).inv ≫ adj.unit ▷ (l ≫ P) ≫ (α_ l r (l ≫ P)).hom) ≫
      l ◁ ((α_ r l P).inv ≫ adj.counit ▷ P ≫ (λ_ P).hom) = 𝟙 _ := by
  have h := congrArg (fun t => (λ_ l).inv ▷ P ≫ t ▷ P ≫ (ρ_ l).hom ▷ P) adj.left_triangle
  simp only [Bicategory.leftZigzag] at h
  calc _ = (λ_ l).inv ▷ P ≫ (adj.unit ▷ l ⊗≫ l ◁ adj.counit) ▷ P ≫ (ρ_ l).hom ▷ P := by
        bicategory
    _ = _ := by rw [h]; bicategory

theorem E2_25_tri3 (adj : Bicategory.Adjunction l r) {c : B} (Q : c ⟶ a) :
    ((ρ_ Q).inv ≫ Q ◁ adj.unit ≫ (α_ Q l r).inv) ▷ l ≫ (α_ (Q ≫ l) r l).hom ≫
      (Q ≫ l) ◁ adj.counit ≫ (ρ_ (Q ≫ l)).hom = 𝟙 _ := by
  have h := congrArg (fun t => Q ◁ (λ_ l).inv ≫ Q ◁ t ≫ Q ◁ (ρ_ l).hom) adj.left_triangle
  simp only [Bicategory.leftZigzag] at h
  calc _ = Q ◁ (λ_ l).inv ≫ Q ◁ (adj.unit ▷ l ⊗≫ l ◁ adj.counit) ≫ Q ◁ (ρ_ l).hom := by
        bicategory
    _ = _ := by rw [h]; bicategory

theorem E2_25_tri4 (adj : Bicategory.Adjunction l r) {c : B} (P : c ⟶ b) :
    ((ρ_ (P ≫ r)).inv ≫ (P ≫ r) ◁ adj.unit ≫ (α_ (P ≫ r) l r).inv) ≫
      ((α_ P r l).hom ≫ P ◁ adj.counit ≫ (ρ_ P).hom) ▷ r = 𝟙 _ := by
  have h := congrArg (fun t => P ◁ (ρ_ r).inv ≫ P ◁ t ≫ P ◁ (λ_ r).hom) adj.right_triangle
  simp only [Bicategory.rightZigzag] at h
  calc _ = P ◁ (ρ_ r).inv ≫ P ◁ (r ◁ adj.unit ⊗≫ adj.counit ▷ r) ≫ P ◁ (λ_ r).hom := by
        bicategory
    _ = _ := by rw [h]; bicategory

/-- `l ⊣ r` gives `(r ≫ -) ⊣ (l ≫ -)` on hom-categories into `c`. -/
noncomputable def E2_25_precompAdj (adj : Bicategory.Adjunction l r) (c : B) :
    Bicategory.precomp c r ⊣ Bicategory.precomp c l :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Q => (λ_ Q).inv ≫ adj.unit ▷ Q ≫ (α_ l r Q).hom
          naturality := by
            intro Q Q' f
            simp only [Functor.id_map, Functor.comp_map, Bicategory.precomp, Category.assoc]
            rw [← Bicategory.associator_naturality_right, ← whisker_exchange_assoc,
              Bicategory.id_whiskerLeft]
            simp }
      counit :=
        { app := fun P => (α_ r l P).inv ≫ adj.counit ▷ P ≫ (λ_ P).hom
          naturality := by
            intro P P' f
            simp only [Functor.id_map, Functor.comp_map, Bicategory.precomp, Category.assoc]
            rw [Bicategory.associator_inv_naturality_right_assoc, whisker_exchange_assoc]
            simp }
      left_triangle := by
        ext Q
        simpa [Bicategory.precomp, Bicategory.postcomp] using E2_25_tri1 adj Q
      right_triangle := by
        ext Q
        simpa [Bicategory.precomp, Bicategory.postcomp] using E2_25_tri2 adj Q }

/-- `l ⊣ r` gives `(- ≫ l) ⊣ (- ≫ r)` on hom-categories out of `c`. -/
noncomputable def E2_25_postcompAdj (adj : Bicategory.Adjunction l r) (c : B) :
    Bicategory.postcomp c l ⊣ Bicategory.postcomp c r :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Q => (ρ_ Q).inv ≫ Q ◁ adj.unit ≫ (α_ Q l r).inv
          naturality := by
            intro Q Q' f
            simp only [Functor.id_map, Functor.comp_map, Bicategory.postcomp, Category.assoc]
            rw [← Bicategory.associator_inv_naturality_left, whisker_exchange_assoc]
            simp }
      counit :=
        { app := fun P => (α_ P r l).hom ≫ P ◁ adj.counit ≫ (ρ_ P).hom
          naturality := by
            intro P P' f
            simp only [Functor.id_map, Functor.comp_map, Bicategory.postcomp, Category.assoc]
            rw [Bicategory.associator_naturality_left_assoc, ← whisker_exchange_assoc]
            simp }
      left_triangle := by
        ext Q
        simpa [Bicategory.precomp, Bicategory.postcomp] using E2_25_tri3 adj Q
      right_triangle := by
        ext Q
        simpa [Bicategory.precomp, Bicategory.postcomp] using E2_25_tri4 adj Q }

end BicatAdj

/-! ### Infrastructure: pushouts and initial objects from local finite colimits -/

section Infra
variable {V H}

/-- `WalkingSpan`, lifted to the 2-cell universe. -/
abbrev E2_25_Span : Type w₂ := ULiftHom.{w₂} (ULift.{w₂} WalkingSpan)

theorem E2_25_span (hfin : HasLocalFiniteColimits.{w} V H) :
    HasLocalColimitsOfShape.{w} V H E2_25_Span.{w₂} :=
  hfin _

theorem E2_25_hasPushouts (hfin : HasLocalFiniteColimits.{w} V H) (A B : V) :
    HasPushouts (ob A ⟶ ob B) := by
  haveI := (E2_25_span hfin).1 A B
  exact hasColimitsOfShape_of_equivalence (ULiftHomULiftCategory.equiv.{w₂, w₂} WalkingSpan).symm

theorem E2_25_prePres (hfin : HasLocalFiniteColimits.{w} V H) (A B C : V) (L : ob A ⟶ ob B) :
    PreservesColimitsOfShape WalkingSpan (Bicategory.precomp (ob C) L) := by
  haveI := (E2_25_span hfin).2.1 A B C L
  exact preservesColimitsOfShape_of_equiv
    (ULiftHomULiftCategory.equiv.{w₂, w₂} WalkingSpan).symm _

theorem E2_25_postPres (hfin : HasLocalFiniteColimits.{w} V H) (A B C : V) (N : ob B ⟶ ob C) :
    PreservesColimitsOfShape WalkingSpan (Bicategory.postcomp (ob A) N) := by
  haveI := (E2_25_span hfin).2.2 A B C N
  exact preservesColimitsOfShape_of_equiv
    (ULiftHomULiftCategory.equiv.{w₂, w₂} WalkingSpan).symm _

/-- A morphism between two "initial" objects is an isomorphism. -/
theorem E2_25_isIso_of_init {C : Type*} [Category C] {a b : C}
    (ua : ∀ {z : C} (f g : a ⟶ z), f = g) (hb : ∀ z, Nonempty (b ⟶ z))
    (ub : ∀ {z : C} (f g : b ⟶ z), f = g) (u : a ⟶ b) : IsIso u :=
  ⟨⟨(hb a).some, ua _ _, ub _ _⟩⟩

variable {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}

/-- Condition 2 unpacked: the four 2-cells (16) are invertible; units as `adjUnit`. -/
theorem E2_25_units (hz : HasLocalInitial.{w} V H) (cM : ChosenCollage M)
    (h : IsIso (E2_23_u hz cM)) :
    IsIso (adjUnit cM.c0 cM.j0) ∧ IsIso cM.E2_23_mu ∧ IsIso (cM.E2_23_bang' hz) ∧
      IsIso (adjUnit cM.c1 cM.j1) := by
  obtain ⟨h00, h01, h10, h11⟩ := (E2_23_simplex_isIso_iff _).1 h
  have e0 : adjUnit cM.c0 cM.j0 = cM.E2_23_eta0 ≫ cM.c0.hat ◁ (λ_ cM.j0.check).hom := by
    rw [ChosenCollage.E2_23_eta0, E2_23_cellEquiv_hU]; simp
  have e1 : adjUnit cM.c1 cM.j1 = cM.E2_23_eta1 ≫ cM.c1.hat ◁ (λ_ cM.j1.check).hom := by
    rw [ChosenCollage.E2_23_eta1, E2_23_cellEquiv_hU]; simp
  haveI : IsIso cM.E2_23_eta0 := h00
  haveI : IsIso cM.E2_23_eta1 := h11
  refine ⟨?_, h01, h10, ?_⟩
  · rw [e0]; infer_instance
  · rw [e1]; infer_instance

/-- `î_{A₁} ⊙ ǐ_{A₀} ⊙ x` is initial (left side). -/
theorem E2_25_leftInit (hz : HasLocalInitial.{w} V H) (cM : ChosenCollage M)
    [IsIso (cM.E2_23_bang' hz)] {Y : V} (x : ob A₀ ⟶ ob Y) :
    (∀ z, Nonempty (cM.c1.hat ≫ cM.j0.check ≫ x ⟶ z)) ∧
      ∀ {z} (f g : cM.c1.hat ≫ cM.j0.check ≫ x ⟶ z), f = g := by
  haveI := hz.2.2 A₁ A₀ Y x
  let e : E2_23_zero hz A₁ A₀ ≫ x ⟶ cM.c1.hat ≫ cM.j0.check ≫ x :=
    cM.E2_23_bang' hz ▷ x ≫ (cM.c1.hat ◁ (λ_ cM.j0.check).hom) ▷ x ≫
      (α_ cM.c1.hat cM.j0.check x).hom
  haveI : IsIso e := by dsimp [e]; infer_instance
  refine ⟨fun z => ⟨inv e ≫ E2_23_initTo hz (Bicategory.postcomp (ob A₁) x) z⟩, ?_⟩
  intro z f g
  rw [← cancel_epi e]
  exact E2_23_initExt hz (Bicategory.postcomp (ob A₁) x) _ _

/-- `x ⊙ î_{B₁} ⊙ ǐ_{B₀}` is initial (right side). -/
theorem E2_25_rightInit (hz : HasLocalInitial.{w} V H) (cM : ChosenCollage M)
    [IsIso (cM.E2_23_bang' hz)] {Y : V} (x : ob Y ⟶ ob A₁) :
    (∀ z, Nonempty ((x ≫ cM.c1.hat) ≫ cM.j0.check ⟶ z)) ∧
      ∀ {z} (f g : (x ≫ cM.c1.hat) ≫ cM.j0.check ⟶ z), f = g := by
  haveI := hz.2.1 Y A₁ A₀ x
  let e : x ≫ E2_23_zero hz A₁ A₀ ⟶ (x ≫ cM.c1.hat) ≫ cM.j0.check :=
    x ◁ cM.E2_23_bang' hz ≫ x ◁ (cM.c1.hat ◁ (λ_ cM.j0.check).hom) ≫
      (α_ x cM.c1.hat cM.j0.check).inv
  haveI : IsIso e := by dsimp [e]; infer_instance
  refine ⟨fun z => ⟨inv e ≫ E2_23_initTo hz (Bicategory.precomp (ob A₀) x) z⟩, ?_⟩
  intro z f g
  rw [← cancel_epi e]
  exact E2_23_initExt hz (Bicategory.precomp (ob A₀) x) _ _

end Infra

/-! ### Generic (any bicategory) data for the two instances of the gluing lemma -/

section SidesGen
variable {B : Type*} [Bicategory B]

theorem E2_25_precompAdj_unit_isIso {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    (adj : Bicategory.Adjunction l r) [IsIso adj.unit] (c : B) (x : a ⟶ c) :
    IsIso ((E2_25_precompAdj adj c).unit.app x) := by
  show IsIso ((λ_ x).inv ≫ adj.unit ▷ x ≫ (α_ l r x).hom)
  infer_instance

theorem E2_25_postcompAdj_unit_isIso {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    (adj : Bicategory.Adjunction l r) [IsIso adj.unit] (c : B) (x : c ⟶ a) :
    IsIso ((E2_25_postcompAdj adj c).unit.app x) := by
  show IsIso ((ρ_ x).inv ≫ x ◁ adj.unit ≫ (α_ x l r).inv)
  infer_instance

theorem E2_25_precompAdj_counit_app {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    (adj : Bicategory.Adjunction l r) (c : B) (P : b ⟶ c) :
    (E2_25_precompAdj adj c).counit.app P = (α_ r l P).inv ≫ adj.counit ▷ P ≫ (λ_ P).hom :=
  rfl

theorem E2_25_postcompAdj_counit_app {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    (adj : Bicategory.Adjunction l r) (c : B) (P : c ⟶ b) :
    (E2_25_postcompAdj adj c).counit.app P = (α_ P r l).hom ≫ P ◁ adj.counit ≫ (ρ_ P).hom :=
  rfl

/-- Component of `E2_25_νLg`. -/
noncomputable def E2_25_νLc {a₀ a₁ x y : B} {M : a₀ ⟶ a₁} {h₀ : a₀ ⟶ x} {r₁ : x ⟶ a₁}
    (m : M ≅ h₀ ≫ 𝟙 x ≫ r₁) (Q : a₁ ⟶ y) : M ≫ Q ≅ h₀ ≫ r₁ ≫ Q :=
  whiskerRightIso (m ≪≫ whiskerLeftIso h₀ (λ_ r₁)) Q ≪≫ α_ h₀ r₁ Q

theorem E2_25_νLc_hom {a₀ a₁ x y : B} {M : a₀ ⟶ a₁} {h₀ : a₀ ⟶ x} {r₁ : x ⟶ a₁}
    (m : M ≅ h₀ ≫ 𝟙 x ≫ r₁) (Q : a₁ ⟶ y) :
    (E2_25_νLc m Q).hom = (m.hom ≫ h₀ ◁ (λ_ r₁).hom) ▷ Q ≫ (α_ h₀ r₁ Q).hom := rfl

/-- Component of `E2_25_νRg`. -/
noncomputable def E2_25_νRc {a₀ a₁ x y : B} {M : a₀ ⟶ a₁} {h₀ : a₀ ⟶ x} {r₁ : x ⟶ a₁}
    (m : M ≅ h₀ ≫ 𝟙 x ≫ r₁) (Q : y ⟶ a₀) : Q ≫ M ≅ (Q ≫ h₀) ≫ r₁ :=
  whiskerLeftIso Q (m ≪≫ whiskerLeftIso h₀ (λ_ r₁)) ≪≫ (α_ Q h₀ r₁).symm

theorem E2_25_νRc_hom {a₀ a₁ x y : B} {M : a₀ ⟶ a₁} {h₀ : a₀ ⟶ x} {r₁ : x ⟶ a₁}
    (m : M ≅ h₀ ≫ 𝟙 x ≫ r₁) (Q : y ⟶ a₀) :
    (E2_25_νRc m Q).hom = Q ◁ (m.hom ≫ h₀ ◁ (λ_ r₁).hom) ≫ (α_ Q h₀ r₁).inv := rfl

/-- `M ⊙ Q ≅ h₀ ⊙ r₁ ⊙ Q` from `m : M ≅ h₀ ⊙ U ⊙ r₁`. -/
noncomputable def E2_25_νLg {a₀ a₁ x : B} {M : a₀ ⟶ a₁} {h₀ : a₀ ⟶ x} {r₁ : x ⟶ a₁}
    (m : M ≅ h₀ ≫ 𝟙 x ≫ r₁) (y : B) :
    Bicategory.precomp y M ≅ Bicategory.precomp y r₁ ⋙ Bicategory.precomp y h₀ :=
  NatIso.ofComponents
    (fun Q => E2_25_νLc m Q)
    (by
      intro Q Q' f
      show M ◁ f ≫ (E2_25_νLc m Q').hom = (E2_25_νLc m Q).hom ≫ h₀ ◁ r₁ ◁ f
      rw [E2_25_νLc_hom, E2_25_νLc_hom]
      simp only [Category.assoc]
      rw [whisker_exchange_assoc, associator_naturality_right])

/-- `Q ⊙ M ≅ Q ⊙ h₀ ⊙ r₁`. -/
noncomputable def E2_25_νRg {a₀ a₁ x : B} {M : a₀ ⟶ a₁} {h₀ : a₀ ⟶ x} {r₁ : x ⟶ a₁}
    (m : M ≅ h₀ ≫ 𝟙 x ≫ r₁) (y : B) :
    Bicategory.postcomp y M ≅ Bicategory.postcomp y h₀ ⋙ Bicategory.postcomp y r₁ :=
  NatIso.ofComponents
    (fun Q => E2_25_νRc m Q)
    (by
      intro Q Q' f
      show f ▷ M ≫ (E2_25_νRc m Q').hom = (E2_25_νRc m Q).hom ≫ (f ▷ h₀) ▷ r₁
      rw [E2_25_νRc_hom, E2_25_νRc_hom]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc, associator_inv_naturality_left])

theorem E2_25_θLg {a₀ a₁ x y : B} {M : a₀ ⟶ a₁} {h₀ : a₀ ⟶ x} {h₁ : a₁ ⟶ x} {r₁ : x ⟶ a₁}
    (adj₁ : Bicategory.Adjunction h₁ r₁) (m : M ≅ h₀ ≫ 𝟙 x ≫ r₁) (P : x ⟶ y) :
    E2_25_glueθ (E2_25_precompAdj adj₁ y) (E2_25_νLg m y) P =
      (α_ M h₁ P).inv ≫ (adj₁.homEquiv₂.symm (m.hom ≫ (α_ h₀ (𝟙 x) r₁).inv) ≫ (ρ_ h₀).hom) ▷ P := by
  show (E2_25_νLc m (h₁ ≫ P)).hom ≫
      h₀ ◁ ((α_ r₁ h₁ P).inv ≫ adj₁.counit ▷ P ≫ (λ_ P).hom) = _
  rw [E2_25_νLc_hom, Adjunction.homEquiv₂_symm_apply]
  bicategory

theorem E2_25_θRg {a₀ a₁ x y : B} {M : a₀ ⟶ a₁} {h₀ : a₀ ⟶ x} {r₀ : x ⟶ a₀} {r₁ : x ⟶ a₁}
    (adj₀ : Bicategory.Adjunction h₀ r₀) (m : M ≅ h₀ ≫ 𝟙 x ≫ r₁) (P : y ⟶ x) :
    E2_25_glueθ (E2_25_postcompAdj adj₀ y) (E2_25_νRg m y) P =
      (α_ P r₀ M).hom ≫ P ◁ (adj₀.homEquiv₁ m.hom ≫ (λ_ r₁).hom) := by
  show (E2_25_νRc m (P ≫ r₀)).hom ≫
      ((α_ P r₀ h₀).hom ≫ P ◁ adj₀.counit ≫ (ρ_ P).hom) ▷ r₁ = _
  rw [E2_25_νRc_hom, Adjunction.homEquiv₁_apply]
  bicategory

theorem E2_25_poLg {a₀ a₁ x y : B} {h₀ : a₀ ⟶ x} {r₀ : x ⟶ a₀} {h₁ : a₁ ⟶ x} {r₁ : x ⟶ a₁}
    (adj₀ : Bicategory.Adjunction h₀ r₀) (adj₁ : Bicategory.Adjunction h₁ r₁)
    (hsq : IsPushout ((adj₀.counit ▷ (r₁ ≫ h₁)) ≫ (λ_ (r₁ ≫ h₁)).hom)
      (((r₀ ≫ h₀) ◁ adj₁.counit) ≫ (ρ_ (r₀ ≫ h₀)).hom) adj₁.counit adj₀.counit)
    (hpres : ∀ P : x ⟶ y, PreservesColimitsOfShape WalkingSpan (Bicategory.postcomp x P)) :
    E2_25_gluePO (E2_25_precompAdj adj₀ y) (E2_25_precompAdj adj₁ y) := by
  intro P
  haveI := hpres P
  have h := hsq.map (Bicategory.postcomp x P)
  simp only [Bicategory.postcomp_map] at h
  refine h.of_iso
    (α_ _ _ P ≪≫ α_ r₀ h₀ _ ≪≫ whiskerLeftIso r₀ (whiskerLeftIso h₀ (α_ r₁ h₁ P)))
    (α_ r₁ h₁ P) (α_ r₀ h₀ P) (λ_ P) ?_ ?_ ?_ ?_
  all_goals
    try dsimp only [Bicategory.precomp_obj, Bicategory.precomp_map, Bicategory.postcomp_obj,
      Bicategory.postcomp_map]
  all_goals
    try simp only [E2_25_precompAdj_counit_app, E2_25_postcompAdj_counit_app,
      Bicategory.precomp_obj, Bicategory.precomp_map, Bicategory.postcomp_obj,
      Bicategory.postcomp_map, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.id_comp, Category.comp_id, Bicategory.whiskerLeft_id,
      Bicategory.id_whiskerRight]
  case refine_1 =>
    show (adj₀.counit ▷ (r₁ ≫ h₁) ≫ (λ_ (r₁ ≫ h₁)).hom) ▷ P ≫ (α_ r₁ h₁ P).hom =
      ((α_ (r₀ ≫ h₀) (r₁ ≫ h₁) P).hom ≫ (α_ r₀ h₀ ((r₁ ≫ h₁) ≫ P)).hom ≫
        r₀ ◁ h₀ ◁ (α_ r₁ h₁ P).hom) ≫
      (α_ r₀ h₀ (r₁ ≫ h₁ ≫ P)).inv ≫ adj₀.counit ▷ (r₁ ≫ h₁ ≫ P) ≫ (λ_ (r₁ ≫ h₁ ≫ P)).hom
    bicategory
  case refine_2 =>
    show ((r₀ ≫ h₀) ◁ adj₁.counit ≫ (ρ_ (r₀ ≫ h₀)).hom) ▷ P ≫ (α_ r₀ h₀ P).hom =
      ((α_ (r₀ ≫ h₀) (r₁ ≫ h₁) P).hom ≫ (α_ r₀ h₀ ((r₁ ≫ h₁) ≫ P)).hom ≫
        r₀ ◁ h₀ ◁ (α_ r₁ h₁ P).hom) ≫
      r₀ ◁ h₀ ◁ ((α_ r₁ h₁ P).inv ≫ adj₁.counit ▷ P ≫ (λ_ P).hom)
    bicategory
  all_goals bicategory

theorem E2_25_poRg {a₀ a₁ x y : B} {h₀ : a₀ ⟶ x} {r₀ : x ⟶ a₀} {h₁ : a₁ ⟶ x} {r₁ : x ⟶ a₁}
    (adj₀ : Bicategory.Adjunction h₀ r₀) (adj₁ : Bicategory.Adjunction h₁ r₁)
    (hsq : IsPushout ((adj₀.counit ▷ (r₁ ≫ h₁)) ≫ (λ_ (r₁ ≫ h₁)).hom)
      (((r₀ ≫ h₀) ◁ adj₁.counit) ≫ (ρ_ (r₀ ≫ h₀)).hom) adj₁.counit adj₀.counit)
    (hpres : ∀ P : y ⟶ x, PreservesColimitsOfShape WalkingSpan (Bicategory.precomp x P)) :
    E2_25_gluePO (E2_25_postcompAdj adj₁ y) (E2_25_postcompAdj adj₀ y) := by
  intro P
  haveI := hpres P
  have h := (hsq.map (Bicategory.precomp x P)).flip
  simp only [Bicategory.precomp_map] at h
  refine h.of_iso
    ((α_ P _ _).symm ≪≫ whiskerRightIso (α_ P r₀ h₀).symm _ ≪≫ (α_ _ r₁ h₁).symm)
    (α_ P r₀ h₀).symm (α_ P r₁ h₁).symm (ρ_ P) ?_ ?_ ?_ ?_
  all_goals
    try dsimp only [Bicategory.precomp_obj, Bicategory.precomp_map, Bicategory.postcomp_obj,
      Bicategory.postcomp_map]
  all_goals
    try simp only [E2_25_precompAdj_counit_app, E2_25_postcompAdj_counit_app,
      Bicategory.precomp_obj, Bicategory.precomp_map, Bicategory.postcomp_obj,
      Bicategory.postcomp_map, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.id_comp, Category.comp_id, Bicategory.whiskerLeft_id,
      Bicategory.id_whiskerRight]
  case refine_1 =>
    show P ◁ ((r₀ ≫ h₀) ◁ adj₁.counit ≫ (ρ_ (r₀ ≫ h₀)).hom) ≫ (α_ P r₀ h₀).inv =
      ((α_ P (r₀ ≫ h₀) (r₁ ≫ h₁)).inv ≫ (α_ P r₀ h₀).inv ▷ (r₁ ≫ h₁) ≫
        (α_ ((P ≫ r₀) ≫ h₀) r₁ h₁).inv) ≫
      (α_ ((P ≫ r₀) ≫ h₀) r₁ h₁).hom ≫ ((P ≫ r₀) ≫ h₀) ◁ adj₁.counit ≫
        (ρ_ ((P ≫ r₀) ≫ h₀)).hom
    bicategory
  case refine_2 =>
    show P ◁ (adj₀.counit ▷ (r₁ ≫ h₁) ≫ (λ_ (r₁ ≫ h₁)).hom) ≫ (α_ P r₁ h₁).inv =
      ((α_ P (r₀ ≫ h₀) (r₁ ≫ h₁)).inv ≫ (α_ P r₀ h₀).inv ▷ (r₁ ≫ h₁) ≫
        (α_ ((P ≫ r₀) ≫ h₀) r₁ h₁).inv) ≫
      ((α_ P r₀ h₀).hom ≫ P ◁ adj₀.counit ≫ (ρ_ P).hom) ▷ r₁ ▷ h₁
    bicategory
  all_goals bicategory

end SidesGen

/-! ### The two instances of the gluing lemma (left: `î_{A_j} ⊙ -`, right: `- ⊙ ǐ_{A_j}`) -/

section Sides
variable {V H}
variable {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}

theorem E2_25_resL_eq (cM : ChosenCollage M) :
    cM.resL = (companionAdjConjoint cM.c1 cM.j1).homEquiv₂.symm
      (cM.E2_23_mu ≫ (α_ cM.c0.hat (𝟙 (ob cM.X)) cM.j1.check).inv) ≫ (ρ_ cM.c0.hat).hom := by
  simp only [ChosenCollage.resL, cellHat, cellEquiv₂, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_inv, Iso.symm_hom, Category.id_comp, ChosenCollage.E2_23_mu]

theorem E2_25_resR_eq (cM : ChosenCollage M) :
    cM.resR = (companionAdjConjoint cM.c0 cM.j0).homEquiv₁ cM.E2_23_mu ≫
      (λ_ cM.j1.check).hom := rfl

theorem E2_25_poL (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (cM : ChosenCollage M) (Y : V) :
    E2_25_gluePO (E2_25_precompAdj (companionAdjConjoint cM.c0 cM.j0) (ob Y))
      (E2_25_precompAdj (companionAdjConjoint cM.c1 cM.j1) (ob Y)) :=
  E2_25_poLg _ _ (h3 M cM) (fun P => E2_25_postPres hfin cM.X cM.X Y P)

theorem E2_25_poR (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (cM : ChosenCollage M) (Y : V) :
    E2_25_gluePO (E2_25_postcompAdj (companionAdjConjoint cM.c1 cM.j1) (ob Y))
      (E2_25_postcompAdj (companionAdjConjoint cM.c0 cM.j0) (ob Y)) :=
  E2_25_poRg _ _ (h3 M cM) (fun P => E2_25_prePres hfin Y cM.X cM.X P)

theorem E2_25_θL (cM : ChosenCollage M) [IsIso cM.E2_23_mu] (Y : V) (P : ob cM.X ⟶ ob Y) :
    E2_25_glueθ (E2_25_precompAdj (companionAdjConjoint cM.c1 cM.j1) (ob Y))
      (E2_25_νLg (asIso cM.E2_23_mu) (ob Y)) P = (α_ M cM.c1.hat P).inv ≫ cM.resL ▷ P := by
  rw [E2_25_θLg, E2_25_resL_eq, asIso_hom]

theorem E2_25_θR (cM : ChosenCollage M) [IsIso cM.E2_23_mu] (Y : V) (P : ob Y ⟶ ob cM.X) :
    E2_25_glueθ (E2_25_postcompAdj (companionAdjConjoint cM.c0 cM.j0) (ob Y))
      (E2_25_νRg (asIso cM.E2_23_mu) (ob Y)) P = (α_ P cM.j0.check M).hom ≫ P ◁ cM.resR := by
  rw [E2_25_θRg, E2_25_resR_eq, asIso_hom]

theorem E2_25_leftFaithful (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (cM : ChosenCollage M) {Y : V} {P P' : ob cM.X ⟶ ob Y} (g g' : P ⟶ P')
    (h1 : cM.c1.hat ◁ g = cM.c1.hat ◁ g') (h0 : cM.c0.hat ◁ g = cM.c0.hat ◁ g') : g = g' :=
  E2_25_glue_faithful (E2_25_poL hfin h3 cM Y) g g' h1 h0

theorem E2_25_leftFull (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (cM : ChosenCollage M) [IsIso cM.E2_23_mu] {Y : V} {P P' : ob cM.X ⟶ ob Y}
    (f₁ : cM.c1.hat ≫ P ⟶ cM.c1.hat ≫ P') (f₀ : cM.c0.hat ≫ P ⟶ cM.c0.hat ≫ P')
    (hc : M ◁ f₁ ≫ (α_ M cM.c1.hat P').inv ≫ cM.resL ▷ P' =
      ((α_ M cM.c1.hat P).inv ≫ cM.resL ▷ P) ≫ f₀) :
    ∃ g : P ⟶ P', cM.c1.hat ◁ g = f₁ ∧ cM.c0.hat ◁ g = f₀ :=
  E2_25_glue_full (E2_25_poL hfin h3 cM Y) (E2_25_νLg (asIso cM.E2_23_mu) (ob Y)) f₁ f₀
    (by rw [E2_25_θL, E2_25_θL]; exact hc)

theorem E2_25_leftEssSurj (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin))
    (cM : ChosenCollage M) {Y : V} (q₁ : ob A₁ ⟶ ob Y) (q₀ : ob A₀ ⟶ ob Y) (c : M ≫ q₁ ⟶ q₀) :
    ∃ (P : ob cM.X ⟶ ob Y) (φ₁ : q₁ ⟶ cM.c1.hat ≫ P) (φ₀ : q₀ ⟶ cM.c0.hat ≫ P),
      IsIso φ₁ ∧ IsIso φ₀ ∧ M ◁ φ₁ ≫ (α_ M cM.c1.hat P).inv ≫ cM.resL ▷ P = c ≫ φ₀ := by
  obtain ⟨u0, u01, u10, u1⟩ := E2_25_units (E2_25_hasLocalInitial hfin) cM (h2 M cM)
  haveI : IsIso (companionAdjConjoint cM.c0 cM.j0).unit := u0
  haveI : IsIso (companionAdjConjoint cM.c1 cM.j1).unit := u1
  haveI := u01
  haveI := u10
  haveI := E2_25_precompAdj_unit_isIso (companionAdjConjoint cM.c0 cM.j0) (ob Y)
  haveI := E2_25_precompAdj_unit_isIso (companionAdjConjoint cM.c1 cM.j1) (ob Y)
  haveI := E2_25_hasPushouts hfin cM.X Y
  haveI := E2_25_prePres hfin A₀ cM.X Y cM.c0.hat
  haveI := E2_25_prePres hfin A₁ cM.X Y cM.c1.hat
  obtain ⟨P, φ₁, φ₀, i1, i0, hφ⟩ :=
    E2_25_glue_essSurj (adj₀ := E2_25_precompAdj (companionAdjConjoint cM.c0 cM.j0) (ob Y))
      (adj₁ := E2_25_precompAdj (companionAdjConjoint cM.c1 cM.j1) (ob Y))
      (fun {x y} u => E2_25_isIso_of_init
        (E2_25_leftInit (E2_25_hasLocalInitial hfin) cM x).2
        (E2_25_leftInit (E2_25_hasLocalInitial hfin) cM y).1
        (E2_25_leftInit (E2_25_hasLocalInitial hfin) cM y).2 _)
      (E2_25_νLg (asIso cM.E2_23_mu) (ob Y)) q₁ q₀ c
  rw [E2_25_θL] at hφ
  exact ⟨P, φ₁, φ₀, i1, i0, hφ⟩

theorem E2_25_rightFaithful (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (cM : ChosenCollage M) {Y : V} {P P' : ob Y ⟶ ob cM.X} (g g' : P ⟶ P')
    (h1 : g ▷ cM.j0.check = g' ▷ cM.j0.check) (h0 : g ▷ cM.j1.check = g' ▷ cM.j1.check) :
    g = g' :=
  E2_25_glue_faithful (E2_25_poR hfin h3 cM Y) g g' h1 h0

theorem E2_25_rightFull (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (cM : ChosenCollage M) [IsIso cM.E2_23_mu] {Y : V} {P P' : ob Y ⟶ ob cM.X}
    (f₁ : P ≫ cM.j0.check ⟶ P' ≫ cM.j0.check) (f₀ : P ≫ cM.j1.check ⟶ P' ≫ cM.j1.check)
    (hc : f₁ ▷ M ≫ (α_ P' cM.j0.check M).hom ≫ P' ◁ cM.resR =
      ((α_ P cM.j0.check M).hom ≫ P ◁ cM.resR) ≫ f₀) :
    ∃ g : P ⟶ P', g ▷ cM.j0.check = f₁ ∧ g ▷ cM.j1.check = f₀ :=
  E2_25_glue_full (E2_25_poR hfin h3 cM Y) (E2_25_νRg (asIso cM.E2_23_mu) (ob Y)) f₁ f₀
    (by rw [E2_25_θR, E2_25_θR]; exact hc)

theorem E2_25_rightEssSurj (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin))
    (cM : ChosenCollage M) {Y : V} (q₁ : ob Y ⟶ ob A₀) (q₀ : ob Y ⟶ ob A₁) (c : q₁ ≫ M ⟶ q₀) :
    ∃ (P : ob Y ⟶ ob cM.X) (φ₁ : q₁ ⟶ P ≫ cM.j0.check) (φ₀ : q₀ ⟶ P ≫ cM.j1.check),
      IsIso φ₁ ∧ IsIso φ₀ ∧ φ₁ ▷ M ≫ (α_ P cM.j0.check M).hom ≫ P ◁ cM.resR = c ≫ φ₀ := by
  obtain ⟨u0, u01, u10, u1⟩ := E2_25_units (E2_25_hasLocalInitial hfin) cM (h2 M cM)
  haveI : IsIso (companionAdjConjoint cM.c0 cM.j0).unit := u0
  haveI : IsIso (companionAdjConjoint cM.c1 cM.j1).unit := u1
  haveI := u01
  haveI := u10
  haveI := E2_25_postcompAdj_unit_isIso (companionAdjConjoint cM.c0 cM.j0) (ob Y)
  haveI := E2_25_postcompAdj_unit_isIso (companionAdjConjoint cM.c1 cM.j1) (ob Y)
  haveI := E2_25_hasPushouts hfin Y cM.X
  haveI := E2_25_postPres hfin Y cM.X A₁ cM.j1.check
  haveI := E2_25_postPres hfin Y cM.X A₀ cM.j0.check
  obtain ⟨P, φ₁, φ₀, i1, i0, hφ⟩ :=
    E2_25_glue_essSurj (adj₀ := E2_25_postcompAdj (companionAdjConjoint cM.c1 cM.j1) (ob Y))
      (adj₁ := E2_25_postcompAdj (companionAdjConjoint cM.c0 cM.j0) (ob Y))
      (fun {x y} u => E2_25_isIso_of_init
        (E2_25_rightInit (E2_25_hasLocalInitial hfin) cM x).2
        (E2_25_rightInit (E2_25_hasLocalInitial hfin) cM y).1
        (E2_25_rightInit (E2_25_hasLocalInitial hfin) cM y).2 _)
      (E2_25_νRg (asIso cM.E2_23_mu) (ob Y)) q₁ q₀ c
  rw [E2_25_θR] at hφ
  exact ⟨P, φ₁, φ₀, i1, i0, hφ⟩

end Sides

/-! ### Generic computations for the assembly `3' ⇒ 3` -/

section AsmGen
variable {B : Type*} [Bicategory B]

theorem E2_25_fullAux {a b c d e : B} (h : a ⟶ b) {P P' : b ⟶ c} (k0 : c ⟶ d) (k1 : c ⟶ e)
    (N : d ⟶ e) (rR : k0 ≫ N ⟶ k1) (h0 : P ≫ k0 ⟶ P' ≫ k0) (h1 : P ≫ k1 ⟶ P' ≫ k1)
    (e : (h ◁ h0) ▷ N ≫ (α_ h (P' ≫ k0) N).hom ≫ h ◁ ((α_ P' k0 N).hom ≫ P' ◁ rR) =
      ((α_ h (P ≫ k0) N).hom ≫ h ◁ ((α_ P k0 N).hom ≫ P ◁ rR)) ≫ h ◁ h1) :
    h ◁ (h0 ▷ N ≫ (α_ P' k0 N).hom ≫ P' ◁ rR) = h ◁ (((α_ P k0 N).hom ≫ P ◁ rR) ≫ h1) := by
  rw [associator_naturality_middle_assoc, Category.assoc] at e
  have e' := (cancel_epi _).1 e
  simp only [whiskerLeft_comp, Category.assoc] at e' ⊢
  exact e'

theorem E2_25_essAux1 {a₀ a₁ b₀ b₁ x : B} (M : a₀ ⟶ a₁) (N : b₀ ⟶ b₁) (k0 : x ⟶ b₀)
    (k1 : x ⟶ b₁) (rR : k0 ≫ N ⟶ k1)
    {X00 : a₀ ⟶ b₀} {X01 : a₀ ⟶ b₁} {X10 : a₁ ⟶ b₀} {X11 : a₁ ⟶ b₁} {R0 : a₀ ⟶ x} {R1 : a₁ ⟶ x}
    (s0 : M ≫ X10 ⟶ X00) (s1 : M ≫ X11 ⟶ X01) (c0 : X00 ≫ N ⟶ X01) (c1 : X10 ≫ N ⟶ X11)
    (a0 : X00 ⟶ R0 ≫ k0) (b0 : X01 ⟶ R0 ≫ k1) (a1 : X10 ⟶ R1 ≫ k0) (b1 : X11 ⟶ R1 ≫ k1)
    [IsIso a1] [IsIso b1]
    (h0 : a0 ▷ N ≫ (α_ R0 k0 N).hom ≫ R0 ◁ rR = c0 ≫ b0)
    (h1 : a1 ▷ N ≫ (α_ R1 k0 N).hom ≫ R1 ◁ rR = c1 ≫ b1)
    (heq : (α_ M X10 N).hom ≫ M ◁ c1 ≫ s1 = s0 ▷ N ≫ c0) :
    ((α_ M R1 k0).hom ≫ M ◁ inv a1 ≫ s0 ≫ a0) ▷ N ≫ (α_ R0 k0 N).hom ≫ R0 ◁ rR =
      ((α_ (M ≫ R1) k0 N).hom ≫ (M ≫ R1) ◁ rR) ≫
        (α_ M R1 k1).hom ≫ M ◁ inv b1 ≫ s1 ≫ b0 := by
  have hc1 : c1 = (a1 ▷ N ≫ (α_ R1 k0 N).hom ≫ R1 ◁ rR) ≫ inv b1 := by
    rw [h1]; simp
  simp only [comp_whiskerRight, Category.assoc]
  rw [h0, ← reassoc_of% heq, hc1]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc]
  have k : M ◁ (inv a1 ▷ N) ≫ M ◁ (a1 ▷ N) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, IsIso.inv_hom_id, id_whiskerRight,
      whiskerLeft_id]
  rw [reassoc_of% k]
  bicategory

theorem E2_25_essAux2 {a₀ a₁ x y z : B} (M : a₀ ⟶ a₁) (k : y ⟶ z) {h1 : a₁ ⟶ x}
    {h0 : a₀ ⟶ x} (rL : M ≫ h1 ⟶ h0) {P : x ⟶ y} {R0 : a₀ ⟶ y} {R1 : a₁ ⟶ y}
    {X10 : a₁ ⟶ z} {X00 : a₀ ⟶ z}
    (s0 : M ≫ X10 ⟶ X00) (a1 : X10 ⟶ R1 ≫ k) [IsIso a1] (a0 : X00 ⟶ R0 ≫ k)
    (g : M ≫ R1 ⟶ R0) (φ₁ : R1 ⟶ h1 ≫ P) (φ₀ : R0 ⟶ h0 ≫ P)
    (hg : g ▷ k = (α_ M R1 k).hom ≫ M ◁ inv a1 ≫ s0 ≫ a0)
    (hφ : M ◁ φ₁ ≫ (α_ M h1 P).inv ≫ rL ▷ P = g ≫ φ₀) :
    M ◁ (a1 ≫ φ₁ ▷ k ≫ (α_ h1 P k).hom) ≫ (α_ M h1 (P ≫ k)).inv ≫ rL ▷ (P ≫ k) =
      s0 ≫ a0 ≫ φ₀ ▷ k ≫ (α_ h0 P k).hom := by
  have e : s0 ≫ a0 = M ◁ a1 ≫ (α_ M R1 k).inv ≫ g ▷ k := by
    rw [hg, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id,
      Category.id_comp]
  rw [reassoc_of% e]
  have e2 : g ▷ k ≫ φ₀ ▷ k = (M ◁ φ₁ ≫ (α_ M h1 P).inv ≫ rL ▷ P) ▷ k := by
    rw [← comp_whiskerRight, hφ]
  rw [reassoc_of% e2]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  bicategory

theorem E2_25_essAux3 {a x y b₀ b₁ : B} (N : b₀ ⟶ b₁) (k0 : y ⟶ b₀) (k1 : y ⟶ b₁)
    (rR : k0 ≫ N ⟶ k1) {h : a ⟶ x} {P : x ⟶ y} {R : a ⟶ y} {X0 : a ⟶ b₀} {X1 : a ⟶ b₁}
    (c : X0 ≫ N ⟶ X1) (a' : X0 ⟶ R ≫ k0) (b : X1 ⟶ R ≫ k1) (φ : R ⟶ h ≫ P)
    (hφ : a' ▷ N ≫ (α_ R k0 N).hom ≫ R ◁ rR = c ≫ b) :
    (a' ≫ φ ▷ k0 ≫ (α_ h P k0).hom) ▷ N ≫ (α_ h (P ≫ k0) N).hom ≫
        h ◁ ((α_ P k0 N).hom ≫ P ◁ rR) =
      c ≫ b ≫ φ ▷ k1 ≫ (α_ h P k1).hom := by
  rw [← reassoc_of% hφ, reassoc_of% (whisker_exchange φ rR)]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  bicategory

end AsmGen

/-! ### Assembly `3' ⇒ 3` -/

section Asm
variable {V H}
variable {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁}

theorem E2_25_gS0 (cM : ChosenCollage M) (cN : ChosenCollage N) (P : ob cM.X ⟶ ob cN.X) :
    globular ((simplexRes cM cN).obj P).cellS0 =
      (α_ M cM.c1.hat _).inv ≫ cM.resL ▷ (P ≫ cN.j0.check) :=
  globular.apply_symm_apply _

theorem E2_25_gS1 (cM : ChosenCollage M) (cN : ChosenCollage N) (P : ob cM.X ⟶ ob cN.X) :
    globular ((simplexRes cM cN).obj P).cellS1 =
      (α_ M cM.c1.hat _).inv ≫ cM.resL ▷ (P ≫ cN.j1.check) :=
  globular.apply_symm_apply _

theorem E2_25_g0S (cM : ChosenCollage M) (cN : ChosenCollage N) (P : ob cM.X ⟶ ob cN.X) :
    globular ((simplexRes cM cN).obj P).cell0S = (α_ cM.c0.hat _ N).hom ≫ cM.c0.hat ◁
      ((α_ P cN.j0.check N).hom ≫ P ◁ cN.resR) :=
  globular.apply_symm_apply _

theorem E2_25_g1S (cM : ChosenCollage M) (cN : ChosenCollage N) (P : ob cM.X ⟶ ob cN.X) :
    globular ((simplexRes cM cN).obj P).cell1S = (α_ cM.c1.hat _ N).hom ≫ cM.c1.hat ◁
      ((α_ P cN.j0.check N).hom ≫ P ◁ cN.resR) :=
  globular.apply_symm_apply _

theorem E2_25_muIso (hfin : HasLocalFiniteColimits.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin)) (cM : ChosenCollage M) :
    IsIso cM.E2_23_mu :=
  (E2_25_units (E2_25_hasLocalInitial hfin) cM (h2 M cM)).2.1

theorem E2_25_faithful (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (cM : ChosenCollage M) (cN : ChosenCollage N) : (simplexRes cM cN).Faithful where
  map_injective {P P'} {g g'} h := by
    have h00 : cM.c0.hat ◁ (g ▷ cN.j0.check) = cM.c0.hat ◁ (g' ▷ cN.j0.check) :=
      congrArg SimplexHom.α00 h
    have h01 : cM.c0.hat ◁ (g ▷ cN.j1.check) = cM.c0.hat ◁ (g' ▷ cN.j1.check) :=
      congrArg SimplexHom.α01 h
    have h10 : cM.c1.hat ◁ (g ▷ cN.j0.check) = cM.c1.hat ◁ (g' ▷ cN.j0.check) :=
      congrArg SimplexHom.α10 h
    have h11 : cM.c1.hat ◁ (g ▷ cN.j1.check) = cM.c1.hat ◁ (g' ▷ cN.j1.check) :=
      congrArg SimplexHom.α11 h
    exact E2_25_rightFaithful hfin h3 cN g g' (E2_25_leftFaithful hfin h3 cM _ _ h10 h00)
      (E2_25_leftFaithful hfin h3 cM _ _ h11 h01)

theorem E2_25_full (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin))
    (cM : ChosenCollage M) (cN : ChosenCollage N) : (simplexRes cM cN).Full where
  map_surjective {P P'} φ := by
    haveI := E2_25_muIso hfin h2 cM
    haveI := E2_25_muIso hfin h2 cN
    obtain ⟨h0, e10, e00⟩ := E2_25_leftFull hfin h3 cM (P := P ≫ cN.j0.check)
      (P' := P' ≫ cN.j0.check) φ.α10 φ.α00
      (by have e := φ.comm_S0; rwa [E2_25_gS0, E2_25_gS0] at e)
    obtain ⟨h1, e11, e01⟩ := E2_25_leftFull hfin h3 cM (P := P ≫ cN.j1.check)
      (P' := P' ≫ cN.j1.check) φ.α11 φ.α01
      (by have e := φ.comm_S1; rwa [E2_25_gS1, E2_25_gS1] at e)
    obtain ⟨g, g0, g1⟩ := E2_25_rightFull hfin h3 cN (P := P) (P' := P') h0 h1 (by
      apply E2_25_leftFaithful hfin h3 cM
      · have e := φ.comm_1S
        rw [E2_25_g1S, E2_25_g1S, ← e10, ← e11] at e
        exact E2_25_fullAux _ _ _ _ _ _ _ e
      · have e := φ.comm_0S
        rw [E2_25_g0S, E2_25_g0S, ← e00, ← e01] at e
        exact E2_25_fullAux _ _ _ _ _ _ _ e)
    refine ⟨g, ?_⟩
    apply SimplexHom.ext
    · show cM.c0.hat ◁ (g ▷ cN.j0.check) = _
      rw [g0, e00]
    · show cM.c0.hat ◁ (g ▷ cN.j1.check) = _
      rw [g1, e01]
    · show cM.c1.hat ◁ (g ▷ cN.j0.check) = _
      rw [g0, e10]
    · show cM.c1.hat ◁ (g ▷ cN.j1.check) = _
      rw [g1, e11]

theorem E2_25_essSurj (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin))
    (cM : ChosenCollage M) (cN : ChosenCollage N) : (simplexRes cM cN).EssSurj where
  mem_essImage X := by
    haveI := E2_25_muIso hfin h2 cM
    haveI := E2_25_muIso hfin h2 cN
    obtain ⟨R1, a1, b1, ia1, ib1, hφ1⟩ :=
      E2_25_rightEssSurj hfin h3 h2 cN X.X10 X.X11 (globular X.cell1S)
    obtain ⟨R0, a0, b0, ia0, ib0, hφ0⟩ :=
      E2_25_rightEssSurj hfin h3 h2 cN X.X00 X.X01 (globular X.cell0S)
    obtain ⟨g, g0, g1⟩ := E2_25_rightFull hfin h3 cN (P := M ≫ R1) (P' := R0)
      ((α_ M R1 cN.j0.check).hom ≫ M ◁ inv a1 ≫ globular X.cellS0 ≫ a0)
      ((α_ M R1 cN.j1.check).hom ≫ M ◁ inv b1 ≫ globular X.cellS1 ≫ b0)
      (E2_25_essAux1 M N _ _ cN.resR _ _ _ _ a0 b0 a1 b1 hφ0 hφ1 X.eq)
    obtain ⟨P, φ₁, φ₀, i1, i0, hφ⟩ := E2_25_leftEssSurj hfin h3 h2 cM (Y := cN.X) R1 R0 g
    haveI := ia0
    haveI := ia1
    haveI := ib0
    haveI := ib1
    haveI := i0
    haveI := i1
    let β : X ⟶ (simplexRes cM cN).obj P :=
      { α00 := a0 ≫ φ₀ ▷ cN.j0.check ≫ (α_ _ _ _).hom
        α01 := b0 ≫ φ₀ ▷ cN.j1.check ≫ (α_ _ _ _).hom
        α10 := a1 ≫ φ₁ ▷ cN.j0.check ≫ (α_ _ _ _).hom
        α11 := b1 ≫ φ₁ ▷ cN.j1.check ≫ (α_ _ _ _).hom
        comm_S0 := by
          rw [E2_25_gS0]
          exact E2_25_essAux2 M _ cM.resL _ a1 a0 g φ₁ φ₀ g0 hφ
        comm_S1 := by
          rw [E2_25_gS1]
          exact E2_25_essAux2 M _ cM.resL _ b1 b0 g φ₁ φ₀ g1 hφ
        comm_0S := by
          rw [E2_25_g0S]
          exact E2_25_essAux3 N _ _ cN.resR _ a0 b0 φ₀ hφ0
        comm_1S := by
          rw [E2_25_g1S]
          exact E2_25_essAux3 N _ _ cN.resR _ a1 b1 φ₁ hφ1 }
    haveI : IsIso β := (E2_23_simplex_isIso_iff β).2
      ⟨(asIso a0 ≪≫ whiskerRightIso (asIso φ₀) _ ≪≫ α_ _ _ _).isIso_hom,
        (asIso b0 ≪≫ whiskerRightIso (asIso φ₀) _ ≪≫ α_ _ _ _).isIso_hom,
        (asIso a1 ≪≫ whiskerRightIso (asIso φ₁) _ ≪≫ α_ _ _ _).isIso_hom,
        (asIso b1 ≪≫ whiskerRightIso (asIso φ₁) _ ≪≫ α_ _ _ _).isIso_hom⟩
    exact ⟨P, ⟨(asIso β).symm⟩⟩

theorem E2_25_three (hfin : HasLocalFiniteColimits.{w} V H) (h3 : Cond3'.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin))
    (cM : ChosenCollage M) (cN : ChosenCollage N) : (simplexRes cM cN).IsEquivalence where
  faithful := E2_25_faithful hfin h3 cM cN
  full := E2_25_full hfin h3 h2 cM cN
  essSurj := E2_25_essSurj hfin h3 h2 cM cN

end Asm

/-! ### `3 ⇒ 3'` -/

section Conv
variable {B : Type*} [Bicategory B]

theorem E2_25_isIso_comparison {C D : Type*} [Category C] [Category D] {Z X Y P Q : C}
    {f : Z ⟶ X} {g : Z ⟶ Y} {i1 : X ⟶ P} {i0 : Y ⟶ P} {e1 : X ⟶ Q} {e0 : Y ⟶ Q}
    (h : IsPushout f g i1 i0) (κ : P ⟶ Q) (hκ1 : i1 ≫ κ = e1) (hκ0 : i0 ≫ κ = e0)
    (G : C ⥤ D) [PreservesColimitsOfShape WalkingSpan G]
    (h2 : IsPushout (G.map f) (G.map g) (G.map e1) (G.map e0)) : IsIso (G.map κ) := by
  have h1 := h.map G
  refine ⟨⟨h2.desc (G.map i1) (G.map i0) (by rw [← G.map_comp, ← G.map_comp, h.w]), ?_, ?_⟩⟩
  · apply h1.hom_ext
    · rw [← Category.assoc, ← G.map_comp, hκ1, h2.inl_desc, Category.comp_id]
    · rw [← Category.assoc, ← G.map_comp, hκ0, h2.inr_desc, Category.comp_id]
  · apply h2.hom_ext
    · rw [← Category.assoc, h2.inl_desc, ← G.map_comp, hκ1, Category.comp_id]
    · rw [← Category.assoc, h2.inr_desc, ← G.map_comp, hκ0, Category.comp_id]

theorem E2_25_isIso_wl_wr {a b b' c : B} (h : a ⟶ b) {X Y : b ⟶ b'} (e : X ⟶ Y)
    [IsIso (h ◁ e)] (V : b' ⟶ c) : IsIso (h ◁ (e ▷ V)) := by
  have : h ◁ (e ▷ V) = (α_ h X V).inv ≫ (h ◁ e) ▷ V ≫ (α_ h Y V).hom := by bicategory
  rw [this]; infer_instance

theorem E2_25_isIso_wl_counit {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    (adj : Bicategory.Adjunction l r) [IsIso adj.unit] : IsIso (l ◁ adj.counit) := by
  have e := adj.left_triangle
  have h : (adj.unit ▷ l ≫ (α_ l r l).hom) ≫ l ◁ adj.counit = (λ_ l).hom ≫ (ρ_ l).inv := by
    rw [← e, Bicategory.leftZigzag]
    first | bicategory | simp [bicategoricalComp]
  haveI : IsIso ((adj.unit ▷ l ≫ (α_ l r l).hom) ≫ l ◁ adj.counit) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (adj.unit ▷ l ≫ (α_ l r l).hom) (l ◁ adj.counit)

theorem E2_25_sqw {a : B} {V W : a ⟶ a} (e0 : V ⟶ 𝟙 a) (e1 : W ⟶ 𝟙 a) :
    (e0 ▷ W ≫ (λ_ W).hom) ≫ e1 = (V ◁ e1 ≫ (ρ_ V).hom) ≫ e0 := by
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← rightUnitor_naturality,
    whisker_exchange_assoc, unitors_equal]

theorem E2_25_init_of_iso {C : Type*} [Category C] {a a' : C} (e : a ≅ a')
    (ha : (∀ z, Nonempty (a' ⟶ z)) ∧ ∀ {z} (f g : a' ⟶ z), f = g) :
    (∀ z, Nonempty (a ⟶ z)) ∧ ∀ {z} (f g : a ⟶ z), f = g :=
  ⟨fun z => ⟨e.hom ≫ (ha.1 z).some⟩, fun f g => by
    rw [← e.hom_inv_id_assoc f, ← e.hom_inv_id_assoc g, ha.2 (e.inv ≫ f) (e.inv ≫ g)]⟩

end Conv

section Conv2
variable {V H}
variable {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}

theorem E2_25_cmp (hfin : HasLocalFiniteColimits.{w} V H) {X Aj Ak : V} (h : ob Aj ⟶ ob X)
    (k : ob X ⟶ ob Ak) {Z X1 Y1 P Q : ob X ⟶ ob X} {f : Z ⟶ X1} {g : Z ⟶ Y1} {i1 : X1 ⟶ P}
    {i0 : Y1 ⟶ P} {e1 : X1 ⟶ Q} {e0 : Y1 ⟶ Q} (hp : IsPushout f g i1 i0) (κ : P ⟶ Q)
    (hκ1 : i1 ≫ κ = e1) (hκ0 : i0 ≫ κ = e0)
    (h2 : IsPushout (h ◁ (f ▷ k)) (h ◁ (g ▷ k)) (h ◁ (e1 ▷ k)) (h ◁ (e0 ▷ k))) :
    IsIso (h ◁ (κ ▷ k)) := by
  haveI := E2_25_postPres hfin X X Ak k
  haveI := E2_25_prePres hfin Aj X Ak h
  exact E2_25_isIso_comparison hp κ hκ1 hκ0
    (Bicategory.postcomp (ob X) k ⋙ Bicategory.precomp (ob Ak) h) h2

theorem E2_25_sq0 (hfin : HasLocalFiniteColimits.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin)) (cM : ChosenCollage M) {Ak : V}
    (k : ob cM.X ⟶ ob Ak) :
    IsPushout
      (cM.c0.hat ◁ (((adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) ≫
        (λ_ (cM.j1.check ≫ cM.c1.hat)).hom) ▷ k))
      (cM.c0.hat ◁ ((((cM.j0.check ≫ cM.c0.hat) ◁ adjCounit cM.c1 cM.j1) ≫
        (ρ_ (cM.j0.check ≫ cM.c0.hat)).hom) ▷ k))
      (cM.c0.hat ◁ (adjCounit cM.c1 cM.j1 ▷ k)) (cM.c0.hat ◁ (adjCounit cM.c0 cM.j0 ▷ k)) := by
  obtain ⟨u0, -, -, -⟩ := E2_25_units (E2_25_hasLocalInitial hfin) cM (h2 M cM)
  haveI : IsIso (companionAdjConjoint cM.c0 cM.j0).unit := u0
  haveI : IsIso (cM.c0.hat ◁ adjCounit cM.c0 cM.j0) :=
    E2_25_isIso_wl_counit (companionAdjConjoint cM.c0 cM.j0)
  haveI := E2_25_isIso_wl_wr cM.c0.hat (adjCounit cM.c0 cM.j0) (cM.j1.check ≫ cM.c1.hat)
  haveI := E2_25_isIso_wl_wr cM.c0.hat (adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) k
  haveI := E2_25_isIso_wl_wr cM.c0.hat (adjCounit cM.c0 cM.j0) k
  haveI : IsIso (cM.c0.hat ◁ (((adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) ≫
      (λ_ (cM.j1.check ≫ cM.c1.hat)).hom) ▷ k)) := by
    rw [comp_whiskerRight, whiskerLeft_comp]; infer_instance
  refine IsPushout.of_horiz_isIso ⟨?_⟩
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← comp_whiskerRight,
    E2_25_sqw]

theorem E2_25_sq1 (hfin : HasLocalFiniteColimits.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin)) (cM : ChosenCollage M) {Ak : V}
    (k : ob cM.X ⟶ ob Ak) :
    IsPushout
      (cM.c1.hat ◁ (((adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) ≫
        (λ_ (cM.j1.check ≫ cM.c1.hat)).hom) ▷ k))
      (cM.c1.hat ◁ ((((cM.j0.check ≫ cM.c0.hat) ◁ adjCounit cM.c1 cM.j1) ≫
        (ρ_ (cM.j0.check ≫ cM.c0.hat)).hom) ▷ k))
      (cM.c1.hat ◁ (adjCounit cM.c1 cM.j1 ▷ k)) (cM.c1.hat ◁ (adjCounit cM.c0 cM.j0 ▷ k)) := by
  obtain ⟨-, -, u10, u1⟩ := E2_25_units (E2_25_hasLocalInitial hfin) cM (h2 M cM)
  haveI := u10
  haveI : IsIso (companionAdjConjoint cM.c1 cM.j1).unit := u1
  haveI : IsIso (cM.c1.hat ◁ adjCounit cM.c1 cM.j1) :=
    E2_25_isIso_wl_counit (companionAdjConjoint cM.c1 cM.j1)
  haveI := E2_25_isIso_wl_wr cM.c1.hat (adjCounit cM.c1 cM.j1) k
  have src := E2_25_init_of_iso
    (whiskerLeftIso cM.c1.hat (whiskerRightIso (α_ cM.j0.check cM.c0.hat
      (cM.j1.check ≫ cM.c1.hat)) k ≪≫ α_ _ _ _))
    (E2_25_leftInit (E2_25_hasLocalInitial hfin) cM ((cM.c0.hat ≫ cM.j1.check ≫ cM.c1.hat) ≫ k))
  have tgt := E2_25_init_of_iso
    (whiskerLeftIso cM.c1.hat (α_ cM.j0.check cM.c0.hat k))
    (E2_25_leftInit (E2_25_hasLocalInitial hfin) cM (cM.c0.hat ≫ k))
  haveI : IsIso (cM.c1.hat ◁ ((((cM.j0.check ≫ cM.c0.hat) ◁ adjCounit cM.c1 cM.j1) ≫
      (ρ_ (cM.j0.check ≫ cM.c0.hat)).hom) ▷ k)) :=
    E2_25_isIso_of_init src.2 tgt.1 tgt.2 _
  refine IsPushout.of_vert_isIso ⟨?_⟩
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← comp_whiskerRight,
    E2_25_sqw]

theorem E2_25_three' (hfin : HasLocalFiniteColimits.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin)) (h3 : Cond3.{w} V H) : Cond3'.{w} V H := by
  intro A₀ A₁ M cM
  haveI := E2_25_hasPushouts hfin cM.X cM.X
  have hw := E2_25_sqw (adjCounit cM.c0 cM.j0) (adjCounit cM.c1 cM.j1)
  have hpo := IsPushout.of_hasPushout
    ((adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) ≫ (λ_ (cM.j1.check ≫ cM.c1.hat)).hom)
    (((cM.j0.check ≫ cM.c0.hat) ◁ adjCounit cM.c1 cM.j1) ≫ (ρ_ (cM.j0.check ≫ cM.c0.hat)).hom)
  let κ := pushout.desc _ _ hw
  have hκ1 : pushout.inl _ _ ≫ κ = adjCounit cM.c1 cM.j1 := pushout.inl_desc _ _ hw
  have hκ0 : pushout.inr _ _ ≫ κ = adjCounit cM.c0 cM.j0 := pushout.inr_desc _ _ hw
  haveI : IsIso κ := by
    haveI := h3 M M cM cM
    haveI : IsIso ((simplexRes cM cM).map κ) := (E2_23_simplex_isIso_iff _).2
      ⟨E2_25_cmp hfin _ _ hpo κ hκ1 hκ0 (E2_25_sq0 hfin h2 cM _),
        E2_25_cmp hfin _ _ hpo κ hκ1 hκ0 (E2_25_sq0 hfin h2 cM _),
        E2_25_cmp hfin _ _ hpo κ hκ1 hκ0 (E2_25_sq1 hfin h2 cM _),
        E2_25_cmp hfin _ _ hpo κ hκ1 hκ0 (E2_25_sq1 hfin h2 cM _)⟩
    exact isIso_of_reflects_iso κ (simplexRes cM cM)
  exact hpo.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso κ) (by simp) (by simp)
    (by simp [hκ1]) (by simp [hκ0])

end Conv2

/-- **Proposition 2.25** (paper lines 1156-1180).  For an equipment with collages satisfying
condition 2 and having local finite colimits, condition 3 of Definition 2.24 is equivalent to
condition 3'. -/
theorem E2_25 (hE : IsEquipment V H) (hC : HasCollages V H)
    (hfin : HasLocalFiniteColimits.{w} V H)
    (h2 : Cond2.{w} V H (E2_25_hasLocalInitial hfin)) :
    Cond3.{w} V H ↔ Cond3'.{w} V H :=
  ⟨fun h3 => E2_25_three' hfin h2 h3,
    fun h3 _ _ _ _ _ _ cM cN => E2_25_three hfin h3 h2 cM cN⟩

end AlgDB.Double
