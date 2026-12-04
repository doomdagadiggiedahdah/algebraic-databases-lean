import AlgDB.Paper.E2_27_paper

/-!
# Remark 2.26, specialised to ℙrof: `Col ⊣ U` (DRAFT; this is NOT a paper theorem)

Paper `ref/paper.txt` lines 1464-1481 (Remark 2.26, a speculative sketch for a general equipment
`𝔻` with extensive collages, via `𝕊imp(𝔻)`), together with Example 2.19 (collage of a
profunctor; `ℙrof₁ ≃ Cat/2`, display (13)).  The statement below is a ℙrof-only instance of the
sketch, approved by the project owner, and is *not* a theorem of the paper.

## Form chosen
In ℙrof the simplices of `𝕊imp(ℙrof)` between proarrows `M : A ⇸ B` and `N : C ⇸ D` over
`(f, g)` are exactly the squares `PCell f g M N`; the 1-categorical shadow of `Col ⊣ U` is an
adjunction between

* `R2_26_prof_Arr`: the category of proarrows of ℙrof (objects `(A, B, M)`, morphisms
  `(f, g, θ : M ⟹ N(f-, g-))`, composed by `pvcomp`), and
* `Over (2 : Cat)`: categories over the walking arrow `2`.

`R2_26_prof_Col` sends `M` to its collage with projection to `2` (`E2_27_Coll`), and
`R2_26_prof_U` sends `p : X → 2` to the fibre profunctor `X₀ ⇸ X₁`, `(x₀, x₁) ↦ X(x₀, x₁)`.
The adjunction `Col ⊣ U` is the universal property of collages (Def 2.16) read in `Cat/2`:
functors `M̃ → X` over `2` correspond to `(F_A, F_B, M ⟹ X(F_A-, F_B-))`.
Because the collage of the fibre profunctor of `p` is `X` (extensive-collage/normal-collage
property, Ex 2.19 and Ex 2.27) and the fibre profunctor of `M̃` is `M`, both unit and counit are
isomorphisms; so the honest 1-categorical content is `Col ⊣ U` plus `Col` being an equivalence
(`ℙrof₁ ≃ Cat/2` of (13), but with all squares as morphisms, not just the vertical ones).
Conditions 1, 2, 3' of Definition 2.24 are not formalised here (the sketch only says they are
"related"); neither is the double-categorical (non-1-categorical) adjunction.
-/

universe u

namespace AlgDB.Double.ProfDouble

open CategoryTheory Opposite AlgDB.Paper

/-- The walking arrow `2 = {0 → 1}` as an object of `Cat.{u, u}`. -/
abbrev R2_26_prof_Two : Cat.{u, u} := Cat.of (AsSmall.{u} (Fin 2))

/-- The object `0` of `2`. -/
abbrev R2_26_prof_zero : AsSmall.{u} (Fin 2) := (AsSmall.up : Fin 2 ⥤ AsSmall.{u} (Fin 2)).obj 0

/-- The object `1` of `2`. -/
abbrev R2_26_prof_one : AsSmall.{u} (Fin 2) := (AsSmall.up : Fin 2 ⥤ AsSmall.{u} (Fin 2)).obj 1

/-- Proarrows of ℙrof: a pair of small categories with a profunctor `M : A ⇸ B`. -/
structure R2_26_prof_Arr : Type (u + 1) where
  A : Cat.{u, u}
  B : Cat.{u, u}
  M : Prof.{u} A B

/-- A morphism of proarrows: functors `f, g` and a square `M ⟹ N(f-, g-)`. -/
structure R2_26_prof_Hom (X Y : R2_26_prof_Arr.{u}) : Type u where
  f : X.A ⟶ Y.A
  g : X.B ⟶ Y.B
  θ : PCell f g X.M Y.M

/-- Extensionality for morphisms of proarrows. -/
theorem R2_26_prof_hom_ext {X Y : R2_26_prof_Arr.{u}} {φ ψ : R2_26_prof_Hom X Y}
    (hf : φ.f = ψ.f) (hg : φ.g = ψ.g) (hθ : HEq φ.θ ψ.θ) : φ = ψ := by
  rcases φ with ⟨f, g, θ⟩
  rcases ψ with ⟨f', g', θ'⟩
  dsimp only at hf hg
  subst hf hg
  cases hθ
  rfl

/-- The category of proarrows of ℙrof, composition by vertical composite of squares. -/
instance R2_26_prof_cat : Category.{u} R2_26_prof_Arr.{u} where
  Hom := R2_26_prof_Hom
  id X := ⟨𝟙 _, 𝟙 _, 𝟙 X.M⟩
  comp φ ψ := ⟨φ.f ≫ ψ.f, φ.g ≫ ψ.g, pvcomp φ.θ ψ.θ⟩
  id_comp φ := R2_26_prof_hom_ext (Category.id_comp φ.f) (Category.id_comp φ.g) HEq.rfl
  comp_id φ := R2_26_prof_hom_ext (Category.comp_id φ.f) (Category.comp_id φ.g) HEq.rfl
  assoc φ ψ χ := R2_26_prof_hom_ext (Category.assoc φ.f ψ.f χ.f) (Category.assoc φ.g ψ.g χ.g)
    HEq.rfl

/-- The walking arrow is a thin category: hom-types are subsingletons. -/
instance R2_26_prof_thin {x y : AsSmall.{u} (Fin 2)} : Subsingleton (x ⟶ y) :=
  ⟨fun f g => by
    rcases f with ⟨⟨⟨_⟩⟩⟩
    rcases g with ⟨⟨⟨_⟩⟩⟩
    rfl⟩

/-- Projection of the collage to `2`: `A ↦ 0`, `B ↦ 1`. -/
def R2_26_prof_collToTwo {A B : Cat.{u, u}} (M : Prof.{u} A B) :
    E2_27_Coll M ⥤ AsSmall.{u} (Fin 2) where
  obj x := match (x : A ⊕ B) with
    | .inl _ => R2_26_prof_zero
    | .inr _ => R2_26_prof_one
  map {x y} f := match (x : A ⊕ B), (y : A ⊕ B), f with
    | .inl _, .inl _, _ => 𝟙 _
    | .inr _, .inr _, _ => 𝟙 _
    | .inl _, .inr _, _ => (AsSmall.up : Fin 2 ⥤ AsSmall.{u} (Fin 2)).map (homOfLE (by decide))
    | .inr _, .inl _, f => PEmpty.elim f
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The collage of a proarrow, as an object over `2`. -/
def R2_26_prof_colObj (X : R2_26_prof_Arr.{u}) : Over R2_26_prof_Two.{u} :=
  Over.mk (R2_26_prof_collToTwo X.M).toCatHom

/-- A functor between collages which respects the two sides preserves the projection to `2`. -/
theorem R2_26_prof_two_ext {A B C D : Cat.{u, u}} {M : Prof.{u} A B} {N : Prof.{u} C D}
    (F : E2_27_Coll M ⥤ E2_27_Coll N)
    (hF : ∀ x, (R2_26_prof_collToTwo N).obj (F.obj x) = (R2_26_prof_collToTwo M).obj x) :
    F ⋙ R2_26_prof_collToTwo N = R2_26_prof_collToTwo M :=
by
  refine CategoryTheory.Functor.ext (fun x => hF x) ?_
  intros
  exact Subsingleton.elim _ _

/-- `Col`: collage, acting on squares by the pushout/universal property of collages. -/
def R2_26_prof_Col : R2_26_prof_Arr.{u} ⥤ Over R2_26_prof_Two.{u} where
  obj := R2_26_prof_colObj
  map {X Y} φ := Over.homMk
    (E2_27_lift (M := X.M) (φ.f ≫ (E2_27_inlF Y.M).toCatHom) (φ.g ≫ (E2_27_inrF Y.M).toCatHom)
      (pvcomp φ.θ (E2_27_μ Y.M))).toCatHom
    (Cat.Hom.ext (R2_26_prof_two_ext _ (fun x => by
      rcases x with a | b
      · rfl
      · rfl)))
  map_id X := by
    refine Over.OverMorphism.ext (Cat.Hom.ext ?_)
    refine E2_27_functor_ext ?_ ?_ ?_
    · rfl
    · rfl
    · intro a b m
      rfl
  map_comp {X Y Z} φ ψ := by
    refine Over.OverMorphism.ext (Cat.Hom.ext ?_)
    refine E2_27_functor_ext ?_ ?_ ?_
    · rfl
    · rfl
    · intro a b m
      rfl

/-- Fibre of `p : X → 2` over `i`, as a full subcategory. -/
def R2_26_prof_fibre (p : Over R2_26_prof_Two.{u}) (i : AsSmall.{u} (Fin 2)) : Cat.{u, u} :=
  Cat.of (ObjectProperty.FullSubcategory (fun x : p.left => p.hom.toFunctor.obj x = i))

/-- Inclusion of a fibre. -/
def R2_26_prof_fibreι (p : Over R2_26_prof_Two.{u}) (i : AsSmall.{u} (Fin 2)) :
    R2_26_prof_fibre p i ⟶ p.left :=
  (ObjectProperty.ι _).toCatHom

/-- Functor induced on fibres by a morphism over `2`. -/
def R2_26_prof_fibreMap {p q : Over R2_26_prof_Two.{u}} (F : p ⟶ q) (i : AsSmall.{u} (Fin 2)) :
    R2_26_prof_fibre p i ⟶ R2_26_prof_fibre q i :=
  (ObjectProperty.lift _ ((R2_26_prof_fibreι p i).toFunctor ⋙ F.left.toFunctor) (fun x => by
    have h := Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w F)) x.1
    exact h.trans x.2)).toCatHom

/-- The fibre profunctor `X₀ ⇸ X₁`, `(x₀, x₁) ↦ X(x₀, x₁)`, as the restriction of `U_X`
along the two fibre inclusions. -/
def R2_26_prof_fibreProf (p : Over R2_26_prof_Two.{u}) :
    Prof.{u} (R2_26_prof_fibre p (R2_26_prof_zero)) (R2_26_prof_fibre p (R2_26_prof_one)) :=
  (restrictFun (R2_26_prof_fibreι p R2_26_prof_zero) (R2_26_prof_fibreι p R2_26_prof_one)).obj
    (homProf p.left)

/-- The induced square on fibre profunctors: `h ↦ F h`. -/
def R2_26_prof_fibreCell {p q : Over R2_26_prof_Two.{u}} (F : p ⟶ q) :
    PCell (R2_26_prof_fibreMap F R2_26_prof_zero) (R2_26_prof_fibreMap F R2_26_prof_one)
      (R2_26_prof_fibreProf p) (R2_26_prof_fibreProf q) where
  app c :=
    { app := fun d => ↾(fun h => F.left.toFunctor.map h)
      naturality := by
        intros
        ext x
        exact (F.left.toFunctor.map_comp _ _) }
  naturality := by
    intros
    ext x
    exact (F.left.toFunctor.map_comp _ _)

/-- `U`: `p ↦ X₀ ⇸ X₁` (the unit-embedding of the sketch). -/
def R2_26_prof_U : Over R2_26_prof_Two.{u} ⥤ R2_26_prof_Arr.{u} where
  obj p := ⟨R2_26_prof_fibre p (R2_26_prof_zero), R2_26_prof_fibre p (R2_26_prof_one),
    R2_26_prof_fibreProf p⟩
  map F := ⟨R2_26_prof_fibreMap F R2_26_prof_zero, R2_26_prof_fibreMap F R2_26_prof_one,
    R2_26_prof_fibreCell F⟩
  map_id _ := R2_26_prof_hom_ext rfl rfl HEq.rfl
  map_comp _ _ := R2_26_prof_hom_ext rfl rfl HEq.rfl

/-- A functor into `Cat` over `2` respects the projection: general form. -/
theorem R2_26_prof_two_gen {A B : Cat.{u, u}} {M : Prof.{u} A B} {Y : Cat.{u, u}}
    (F : E2_27_Coll M ⥤ Y) (q : Y ⥤ AsSmall.{u} (Fin 2))
    (hF : ∀ x : E2_27_Coll M, q.obj (F.obj x) = (R2_26_prof_collToTwo M).obj x) :
    F ⋙ q = R2_26_prof_collToTwo M := by
  refine CategoryTheory.Functor.ext (fun x => hF x) ?_
  intros
  exact Subsingleton.elim _ _

/-- The `0`-part of a morphism from a collage to `p`. -/
def R2_26_prof_h0 {X : R2_26_prof_Arr.{u}} {p : Over R2_26_prof_Two.{u}}
    (F : R2_26_prof_colObj X ⟶ p) : X.A ⟶ R2_26_prof_fibre p R2_26_prof_zero :=
  (ObjectProperty.lift _ (E2_27_inlF X.M ⋙ F.left.toFunctor) (fun a =>
    Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w F)) (Sum.inl a))).toCatHom

/-- The `1`-part of a morphism from a collage to `p`. -/
def R2_26_prof_h1 {X : R2_26_prof_Arr.{u}} {p : Over R2_26_prof_Two.{u}}
    (F : R2_26_prof_colObj X ⟶ p) : X.B ⟶ R2_26_prof_fibre p R2_26_prof_one :=
  (ObjectProperty.lift _ (E2_27_inrF X.M ⋙ F.left.toFunctor) (fun b =>
    Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w F)) (Sum.inr b))).toCatHom

/-- The square of a morphism from a collage to `p`. -/
def R2_26_prof_sq {X : R2_26_prof_Arr.{u}} {p : Over R2_26_prof_Two.{u}}
    (F : R2_26_prof_colObj X ⟶ p) :
    PCell (R2_26_prof_h0 F) (R2_26_prof_h1 F) X.M (R2_26_prof_fibreProf p) :=
  pvcomp (E2_27_μ X.M) (phU F.left)

/-- Forward direction of the hom-equivalence. -/
def R2_26_prof_fwd {X : R2_26_prof_Arr.{u}} {p : Over R2_26_prof_Two.{u}}
    (F : R2_26_prof_colObj X ⟶ p) : X ⟶ R2_26_prof_U.{u}.obj p :=
  (⟨R2_26_prof_h0 F, R2_26_prof_h1 F, R2_26_prof_sq F⟩ :
    R2_26_prof_Hom X (R2_26_prof_U.{u}.obj p))

/-- Backward direction of the hom-equivalence. -/
def R2_26_prof_bwd {X : R2_26_prof_Arr.{u}} {p : Over R2_26_prof_Two.{u}}
    (φ : X ⟶ R2_26_prof_U.{u}.obj p) : R2_26_prof_colObj X ⟶ p :=
  Over.homMk
    (E2_27_lift (M := X.M) (φ.f ≫ (R2_26_prof_fibreι p R2_26_prof_zero))
      (φ.g ≫ (R2_26_prof_fibreι p R2_26_prof_one))
      (φ.θ : PCell _ _ X.M (homProf p.left))).toCatHom
    (Cat.Hom.ext (R2_26_prof_two_gen _ p.hom.toFunctor (fun x => by
      rcases x with a | b
      · exact (φ.f.toFunctor.obj a).2
      · exact (φ.g.toFunctor.obj b).2)))

theorem R2_26_prof_left_inv {X : R2_26_prof_Arr.{u}} {p : Over R2_26_prof_Two.{u}}
    (F : R2_26_prof_colObj X ⟶ p) : R2_26_prof_bwd (R2_26_prof_fwd F) = F := by
  apply Over.OverMorphism.ext
  apply Cat.Hom.ext
  apply E2_27_functor_ext
  · rfl
  · rfl
  · intro a b m
    rfl

theorem R2_26_prof_right_inv {X : R2_26_prof_Arr.{u}} {p : Over R2_26_prof_Two.{u}}
    (φ : X ⟶ R2_26_prof_U.{u}.obj p) : R2_26_prof_fwd (R2_26_prof_bwd φ) = φ :=
  R2_26_prof_hom_ext rfl rfl HEq.rfl

/-- The hom-equivalence `Col X ⟶ p ≃ X ⟶ U p`. -/
def R2_26_prof_homEquiv (X : R2_26_prof_Arr.{u}) (p : Over R2_26_prof_Two.{u}) :
    (R2_26_prof_colObj X ⟶ p) ≃ (X ⟶ R2_26_prof_U.{u}.obj p) where
  toFun := R2_26_prof_fwd
  invFun := R2_26_prof_bwd
  left_inv F := R2_26_prof_left_inv F
  right_inv φ := R2_26_prof_right_inv φ

theorem R2_26_prof_nat_left {X' X : R2_26_prof_Arr.{u}} {p : Over R2_26_prof_Two.{u}}
    (f : X' ⟶ X) (g : X ⟶ R2_26_prof_U.{u}.obj p) :
    R2_26_prof_bwd (f ≫ g) = R2_26_prof_Col.{u}.map f ≫ R2_26_prof_bwd g := by
  apply Over.OverMorphism.ext
  apply Cat.Hom.ext
  apply E2_27_functor_ext
  · rfl
  · rfl
  · intro a b m
    rfl

theorem R2_26_prof_nat_right {X : R2_26_prof_Arr.{u}} {p q : Over R2_26_prof_Two.{u}}
    (f : R2_26_prof_colObj X ⟶ p) (g : p ⟶ q) :
    R2_26_prof_fwd (f ≫ g) = R2_26_prof_fwd f ≫ R2_26_prof_U.{u}.map g :=
  R2_26_prof_hom_ext rfl rfl HEq.rfl

/-- **Remark 2.26 for ℙrof (draft).** `Col ⊣ U`. -/
def R2_26_prof_adj : R2_26_prof_Col.{u} ⊣ R2_26_prof_U.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := R2_26_prof_homEquiv
      homEquiv_naturality_left_symm := fun f g => R2_26_prof_nat_left f g
      homEquiv_naturality_right := fun f g => R2_26_prof_nat_right f g }

/-! ### Counit: the collage projection of `U p` is an isomorphism of categories -/

theorem R2_26_prof_one_ne_zero : R2_26_prof_one.{u} ≠ R2_26_prof_zero.{u} := by
  intro h
  have h' : (1 : Fin 2) = 0 := congrArg (fun z : AsSmall.{u} (Fin 2) => AsSmall.down.obj z) h
  exact absurd h' (by decide)

theorem R2_26_prof_eq_one_of_ne {z : AsSmall.{u} (Fin 2)} (h : z ≠ R2_26_prof_zero.{u}) :
    z = R2_26_prof_one.{u} := by
  rcases z with ⟨⟨i, hi⟩⟩
  rcases i with _ | _ | n
  · exact absurd rfl h
  · rfl
  · omega

theorem R2_26_prof_not_map {C : Type u} [Category.{u} C] (p : C ⥤ AsSmall.{u} (Fin 2)) {x y : C}
    (f : x ⟶ y) (hx : p.obj x ≠ R2_26_prof_zero.{u}) (hy : p.obj y = R2_26_prof_zero.{u}) :
    False := by
  have g := p.map f
  rw [R2_26_prof_eq_one_of_ne hx, hy] at g
  rcases g with ⟨⟨⟨h⟩⟩⟩
  exact absurd h (by decide)

/-- The counit's left component `Coll (fibreProf p) ⥤ p.left`. -/
abbrev R2_26_prof_cL (p : Over R2_26_prof_Two.{u}) :
    E2_27_Coll (R2_26_prof_fibreProf.{u} p) ⥤ p.left :=
  (R2_26_prof_bwd (𝟙 (R2_26_prof_U.{u}.obj p))).left.toFunctor

/-- Case analysis on collage objects keeping the type `E2_27_Coll M`. -/
@[elab_as_elim]
def R2_26_prof_collRec {A B : Cat.{u, u}} {M : Prof.{u} A B} {motive : E2_27_Coll M → Sort*}
    (hl : ∀ a : A, motive (Sum.inl a)) (hr : ∀ b : B, motive (Sum.inr b)) :
    ∀ x : E2_27_Coll M, motive x := fun x => Sum.rec hl hr x

theorem R2_26_prof_cL_faithful (p : Over R2_26_prof_Two.{u}) : (R2_26_prof_cL p).Faithful := by
  refine ⟨fun {x y} f g h => ?_⟩
  induction x using R2_26_prof_collRec with
  | hl x =>
    induction y using R2_26_prof_collRec with
    | hl y => exact ObjectProperty.hom_ext _ (X := x) (Y := y) (f := f) (g := g) h
    | hr y => exact h
  | hr x =>
    induction y using R2_26_prof_collRec with
    | hl y => exact (f : PEmpty).elim
    | hr y => exact ObjectProperty.hom_ext _ (X := x) (Y := y) (f := f) (g := g) h

theorem R2_26_prof_cL_full (p : Over R2_26_prof_Two.{u}) : (R2_26_prof_cL p).Full := by
  refine ⟨fun {x y} g => ?_⟩
  induction x using R2_26_prof_collRec with
  | hl x =>
    induction y using R2_26_prof_collRec with
    | hl y => exact ⟨show x ⟶ y from ObjectProperty.homMk g, rfl⟩
    | hr y => exact ⟨g, rfl⟩
  | hr x =>
    induction y using R2_26_prof_collRec with
    | hl y =>
      exact (R2_26_prof_not_map p.hom.toFunctor g (by
        have : p.hom.toFunctor.obj x.1 = R2_26_prof_one := x.2
        exact fun hh => R2_26_prof_one_ne_zero (this.symm.trans hh)) y.2).elim
    | hr y => exact ⟨show x ⟶ y from ObjectProperty.homMk g, rfl⟩

theorem R2_26_prof_cL_bij (p : Over R2_26_prof_Two.{u}) :
    Function.Bijective (R2_26_prof_cL p).obj := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · induction x using R2_26_prof_collRec with
    | hl x =>
      induction y using R2_26_prof_collRec with
      | hl y => exact congrArg Sum.inl (ObjectProperty.FullSubcategory.ext hxy)
      | hr y =>
        exact absurd (x.2.symm.trans ((congrArg p.hom.toFunctor.obj (show x.1 = y.1 from hxy)).trans y.2))
          R2_26_prof_one_ne_zero.symm
    | hr x =>
      induction y using R2_26_prof_collRec with
      | hl y =>
        exact absurd (y.2.symm.trans ((congrArg p.hom.toFunctor.obj (show y.1 = x.1 from hxy.symm)).trans x.2))
          R2_26_prof_one_ne_zero.symm
      | hr y => exact congrArg Sum.inr (ObjectProperty.FullSubcategory.ext hxy)
  · by_cases h : p.hom.toFunctor.obj y = R2_26_prof_zero.{u}
    · exact ⟨Sum.inl ⟨y, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨y, R2_26_prof_eq_one_of_ne h⟩, rfl⟩

instance R2_26_prof_cL_isIso (p : Over R2_26_prof_Two.{u}) : (R2_26_prof_cL p).IsIso where
  faithful := R2_26_prof_cL_faithful p
  full := R2_26_prof_cL_full p
  bijective_obj := R2_26_prof_cL_bij p

theorem R2_26_prof_cL_w (p : Over R2_26_prof_Two.{u}) :
    R2_26_prof_cL p ⋙ p.hom.toFunctor = R2_26_prof_collToTwo (R2_26_prof_fibreProf.{u} p) :=
  congrArg Cat.Hom.toFunctor (Over.w (R2_26_prof_bwd (𝟙 (R2_26_prof_U.{u}.obj p))))

/-- The inverse of the counit, as a morphism over `2`. -/
noncomputable def R2_26_prof_counitInv (p : Over R2_26_prof_Two.{u}) :
    p ⟶ R2_26_prof_colObj (R2_26_prof_U.{u}.obj p) :=
  Over.homMk (R2_26_prof_cL p).strictInv.toCatHom (Cat.Hom.ext (by
    show (R2_26_prof_cL p).strictInv ⋙ R2_26_prof_collToTwo (R2_26_prof_fibreProf.{u} p) =
      p.hom.toFunctor
    rw [← R2_26_prof_cL_w p, ← Functor.assoc]
    have := (R2_26_prof_cL p).asIsomorphism.counit_eq
    exact congrArg (· ⋙ p.hom.toFunctor) this))

instance R2_26_prof_counit_isIso (p : Over R2_26_prof_Two.{u}) :
    IsIso (R2_26_prof_adj.{u}.counit.app p) :=
  ⟨⟨R2_26_prof_counitInv p,
    Over.OverMorphism.ext (Cat.Hom.ext (by
      exact (R2_26_prof_cL p).asIsomorphism.unit_eq.symm)),
    Over.OverMorphism.ext (Cat.Hom.ext (by
      exact (R2_26_prof_cL p).asIsomorphism.counit_eq))⟩⟩

/-! ### Unit: the fibre profunctor of a collage is the original profunctor -/

section Unit

variable {A B : Cat.{u, u}} (M : Prof.{u} A B)

/-- Extract an `A`-object from a collage object lying over `0`. -/
def R2_26_prof_toA : ∀ (x : A ⊕ B), (R2_26_prof_collToTwo M).obj x = R2_26_prof_zero.{u} → A
  | Sum.inl a, _ => a
  | Sum.inr _, h => absurd h R2_26_prof_one_ne_zero

/-- Extract a `B`-object from a collage object lying over `1`. -/
def R2_26_prof_toB : ∀ (x : A ⊕ B), (R2_26_prof_collToTwo M).obj x = R2_26_prof_one.{u} → B
  | Sum.inr b, _ => b
  | Sum.inl _, h => absurd h R2_26_prof_one_ne_zero.symm

/-- Morphisms of `A`-type collage objects. -/
def R2_26_prof_toAMap : ∀ (x y : A ⊕ B) (hx : (R2_26_prof_collToTwo M).obj x = R2_26_prof_zero.{u})
    (hy : (R2_26_prof_collToTwo M).obj y = R2_26_prof_zero.{u}), E2_27_CollHom M x y →
    (R2_26_prof_toA M x hx ⟶ R2_26_prof_toA M y hy)
  | Sum.inl _, Sum.inl _, _, _, f => f
  | Sum.inl _, Sum.inr _, _, hy, _ => absurd hy R2_26_prof_one_ne_zero
  | Sum.inr _, _, hx, _, _ => absurd hx R2_26_prof_one_ne_zero

/-- Morphisms of `B`-type collage objects. -/
def R2_26_prof_toBMap : ∀ (x y : A ⊕ B) (hx : (R2_26_prof_collToTwo M).obj x = R2_26_prof_one.{u})
    (hy : (R2_26_prof_collToTwo M).obj y = R2_26_prof_one.{u}), E2_27_CollHom M x y →
    (R2_26_prof_toB M x hx ⟶ R2_26_prof_toB M y hy)
  | Sum.inr _, Sum.inr _, _, _, f => f
  | Sum.inl _, _, hx, _, _ => absurd hx R2_26_prof_one_ne_zero.symm
  | Sum.inr _, Sum.inl _, _, hy, _ => absurd hy R2_26_prof_one_ne_zero.symm



theorem R2_26_prof_toAMap_id (x : E2_27_Coll M) (hx : (R2_26_prof_collToTwo M).obj x = R2_26_prof_zero.{u}) :
    R2_26_prof_toAMap M x x hx hx (𝟙 x) = 𝟙 _ := by
  induction x using R2_26_prof_collRec with
  | hl a => rfl
  | hr b => exact absurd hx R2_26_prof_one_ne_zero

theorem R2_26_prof_toAMap_comp (x y z : E2_27_Coll M)
    (hx : (R2_26_prof_collToTwo M).obj x = R2_26_prof_zero.{u})
    (hy : (R2_26_prof_collToTwo M).obj y = R2_26_prof_zero.{u})
    (hz : (R2_26_prof_collToTwo M).obj z = R2_26_prof_zero.{u})
    (f : x ⟶ y) (g : y ⟶ z) :
    R2_26_prof_toAMap M x z hx hz (f ≫ g) =
      R2_26_prof_toAMap M x y hx hy f ≫ R2_26_prof_toAMap M y z hy hz g := by
  induction x using R2_26_prof_collRec with
  | hl a =>
    induction y using R2_26_prof_collRec with
    | hl a' =>
      induction z using R2_26_prof_collRec with
      | hl a'' => rfl
      | hr b'' => exact absurd hz R2_26_prof_one_ne_zero
    | hr b' => exact absurd hy R2_26_prof_one_ne_zero
  | hr b => exact absurd hx R2_26_prof_one_ne_zero


theorem R2_26_prof_toBMap_id (x : E2_27_Coll M) (hx : (R2_26_prof_collToTwo M).obj x = R2_26_prof_one.{u}) :
    R2_26_prof_toBMap M x x hx hx (𝟙 x) = 𝟙 _ := by
  induction x using R2_26_prof_collRec with
  | hl a => exact absurd hx R2_26_prof_one_ne_zero.symm
  | hr b => rfl

theorem R2_26_prof_toBMap_comp (x y z : E2_27_Coll M)
    (hx : (R2_26_prof_collToTwo M).obj x = R2_26_prof_one.{u})
    (hy : (R2_26_prof_collToTwo M).obj y = R2_26_prof_one.{u})
    (hz : (R2_26_prof_collToTwo M).obj z = R2_26_prof_one.{u})
    (f : x ⟶ y) (g : y ⟶ z) :
    R2_26_prof_toBMap M x z hx hz (f ≫ g) =
      R2_26_prof_toBMap M x y hx hy f ≫ R2_26_prof_toBMap M y z hy hz g := by
  induction x using R2_26_prof_collRec with
  | hl a => exact absurd hx R2_26_prof_one_ne_zero.symm
  | hr b =>
    induction y using R2_26_prof_collRec with
    | hl a' => exact absurd hy R2_26_prof_one_ne_zero.symm
    | hr b' =>
      induction z using R2_26_prof_collRec with
      | hl a'' => exact absurd hz R2_26_prof_one_ne_zero.symm
      | hr b'' => rfl


/-- Extract an `M`-element from a collage morphism between objects over `0` and `1`. -/
def R2_26_prof_toMap : ∀ (x y : A ⊕ B) (hx : (R2_26_prof_collToTwo M).obj x = R2_26_prof_zero.{u})
    (hy : (R2_26_prof_collToTwo M).obj y = R2_26_prof_one.{u}), E2_27_CollHom M x y →
    (M.obj (op (R2_26_prof_toA M x hx))).obj (R2_26_prof_toB M y hy)
  | Sum.inl _, Sum.inr _, _, _, m => m
  | Sum.inr _, _, hx, _, _ => absurd hx R2_26_prof_one_ne_zero
  | Sum.inl _, Sum.inl _, _, hy, _ => absurd hy R2_26_prof_one_ne_zero.symm


theorem R2_26_prof_toMap_natR (x y y' : E2_27_Coll M)
    (hx : (R2_26_prof_collToTwo M).obj x = R2_26_prof_zero.{u})
    (hy : (R2_26_prof_collToTwo M).obj y = R2_26_prof_one.{u})
    (hy' : (R2_26_prof_collToTwo M).obj y' = R2_26_prof_one.{u})
    (m : x ⟶ y) (g : y ⟶ y') :
    R2_26_prof_toMap M x y' hx hy' (m ≫ g) =
      E2_27_actR M (R2_26_prof_toMap M x y hx hy m) (R2_26_prof_toBMap M y y' hy hy' g) := by
  induction x using R2_26_prof_collRec with
  | hl a =>
    induction y using R2_26_prof_collRec with
    | hl a' => exact absurd hy R2_26_prof_one_ne_zero.symm
    | hr b' =>
      induction y' using R2_26_prof_collRec with
      | hl a'' => exact absurd hy' R2_26_prof_one_ne_zero.symm
      | hr b'' => rfl
  | hr b => exact absurd hx R2_26_prof_one_ne_zero

theorem R2_26_prof_toMap_natL (x' x y : E2_27_Coll M)
    (hx' : (R2_26_prof_collToTwo M).obj x' = R2_26_prof_zero.{u})
    (hx : (R2_26_prof_collToTwo M).obj x = R2_26_prof_zero.{u})
    (hy : (R2_26_prof_collToTwo M).obj y = R2_26_prof_one.{u})
    (f : x' ⟶ x) (m : x ⟶ y) :
    R2_26_prof_toMap M x' y hx' hy (f ≫ m) =
      E2_27_actL M (R2_26_prof_toAMap M x' x hx' hx f) (R2_26_prof_toMap M x y hx hy m) := by
  induction x' using R2_26_prof_collRec with
  | hl a =>
    induction x using R2_26_prof_collRec with
    | hl a' =>
      induction y using R2_26_prof_collRec with
      | hl a'' => exact absurd hy R2_26_prof_one_ne_zero.symm
      | hr b'' => rfl
    | hr b' => exact absurd hx R2_26_prof_one_ne_zero
  | hr b => exact absurd hx' R2_26_prof_one_ne_zero

end Unit

/-- The `0`-fibre retraction `R0 : (Col X)₀ ⥤ X.A`. -/
def R2_26_prof_R0 (X : R2_26_prof_Arr.{u}) :
    R2_26_prof_fibre (R2_26_prof_colObj X) R2_26_prof_zero.{u} ⥤ X.A where
  obj z := R2_26_prof_toA X.M z.1 z.2
  map {z w} f := R2_26_prof_toAMap X.M z.1 w.1 z.2 w.2 f.hom
  map_id z := R2_26_prof_toAMap_id X.M z.1 z.2
  map_comp {z y w} f g := R2_26_prof_toAMap_comp X.M z.1 y.1 w.1 z.2 y.2 w.2 f.hom g.hom

/-- The `1`-fibre retraction `R1 : (Col X)₁ ⥤ X.B`. -/
def R2_26_prof_R1 (X : R2_26_prof_Arr.{u}) :
    R2_26_prof_fibre (R2_26_prof_colObj X) R2_26_prof_one.{u} ⥤ X.B where
  obj z := R2_26_prof_toB X.M z.1 z.2
  map {z w} f := R2_26_prof_toBMap X.M z.1 w.1 z.2 w.2 f.hom
  map_id z := R2_26_prof_toBMap_id X.M z.1 z.2
  map_comp {z y w} f g := R2_26_prof_toBMap_comp X.M z.1 y.1 w.1 z.2 y.2 w.2 f.hom g.hom

/-- The inverse square `θ' : (Col X)-fibre profunctor ⟹ X.M(R0-, R1-)`. -/
def R2_26_prof_θ' (X : R2_26_prof_Arr.{u}) :
    PCell (R2_26_prof_R0 X).toCatHom (R2_26_prof_R1 X).toCatHom
      (R2_26_prof_fibreProf (R2_26_prof_colObj X)) X.M where
  app c :=
    { app := fun d => ↾(fun m => R2_26_prof_toMap X.M c.unop.1 d.1 c.unop.2 d.2 m)
      naturality := by
        intros
        ext x
        exact R2_26_prof_toMap_natR X.M _ _ _ _ _ _ _ _ }
  naturality := by
    intros
    ext x
    exact R2_26_prof_toMap_natL X.M _ _ _ _ _ _ _ _

theorem R2_26_prof_pcell_heq {A B C D : Cat.{u, u}} {f f' : A ⟶ C} {g g' : B ⟶ D}
    {M : Prof.{u} A B} {N : Prof.{u} C D} (hf : f = f') (hg : g = g')
    (θ : PCell f g M N) (θ' : PCell f' g' M N)
    (h : ∀ (c : A) (d : B) (m : (M.obj (op c)).obj d),
      HEq ((θ.app (op c)).app d m) ((θ'.app (op c)).app d m)) : HEq θ θ' := by
  subst hf hg
  apply heq_of_eq
  ext c d m
  exact eq_of_heq (h c.unop d m)

section UnitIso

variable (X : R2_26_prof_Arr.{u})

/-- The `0`-fibre inclusion of the unit. -/
abbrev R2_26_prof_L0 : X.A ⥤ R2_26_prof_fibre (R2_26_prof_colObj X) R2_26_prof_zero.{u} :=
  (R2_26_prof_h0 (𝟙 (R2_26_prof_colObj X))).toFunctor

/-- The `1`-fibre inclusion of the unit. -/
abbrev R2_26_prof_L1 : X.B ⥤ R2_26_prof_fibre (R2_26_prof_colObj X) R2_26_prof_one.{u} :=
  (R2_26_prof_h1 (𝟙 (R2_26_prof_colObj X))).toFunctor

theorem R2_26_prof_L0_R0 : R2_26_prof_L0 X ⋙ R2_26_prof_R0 X = 𝟭 _ := rfl

theorem R2_26_prof_L1_R1 : R2_26_prof_L1 X ⋙ R2_26_prof_R1 X = 𝟭 _ := rfl

theorem R2_26_prof_L0_faithful : (R2_26_prof_L0 X).Faithful := by
  refine ⟨fun {a b} f g h => ?_⟩
  exact congrArg (R2_26_prof_R0 X).map h

theorem R2_26_prof_L0_full : (R2_26_prof_L0 X).Full := by
  refine ⟨fun {a b} g => ?_⟩
  exact ⟨(R2_26_prof_R0 X).map g, rfl⟩

theorem R2_26_prof_L0_bij : Function.Bijective (R2_26_prof_L0 X).obj := by
  constructor
  · intro a b h
    exact congrArg (R2_26_prof_R0 X).obj h
  · intro z
    rcases z with ⟨x, hx⟩
    rcases x with a | b
    ·  exact ⟨a, rfl⟩
    · exact absurd hx R2_26_prof_one_ne_zero

instance R2_26_prof_L0_isIso : (R2_26_prof_L0 X).IsIso where
  faithful := R2_26_prof_L0_faithful X
  full := R2_26_prof_L0_full X
  bijective_obj := R2_26_prof_L0_bij X

theorem R2_26_prof_L1_faithful : (R2_26_prof_L1 X).Faithful := by
  refine ⟨fun {a b} f g h => ?_⟩
  exact congrArg (R2_26_prof_R1 X).map h

theorem R2_26_prof_L1_full : (R2_26_prof_L1 X).Full := by
  refine ⟨fun {a b} g => ?_⟩
  exact ⟨(R2_26_prof_R1 X).map g, rfl⟩

theorem R2_26_prof_L1_bij : Function.Bijective (R2_26_prof_L1 X).obj := by
  constructor
  · intro a b h
    exact congrArg (R2_26_prof_R1 X).obj h
  · intro z
    rcases z with ⟨x, hx⟩
    rcases x with a | b
    ·  exact absurd hx R2_26_prof_one_ne_zero.symm
    · exact ⟨b, rfl⟩

instance R2_26_prof_L1_isIso : (R2_26_prof_L1 X).IsIso where
  faithful := R2_26_prof_L1_faithful X
  full := R2_26_prof_L1_full X
  bijective_obj := R2_26_prof_L1_bij X

theorem R2_26_prof_R0_eq : R2_26_prof_R0 X = (R2_26_prof_L0 X).strictInv := by
  have h : (R2_26_prof_L0 X).strictInv ⋙ R2_26_prof_L0 X = 𝟭 _ :=
    (R2_26_prof_L0 X).asIsomorphism.counit_eq
  calc R2_26_prof_R0 X = 𝟭 _ ⋙ R2_26_prof_R0 X := rfl
    _ = ((R2_26_prof_L0 X).strictInv ⋙ R2_26_prof_L0 X) ⋙ R2_26_prof_R0 X := by rw [h]
    _ = (R2_26_prof_L0 X).strictInv ⋙ (R2_26_prof_L0 X ⋙ R2_26_prof_R0 X) := Functor.assoc _ _ _
    _ = (R2_26_prof_L0 X).strictInv := by rw [R2_26_prof_L0_R0]; rfl

theorem R2_26_prof_R1_eq : R2_26_prof_R1 X = (R2_26_prof_L1 X).strictInv := by
  have h : (R2_26_prof_L1 X).strictInv ⋙ R2_26_prof_L1 X = 𝟭 _ :=
    (R2_26_prof_L1 X).asIsomorphism.counit_eq
  calc R2_26_prof_R1 X = 𝟭 _ ⋙ R2_26_prof_R1 X := rfl
    _ = ((R2_26_prof_L1 X).strictInv ⋙ R2_26_prof_L1 X) ⋙ R2_26_prof_R1 X := by rw [h]
    _ = (R2_26_prof_L1 X).strictInv ⋙ (R2_26_prof_L1 X ⋙ R2_26_prof_R1 X) := Functor.assoc _ _ _
    _ = (R2_26_prof_L1 X).strictInv := by rw [R2_26_prof_L1_R1]; rfl

theorem R2_26_prof_R0_L0 : R2_26_prof_R0 X ⋙ R2_26_prof_L0 X = 𝟭 _ := by
  rw [R2_26_prof_R0_eq]; exact (R2_26_prof_L0 X).asIsomorphism.counit_eq

theorem R2_26_prof_R1_L1 : R2_26_prof_R1 X ⋙ R2_26_prof_L1 X = 𝟭 _ := by
  rw [R2_26_prof_R1_eq]; exact (R2_26_prof_L1 X).asIsomorphism.counit_eq

/-- The inverse of the unit. -/
def R2_26_prof_ψ : R2_26_prof_U.{u}.obj (R2_26_prof_colObj X) ⟶ X :=
  (⟨(R2_26_prof_R0 X).toCatHom, (R2_26_prof_R1 X).toCatHom, R2_26_prof_θ' X⟩ :
    R2_26_prof_Hom (R2_26_prof_U.{u}.obj (R2_26_prof_colObj X)) X)

theorem R2_26_prof_unit_ψ :
    R2_26_prof_fwd (𝟙 (R2_26_prof_colObj X)) ≫ R2_26_prof_ψ X = 𝟙 X :=
  R2_26_prof_hom_ext rfl rfl HEq.rfl

theorem R2_26_prof_ψ_unit :
    R2_26_prof_ψ X ≫ R2_26_prof_fwd (𝟙 (R2_26_prof_colObj X)) =
      𝟙 (R2_26_prof_U.{u}.obj (R2_26_prof_colObj X)) := by
  refine R2_26_prof_hom_ext (Cat.Hom.ext (R2_26_prof_R0_L0 X)) (Cat.Hom.ext (R2_26_prof_R1_L1 X)) ?_
  refine R2_26_prof_pcell_heq (Cat.Hom.ext (R2_26_prof_R0_L0 X)) (Cat.Hom.ext (R2_26_prof_R1_L1 X)) _ _ ?_
  intro c d m
  rcases c with ⟨x, hx⟩
  rcases d with ⟨y, hy⟩
  rcases x with a | b
  · rcases y with a' | b'
    · exact absurd hy R2_26_prof_one_ne_zero.symm
    · exact HEq.rfl
  · exact absurd hx R2_26_prof_one_ne_zero

instance R2_26_prof_unit_isIso : IsIso (R2_26_prof_adj.{u}.unit.app X) :=
  ⟨⟨R2_26_prof_ψ X, R2_26_prof_unit_ψ X, R2_26_prof_ψ_unit X⟩⟩

end UnitIso

/-- Unit and counit of `Col ⊣ U` are invertible: `Col` is an equivalence `ℙrof-proarrows ≃ Cat/2`
(Example 2.19, display (13)). -/
theorem R2_26_prof_isEquivalence : R2_26_prof_Col.{u}.IsEquivalence :=
  R2_26_prof_adj.{u}.toEquivalence.isEquivalence_functor

end AlgDB.Double.ProfDouble
