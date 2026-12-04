import AlgDB.Double.Prof
import AlgDB.Paper.P2_25
import AlgDB.Paper.TensorLan
import AlgDB.Paper.S2_2

/-!
# Example 2.27: the equipment ℙrof has extensive collages

Paper `ref/paper.txt` lines 1482-1542.

Paper, Example 2.27, paraphrased: ℙrof has extensive collages. Indeed it has local colimits (Example 2.14) and normal collages (Example 2.19), and it satisfies condition 3′ of Proposition 2.25; the last point is a pointwise pushout check of (17) in [M̃^op × M̃, Set].

## Remark 2.26 (lines 1464-1481)
Remark 2.26 is a speculative sketch (an unproved adjunction `Col ⊣ U` between `𝔻` and
`𝕊imp(𝔻)`, with heuristic matching of conditions 1, 2, 3' to properties of the adjunction); it
states no checkable claim about ℙrof and is deliberately not formalised (no `R2_26`).

## Encoding
The paper's argument is split into the four ingredients it names; `E2_27` is the locked
conclusion `HasExtensiveCollages`.
-/

universe u

namespace AlgDB.Double.ProfDouble

open CategoryTheory AlgDB.Double

/-! ### The collage category of a profunctor -/

section Coll

open Opposite AlgDB.Paper

variable {A B : Type u} [SmallCategory A] [SmallCategory B]

/-- Left action `M(a', b) → M(a, b)` along `f : a ⟶ a'`. -/
def E2_27_actL (M : Prof.{u} A B) {a a' : A} (f : a ⟶ a') {b : B} (m : (M.obj (op a')).obj b) :
    (M.obj (op a)).obj b := (M.map f.op).app b m

/-- Right action `M(a, b) → M(a, b')` along `g : b ⟶ b'`. -/
def E2_27_actR (M : Prof.{u} A B) {a : A} {b b' : B} (m : (M.obj (op a)).obj b) (g : b ⟶ b') :
    (M.obj (op a)).obj b' := ((M.obj (op a)).map g) m

theorem E2_27_actL_id (M : Prof.{u} A B) {a : A} {b : B} (m : (M.obj (op a)).obj b) :
    E2_27_actL M (𝟙 a) m = m := by
  simp [E2_27_actL]

theorem E2_27_actR_id (M : Prof.{u} A B) {a : A} {b : B} (m : (M.obj (op a)).obj b) :
    E2_27_actR M m (𝟙 b) = m := by
  simp [E2_27_actR]

theorem E2_27_actL_comp (M : Prof.{u} A B) {a a' a'' : A} (f : a ⟶ a') (g : a' ⟶ a'') {b : B}
    (m : (M.obj (op a'')).obj b) :
    E2_27_actL M (f ≫ g) m = E2_27_actL M f (E2_27_actL M g m) := by
  simp only [E2_27_actL, op_comp, Functor.map_comp]; rfl

theorem E2_27_actR_comp (M : Prof.{u} A B) {a : A} {b b' b'' : B} (m : (M.obj (op a)).obj b)
    (g : b ⟶ b') (h : b' ⟶ b'') :
    E2_27_actR M m (g ≫ h) = E2_27_actR M (E2_27_actR M m g) h := by
  simp only [E2_27_actR, Functor.map_comp]; rfl

theorem E2_27_actL_actR (M : Prof.{u} A B) {a a' : A} (f : a ⟶ a') {b b' : B}
    (m : (M.obj (op a')).obj b) (g : b ⟶ b') :
    E2_27_actR M (E2_27_actL M f m) g = E2_27_actL M f (E2_27_actR M m g) := by
  simp only [E2_27_actL, E2_27_actR]
  exact (ConcreteCategory.congr_hom ((M.map f.op).naturality g) m).symm

/-- Hom-types of the collage of `M : A ⇸ B` on `A ⊕ B`. -/
def E2_27_CollHom (M : Prof.{u} A B) : A ⊕ B → A ⊕ B → Type u
  | .inl a, .inl a' => (a ⟶ a')
  | .inl a, .inr b => (M.obj (op a)).obj b
  | .inr _, .inl _ => PEmpty
  | .inr b, .inr b' => (b ⟶ b')

/-- Composition in the collage. -/
def E2_27_collComp (M : Prof.{u} A B) :
    ∀ {x y z : A ⊕ B}, E2_27_CollHom M x y → E2_27_CollHom M y z → E2_27_CollHom M x z
  | .inl _, .inl _, .inl _, f, g => f ≫ g
  | .inl _, .inl _, .inr _, f, m => E2_27_actL M f m
  | .inl _, .inr _, .inr _, m, g => E2_27_actR M m g
  | .inr _, .inr _, .inr _, f, g => f ≫ g
  | .inl _, .inr _, .inl _, _, g => PEmpty.elim g
  | .inr _, .inl _, _, f, _ => PEmpty.elim f
  | .inr _, .inr _, .inl _, _, g => PEmpty.elim g

/-- The identity of the collage. -/
def E2_27_collId (M : Prof.{u} A B) : ∀ x : A ⊕ B, E2_27_CollHom M x x
  | .inl a => 𝟙 a
  | .inr b => 𝟙 b

/-- The type of objects of the collage `M̃` (a synonym of `A ⊕ B`, carrying the category). -/
def E2_27_Coll (_M : Prof.{u} A B) : Type u := A ⊕ B

/-- The collage category `M̃` on `A ⊕ B`. -/
instance E2_27_collCategory (M : Prof.{u} A B) : SmallCategory (E2_27_Coll M) where
  Hom := E2_27_CollHom M
  id := E2_27_collId M
  comp := E2_27_collComp M
  id_comp := by
    rintro (a | b) (a' | b') f
    · exact Category.id_comp (f : a ⟶ a')
    · exact E2_27_actL_id M (f : (M.obj (op a)).obj b')
    · exact PEmpty.elim f
    · exact Category.id_comp (f : b ⟶ b')
  comp_id := by
    rintro (a | b) (a' | b') f
    · exact Category.comp_id (f : a ⟶ a')
    · exact E2_27_actR_id M (f : (M.obj (op a)).obj b')
    · exact PEmpty.elim f
    · exact Category.comp_id (f : b ⟶ b')
  assoc := by
    rintro (a | b) (a' | b') (a'' | b'') (a''' | b''') f g h <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | skip
    · exact Category.assoc (f : a ⟶ a') (g : a' ⟶ a'') (h : a'' ⟶ a''')
    · exact E2_27_actL_comp M (f : a ⟶ a') (g : a' ⟶ a'') (h : (M.obj (op a'')).obj b''')
    · exact E2_27_actL_actR M (f : a ⟶ a') (g : (M.obj (op a')).obj b'') (h : b'' ⟶ b''')
    · exact (E2_27_actR_comp M (f : (M.obj (op a)).obj b') (g : b' ⟶ b'') (h : b'' ⟶ b''')).symm
    · exact Category.assoc (f : b ⟶ b') (g : b' ⟶ b'') (h : b'' ⟶ b''')

end Coll

/-! ### Universal cell of the collage -/

section CollCell

open Opposite AlgDB.Paper

variable {A B : Cat.{u, u}}

/-- The collage as an object of `Cat`. -/
abbrev E2_27_collCat (M : Prof.{u} A B) : Cat.{u, u} := Cat.of (E2_27_Coll M)

/-- Inclusion of `A` into the collage. -/
def E2_27_inlF (M : Prof.{u} A B) : A ⥤ E2_27_Coll M where
  obj a := Sum.inl a
  map f := (f : E2_27_CollHom M (.inl _) (.inl _))
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Inclusion of `B` into the collage. -/
def E2_27_inrF (M : Prof.{u} A B) : B ⥤ E2_27_Coll M where
  obj b := Sum.inr b
  map f := (f : E2_27_CollHom M (.inr _) (.inr _))
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The universal cell `μ : M ⇒ U_{M̃}` over `(inl, inr)`. -/
def E2_27_μ (M : Prof.{u} A B) :
    PCell (E2_27_inlF M).toCatHom (E2_27_inrF M).toCatHom M (homProf (E2_27_collCat M)) where
  app a :=
    { app := fun b => TypeCat.ofHom (fun m => (m : E2_27_CollHom M (.inl a.unop) (.inr b)))
      naturality := by intros; rfl }
  naturality := by intros; rfl

end CollCell

/-! ### Universal property of the collage -/

section CollLift

open Opposite AlgDB.Paper

variable {A B Y : Cat.{u, u}} {M : Prof.{u} A B}

theorem E2_27_φ_natL {fA : A ⟶ Y} {fB : B ⟶ Y} (φ : PCell fA fB M (homProf Y)) {a a' : A}
    (f : a ⟶ a') {b : B} (m : (M.obj (op a')).obj b) :
    (φ.app (op a)).app b (E2_27_actL M f m) =
      fA.toFunctor.map f ≫ (φ.app (op a')).app b m :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality f.op) b) m)

theorem E2_27_φ_natR {fA : A ⟶ Y} {fB : B ⟶ Y} (φ : PCell fA fB M (homProf Y)) {a : A}
    {b b' : B} (m : (M.obj (op a)).obj b) (g : b ⟶ b') :
    (φ.app (op a)).app b' (E2_27_actR M m g) =
      (φ.app (op a)).app b m ≫ fB.toFunctor.map g :=
  (ConcreteCategory.congr_hom ((φ.app (op a)).naturality g) m)

/-- Object part of the functor induced out of the collage. -/
def E2_27_liftObj (fA : A ⟶ Y) (fB : B ⟶ Y) : A ⊕ B → Y
  | .inl a => fA.toFunctor.obj a
  | .inr b => fB.toFunctor.obj b

/-- Morphism part of the functor induced out of the collage. -/
def E2_27_liftMap (fA : A ⟶ Y) (fB : B ⟶ Y) (φ : PCell fA fB M (homProf Y)) :
    ∀ {x y : A ⊕ B}, E2_27_CollHom M x y → (E2_27_liftObj fA fB x ⟶ E2_27_liftObj fA fB y)
  | .inl _, .inl _, f => fA.toFunctor.map f
  | .inl a, .inr b, m => (φ.app (op a)).app b m
  | .inr _, .inl _, f => PEmpty.elim f
  | .inr _, .inr _, f => fB.toFunctor.map f

/-- The functor `M̃ ⥤ Y` induced by `(fA, fB, φ)`. -/
def E2_27_lift (fA : A ⟶ Y) (fB : B ⟶ Y) (φ : PCell fA fB M (homProf Y)) :
    E2_27_Coll M ⥤ Y where
  obj := E2_27_liftObj fA fB
  map := fun {x y} f => E2_27_liftMap fA fB φ (x := x) (y := y) f
  map_id := by
    rintro (a | b)
    · exact fA.toFunctor.map_id a
    · exact fB.toFunctor.map_id b
  map_comp := by
    rintro (a | b) (a' | b') (a'' | b'') f g <;>
      first
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | skip
    · exact fA.toFunctor.map_comp (f : a ⟶ a') (g : a' ⟶ a'')
    · exact E2_27_φ_natL φ (f : a ⟶ a') (g : (M.obj (op a')).obj b'')
    · exact E2_27_φ_natR φ (f : (M.obj (op a)).obj b') (g : b' ⟶ b'')
    · exact fB.toFunctor.map_comp (f : b ⟶ b') (g : b' ⟶ b'')

end CollLift

section CollUniv

open Opposite AlgDB.Paper PseudoDoubleCat

variable {A B Y : Cat.{u, u}} {M : Prof.{u} A B}

theorem E2_27_map_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x x' y y' : C}
    (hx : x = x') (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'} (h : HEq f f') :
    HEq (F.map f) (F.map f') := by
  subst hx hy; cases h; rfl

/-- Left object of the collage. -/
abbrev E2_27_cl (M : Prof.{u} A B) (a : A) : E2_27_Coll M := Sum.inl a

/-- Right object of the collage. -/
abbrev E2_27_cr (M : Prof.{u} A B) (b : B) : E2_27_Coll M := Sum.inr b

/-- An element of `M(a, b)` as a morphism of the collage. -/
def E2_27_mor (M : Prof.{u} A B) {a : A} {b : B} (m : (M.obj (op a)).obj b) :
    E2_27_cl M a ⟶ E2_27_cr M b := m

theorem E2_27_reframe_iff {X : Cat.{u, u}} {iA : A ⟶ X} {iB : B ⟶ X}
    (μ : PCell iA iB M (homProf X)) (F : X ⟶ Y) {fA : A ⟶ Y} {fB : B ⟶ Y}
    (h₁ : iA ≫ F = fA) (h₂ : iB ≫ F = fB)
    (φ : Cell fA fB M (𝟙 (ob Y))) :
    reframe h₁ h₂ (vcomp (μ : Cell _ _ M (𝟙 (ob X))) (hU F)) = φ ↔
      ∀ (a : A) (b : B) (m : (M.obj (op a)).obj b),
        HEq ((φ.app (op a)).app b m) (F.toFunctor.map ((μ.app (op a)).app b m)) := by
  subst h₁ h₂
  simp only [reframe_rfl]
  constructor
  · rintro rfl a b m
    rfl
  · intro h
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
    ext m
    exact (eq_of_heq (h a.unop b m)).symm

end CollUniv

section CollUniv2

open Opposite AlgDB.Paper PseudoDoubleCat

variable {A B Y : Cat.{u, u}} {M : Prof.{u} A B}

/-- Functors out of the collage are determined by their restrictions and the `M`-part. -/
theorem E2_27_functor_ext {F G : E2_27_Coll M ⥤ Y} (hA : E2_27_inlF M ⋙ F = E2_27_inlF M ⋙ G)
    (hB : E2_27_inrF M ⋙ F = E2_27_inrF M ⋙ G)
    (hM : ∀ (a : A) (b : B) (m : (M.obj (op a)).obj b),
      HEq (F.map (E2_27_mor M m)) (G.map (E2_27_mor M m))) : F = G := by
  have hobj : ∀ x : E2_27_Coll M, F.obj x = G.obj x := by
    rintro (a | b)
    · exact Functor.congr_obj hA a
    · exact Functor.congr_obj hB b
  refine Functor.hext hobj ?_
  rintro (a | b) (a' | b') f
  · exact (conj_eqToHom_iff_heq _ _ (hobj _) (hobj _)).1
      (Functor.congr_hom hA (f : a ⟶ a'))
  · exact hM a b' f
  · exact PEmpty.elim f
  · exact (conj_eqToHom_iff_heq _ _ (hobj _) (hobj _)).1
      (Functor.congr_hom hB (f : b ⟶ b'))

theorem E2_27_isCollage (M : Prof.{u} A B) :
    IsCollage (A := A) (B := B) M (E2_27_inlF M).toCatHom (E2_27_inrF M).toCatHom
      (E2_27_μ M : Cell _ _ M (𝟙 (ob (E2_27_collCat M)))) := by
  intro Y fA fB φ
  refine ⟨(E2_27_lift fA fB φ).toCatHom, ⟨rfl, rfl, ?_⟩, ?_⟩
  · exact (E2_27_reframe_iff (E2_27_μ M) (E2_27_lift fA fB φ).toCatHom rfl rfl φ).2 (fun a b m => heq_of_eq rfl)
  · rintro F' ⟨h₁, h₂, h⟩
    have hm := (E2_27_reframe_iff (E2_27_μ M) F' h₁ h₂ φ).1 h
    apply Cat.Hom.ext
    exact E2_27_functor_ext (congrArg Cat.Hom.toFunctor h₁) (congrArg Cat.Hom.toFunctor h₂)
      (fun a b m => (hm a b m).symm)

end CollUniv2

section Cart

open Opposite AlgDB.Paper PseudoDoubleCat

theorem E2_27_θ_natB {A B C D : Cat.{u, u}} {f : A ⟶ C} {g : B ⟶ D}
    {M : Prof.{u} A B} {N : Prof.{u} C D} (θ : PCell f g M N) {a : A} {d d' : B}
    (k : d ⟶ d') (x : (M.obj (op a)).obj d) :
    (θ.app (op a)).app d' ((M.obj (op a)).map k x) =
      (N.obj (op (f.toFunctor.obj a))).map (g.toFunctor.map k) ((θ.app (op a)).app d x) :=
  ConcreteCategory.congr_hom ((θ.app (op a)).naturality k) x

theorem E2_27_θ_natA {A B C D : Cat.{u, u}} {f : A ⟶ C} {g : B ⟶ D}
    {M : Prof.{u} A B} {N : Prof.{u} C D} (θ : PCell f g M N) {a a' : A} (u : a ⟶ a') {d : B}
    (x : (M.obj (op a')).obj d) :
    (θ.app (op a)).app d ((M.map u.op).app d x) =
      (N.map (f.toFunctor.map u).op).app (g.toFunctor.obj d) ((θ.app (op a')).app d x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (θ.naturality u.op) d) x

/-- In `ℙrof`, a cell whose components are bijections is cartesian. -/
theorem E2_27_isCartesian_of_bijective {A B C D : Cat.{u, u}} {f : A ⟶ C} {g : B ⟶ D}
    {M : Prof.{u} A B} {N : Prof.{u} C D} (θ : PCell f g M N)
    (h : ∀ (a : A) (b : B), Function.Bijective ((θ.app (op a)).app b)) :
    IsCartesian (f := f) (g := g) (M := M) (N := N) θ := by
  intro A' B' f' g' K φ
  let e : ∀ (a : A) (b : B), (M.obj (op a)).obj b ≃
      (N.obj (op (f.toFunctor.obj a))).obj (g.toFunctor.obj b) :=
    fun a b => Equiv.ofBijective _ (h a b)
  let ι : ∀ (a' : A') (b' : B'), (K.obj (op a')).obj b' →
      (M.obj (op (f'.toFunctor.obj a'))).obj (g'.toFunctor.obj b') :=
    fun a' b' k => (e _ _).symm ((φ.app (op a')).app b' k)
  have hι : ∀ a' b' k, (θ.app (op (f'.toFunctor.obj a'))).app (g'.toFunctor.obj b') (ι a' b' k) =
      (φ.app (op a')).app b' k := fun a' b' k => (e _ _).apply_symm_apply _
  have natB : ∀ (a' : A') {b b' : B'} (k : b ⟶ b') (x : (K.obj (op a')).obj b),
      (M.obj (op (f'.toFunctor.obj a'))).map (g'.toFunctor.map k) (ι a' b x) =
        ι a' b' ((K.obj (op a')).map k x) := by
    intro a' b b' k x
    apply (h _ _).1
    exact (E2_27_θ_natB θ _ _).trans ((congrArg _ (hι a' b x)).trans
      ((E2_27_θ_natB φ k x).symm.trans (hι a' b' _).symm))
  have natA : ∀ {a a' : A'} (u : a ⟶ a') {b : B'} (x : (K.obj (op a')).obj b),
      (M.map (f'.toFunctor.map u).op).app (g'.toFunctor.obj b) (ι a' b x) =
        ι a b ((K.map u.op).app b x) := by
    intro a a' u b x
    apply (h _ _).1
    exact (E2_27_θ_natA θ _ _).trans ((congrArg _ (hι a' b x)).trans
      ((E2_27_θ_natA φ u x).symm.trans (hι a b _).symm))
  let ψ : PCell f' g' K M :=
    { app := fun a' =>
        { app := fun b' => TypeCat.ofHom (ι a'.unop b')
          naturality := fun b b' k => by ext x; exact (natB a'.unop k x).symm }
      naturality := fun a a' u => by
        ext b x; exact (natA u.unop x).symm }
  refine ⟨ψ, ?_, ?_⟩
  · refine NatTrans.ext (funext fun a' => NatTrans.ext (funext fun b' => ?_))
    ext x
    exact hι a'.unop b' x
  · intro y hy
    refine NatTrans.ext (funext fun a' => NatTrans.ext (funext fun b' => ?_))
    ext x
    apply (h _ _).1
    refine Eq.trans ?_ (hι a'.unop b' x).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hy a') b') x

end Cart

section Pres

open Opposite AlgDB.Paper AlgDB.LanCoyo CategoryTheory.Limits

variable {A B C : Cat.{u, u}}

theorem E2_27_wr_eq {M M' : Prof.{u} A B} (a : M ⟶ M') (N : Prof.{u} B C) :
    wr a N = (profEquiv A C).inverse.map
      (Profunctor.whiskerRight ((profEquiv B C).functor.obj N) ((profEquiv A B).functor.map a)) := by
  unfold wr tensorFunctor
  simp [bicatCompFunctor]
  rfl


theorem E2_27_wl_eq (L : Prof.{u} A B) {N N' : Prof.{u} B C} (b : N ⟶ N') :
    wl L b = (profEquiv A C).inverse.map
      (Profunctor.whiskerLeft ((profEquiv A B).functor.obj L) ((profEquiv B C).functor.map b)) := by
  unfold wl tensorFunctor
  simp [bicatCompFunctor]
  rfl

/-- `- ⊙ N` as a functor. -/
noncomputable abbrev E2_27_post (A : Cat.{u, u}) (N : Prof.{u} B C) : Prof.{u} A B ⥤ Prof.{u} A C :=
  Bicategory.postcomp (a := PseudoDoubleCat.ob A) (b := PseudoDoubleCat.ob B)
    (c := PseudoDoubleCat.ob C) N

/-- `L ⊙ -` as a functor. -/
noncomputable abbrev E2_27_pre (C : Cat.{u, u}) (L : Prof.{u} A B) : Prof.{u} B C ⥤ Prof.{u} A C :=
  Bicategory.precomp (a := PseudoDoubleCat.ob A) (b := PseudoDoubleCat.ob B)
    (c := PseudoDoubleCat.ob C) L

/-- `- ⊙ N` is `Λ_N` applied pointwise. -/
noncomputable def E2_27_postIso (N : Prof.{u} B C) :
    E2_27_post A N ≅
      (Functor.whiskeringRight Aᵒᵖ (B ⥤ Type u) (C ⥤ Type u)).obj (lambdaProf N) :=
  NatIso.ofComponents (fun M => (LanCoyo.bridge M N)) (fun {M M'} a => by
    have := LanCoyo.bridge_natLeft a N
    rw [← E2_27_wr_eq] at this
    exact this)

/-- `L ⊙ -` is `Lan` followed by precomposition with `L`. -/
noncomputable def E2_27_preIso (L : Prof.{u} A B) :
    E2_27_pre C L ≅
      (coyoneda : Bᵒᵖ ⥤ B ⥤ Type u).lan ⋙
        (Functor.whiskeringLeft Aᵒᵖ (B ⥤ Type u) (C ⥤ Type u)).obj L :=
  NatIso.ofComponents (fun N => (LanCoyo.bridge L N)) (fun {N N'} b => by
    have := LanCoyo.bridge_natRight L b
    rw [← E2_27_wl_eq] at this
    exact this)


theorem E2_27_post_pres (N : Prof.{u} B C) (J : Type u) [Category.{u} J] :
    PreservesColimitsOfShape J (E2_27_post A N) := by
  have : PreservesColimitsOfShape J
      ((Functor.whiskeringRight Aᵒᵖ (B ⥤ Type u) (C ⥤ Type u)).obj (lambdaProf N)) := by
    have := lambdaProf_preservesColimits N
    refine preservesColimitsOfShape_of_evaluation _ J fun k => ?_
    exact inferInstanceAs (PreservesColimitsOfShape J
      ((evaluation Aᵒᵖ (B ⥤ Type u)).obj k ⋙ lambdaProf N))
  exact preservesColimitsOfShape_of_natIso (E2_27_postIso N).symm

theorem E2_27_pre_pres (L : Prof.{u} A B) (J : Type u) [Category.{u} J] :
    PreservesColimitsOfShape J (E2_27_pre C L) := by
  have : PreservesColimitsOfShape J
      ((coyoneda : Bᵒᵖ ⥤ B ⥤ Type u).lan ⋙
        (Functor.whiskeringLeft Aᵒᵖ (B ⥤ Type u) (C ⥤ Type u)).obj L) := by
    refine preservesColimitsOfShape_of_evaluation _ J fun k => ?_
    exact inferInstanceAs (PreservesColimitsOfShape J
      ((coyoneda : Bᵒᵖ ⥤ B ⥤ Type u).lan ⋙
        (evaluation (B ⥤ Type u) (C ⥤ Type u)).obj (L.obj k)))
  exact preservesColimitsOfShape_of_natIso (E2_27_preIso L).symm

theorem E2_27_localColimitsOfShape (J : Type u) [Category.{u} J] :
    HasLocalColimitsOfShape.{u} Cat.{u, u} ProfH.{u} J :=
  ⟨fun A B => (inferInstance : HasColimitsOfShape J (Prof.{u} A B)),
   fun A B C L => E2_27_pre_pres L J, fun A B C N => E2_27_post_pres N J⟩

end Pres

/-- ℙrof has local colimits (Example 2.14), used here in the form needed by Prop 2.25:
local finite colimits. -/
theorem E2_27_localFiniteColimits : HasLocalFiniteColimits.{u} Cat.{u, u} ProfH.{u} :=
  fun J _ _ _ => E2_27_localColimitsOfShape J

/-- ℙrof has normal collages (Example 2.19). -/
theorem E2_27_normalCollages : HasNormalCollages Cat.{u, u} ProfH.{u} := by
  intro A B M
  refine ⟨E2_27_collCat M, (E2_27_inlF M).toCatHom, (E2_27_inrF M).toCatHom,
    (E2_27_μ M : PseudoDoubleCat.Cell _ _ M (𝟙 (PseudoDoubleCat.ob (E2_27_collCat M)))), E2_27_isCollage M, ?_⟩
  exact E2_27_isCartesian_of_bijective (E2_27_μ M) fun a b => Function.bijective_id


section Cond2

open Opposite AlgDB.Paper PseudoDoubleCat

/-- The initial proarrow has empty values (it maps to the constantly empty profunctor). -/
theorem E2_27_zero_empty (hz : HasLocalInitial.{u} Cat.{u, u} ProfH.{u}) (A B : Cat.{u, u})
    (a : A) (b : B) : IsEmpty (((E2_23_zero hz A B).obj (op a)).obj b) := by
  let Z : Prof.{u} A B := (Functor.const _).obj ((Functor.const _).obj PEmpty.{u + 1})
  refine ⟨fun x => ?_⟩
  exact PEmpty.elim (((E2_23_bang hz (A := A) (B := B) Z).app (op a)).app b x)

variable {A B : Cat.{u, u}} {M : Prof.{u} A B} (cM : ChosenCollage (A₀ := A) (A₁ := B) M)

/-- The comparison functor `X ⟶ M̃` out of an arbitrary collage. -/
noncomputable def E2_27_eMap : cM.X ⟶ E2_27_collCat M :=
  (cM.isCollage (E2_27_inlF M).toCatHom (E2_27_inrF M).toCatHom
    (E2_27_μ M : Cell _ _ M (𝟙 (ob (E2_27_collCat M))))).exists.choose


theorem E2_27_eSpec : ∃ (h₁ : cM.i0 ≫ E2_27_eMap cM = (E2_27_inlF M).toCatHom)
    (h₂ : cM.i1 ≫ E2_27_eMap cM = (E2_27_inrF M).toCatHom),
    reframe h₁ h₂ (vcomp cM.μ (hU (E2_27_eMap cM))) =
      (E2_27_μ M : Cell _ _ M (𝟙 (ob (E2_27_collCat M)))) :=
  (cM.isCollage (E2_27_inlF M).toCatHom (E2_27_inrF M).toCatHom
    (E2_27_μ M : Cell _ _ M (𝟙 (ob (E2_27_collCat M))))).exists.choose_spec

/-- The comparison functor `M̃ ⟶ X`. -/
def E2_27_dMap : E2_27_collCat M ⟶ cM.X := (E2_27_lift cM.i0 cM.i1 cM.μ).toCatHom

theorem E2_27_e_i0 : cM.i0 ≫ E2_27_eMap cM = (E2_27_inlF M).toCatHom := (E2_27_eSpec cM).1
theorem E2_27_e_i1 : cM.i1 ≫ E2_27_eMap cM = (E2_27_inrF M).toCatHom := (E2_27_eSpec cM).2.1

theorem E2_27_e_mu (a : A) (b : B) (m : (M.obj (op a)).obj b) :
    HEq m ((E2_27_eMap cM).toFunctor.map ((cM.μ.app (op a)).app b m)) := by
  obtain ⟨h₁, h₂, h⟩ := E2_27_eSpec cM
  have := (E2_27_reframe_iff cM.μ (E2_27_eMap cM) h₁ h₂
    (E2_27_μ M : Cell _ _ M (𝟙 (ob (E2_27_collCat M))))).1 h a b m
  exact this

theorem E2_27_de : E2_27_dMap cM ≫ E2_27_eMap cM = 𝟙 _ := by
  apply Cat.Hom.ext
  refine E2_27_functor_ext (F := (E2_27_dMap cM ≫ E2_27_eMap cM).toFunctor) (G := 𝟭 _) ?_ ?_ ?_
  · exact congrArg Cat.Hom.toFunctor (E2_27_e_i0 cM)
  · exact congrArg Cat.Hom.toFunctor (E2_27_e_i1 cM)
  · intro a b m
    exact (E2_27_e_mu cM a b m).symm


theorem E2_27_ed : E2_27_eMap cM ≫ E2_27_dMap cM = 𝟙 _ := by
  have key : ∀ F : cM.X ⟶ cM.X, (∃ (h₁ : cM.i0 ≫ F = cM.i0) (h₂ : cM.i1 ≫ F = cM.i1),
      reframe h₁ h₂ (vcomp cM.μ (hU F)) = cM.μ) ↔
      ∃ (h₁ : cM.i0 ≫ F = cM.i0) (h₂ : cM.i1 ≫ F = cM.i1), ∀ (a : A) (b : B)
        (m : (M.obj (op a)).obj b), HEq ((cM.μ.app (op a)).app b m)
          (F.toFunctor.map ((cM.μ.app (op a)).app b m)) := by
    intro F
    constructor
    · rintro ⟨h₁, h₂, h⟩
      exact ⟨h₁, h₂, (E2_27_reframe_iff cM.μ F h₁ h₂ cM.μ).1 h⟩
    · rintro ⟨h₁, h₂, h⟩
      exact ⟨h₁, h₂, (E2_27_reframe_iff cM.μ F h₁ h₂ cM.μ).2 h⟩
  refine (cM.isCollage cM.i0 cM.i1 cM.μ).unique ?_ ?_
  · refine (key _).2 ⟨?_, ?_, ?_⟩
    · rw [← Category.assoc, E2_27_e_i0]; rfl
    · rw [← Category.assoc, E2_27_e_i1]; rfl
    · intro a b m
      have hx : (E2_27_eMap cM).toFunctor.obj (cM.i0.toFunctor.obj a) = Sum.inl a :=
        Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i0 cM)) a
      have hy : (E2_27_eMap cM).toFunctor.obj (cM.i1.toFunctor.obj b) = Sum.inr b :=
        Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i1 cM)) b
      exact (E2_27_map_heq (E2_27_dMap cM).toFunctor hx hy (E2_27_e_mu cM a b m).symm).symm
  · refine (key _).2 ⟨?_, ?_, fun a b m => HEq.rfl⟩
    · exact Category.comp_id _
    · exact Category.comp_id _


theorem E2_27_e_isEquiv : (E2_27_eMap cM).toFunctor.IsEquivalence :=
  (Cat.equivOfIso (⟨E2_27_eMap cM, E2_27_dMap cM, E2_27_ed cM, E2_27_de cM⟩ :
    cM.X ≅ E2_27_collCat M)).isEquivalence_functor

/-- Hom-sets of `M̃` from `inl a` to `inr b` are `M(a,b)`. -/
theorem E2_27_coll_lr {a : A} {b : B} {x x' : E2_27_Coll M} (hx : x = Sum.inl a)
    (hx' : x' = Sum.inr b) (z : x ⟶ x') : ∃ m : (M.obj (op a)).obj b, HEq z m := by
  subst hx hx'; exact ⟨z, HEq.rfl⟩

theorem E2_27_coll_rl {a : A} {b : B} {x x' : E2_27_Coll M} (hx : x = Sum.inr b)
    (hx' : x' = Sum.inl a) (z : x ⟶ x') : False := by
  subst hx hx'; exact PEmpty.elim z

theorem E2_27_cart_i0 : IsCartesian (hU cM.i0) := by
  have := E2_27_e_isEquiv cM
  have hF : (cM.i0.toFunctor ⋙ (E2_27_eMap cM).toFunctor) = E2_27_inlF M :=
    congrArg Cat.Hom.toFunctor (E2_27_e_i0 cM)
  have : (cM.i0.toFunctor ⋙ (E2_27_eMap cM).toFunctor).Faithful := by
    rw [hF]; exact ⟨fun h => h⟩
  have : (cM.i0.toFunctor ⋙ (E2_27_eMap cM).toFunctor).Full := by
    rw [hF]; exact ⟨fun f => ⟨f, rfl⟩⟩
  have : cM.i0.toFunctor.Faithful := Functor.Faithful.of_comp cM.i0.toFunctor (E2_27_eMap cM).toFunctor
  have : cM.i0.toFunctor.Full := Functor.Full.of_comp_faithful (F := cM.i0.toFunctor) (G := (E2_27_eMap cM).toFunctor)
  apply E2_27_isCartesian_of_bijective
  intro a a'
  exact ⟨cM.i0.toFunctor.map_injective, cM.i0.toFunctor.map_surjective⟩

theorem E2_27_cart_i1 : IsCartesian (hU cM.i1) := by
  have := E2_27_e_isEquiv cM
  have hF : (cM.i1.toFunctor ⋙ (E2_27_eMap cM).toFunctor) = E2_27_inrF M :=
    congrArg Cat.Hom.toFunctor (E2_27_e_i1 cM)
  have : (cM.i1.toFunctor ⋙ (E2_27_eMap cM).toFunctor).Faithful := by
    rw [hF]; exact ⟨fun h => h⟩
  have : (cM.i1.toFunctor ⋙ (E2_27_eMap cM).toFunctor).Full := by
    rw [hF]; exact ⟨fun f => ⟨f, rfl⟩⟩
  have : cM.i1.toFunctor.Faithful := Functor.Faithful.of_comp cM.i1.toFunctor (E2_27_eMap cM).toFunctor
  have : cM.i1.toFunctor.Full := Functor.Full.of_comp_faithful (F := cM.i1.toFunctor) (G := (E2_27_eMap cM).toFunctor)
  apply E2_27_isCartesian_of_bijective
  intro a a'
  exact ⟨cM.i1.toFunctor.map_injective, cM.i1.toFunctor.map_surjective⟩


theorem E2_27_cart_mu : IsCartesian cM.μ := by
  have heq1 := E2_27_e_isEquiv cM
  apply E2_27_isCartesian_of_bijective
  intro a b
  constructor
  · intro m m' h
    have h1 := E2_27_e_mu cM a b m
    have h2 := E2_27_e_mu cM a b m'
    rw [h] at h1
    exact eq_of_heq (h1.trans h2.symm)
  · intro y
    have hx : (E2_27_eMap cM).toFunctor.obj (cM.i0.toFunctor.obj a) = Sum.inl a :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i0 cM)) a
    have hy : (E2_27_eMap cM).toFunctor.obj (cM.i1.toFunctor.obj b) = Sum.inr b :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i1 cM)) b
    obtain ⟨m, hm⟩ := E2_27_coll_lr hx hy ((E2_27_eMap cM).toFunctor.map y)
    refine ⟨m, ?_⟩
    apply (E2_27_eMap cM).toFunctor.map_injective
    exact eq_of_heq ((E2_27_e_mu cM a b m).symm.trans hm.symm)

theorem E2_27_cart_zero (hz : HasLocalInitial.{u} Cat.{u, u} ProfH.{u}) :
    IsCartesian (cM.E2_23_zcell hz) := by
  have heq1 := E2_27_e_isEquiv cM
  apply E2_27_isCartesian_of_bijective
  intro b a
  have h1 := E2_27_zero_empty hz B A b a
  have h2 : IsEmpty (cM.i1.toFunctor.obj b ⟶ cM.i0.toFunctor.obj a) := ⟨fun y => by
    have hx : (E2_27_eMap cM).toFunctor.obj (cM.i1.toFunctor.obj b) = Sum.inr b :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i1 cM)) b
    have hy : (E2_27_eMap cM).toFunctor.obj (cM.i0.toFunctor.obj a) = Sum.inl a :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i0 cM)) a
    exact E2_27_coll_rl hx hy ((E2_27_eMap cM).toFunctor.map y)⟩
  exact ⟨fun x => h1.elim x, fun y => h2.elim y⟩

end Cond2

section Cond3p

open CategoryTheory Bicategory Limits AlgDB.Double AlgDB.Paper Opposite PseudoDoubleCat



variable {A X : Cat.{u, u}} {f : A ⟶ X}

theorem E2_27_comp_vert (cf : Companion f) (a a' : A) (g : a ⟶ a') :
    (cf.p₁.app (op a)).app (f.toFunctor.obj a') ((cf.p₂.app (op a)).app a' g) = f.toFunctor.map g := by
  have h := congrArg (fun θ => ((θ.app (op a)).app a') g) cf.vert
  exact h

theorem E2_27_conj_vert (cj : Conjoint f) (a a' : A) (g : a ⟶ a') :
    (cj.q₂.app (op (f.toFunctor.obj a))).app a' ((cj.q₁.app (op a)).app a' g) = f.toFunctor.map g := by
  have h := congrArg (fun θ => ((θ.app (op a)).app a') g) cj.vert
  exact h

theorem E2_27_comp_inj (cf : Companion f) (a : A) (y : X)
    (m : (cf.hat.obj (op a)).obj y) :
    (cf.hat.obj (op a)).map ((cf.p₁.app (op a)).app y m) ((cf.p₂.app (op a)).app a (𝟙 a)) = m := by
  have h := congrArg (fun θ => ((θ.app (op a)).app y) (tmk (homProf A) cf.hat a y a (𝟙 a) m)) cf.horiz
  dsimp only at h
  have h1 : (((hcomp cf.p₂ cf.p₁).app (op a)).app y) (tmk (homProf A) cf.hat a y a (𝟙 a) m) =
      tmk cf.hat (homProf X) a y (f.toFunctor.obj a) ((cf.p₂.app (op a)).app a (𝟙 a)) ((cf.p₁.app (op a)).app y m) :=
    phcomp_tmk cf.p₂ cf.p₁ a y a (𝟙 a) m
  have h2 : (((globular.symm ((λ_ cf.hat).hom ≫ (ρ_ cf.hat).inv)).app (op a)).app y)
      (tmk (homProf A) cf.hat a y a (𝟙 a) m) = (((ρ_ cf.hat).inv.app (op a)).app y) m := by
    show (((ρ_ cf.hat).inv.app (op a)).app y) ((((λ_ cf.hat).hom.app (op a)).app y) _) = _
    have := profLeftUnitor_hom_tmk cf.hat a y a (𝟙 a) m
    erw [this]
    simp
  rw [h1, h2] at h
  have h3 := congrArg (fun z => (((ρ_ cf.hat).hom.app (op a)).app y) z) h
  dsimp only at h3
  have h4 := profRightUnitor_hom_tmk cf.hat a y (f.toFunctor.obj a) ((cf.p₂.app (op a)).app a (𝟙 a)) ((cf.p₁.app (op a)).app y m)
  have h5 : (((ρ_ cf.hat).hom.app (op a)).app y) ((((ρ_ cf.hat).inv.app (op a)).app y) m) = m := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (Iso.inv_hom_id (ρ_ cf.hat)) (op a)) y) m
    exact e
  erw [h4] at h3
  exact h3.trans h5

theorem E2_27_comp_bij (cf : Companion f) (a : A) (y : X) :
    Function.Bijective ((cf.p₁.app (op a)).app y) := by
  constructor
  · intro m m' h
    rw [← E2_27_comp_inj cf a y m, ← E2_27_comp_inj cf a y m']
    exact congrArg (fun k => (cf.hat.obj (op a)).map k ((cf.p₂.app (op a)).app a (𝟙 a))) h
  · intro k
    refine ⟨(cf.hat.obj (op a)).map (show f.toFunctor.obj a ⟶ y from k) ((cf.p₂.app (op a)).app a (𝟙 a)), ?_⟩
    have h1 := E2_27_θ_natB cf.p₁ (show f.toFunctor.obj a ⟶ y from k) ((cf.p₂.app (op a)).app a (𝟙 a))
    have h2 := E2_27_comp_vert cf a a (𝟙 a)
    refine h1.trans ?_
    erw [h2]
    simp
    first | exact Category.id_comp k | exact Category.comp_id k

theorem E2_27_conj_inj (cj : Conjoint f) (x : X) (a : A)
    (n : (cj.check.obj (op x)).obj a) :
    (cj.check.map ((cj.q₂.app (op x)).app a n).op).app a ((cj.q₁.app (op a)).app a (𝟙 a)) = n := by
  have h := congrArg (fun θ => ((θ.app (op x)).app a) (tmk cj.check (homProf A) x a a n (𝟙 a))) cj.horiz
  dsimp only at h
  have h1 : (((hcomp cj.q₂ cj.q₁).app (op x)).app a) (tmk cj.check (homProf A) x a a n (𝟙 a)) =
      tmk (homProf X) cj.check x a (f.toFunctor.obj a) ((cj.q₂.app (op x)).app a n) ((cj.q₁.app (op a)).app a (𝟙 a)) :=
    phcomp_tmk cj.q₂ cj.q₁ x a a n (𝟙 a)
  have h2 : (((globular.symm ((ρ_ cj.check).hom ≫ (λ_ cj.check).inv)).app (op x)).app a)
      (tmk cj.check (homProf A) x a a n (𝟙 a)) = (((λ_ cj.check).inv.app (op x)).app a) n := by
    show (((λ_ cj.check).inv.app (op x)).app a) ((((ρ_ cj.check).hom.app (op x)).app a) _) = _
    have := profRightUnitor_hom_tmk cj.check x a a n (𝟙 a)
    erw [this]
    simp
  rw [h1, h2] at h
  have h3 := congrArg (fun z => (((λ_ cj.check).hom.app (op x)).app a) z) h
  dsimp only at h3
  have h4 := profLeftUnitor_hom_tmk cj.check x a (f.toFunctor.obj a) ((cj.q₂.app (op x)).app a n) ((cj.q₁.app (op a)).app a (𝟙 a))
  have h5 : (((λ_ cj.check).hom.app (op x)).app a) ((((λ_ cj.check).inv.app (op x)).app a) n) = n := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (Iso.inv_hom_id (λ_ cj.check)) (op x)) a) n
    exact e
  erw [h4] at h3
  exact h3.trans h5

theorem E2_27_conj_bij (cj : Conjoint f) (x : X) (a : A) :
    Function.Bijective ((cj.q₂.app (op x)).app a) := by
  constructor
  · intro n n' h
    rw [← E2_27_conj_inj cj x a n, ← E2_27_conj_inj cj x a n']
    exact congrArg (fun k => (cj.check.map k.op).app a ((cj.q₁.app (op a)).app a (𝟙 a))) h
  · intro k
    refine ⟨(cj.check.map (show x ⟶ f.toFunctor.obj a from k).op).app a ((cj.q₁.app (op a)).app a (𝟙 a)), ?_⟩
    have h1 := E2_27_θ_natA cj.q₂ (show x ⟶ f.toFunctor.obj a from k) (d := a) ((cj.q₁.app (op a)).app a (𝟙 a))
    have h2 := E2_27_conj_vert cj a a (𝟙 a)
    refine h1.trans ?_
    erw [h2]
    simp
    first | exact Category.id_comp k | exact Category.comp_id k


theorem E2_27_eps_tmk (cf : Companion f) (cj : Conjoint f) (x y : X) (a : A)
    (n : (cj.check.obj (op x)).obj a) (m : (cf.hat.obj (op a)).obj y) :
    ((adjCounit cf cj).app (op x)).app y (tmk cj.check cf.hat x y a n m) =
      (show x ⟶ f.toFunctor.obj a from (cj.q₂.app (op x)).app a n) ≫
        (show f.toFunctor.obj a ⟶ y from (cf.p₁.app (op a)).app y m) := by
  unfold adjCounit
  show (((λ_ (𝟙 (ob X))).hom.app (op x)).app y)
    ((((hcomp cj.q₂ cf.p₁).app (op x)).app y) (tmk cj.check cf.hat x y a n m)) = _
  have h1 : (((hcomp cj.q₂ cf.p₁).app (op x)).app y) (tmk cj.check cf.hat x y a n m) =
      tmk (homProf X) (homProf X) x y (f.toFunctor.obj a) ((cj.q₂.app (op x)).app a n) ((cf.p₁.app (op a)).app y m) :=
    phcomp_tmk cj.q₂ cf.p₁ x y a n m
  rw [h1]
  exact profLeftUnitor_hom_tmk (homProf X) x y _ _ _



noncomputable def E2_27_nAt (cj : Conjoint f) (x : X) (a : A) (k : x ⟶ f.toFunctor.obj a) :
    (cj.check.obj (op x)).obj a :=
  (Equiv.ofBijective _ (E2_27_conj_bij cj x a)).symm k

theorem E2_27_q₂_nAt (cj : Conjoint f) (x : X) (a : A) (k : x ⟶ f.toFunctor.obj a) :
    (cj.q₂.app (op x)).app a (E2_27_nAt cj x a k) = k :=
  (Equiv.ofBijective _ (E2_27_conj_bij cj x a)).apply_symm_apply k

noncomputable def E2_27_mAt (cf : Companion f) (a : A) (y : X) (k : f.toFunctor.obj a ⟶ y) :
    (cf.hat.obj (op a)).obj y :=
  (Equiv.ofBijective _ (E2_27_comp_bij cf a y)).symm k

theorem E2_27_p₁_mAt (cf : Companion f) (a : A) (y : X) (k : f.toFunctor.obj a ⟶ y) :
    (cf.p₁.app (op a)).app y (E2_27_mAt cf a y k) = k :=
  (Equiv.ofBijective _ (E2_27_comp_bij cf a y)).apply_symm_apply k

/-- Naturality of `q₂` in the `A`-variable. -/
theorem E2_27_q₂_natA (cj : Conjoint f) (x : X) {a a' : A} (h : a ⟶ a')
    (n : (cj.check.obj (op x)).obj a) :
    (cj.q₂.app (op x)).app a' ((cj.check.obj (op x)).map h n) =
      (show x ⟶ f.toFunctor.obj a from (cj.q₂.app (op x)).app a n) ≫ f.toFunctor.map h :=
  E2_27_θ_natB cj.q₂ h n

/-- Naturality of `p₁` in the `X`-variable. -/
theorem E2_27_p₁_natY (cf : Companion f) (a : A) {y y' : X} (k : y ⟶ y')
    (m : (cf.hat.obj (op a)).obj y) :
    (cf.p₁.app (op a)).app y' ((cf.hat.obj (op a)).map k m) =
      (show f.toFunctor.obj a ⟶ y from (cf.p₁.app (op a)).app y m) ≫ k :=
  E2_27_θ_natB cf.p₁ k m

/-- Naturality of `p₁` in the `A`-variable. -/
theorem E2_27_p₁_natA (cf : Companion f) {a a' : A} (h : a ⟶ a') (y : X)
    (m : (cf.hat.obj (op a')).obj y) :
    (cf.p₁.app (op a)).app y ((cf.hat.map h.op).app y m) =
      f.toFunctor.map h ≫ (show f.toFunctor.obj a' ⟶ y from (cf.p₁.app (op a')).app y m) :=
  E2_27_θ_natA cf.p₁ h m

/-- Naturality of `q₂` in the `X`-variable. -/
theorem E2_27_q₂_natX (cj : Conjoint f) {x x' : X} (k : x ⟶ x') (a : A)
    (n : (cj.check.obj (op x')).obj a) :
    (cj.q₂.app (op x)).app a ((cj.check.map k.op).app a n) =
      k ≫ (show x' ⟶ f.toFunctor.obj a from (cj.q₂.app (op x')).app a n) :=
  E2_27_θ_natA cj.q₂ k n

section Elem
variable (cf : Companion f) (cj : Conjoint f)

/-- Every element of `P(x,z)` with `x ≅ f a₀` is `[n₀, m']`. -/
theorem E2_27_form_left (hf : f.toFunctor.Full) (x : X) (a0 : A) (φ : x ≅ f.toFunctor.obj a0)
    (z : X) (p : ((tensor cj.check cf.hat).obj (op x)).obj z) :
    ∃ m', p = tmk cj.check cf.hat x z a0 (E2_27_nAt cj x a0 φ.hom) m' := by
  obtain ⟨a, n, m, rfl⟩ := tmk_surj cj.check cf.hat x z p
  obtain ⟨h, hh⟩ := hf.map_surjective (φ.inv ≫ (cj.q₂.app (op x)).app a n)
  have hn : n = (cj.check.obj (op x)).map h (E2_27_nAt cj x a0 φ.hom) := by
    apply (E2_27_conj_bij cj x a).1
    rw [E2_27_q₂_natA, E2_27_q₂_nAt, hh]
    exact (Iso.hom_inv_id_assoc φ _).symm
  refine ⟨(cf.hat.map h.op).app z m, ?_⟩
  rw [hn, tmk_dinat]

end Elem


section Elem2
variable (cf : Companion f) (cj : Conjoint f)

/-- Every element of `P(x,y)` with `y ≅ f b₀` is `[n', m₀]`. -/
theorem E2_27_form_right (hf : f.toFunctor.Full) (y : X) (b0 : A) (ψ : y ≅ f.toFunctor.obj b0)
    (x : X) (p : ((tensor cj.check cf.hat).obj (op x)).obj y) :
    ∃ n', p = tmk cj.check cf.hat x y b0 n' (E2_27_mAt cf b0 y ψ.inv) := by
  obtain ⟨b, n, m, rfl⟩ := tmk_surj cj.check cf.hat x y p
  obtain ⟨h, hh⟩ := hf.map_surjective ((cf.p₁.app (op b)).app y m ≫ ψ.hom)
  have hm : m = (cf.hat.map h.op).app y (E2_27_mAt cf b0 y ψ.inv) := by
    apply (E2_27_comp_bij cf b y).1
    rw [E2_27_p₁_natA, E2_27_p₁_mAt, hh]
    have e : ∀ k : f.toFunctor.obj b ⟶ y, k = (k ≫ ψ.hom) ≫ ψ.inv := fun k => by simp
    exact e _
  refine ⟨(cj.check.obj (op x)).map h n, ?_⟩
  rw [hm]
  exact (tmk_dinat cj.check cf.hat x y h n _).symm

theorem E2_27_eps_bij_left (hf : f.toFunctor.Full) (x : X) (a0 : A) (φ : x ≅ f.toFunctor.obj a0)
    (z : X) : Function.Bijective (((adjCounit cf cj).app (op x)).app z) := by
  constructor
  · intro p p' hpp
    obtain ⟨m, rfl⟩ := E2_27_form_left cf cj hf x a0 φ z p
    obtain ⟨m', rfl⟩ := E2_27_form_left cf cj hf x a0 φ z p'
    rw [E2_27_eps_tmk, E2_27_eps_tmk, E2_27_q₂_nAt] at hpp
    have := (cancel_epi φ.hom).1 (show φ.hom ≫ ((cf.p₁.app (op a0)).app z m : f.toFunctor.obj a0 ⟶ z) =
      φ.hom ≫ ((cf.p₁.app (op a0)).app z m' : f.toFunctor.obj a0 ⟶ z) from hpp)
    rw [(E2_27_comp_bij cf a0 z).1 this]
  · intro (g : x ⟶ z)
    refine ⟨tmk cj.check cf.hat x z a0 (E2_27_nAt cj x a0 φ.hom)
      (E2_27_mAt cf a0 z (φ.inv ≫ g)), ?_⟩
    rw [E2_27_eps_tmk, E2_27_q₂_nAt, E2_27_p₁_mAt]
    simp
    rfl

theorem E2_27_eps_bij_right (hf : f.toFunctor.Full) (y : X) (b0 : A) (ψ : y ≅ f.toFunctor.obj b0)
    (x : X) : Function.Bijective (((adjCounit cf cj).app (op x)).app y) := by
  constructor
  · intro p p' hpp
    obtain ⟨n, rfl⟩ := E2_27_form_right cf cj hf y b0 ψ x p
    obtain ⟨n', rfl⟩ := E2_27_form_right cf cj hf y b0 ψ x p'
    rw [E2_27_eps_tmk, E2_27_eps_tmk, E2_27_p₁_mAt] at hpp
    have := (cancel_mono ψ.inv).1 (show ((cj.q₂.app (op x)).app b0 n : x ⟶ f.toFunctor.obj b0) ≫ ψ.inv =
      ((cj.q₂.app (op x)).app b0 n' : x ⟶ f.toFunctor.obj b0) ≫ ψ.inv from hpp)
    rw [(E2_27_conj_bij cj x b0).1 this]
  · intro (g : x ⟶ y)
    refine ⟨tmk cj.check cf.hat x y b0 (E2_27_nAt cj x b0 (g ≫ ψ.hom))
      (E2_27_mAt cf b0 y ψ.inv), ?_⟩
    rw [E2_27_eps_tmk, E2_27_q₂_nAt, E2_27_p₁_mAt]
    simp
    rfl

theorem E2_27_P_empty {x : X} (h : ∀ a, IsEmpty (x ⟶ f.toFunctor.obj a)) (z : X) :
    IsEmpty (((tensor cj.check cf.hat).obj (op x)).obj z) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨a, n, m, rfl⟩ := tmk_surj cj.check cf.hat x z p
  exact (h a).false (show x ⟶ f.toFunctor.obj a from (cj.q₂.app (op x)).app a n)

theorem E2_27_Q_empty {y : X} (h : ∀ a, IsEmpty (f.toFunctor.obj a ⟶ y)) (x : X) :
    IsEmpty (((tensor cj.check cf.hat).obj (op x)).obj y) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨a, n, m, rfl⟩ := tmk_surj cj.check cf.hat x y p
  exact (h a).false (show f.toFunctor.obj a ⟶ y from (cf.p₁.app (op a)).app y m)

end Elem2



theorem E2_27_isPushout_of_eval {K E : Type*} [Category K] [Category E] {Z X Y P : K ⥤ E}
    {f : Z ⟶ X} {g : Z ⟶ Y} {h : X ⟶ P} {i : Y ⟶ P} (w : f ≫ h = g ≫ i)
    (H : ∀ k, IsPushout (f.app k) (g.app k) (h.app k) (i.app k)) : IsPushout f g h i := by
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk _ (fun s => ?_) ?_ ?_ ?_
  · refine
      { app := fun k => (H k).desc (s.inl.app k) (s.inr.app k)
          (by simpa using congrArg (fun t => t.app k) s.condition)
        naturality := ?_ }
    intro k k' u
    apply (H k).hom_ext
    · simp
      have := h.naturality u
      rw [← Category.assoc, ← this, Category.assoc, (H k').inl_desc]
      exact s.inl.naturality u
    · simp
      have := i.naturality u
      rw [← Category.assoc, ← this, Category.assoc, (H k').inr_desc]
      exact s.inr.naturality u
  · intro s; ext k; simp
  · intro s; ext k; simp
  · intro s m h1 h2; ext k; apply (H k).hom_ext <;> simp [← h1, ← h2]



theorem E2_27_top_tmk {P Q : ob X ⟶ ob X} (ε : P ⟶ 𝟙 (ob X)) (x y z : X)
    (p : (P.obj (op x)).obj z) (q : (Q.obj (op z)).obj y) :
    ((((ε ▷ Q) ≫ (λ_ Q).hom).app (op x)).app y) (tmk P Q x y z p q) =
      (Q.map (show x ⟶ z from (ε.app (op x)).app z p).op).app y q := by
  show (((λ_ Q).hom.app (op x)).app y) ((((wr ε Q).app (op x)).app y) (tmk P Q x y z p q)) = _
  rw [wr_tmk]
  exact profLeftUnitor_hom_tmk Q x y z _ q

section Elem3
variable (cf : Companion f) (cj : Conjoint f)

theorem E2_27_form_PQ (hf : f.toFunctor.Full) (x : X) (a0 : A) (φ : x ≅ f.toFunctor.obj a0)
    (Q : Prof.{u} X X) (y : X)
    (t : ((tensor (tensor cj.check cf.hat) Q).obj (op x)).obj y) :
    ∃ q, t = tmk (tensor cj.check cf.hat) Q x y x
      (tmk cj.check cf.hat x x a0 (E2_27_nAt cj x a0 φ.hom) (E2_27_mAt cf a0 x φ.inv)) q := by
  obtain ⟨z, p, q, rfl⟩ := tmk_surj (tensor cj.check cf.hat) Q x y t
  obtain ⟨m', rfl⟩ := E2_27_form_left cf cj hf x a0 φ z p
  let g : x ⟶ z := φ.hom ≫ (show f.toFunctor.obj a0 ⟶ z from (cf.p₁.app (op a0)).app z m')
  have hg : (cf.hat.obj (op a0)).map g (E2_27_mAt cf a0 x φ.inv) = m' := by
    apply (E2_27_comp_bij cf a0 z).1
    rw [E2_27_p₁_natY, E2_27_p₁_mAt]
    exact Iso.inv_hom_id_assoc φ (show f.toFunctor.obj a0 ⟶ z from (cf.p₁.app (op a0)).app z m')
  have hp : tmk cj.check cf.hat x z a0 (E2_27_nAt cj x a0 φ.hom) m' =
      ((tensor cj.check cf.hat).obj (op x)).map g
        (tmk cj.check cf.hat x x a0 (E2_27_nAt cj x a0 φ.hom) (E2_27_mAt cf a0 x φ.inv)) := by
    rw [tmk_mapR, hg]
  refine ⟨(Q.map g.op).app y q, ?_⟩
  rw [hp]
  exact tmk_dinat (tensor cj.check cf.hat) Q x y g _ q

theorem E2_27_top_bij (hf : f.toFunctor.Full) (x : X) (a0 : A) (φ : x ≅ f.toFunctor.obj a0)
    (Q : ob X ⟶ ob X) (y : X) :
    Function.Bijective ((((adjCounit cf cj ▷ Q) ≫ (λ_ Q).hom).app (op x)).app y) := by
  let p0 := tmk cj.check cf.hat x x a0 (E2_27_nAt cj x a0 φ.hom) (E2_27_mAt cf a0 x φ.inv)
  have hp0 : ((adjCounit cf cj).app (op x)).app x p0 = 𝟙 x := by
    rw [E2_27_eps_tmk, E2_27_q₂_nAt, E2_27_p₁_mAt]
    simp
    rfl
  have key : ∀ q : (Q.obj (op x)).obj y,
      ((((adjCounit cf cj ▷ Q) ≫ (λ_ Q).hom).app (op x)).app y)
        (tmk (tensor cj.check cf.hat) Q x y x p0 q) = q := by
    intro q
    refine (E2_27_top_tmk (adjCounit cf cj) x y x p0 q).trans ?_
    rw [hp0]
    simp
  constructor
  · intro t t' htt
    obtain ⟨q, rfl⟩ := E2_27_form_PQ cf cj hf x a0 φ Q y t
    obtain ⟨q', rfl⟩ := E2_27_form_PQ cf cj hf x a0 φ Q y t'
    rw [key, key] at htt
    rw [htt]
  · intro q
    exact ⟨tmk (tensor cj.check cf.hat) Q x y x p0 q, key q⟩

end Elem3


section Main
variable {A B : Cat.{u, u}} {M : Prof.{u} A B} (cM : ChosenCollage (A₀ := A) (A₁ := B) M)

theorem E2_27_i0_full : cM.i0.toFunctor.Full := by
  have := E2_27_e_isEquiv cM
  have hF : (cM.i0.toFunctor ⋙ (E2_27_eMap cM).toFunctor) = E2_27_inlF M :=
    congrArg Cat.Hom.toFunctor (E2_27_e_i0 cM)
  have : (cM.i0.toFunctor ⋙ (E2_27_eMap cM).toFunctor).Full := by
    rw [hF]; exact ⟨fun f => ⟨f, rfl⟩⟩
  exact Functor.Full.of_comp_faithful (F := cM.i0.toFunctor) (G := (E2_27_eMap cM).toFunctor)

theorem E2_27_i1_full : cM.i1.toFunctor.Full := by
  have := E2_27_e_isEquiv cM
  have hF : (cM.i1.toFunctor ⋙ (E2_27_eMap cM).toFunctor) = E2_27_inrF M :=
    congrArg Cat.Hom.toFunctor (E2_27_e_i1 cM)
  have : (cM.i1.toFunctor ⋙ (E2_27_eMap cM).toFunctor).Full := by
    rw [hF]; exact ⟨fun f => ⟨f, rfl⟩⟩
  exact Functor.Full.of_comp_faithful (F := cM.i1.toFunctor) (G := (E2_27_eMap cM).toFunctor)

theorem E2_27_rl_empty (b : B) (a : A) : IsEmpty (cM.i1.toFunctor.obj b ⟶ cM.i0.toFunctor.obj a) :=
  ⟨fun y => by
    have hx : (E2_27_eMap cM).toFunctor.obj (cM.i1.toFunctor.obj b) = Sum.inr b :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i1 cM)) b
    have hy : (E2_27_eMap cM).toFunctor.obj (cM.i0.toFunctor.obj a) = Sum.inl a :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i0 cM)) a
    exact E2_27_coll_rl hx hy ((E2_27_eMap cM).toFunctor.map y)⟩

theorem E2_27_obj_cases (x : cM.X) :
    (∃ a : A, Nonempty (x ≅ cM.i0.toFunctor.obj a)) ∨ ∃ b : B, Nonempty (x ≅ cM.i1.toFunctor.obj b) := by
  have := E2_27_e_isEquiv cM
  have h0 : ∀ a : A, (E2_27_eMap cM).toFunctor.obj (cM.i0.toFunctor.obj a) = Sum.inl a := fun a =>
    Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i0 cM)) a
  have h1 : ∀ b : B, (E2_27_eMap cM).toFunctor.obj (cM.i1.toFunctor.obj b) = Sum.inr b := fun b =>
    Functor.congr_obj (congrArg Cat.Hom.toFunctor (E2_27_e_i1 cM)) b
  rcases hx : (E2_27_eMap cM).toFunctor.obj x with a | b
  · left
    refine ⟨a, ⟨(E2_27_eMap cM).toFunctor.preimageIso (eqToIso (hx.trans (h0 a).symm))⟩⟩
  · right
    refine ⟨b, ⟨(E2_27_eMap cM).toFunctor.preimageIso (eqToIso (hx.trans (h1 b).symm))⟩⟩

theorem E2_27_c3_w : ((adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) ≫ (λ_ (cM.j1.check ≫ cM.c1.hat)).hom) ≫
      adjCounit cM.c1 cM.j1 =
    (((cM.j0.check ≫ cM.c0.hat) ◁ adjCounit cM.c1 cM.j1) ≫ (ρ_ (cM.j0.check ≫ cM.c0.hat)).hom) ≫
      adjCounit cM.c0 cM.j0 := by
  rw [Category.assoc, Category.assoc, ← Bicategory.leftUnitor_naturality, ← Bicategory.rightUnitor_naturality]
  rw [← Category.assoc, ← Category.assoc, Bicategory.whisker_exchange]
  simp


theorem E2_27_iso_of_empty {α β : Type u} [IsEmpty α] [IsEmpty β] (f : α ⟶ β) : IsIso f :=
  (isIso_iff_bijective f).2 ⟨fun a => isEmptyElim a, fun b => isEmptyElim b⟩

theorem E2_27_c3_pt (x y : cM.X) :
    IsPushout
      ((((adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) ≫ (λ_ (cM.j1.check ≫ cM.c1.hat)).hom).app (op x)).app y)
      (((((cM.j0.check ≫ cM.c0.hat) ◁ adjCounit cM.c1 cM.j1) ≫ (ρ_ (cM.j0.check ≫ cM.c0.hat)).hom).app (op x)).app y)
      (((adjCounit cM.c1 cM.j1).app (op x)).app y)
      (((adjCounit cM.c0 cM.j0).app (op x)).app y) := by
  have hw := E2_27_c3_w cM
  have sq : CommSq
      ((((adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) ≫ (λ_ (cM.j1.check ≫ cM.c1.hat)).hom).app (op x)).app y)
      (((((cM.j0.check ≫ cM.c0.hat) ◁ adjCounit cM.c1 cM.j1) ≫ (ρ_ (cM.j0.check ≫ cM.c0.hat)).hom).app (op x)).app y)
      (((adjCounit cM.c1 cM.j1).app (op x)).app y)
      (((adjCounit cM.c0 cM.j0).app (op x)).app y) :=
    ⟨by
      have := congrArg (fun t => (t.app (op x)).app y) hw
      exact this⟩
  have f0 := E2_27_i0_full cM
  have f1 := E2_27_i1_full cM
  rcases E2_27_obj_cases cM x with ⟨a0, ⟨φ⟩⟩ | ⟨b0, ⟨φ⟩⟩
  · have h1 := E2_27_top_bij cM.c0 cM.j0 f0 x a0 φ (cM.j1.check ≫ cM.c1.hat) y
    have h2 := E2_27_eps_bij_left cM.c0 cM.j0 f0 x a0 φ y
    haveI : IsIso ((((adjCounit cM.c0 cM.j0 ▷ (cM.j1.check ≫ cM.c1.hat)) ≫ (λ_ (cM.j1.check ≫ cM.c1.hat)).hom).app (op x)).app y) :=
      (isIso_iff_bijective _).2 h1
    haveI : IsIso (((adjCounit cM.c0 cM.j0).app (op x)).app y) := (isIso_iff_bijective _).2 h2
    exact IsPushout.of_horiz_isIso sq
  · have hP : ∀ z, IsEmpty (((cM.j0.check ≫ cM.c0.hat).obj (op x)).obj z) := fun z =>
      E2_27_P_empty cM.c0 cM.j0 (fun a => ⟨fun k =>
        (E2_27_rl_empty cM b0 a).false (φ.inv ≫ k)⟩) z
    have hZ : IsEmpty ((((cM.j0.check ≫ cM.c0.hat) ≫ (cM.j1.check ≫ cM.c1.hat)).obj (op x)).obj y) := by
      refine ⟨fun t => ?_⟩
      obtain ⟨z, p, q, rfl⟩ := tmk_surj (cM.j0.check ≫ cM.c0.hat) (cM.j1.check ≫ cM.c1.hat) x y t
      exact (hP z).false p
    haveI := hP y
    haveI := hZ
    haveI : IsIso ((((cM.j0.check ≫ cM.c0.hat) ◁ adjCounit cM.c1 cM.j1 ≫ (ρ_ (cM.j0.check ≫ cM.c0.hat)).hom).app (op x)).app y) :=
      E2_27_iso_of_empty _
    haveI : IsIso (((adjCounit cM.c1 cM.j1).app (op x)).app y) := by
      rcases E2_27_obj_cases cM y with ⟨a0, ⟨ψ⟩⟩ | ⟨b1, ⟨ψ⟩⟩
      · haveI : IsEmpty (((cM.j1.check ≫ cM.c1.hat).obj (op x)).obj y) :=
          E2_27_Q_empty cM.c1 cM.j1 (fun b => ⟨fun k => (E2_27_rl_empty cM b a0).false (k ≫ ψ.hom)⟩) x
        haveI : IsEmpty (((𝟙 (ob cM.X) : ob cM.X ⟶ ob cM.X).obj (op x)).obj y) :=
          (show IsEmpty (x ⟶ y) from ⟨fun k => (E2_27_rl_empty cM b0 a0).false (φ.inv ≫ k ≫ ψ.hom)⟩)
        exact E2_27_iso_of_empty _
      · exact (isIso_iff_bijective _).2 (E2_27_eps_bij_right cM.c1 cM.j1 f1 y b1 ψ x)
    exact IsPushout.of_vert_isIso sq


/-- ℙrof satisfies condition 3' of Proposition 2.25: the square (17) is a pushout in
`H(ℙrof)(M̃, M̃)`, checked pointwise in `[M̃^op × M̃, Set]`, for every proarrow and every chosen
collage. -/
theorem E2_27_cond3' : Cond3'.{u} Cat.{u, u} ProfH.{u} := by
  intro A₀ A₁ M cM
  refine E2_27_isPushout_of_eval (K := (cM.X)ᵒᵖ) (E := (cM.X ⥤ Type u)) (E2_27_c3_w cM) ?_
  intro k
  refine E2_27_isPushout_of_eval (K := cM.X) (E := Type u) ?_ ?_
  · exact congrArg (fun t => t.app k) (E2_27_c3_w cM)
  · intro y
    exact E2_27_c3_pt cM k.unop y

end Main

end Cond3p











/-- Helper: condition 2 of Definition 2.24 for ℙrof (the four cells (15) are cartesian, by the
explicit shape of the collage, so `u_M` is invertible by Prop 2.23). -/
theorem E2_27_cond2 (hz : HasLocalInitial.{u} Cat.{u, u} ProfH.{u}) :
    Cond2.{u} Cat.{u, u} ProfH.{u} hz := by
  intro A₀ A₁ M cM
  refine ((E2_23_tfae hz cM).out 2 1 rfl rfl).1 ?_
  exact ⟨E2_27_cart_i0 cM, E2_27_cart_mu cM, E2_27_cart_zero cM hz, E2_27_cart_i1 cM⟩

/-- **Example 2.27.** The equipment ℙrof has extensive collages. -/
theorem E2_27 : HasExtensiveCollages Cat.{u, u} ProfH.{u} := by
  have hfin := E2_27_localFiniteColimits
  have hC : HasCollages Cat.{u, u} ProfH.{u} := fun M => by
    obtain ⟨X, iA, iB, μ, h, -⟩ := E2_27_normalCollages M
    exact ⟨X, iA, iB, μ, h⟩
  have h2 : Cond2.{u} Cat.{u, u} ProfH.{u} (E2_25_hasLocalInitial hfin) :=
    E2_27_cond2 _
  exact ⟨E2_12_isEquipment, hC, E2_25_hasLocalInitial hfin, fun M cM => h2 M cM,
    fun M N cM cN => (E2_25 _ _ E2_12_isEquipment hC hfin h2).2 E2_27_cond3' M N cM cN⟩

end AlgDB.Double.ProfDouble
