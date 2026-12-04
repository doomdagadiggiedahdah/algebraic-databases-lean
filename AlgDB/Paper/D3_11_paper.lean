import AlgDB.Paper.D3_10_paper
import AlgDB.Paper.D3_11
import AlgDB.Paper.LanCoyoneda
import AlgDB.Paper.S2_5
import AlgDB.Paper.S2_5_paper

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

attribute [local instance] alg_hasColimits

section Generic

variable {D D' : Type u} [SmallCategory D] [SmallCategory D']
  {A A' : Type (u + 1)} [Category.{u} A] [Category.{u} A']
  [HasColimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A']

/-- The leg `N'(d') ⟶ Λ_{N'}(K)` at an element `y ∈ K(d')`. -/
noncomputable def lanLeg (N' : D'ᵒᵖ ⥤ A') (K : D' ⥤ Type u) (d' : D') (y : K.obj d') :
    N'.obj (op d') ⟶ ((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lan.obj N').obj K :=
  ((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lanUnit.app N').app (op d') ≫
    ((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lan.obj N').map (coyonedaEquiv.symm y)

theorem lanLeg_map (N' : D'ᵒᵖ ⥤ A') (K : D' ⥤ Type u) {d₁ d₂ : D'} (k : d₁ ⟶ d₂)
    (y : K.obj d₁) : N'.map k.op ≫ lanLeg N' K d₁ y = lanLeg N' K d₂ (K.map k y) := by
  unfold lanLeg
  rw [← Category.assoc]
  have h : N'.map k.op ≫ ((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lanUnit.app N').app (op d₁) =
      ((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lanUnit.app N').app (op d₂) ≫
        ((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lan.obj N').map
          ((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).map k.op) :=
    ((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lanUnit.app N').naturality k.op
  rw [h, Category.assoc, ← Functor.map_comp]
  congr 2
  apply coyonedaEquiv.injective
  simp [coyonedaEquiv_comp]
  congr 2
  simp [coyonedaEquiv]

/-- Functoriality of `Λ` (generic): given `g : 𝒟 ⥤ 𝒟'`, `Φ : A' ⥤ A` and `β : N ⟶ N' ∘ g` in
`A`, a map `Λ_N(K ∘ g) ⟶ Φ(Λ_{N'} K)`. -/
noncomputable def lanCell (Φ : A' ⥤ A) (g : D ⥤ D') (N : Dᵒᵖ ⥤ A) (N' : D'ᵒᵖ ⥤ A')
    (β : N ⟶ g.op ⋙ N' ⋙ Φ) (K : D' ⥤ Type u) :
    ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj N).obj (g ⋙ K) ⟶
      Φ.obj (((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lan.obj N').obj K) :=
  ((LanCoyo.adj N).homEquiv (g ⋙ K) _)
    |>.symm
    { app := fun d => TypeCat.ofHom (fun y => β.app (op d) ≫ Φ.map (lanLeg N' K (g.obj d) y))
      naturality := by
        intro d d' k
        ext y
        change β.app (op d') ≫ Φ.map (lanLeg N' K (g.obj d') (K.map (g.map k) y)) =
          N.map k.op ≫ (β.app (op d) ≫ Φ.map (lanLeg N' K (g.obj d) y))
        rw [← lanLeg_map N' K (g.map k) y, Φ.map_comp, ← Category.assoc, ← Category.assoc]
        congr 1
        exact (β.naturality k.op).symm }

theorem lanLeg_nat (N' : D'ᵒᵖ ⥤ A') {K K' : D' ⥤ Type u} (κ : K ⟶ K') (d : D') (y : K.obj d) :
    lanLeg N' K d y ≫ ((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lan.obj N').map κ =
      lanLeg N' K' d (κ.app d y) := by
  unfold lanLeg
  rw [Category.assoc, ← Functor.map_comp]
  congr 2
  apply coyonedaEquiv.injective
  simp [coyonedaEquiv_comp]

/-- Naturality of `lanCell` in `K`. -/
theorem lanCell_nat (Φ : A' ⥤ A) (g : D ⥤ D') (N : Dᵒᵖ ⥤ A) (N' : D'ᵒᵖ ⥤ A')
    (β : N ⟶ g.op ⋙ N' ⋙ Φ) {K K' : D' ⥤ Type u} (κ : K ⟶ K') :
    ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj N).map (Functor.whiskerLeft g κ) ≫
        lanCell Φ g N N' β K' =
      lanCell Φ g N N' β K ≫ Φ.map (((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lan.obj N').map κ) := by
  unfold lanCell
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  ext d y
  change β.app (op d) ≫ Φ.map (lanLeg N' K' (g.obj d) (κ.app (g.obj d) y)) =
    (β.app (op d) ≫ Φ.map (lanLeg N' K (g.obj d) y)) ≫ _
  rw [Category.assoc, ← Φ.map_comp, lanLeg_nat]

/-- The adjunction `homEquiv` on legs: `(homEquiv c)_d(y) = leg_y ≫ c`. -/
theorem homEquiv_leg {N : Dᵒᵖ ⥤ A} {P : D ⥤ Type u} {B : A}
    (c : ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj N).obj P ⟶ B) (d : D) (y : P.obj d) :
    (((LanCoyo.adj N).homEquiv P B c).app d).hom y = lanLeg N P d y ≫ c := by
  have e : (((LanCoyo.adj N).homEquiv P B c).app d).hom y =
      ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).leftKanExtensionUnit N).app (op d) ≫
        ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj N).map (coyonedaEquiv.symm y) ≫ c := by
    unfold LanCoyo.adj
    simp only [Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  rw [e]
  exact (Category.assoc _ _ _).symm

/-- Legs and the adjunction: `leg_y ≫ (homEquiv.symm F) = F_d(y)`. -/
theorem leg_homEquiv_symm {N : Dᵒᵖ ⥤ A} {P : D ⥤ Type u} {B : A}
    (F : P ⟶ (LanCoyo.nerve N).obj B) (d : D) (y : P.obj d) :
    lanLeg N P d y ≫ ((LanCoyo.adj N).homEquiv P B).symm F = (F.app d).hom y := by
  rw [← homEquiv_leg]
  simp
  rfl

/-- Characterisation of `lanCell` on the legs. -/
theorem lanLeg_lanCell (Φ : A' ⥤ A) (g : D ⥤ D') (N : Dᵒᵖ ⥤ A) (N' : D'ᵒᵖ ⥤ A')
    (β : N ⟶ g.op ⋙ N' ⋙ Φ) (K : D' ⥤ Type u) (d : D) (y : (g ⋙ K).obj d) :
    lanLeg N (g ⋙ K) d y ≫ lanCell Φ g N N' β K =
      β.app (op d) ≫ Φ.map (lanLeg N' K (g.obj d) y) := by
  unfold lanCell
  rw [leg_homEquiv_symm]
  rfl

/-- Maps out of `Λ_N K` are determined by their legs. -/
theorem lan_hom_ext {N : Dᵒᵖ ⥤ A} {K : D ⥤ Type u} {B : A}
    {a b : ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj N).obj K ⟶ B}
    (h : ∀ d y, lanLeg N K d y ≫ a = lanLeg N K d y ≫ b) : a = b := by
  apply ((LanCoyo.adj N).homEquiv K B).injective
  ext d y
  exact (homEquiv_leg a d y).trans ((congrArg (fun t => t) (h d y)).trans (homEquiv_leg b d y).symm)

theorem lanCell_id (N : Dᵒᵖ ⥤ A) (K : D ⥤ Type u) :
    lanCell (𝟭 A) (𝟭 D) N N (𝟙 N) K = 𝟙 _ := by
  apply lan_hom_ext
  intro d y
  rw [lanLeg_lanCell]
  simp
  rfl

theorem lanCell_comp {A'' : Type (u + 1)} [Category.{u, u + 1} A''] [HasColimitsOfSize.{u, u, u, u + 1} A'']
    {D'' : Type u} [SmallCategory D'']
    (Φ : A' ⥤ A) (Ψ : A'' ⥤ A') (g : D ⥤ D') (g' : D' ⥤ D'')
    (N : Dᵒᵖ ⥤ A) (N' : D'ᵒᵖ ⥤ A') (N'' : D''ᵒᵖ ⥤ A'')
    (β : N ⟶ g.op ⋙ N' ⋙ Φ) (β' : N' ⟶ g'.op ⋙ N'' ⋙ Ψ) (K : D'' ⥤ Type u) :
    lanCell (Ψ ⋙ Φ) (g ⋙ g') N N'' (β ≫ Functor.whiskerLeft g.op (Functor.whiskerRight β' Φ)) K =
      lanCell Φ g N N' β (g' ⋙ K) ≫ Φ.map (lanCell Ψ g' N' N'' β' K) := by
  apply lan_hom_ext
  intro d y
  have e1 := lanLeg_lanCell (Ψ ⋙ Φ) (g ⋙ g') N N''
    (β ≫ Functor.whiskerLeft g.op (Functor.whiskerRight β' Φ)) K d y
  have e2 := lanLeg_lanCell Φ g N N' β (g' ⋙ K) d y
  have e3 := lanLeg_lanCell Ψ g' N' N'' β' K (g.obj d) y
  refine e1.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ Φ.map (lanCell Ψ g' N' N'' β' K)) e2).symm
  rw [Category.assoc, ← Φ.map_comp]
  erw [e3]
  simp

/-- The legs of the unit isomorphism `Lan_y N ∘ y ≅ N`: `leg_x ≫ u_c = N(x)`. -/
theorem leg_unitIso (N : Dᵒᵖ ⥤ A) (c d : D) (x : c ⟶ d) :
    lanLeg N (coyoneda.obj (op c)) d x ≫ (LanCoyo.unitIso N).hom.app (op c) = N.map x.op := by
  have h1 : N.map x.op ≫ lanLeg N (coyoneda.obj (op c)) c (𝟙 c) =
      lanLeg N (coyoneda.obj (op c)) d x := by
    rw [lanLeg_map]; simp
  have h2 : lanLeg N (coyoneda.obj (op c)) c (𝟙 c) =
      ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lanUnit.app N).app (op c) := by
    unfold lanLeg
    have e : coyonedaEquiv.symm (𝟙 c) = 𝟙 (coyoneda.obj (op c)) :=
      coyonedaEquiv.injective (by simp [coyonedaEquiv])
    rw [e, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have h3 : ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lanUnit.app N).app (op c) ≫
      (LanCoyo.unitIso N).hom.app (op c) = 𝟙 _ :=
    NatTrans.congr_app (LanCoyo.unitIso N).inv_hom_id (op c)
  rw [← h1, Category.assoc, h2, h3]
  exact Category.comp_id _

end Generic

/-! ### Restriction of algebras along a theory map -/

/-- Restriction `h^* : 𝒯'-Alg ⥤ 𝒯-Alg` along a morphism of theories `h : 𝒯 ⟶ 𝒯'` (precomposition
with `h.F`, which preserves finite products). -/
def resAlg {T T' : ATheory.{u}} (h : T ⟶ T') : Alg (List T'.Srt) ⥤ Alg (List T.Srt) :=
  (IsAlg (List T.Srt)).lift
    ((IsAlg (List T'.Srt)).ι ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj h.F)
    (fun A => by
      haveI := h.preserves
      haveI : PreservesFiniteProducts A.obj := A.property
      exact (inferInstance : PreservesFiniteProducts (h.F ⋙ A.obj)))

/-- The algebra-valued form of an algebraic profunctor (Lemma 3.9). -/
def algOf {C : Type u} [SmallCategory C] {T : ATheory.{u}} (N : Cᵒᵖ ⥤ List T.Srt ⥤ Type u)
    (hN : IsAlgebraicProfunctor N) : Cᵒᵖ ⥤ Alg (List T.Srt) :=
  (IsAlg (List T.Srt)).lift N hN

/-- Lifting a cell of profunctors `β : N ⟶ (g,h)^* N'` to algebra-valued functors. -/
def algCell {D D' : Type u} [SmallCategory D] [SmallCategory D'] {T T' : ATheory.{u}}
    (g : D ⥤ D') (h : T ⟶ T') {N : Dᵒᵖ ⥤ List T.Srt ⥤ Type u}
    {N' : D'ᵒᵖ ⥤ List T'.Srt ⥤ Type u} (hN : IsAlgebraicProfunctor N)
    (hN' : IsAlgebraicProfunctor N') (β : N ⟶ Prof.pull g h.F N') :
    algOf N hN ⟶ g.op ⋙ algOf N' hN' ⋙ resAlg h where
  app d := ObjectProperty.homMk (β.app d)
  naturality := by
    intro d d' k
    apply (IsAlg _).ι.map_injective
    exact β.naturality k

/-- The left frame `L : Prof× → Cat` (first leg of `Prof× → Cat × ATh`). -/
def ProfX.L : ProfXObj.{u} ⥤ Cat.{u, u} where
  obj X := Cat.of X.C
  map φ := φ.f.toCatHom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The right frame `R : Prof× → ATh`. -/
def ProfX.R : ProfXObj.{u} ⥤ ATheory.{u} where
  obj X := X.T
  map φ := φ.h
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ### The composable pairs `ℙrof₁ ×_Cat Prof×` -/

/-- Objects of `ℙrof₁ ×_Cat Prof×`: a profunctor `M : 𝒞 ⇸ 𝒟` and an algebraic profunctor
`N : 𝒟 ⇸ 𝒯` with matching middle category. -/
structure CompObj where
  /-- left category -/
  C : Type u
  /-- middle category -/
  D : Type u
  [catC : SmallCategory C]
  [catD : SmallCategory D]
  /-- the theory -/
  T : ATheory.{u}
  /-- first profunctor -/
  M : Cᵒᵖ ⥤ D ⥤ Type u
  /-- second, algebraic, profunctor -/
  N : Dᵒᵖ ⥤ List T.Srt ⥤ Type u
  /-- algebraicity of `N` -/
  alg : IsAlgebraicProfunctor N

attribute [instance] CompObj.catC CompObj.catD

/-- A morphism of composable pairs: a 2-cell in `ℙrof₁` and a 2-cell in `Prof×` agreeing on the
middle functor `g` (this is the pullback over `Cat`). -/
structure CompHom (X Y : CompObj.{u}) where
  /-- left functor -/
  f : X.C ⥤ Y.C
  /-- middle functor (`R` of the first cell, `L` of the second) -/
  g : X.D ⥤ Y.D
  /-- theory map -/
  h : X.T ⟶ Y.T
  /-- the cell in `ℙrof₁` -/
  α : X.M ⟶ Prof.pull f g Y.M
  /-- the cell in `Prof×` -/
  β : X.N ⟶ Prof.pull g h.F Y.N

theorem CompHom.ext' {X Y : CompObj.{u}} {a b : CompHom X Y} (hf : a.f = b.f) (hg : a.g = b.g)
    (hh : a.h = b.h) (hα : HEq a.α b.α) (hβ : HEq a.β b.β) : a = b := by
  cases a; cases b; cases hf; cases hg; cases hh; cases hα; cases hβ; rfl

instance CompObj.category : Category.{u, u + 1} CompObj.{u} where
  Hom := CompHom
  id X := ⟨𝟭 _, 𝟭 _, 𝟙 _, 𝟙 _, 𝟙 _⟩
  comp φ ψ := ⟨φ.f ⋙ ψ.f, φ.g ⋙ ψ.g, φ.h ≫ ψ.h,
    φ.α ≫ Prof.pullMap φ.f φ.g ψ.α ≫ eqToHom (Prof.pull_comp φ.f ψ.f φ.g ψ.g _),
    φ.β ≫ Prof.pullMap φ.g φ.h.F ψ.β ≫ eqToHom (Prof.pull_comp φ.g ψ.g φ.h.F ψ.h.F _)⟩
  id_comp := by
    intros; apply CompHom.ext' rfl rfl rfl <;> apply heq_of_eq <;> ext c d <;> simp [Prof.pullMap]
  comp_id := by
    intros; apply CompHom.ext' rfl rfl rfl <;> apply heq_of_eq <;> ext c d <;> simp [Prof.pullMap]
  assoc := by
    intros; apply CompHom.ext' rfl rfl rfl <;> apply heq_of_eq <;> ext c d <;> simp [Prof.pullMap]

/-- First projection `ℙrof₁ ×_Cat Prof× → ℙrof₁`. -/
def CompObj.fst : CompObj.{u} ⥤ Prof1Obj.{u} where
  obj X := ⟨X.C, X.D, X.M⟩
  map φ := ⟨φ.f, φ.g, φ.α⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Second projection `ℙrof₁ ×_Cat Prof× → Prof×`. -/
def CompObj.snd : CompObj.{u} ⥤ ProfXObj.{u} where
  obj X := ⟨X.D, X.T, X.N, X.alg⟩
  map φ := ⟨φ.g, φ.h, φ.β⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Pullback condition: `R ∘ fst = L ∘ snd` (both are the middle category). -/
theorem CompObj.R_fst_eq_L_snd : CompObj.fst ⋙ Prof1.R = CompObj.snd ⋙ ProfX.L := by
  rfl

/-! ### The left tensor `⊗ : ℙrof₁ ×_Cat Prof× → Prof×` (paper Def 3.11, diagram (21)) -/

/-- `M ⊗ N = Λ×_N ∘ M`, as an ordinary profunctor `𝒞 ⇸ 𝒯` (the algebra structure forgotten). -/
noncomputable def CompObj.tensorM (X : CompObj.{u}) : X.Cᵒᵖ ⥤ List X.T.Srt ⥤ Type u :=
  X.M ⋙ (coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj (algOf X.N X.alg) ⋙
    (IsAlg (List X.T.Srt)).ι

/-- `M ⊗ N` is algebraic. -/
theorem CompObj.tensor_alg (X : CompObj.{u}) : IsAlgebraicProfunctor X.tensorM := by
  intro c
  exact ((((coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj (algOf X.N X.alg)).obj (X.M.obj c)).property)

/-- The cell of `⊗` on a morphism of pairs: `Λ_N(α_c) ≫ lanCell`. -/
noncomputable def CompObj.tensorCell {X Y : CompObj.{u}} (φ : X ⟶ Y) :
    X.tensorM ⟶ Prof.pull φ.f φ.h.F Y.tensorM where
  app c := (IsAlg (List X.T.Srt)).ι.map
    (((coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj (algOf X.N X.alg)).map (φ.α.app c) ≫
      lanCell (resAlg φ.h) φ.g (algOf X.N X.alg) (algOf Y.N Y.alg)
        (algCell φ.g φ.h X.alg Y.alg φ.β) (Y.M.obj (op (φ.f.obj c.unop))))
  naturality := by
    intro c c' u
    let Lx := (coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj (algOf X.N X.alg)
    have hα : X.M.map u ≫ φ.α.app c' =
        φ.α.app c ≫ Functor.whiskerLeft φ.g (Y.M.map (φ.f.op.map u)) := φ.α.naturality u
    have key : Lx.map (X.M.map u) ≫ (Lx.map (φ.α.app c') ≫
          lanCell (resAlg φ.h) φ.g (algOf X.N X.alg) (algOf Y.N Y.alg)
            (algCell φ.g φ.h X.alg Y.alg φ.β) (Y.M.obj (op (φ.f.obj c'.unop)))) =
        (Lx.map (φ.α.app c) ≫ lanCell (resAlg φ.h) φ.g (algOf X.N X.alg) (algOf Y.N Y.alg)
            (algCell φ.g φ.h X.alg Y.alg φ.β) (Y.M.obj (op (φ.f.obj c.unop)))) ≫
          (resAlg φ.h).map (((coyoneda : Y.Dᵒᵖ ⥤ Y.D ⥤ Type u).lan.obj (algOf Y.N Y.alg)).map
            (Y.M.map (φ.f.op.map u))) := by
      have e1 := lanCell_nat (resAlg φ.h) φ.g (algOf X.N X.alg) (algOf Y.N Y.alg)
        (algCell φ.g φ.h X.alg Y.alg φ.β) (Y.M.map (φ.f.op.map u))
      erw [← Category.assoc, ← Functor.map_comp, hα, Functor.map_comp, Category.assoc, e1]
      exact (Category.assoc _ _ _).symm
    change (IsAlg _).ι.map _ ≫ (IsAlg _).ι.map _ = (IsAlg _).ι.map _ ≫ (IsAlg _).ι.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ key

theorem comp_aux {C : Type _} [Category C] {P Q R S S0 T : C} (a : P ⟶ Q) (b : Q ⟶ R)
    (L : R ⟶ S) (L0 : Q ⟶ S0) (m : S0 ⟶ S) (X : S ⟶ T) (e1 : b ≫ L = L0 ≫ m) :
    (a ≫ b) ≫ L ≫ X = (a ≫ L0) ≫ m ≫ X := by
  rw [Category.assoc, ← Category.assoc b, e1]; simp

set_option maxHeartbeats 1000000 in
/-- Algebra-level form of functoriality of `⊗` on composites. -/
theorem CompObj.tensorCell_comp_alg {X Y Z : CompObj.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (c : X.Cᵒᵖ) :
    ((coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj (algOf X.N X.alg)).map ((φ ≫ ψ).α.app c) ≫
      lanCell (resAlg (φ ≫ ψ).h) (φ ≫ ψ).g (algOf X.N X.alg) (algOf Z.N Z.alg)
        (algCell (φ ≫ ψ).g (φ ≫ ψ).h X.alg Z.alg (φ ≫ ψ).β)
        (Z.M.obj (op ((φ ≫ ψ).f.obj c.unop))) =
    (((coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj (algOf X.N X.alg)).map (φ.α.app c) ≫
      lanCell (resAlg φ.h) φ.g (algOf X.N X.alg) (algOf Y.N Y.alg)
        (algCell φ.g φ.h X.alg Y.alg φ.β) (Y.M.obj (op (φ.f.obj c.unop)))) ≫
    (resAlg φ.h).map
      (((coyoneda : Y.Dᵒᵖ ⥤ Y.D ⥤ Type u).lan.obj (algOf Y.N Y.alg)).map (ψ.α.app (op (φ.f.obj c.unop))) ≫
        lanCell (resAlg ψ.h) ψ.g (algOf Y.N Y.alg) (algOf Z.N Z.alg)
          (algCell ψ.g ψ.h Y.alg Z.alg ψ.β) (Z.M.obj (op (ψ.f.obj (φ.f.obj c.unop))))) := by
  have hα : (φ ≫ ψ).α.app c = φ.α.app c ≫
      Functor.whiskerLeft φ.g (ψ.α.app (op (φ.f.obj c.unop))) := rfl
  have hβ : algCell (φ ≫ ψ).g (φ ≫ ψ).h X.alg Z.alg (φ ≫ ψ).β =
      algCell φ.g φ.h X.alg Y.alg φ.β ≫
        Functor.whiskerLeft φ.g.op (Functor.whiskerRight (algCell ψ.g ψ.h Y.alg Z.alg ψ.β)
          (resAlg φ.h)) := by
    ext d : 2
    apply (IsAlg _).ι.map_injective
    rfl
  have e2 := lanCell_comp (resAlg φ.h) (resAlg ψ.h) φ.g ψ.g (algOf X.N X.alg) (algOf Y.N Y.alg)
    (algOf Z.N Z.alg) (algCell φ.g φ.h X.alg Y.alg φ.β) (algCell ψ.g ψ.h Y.alg Z.alg ψ.β)
    (Z.M.obj (op (ψ.f.obj (φ.f.obj c.unop))))
  have e1 := lanCell_nat (resAlg φ.h) φ.g (algOf X.N X.alg) (algOf Y.N Y.alg)
    (algCell φ.g φ.h X.alg Y.alg φ.β) (ψ.α.app (op (φ.f.obj c.unop)))
  have e2' : lanCell (resAlg (φ ≫ ψ).h) (φ ≫ ψ).g (algOf X.N X.alg) (algOf Z.N Z.alg)
        (algCell (φ ≫ ψ).g (φ ≫ ψ).h X.alg Z.alg (φ ≫ ψ).β)
        (Z.M.obj (op ((φ ≫ ψ).f.obj c.unop))) =
      lanCell (resAlg φ.h) φ.g (algOf X.N X.alg) (algOf Y.N Y.alg)
        (algCell φ.g φ.h X.alg Y.alg φ.β) (ψ.g ⋙ Z.M.obj (op (ψ.f.obj (φ.f.obj c.unop)))) ≫
      (resAlg φ.h).map
        (lanCell (resAlg ψ.h) ψ.g (algOf Y.N Y.alg) (algOf Z.N Z.alg)
          (algCell ψ.g ψ.h Y.alg Z.alg ψ.β) (Z.M.obj (op (ψ.f.obj (φ.f.obj c.unop))))) := by
    rw [hβ]
    exact e2
  rw [hα, e2']
  have h1 := Functor.map_comp ((coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj (algOf X.N X.alg))
    (φ.α.app c) (Functor.whiskerLeft φ.g (ψ.α.app (op (φ.f.obj c.unop))))
  have h2 := Functor.map_comp (resAlg φ.h)
    (((coyoneda : Y.Dᵒᵖ ⥤ Y.D ⥤ Type u).lan.obj (algOf Y.N Y.alg)).map
      (ψ.α.app (op (φ.f.obj c.unop))))
    (lanCell (resAlg ψ.h) ψ.g (algOf Y.N Y.alg) (algOf Z.N Z.alg)
          (algCell ψ.g ψ.h Y.alg Z.alg ψ.β) (Z.M.obj (op (ψ.f.obj (φ.f.obj c.unop)))))
  erw [h1, h2]
  exact comp_aux _ _ _ _ _ _ e1

/-- **Def 3.11 / diagram (21): the functor `⊗ : ℙrof₁ ×_Cat Prof× → Prof×`.** -/
noncomputable def CompObj.tensor : CompObj.{u} ⥤ ProfXObj.{u} where
  obj X := ⟨X.C, X.T, X.tensorM, X.tensor_alg⟩
  map φ := ⟨φ.f, φ.h, CompObj.tensorCell φ⟩
  map_id := by
    intro X
    refine ProfXHom.ext' (M := ⟨X.C, X.T, X.tensorM, X.tensor_alg⟩)
      (N := ⟨X.C, X.T, X.tensorM, X.tensor_alg⟩) rfl rfl ?_
    apply heq_of_eq
    ext c : 2
    refine (congrArg (IsAlg (List X.T.Srt)).ι.map (?_ : _ = (𝟙 _ : _ ⟶ _))).trans
      ((IsAlg _).ι.map_id _)
    change ((coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj (algOf X.N X.alg)).map (𝟙 _) ≫ _ = _
    rw [CategoryTheory.Functor.map_id]
    refine (Category.id_comp _).trans ?_
    apply lan_hom_ext
    intro d y
    rw [lanLeg_lanCell]
    apply (IsAlg _).ι.map_injective
    rfl
  map_comp := by
    intro X Y Z φ ψ
    refine ProfXHom.ext' (M := ⟨X.C, X.T, X.tensorM, X.tensor_alg⟩)
      (N := ⟨Z.C, Z.T, Z.tensorM, Z.tensor_alg⟩) rfl rfl ?_
    apply heq_of_eq
    ext c : 2
    have h := congrArg (IsAlg (List X.T.Srt)).ι.map (CompObj.tensorCell_comp_alg φ ψ c)
    exact h.trans ((IsAlg (List X.T.Srt)).ι.map_comp _ _)

/-- `L ∘ ⊗ = L` (diagram (21)). -/
theorem CompObj.L_tensor : CompObj.tensor ⋙ ProfX.L = CompObj.fst ⋙ Prof1.L := by
  rfl

/-- `R ∘ ⊗ = R` (diagram (21)): the theory of `M ⊗ N` is that of `N`. -/
theorem CompObj.R_tensor : CompObj.tensor ⋙ ProfX.R = CompObj.snd ⋙ ProfX.R := by
  rfl

/-- On objects, `M ⊗ N` is the paper's `Λ×_N ∘ M` (`leftTensor`, D3.11). -/
theorem CompObj.tensorM_eq (X : CompObj.{u}) :
    X.tensorM = leftTensor X.M (algOf X.N X.alg) ⋙ (IsAlg (List X.T.Srt)).ι := by
  rfl

/-! ### The left action of `ℙrof` on `Prof×`: unit -/

/-- The unit cell `U f : Hom_𝒞 ⟶ (f,f)^* Hom_𝒞'`, `x ↦ f x`. -/
def unitCell {C C' : Type u} [SmallCategory C] [SmallCategory C'] (f : C ⥤ C') :
    (coyoneda : Cᵒᵖ ⥤ C ⥤ Type u) ⟶ Prof.pull f f (coyoneda : C'ᵒᵖ ⥤ C' ⥤ Type u) where
  app c := { app d := TypeCat.ofHom (fun x => f.map x), naturality := by intros; ext x; exact f.map_comp _ _ }
  naturality := by intros; ext x y; exact f.map_comp _ _

/-- `N ↦ (Hom_𝒞, N)`, the composable pair formed with the unit profunctor of the left frame. -/
def unitPair : ProfXObj.{u} ⥤ CompObj.{u} where
  obj N := ⟨N.C, N.C, N.T, coyoneda, N.M, N.alg⟩
  map φ := ⟨φ.f, φ.f, φ.h, unitCell φ.f, φ.cell⟩
  map_id := by
    intro X
    refine CompHom.ext' rfl rfl rfl ?_ ?_ <;> apply heq_of_eq
    · ext c d x; rfl
    · rfl
  map_comp := by
    intro X Y Z φ ψ
    refine CompHom.ext' rfl rfl rfl ?_ ?_ <;> apply heq_of_eq
    · ext c d x; rfl
    · rfl

theorem unitor_nat_alg {N N' : ProfXObj.{u}} (φ : N ⟶ N') (c : N.Cᵒᵖ) :
    ((coyoneda : N.Cᵒᵖ ⥤ N.C ⥤ Type u).lan.obj (algOf N.M N.alg)).map
        ((unitCell φ.f).app c) ≫
      lanCell (resAlg φ.h) φ.f (algOf N.M N.alg) (algOf N'.M N'.alg)
        (algCell φ.f φ.h N.alg N'.alg φ.cell) (coyoneda.obj (op (φ.f.obj c.unop))) ≫
      (resAlg φ.h).map ((LanCoyo.unitIso (algOf N'.M N'.alg)).hom.app (op (φ.f.obj c.unop))) =
    (LanCoyo.unitIso (algOf N.M N.alg)).hom.app c ≫
      (algCell φ.f φ.h N.alg N'.alg φ.cell).app c := by
  obtain ⟨c0⟩ := c
  apply lan_hom_ext
  intro d y
  have e1 := lanLeg_nat (algOf N.M N.alg) ((unitCell φ.f).app (op c0)) d y
  have e2 := lanLeg_lanCell (resAlg φ.h) φ.f (algOf N.M N.alg) (algOf N'.M N'.alg)
    (algCell φ.f φ.h N.alg N'.alg φ.cell) (coyoneda.obj (op (φ.f.obj c0))) d (φ.f.map y)
  have e3 := leg_unitIso (algOf N'.M N'.alg) (φ.f.obj c0) (φ.f.obj d) (φ.f.map y)
  have e4 := leg_unitIso (algOf N.M N.alg) c0 d y
  have e5 := (algCell φ.f φ.h N.alg N'.alg φ.cell).naturality y.op
  have L1 : lanLeg (algOf N.M N.alg) (coyoneda.obj (op c0)) d y ≫
      ((coyoneda : N.Cᵒᵖ ⥤ N.C ⥤ Type u).lan.obj (algOf N.M N.alg)).map
        ((unitCell φ.f).app (op c0)) =
      lanLeg (algOf N.M N.alg) (φ.f ⋙ coyoneda.obj (op (φ.f.obj c0))) d (φ.f.map y) := e1
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) L1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (· ≫ _) e2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Functor.map_comp (resAlg φ.h) _ _).symm).trans ?_
  refine (congrArg (fun t => _ ≫ (resAlg φ.h).map t) e3).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) e4).symm.trans (Category.assoc _ _ _))
  exact e5.symm

set_option maxHeartbeats 2000000 in
/-- **Left unitor**: `Hom ⊗ N ≅ N`, natural in `N` (as an iso of endofunctors of `Prof×`). -/
theorem unitor : Nonempty (unitPair ⋙ CompObj.tensor ≅ 𝟭 ProfXObj.{u}) := by
  let iso : ∀ N : ProfXObj.{u}, (unitPair ⋙ CompObj.tensor).obj N ≅ N := fun N =>
    { hom := ⟨𝟭 _, 𝟙 _, Functor.whiskerRight (LanCoyo.unitIso (algOf N.M N.alg)).hom
        (IsAlg (List N.T.Srt)).ι⟩
      inv := ⟨𝟭 _, 𝟙 _, Functor.whiskerRight (LanCoyo.unitIso (algOf N.M N.alg)).inv
        (IsAlg (List N.T.Srt)).ι⟩
      hom_inv_id := by
        refine ProfXHom.ext' rfl rfl ?_
        apply heq_of_eq
        ext c d x
        have h := NatTrans.congr_app (LanCoyo.unitIso (algOf N.M N.alg)).hom_inv_id c
        have h2 := congrArg (fun t => (IsAlg (List N.T.Srt)).ι.map t) h
        exact congrFun (congrArg (fun t => t.app d) (congrArg (fun t => (IsAlg (List N.T.Srt)).ι.map t) h)) x
      inv_hom_id := by
        refine ProfXHom.ext' rfl rfl ?_
        apply heq_of_eq
        ext c d x
        have h := NatTrans.congr_app (LanCoyo.unitIso (algOf N.M N.alg)).inv_hom_id c
        exact congrFun (congrArg (fun t => t.app d) (congrArg (fun t => (IsAlg (List N.T.Srt)).ι.map t) h)) x }
  refine ⟨NatIso.ofComponents iso ?_⟩
  intro N N' φ
  refine ProfXHom.ext' rfl rfl ?_
  apply heq_of_eq
  ext c : 2
  have h := congrArg (IsAlg (List N.T.Srt)).ι.map (unitor_nat_alg φ c)
  exact (((IsAlg (List N.T.Srt)).ι.map_comp _ _).symm.trans h).trans
    ((IsAlg (List N.T.Srt)).ι.map_comp _ _)

/-! ### Associativity -/

/-- Composition `M ⊙ M' = M ⋙ Λ_{M'}` (`Paper.tensor M M' ≅ M ⋙ coyoneda.lan.obj M'`). -/
noncomputable def compM {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    (M : Cᵒᵖ ⥤ D ⥤ Type u) (M' : Dᵒᵖ ⥤ E ⥤ Type u) : Cᵒᵖ ⥤ E ⥤ Type u :=
  M ⋙ (coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M'

/-- Triples `𝒞 ⇸ 𝒟 ⇸ ℰ ⇸ 𝒯` with the last algebraic: the pullback `ℙrof₁ ×_Cat ℙrof₁ ×_Cat Prof×`. -/
structure Comp3Obj where
  /-- categories -/
  C : Type u
  D : Type u
  E : Type u
  [catC : SmallCategory C]
  [catD : SmallCategory D]
  [catE : SmallCategory E]
  /-- theory -/
  T : ATheory.{u}
  M : Cᵒᵖ ⥤ D ⥤ Type u
  M' : Dᵒᵖ ⥤ E ⥤ Type u
  N : Eᵒᵖ ⥤ List T.Srt ⥤ Type u
  alg : IsAlgebraicProfunctor N

attribute [instance] Comp3Obj.catC Comp3Obj.catD Comp3Obj.catE

/-- Morphisms of triples. -/
structure Comp3Hom (X Y : Comp3Obj.{u}) where
  f : X.C ⥤ Y.C
  g : X.D ⥤ Y.D
  k : X.E ⥤ Y.E
  h : X.T ⟶ Y.T
  α : X.M ⟶ Prof.pull f g Y.M
  α' : X.M' ⟶ Prof.pull g k Y.M'
  β : X.N ⟶ Prof.pull k h.F Y.N

theorem Comp3Hom.ext' {X Y : Comp3Obj.{u}} {a b : Comp3Hom X Y} (hf : a.f = b.f)
    (hg : a.g = b.g) (hk : a.k = b.k) (hh : a.h = b.h) (hα : HEq a.α b.α) (hα' : HEq a.α' b.α')
    (hβ : HEq a.β b.β) : a = b := by
  cases a; cases b; cases hf; cases hg; cases hk; cases hh; cases hα; cases hα'; cases hβ; rfl

instance Comp3Obj.category : Category.{u, u + 1} Comp3Obj.{u} where
  Hom := Comp3Hom
  id X := ⟨𝟭 _, 𝟭 _, 𝟭 _, 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _⟩
  comp φ ψ := ⟨φ.f ⋙ ψ.f, φ.g ⋙ ψ.g, φ.k ⋙ ψ.k, φ.h ≫ ψ.h,
    φ.α ≫ Prof.pullMap φ.f φ.g ψ.α ≫ eqToHom (Prof.pull_comp φ.f ψ.f φ.g ψ.g _),
    φ.α' ≫ Prof.pullMap φ.g φ.k ψ.α' ≫ eqToHom (Prof.pull_comp φ.g ψ.g φ.k ψ.k _),
    φ.β ≫ Prof.pullMap φ.k φ.h.F ψ.β ≫ eqToHom (Prof.pull_comp φ.k ψ.k φ.h.F ψ.h.F _)⟩
  id_comp := by
    intros; apply Comp3Hom.ext' rfl rfl rfl rfl <;> apply heq_of_eq <;> ext c d <;> simp [Prof.pullMap]
  comp_id := by
    intros; apply Comp3Hom.ext' rfl rfl rfl rfl <;> apply heq_of_eq <;> ext c d <;> simp [Prof.pullMap]
  assoc := by
    intros; apply Comp3Hom.ext' rfl rfl rfl rfl <;> apply heq_of_eq <;> ext c d <;> simp [Prof.pullMap]


section W1
open CategoryTheory Limits Opposite

attribute [local instance] alg_hasColimits

theorem compCell_nat {C D E C' D' E' : Type u} [SmallCategory C] [SmallCategory D]
    [SmallCategory E] [SmallCategory C'] [SmallCategory D'] [SmallCategory E']
    {M : Cᵒᵖ ⥤ D ⥤ Type u} {M₁ : C'ᵒᵖ ⥤ D' ⥤ Type u}
    {M' : Dᵒᵖ ⥤ E ⥤ Type u} {M'₁ : D'ᵒᵖ ⥤ E' ⥤ Type u}
    (f : C ⥤ C') (g : D ⥤ D') (k : E ⥤ E')
    (α : M ⟶ Prof.pull f g M₁) (α' : M' ⟶ Prof.pull g k M'₁) {c c' : Cᵒᵖ} (u : c ⟶ c') :
    (compM M M').map u ≫
        (((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M').map (α.app c') ≫
          lanCell ((Functor.whiskeringLeft E E' (Type u)).obj k) g M' M'₁ α'
            (M₁.obj (op (f.obj c'.unop)))) =
      (((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M').map (α.app c) ≫
          lanCell ((Functor.whiskeringLeft E E' (Type u)).obj k) g M' M'₁ α'
            (M₁.obj (op (f.obj c.unop)))) ≫
        (Prof.pull f k (compM M₁ M'₁)).map u := by
  let Lx := (coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M'
  have hα : M.map u ≫ α.app c' =
      α.app c ≫ Functor.whiskerLeft g (M₁.map (f.op.map u)) := α.naturality u
  have key : Lx.map (M.map u) ≫ (Lx.map (α.app c') ≫
        lanCell ((Functor.whiskeringLeft E E' (Type u)).obj k) g M' M'₁ α'
          (M₁.obj (op (f.obj c'.unop)))) =
      (Lx.map (α.app c) ≫ lanCell ((Functor.whiskeringLeft E E' (Type u)).obj k) g M' M'₁ α'
          (M₁.obj (op (f.obj c.unop)))) ≫
        ((Functor.whiskeringLeft E E' (Type u)).obj k).map
          (((coyoneda : D'ᵒᵖ ⥤ D' ⥤ Type u).lan.obj M'₁).map (M₁.map (f.op.map u))) := by
    have e1 := lanCell_nat ((Functor.whiskeringLeft E E' (Type u)).obj k) g M' M'₁ α'
      (M₁.map (f.op.map u))
    erw [← Category.assoc, ← Functor.map_comp, hα, Functor.map_comp, Category.assoc, e1]
    exact (Category.assoc _ _ _).symm
  exact key
end W1

/-- The cell of `⊙` on morphisms (generic `lanCell` with `Φ = k^*` on `Set^ℰ`). -/
noncomputable def compCell {C D E C' D' E' : Type u} [SmallCategory C] [SmallCategory D]
    [SmallCategory E] [SmallCategory C'] [SmallCategory D'] [SmallCategory E']
    {M : Cᵒᵖ ⥤ D ⥤ Type u} {M₁ : C'ᵒᵖ ⥤ D' ⥤ Type u}
    {M' : Dᵒᵖ ⥤ E ⥤ Type u} {M'₁ : D'ᵒᵖ ⥤ E' ⥤ Type u}
    (f : C ⥤ C') (g : D ⥤ D') (k : E ⥤ E')
    (α : M ⟶ Prof.pull f g M₁) (α' : M' ⟶ Prof.pull g k M'₁) :
    compM M M' ⟶ Prof.pull f k (compM M₁ M'₁) where
  app c := ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M').map (α.app c) ≫
    lanCell ((Functor.whiskeringLeft E E' (Type u)).obj k) g M' M'₁ α' (M₁.obj (op (f.obj c.unop)))
  naturality := by intro c c' u; exact compCell_nat f g k α α' u


section W2
open CategoryTheory Limits Opposite

/-- The middle pair `(M', N)` of a triple. -/
abbrev Comp3Obj.inner (X : Comp3Obj.{u}) : CompObj.{u} := ⟨X.D, X.E, X.T, X.M', X.N, X.alg⟩

/-- `obj` field of `Comp3Obj.pairR`. -/
noncomputable abbrev pairRObj (X : Comp3Obj.{u}) : CompObj.{u} :=
  ⟨X.C, X.D, X.T, X.M, (CompObj.tensor.obj ⟨X.D, X.E, X.T, X.M', X.N, X.alg⟩).M,
    (CompObj.tensor.obj ⟨X.D, X.E, X.T, X.M', X.N, X.alg⟩).alg⟩

/-- `map` field of `Comp3Obj.pairR`. -/
noncomputable abbrev pairRMap {X Y : Comp3Obj.{u}} (φ : X ⟶ Y) : pairRObj X ⟶ pairRObj Y :=
  ⟨φ.f, φ.g, φ.h, φ.α,
    (CompObj.tensor.map (⟨φ.g, φ.k, φ.h, φ.α', φ.β⟩ :
      (⟨_, _, _, _, _, _⟩ : CompObj.{u}) ⟶ ⟨_, _, _, _, _, _⟩)).cell⟩

theorem pairR_map_id (X : Comp3Obj.{u}) : pairRMap (𝟙 X) = 𝟙 (pairRObj X) :=
  CompHom.ext' rfl rfl rfl HEq.rfl
    (congr_arg_heq (fun k => ProfXHom.cell k) (CompObj.tensor.map_id X.inner))

theorem pairR_map_comp {X Y Z : Comp3Obj.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    pairRMap (φ ≫ ψ) = pairRMap φ ≫ pairRMap ψ :=
  CompHom.ext' rfl rfl rfl HEq.rfl
    (congr_arg_heq (fun k => ProfXHom.cell k)
      (CompObj.tensor.map_comp (X := X.inner) (Y := Y.inner) (Z := Z.inner)
        ⟨φ.g, φ.k, φ.h, φ.α', φ.β⟩ ⟨ψ.g, ψ.k, ψ.h, ψ.α', ψ.β⟩))
end W2


section W3
open CategoryTheory Limits Opposite

attribute [local instance] alg_hasColimits

section

variable {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]

theorem compCell_id (M : Cᵒᵖ ⥤ D ⥤ Type u) (M' : Dᵒᵖ ⥤ E ⥤ Type u) :
    compCell (𝟭 C) (𝟭 D) (𝟭 E) (𝟙 M) (𝟙 M') = 𝟙 (compM M M') := by
  apply NatTrans.ext
  funext c
  show ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M').map (𝟙 (M.obj c)) ≫
      lanCell ((Functor.whiskeringLeft E E (Type u)).obj (𝟭 E)) (𝟭 D) M' M' (𝟙 M') (M.obj c) =
    𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact lanCell_id M' (M.obj c)

variable {C₁ D₁ E₁ C₂ D₂ E₂ : Type u} [SmallCategory C₁] [SmallCategory D₁]
  [SmallCategory E₁] [SmallCategory C₂] [SmallCategory D₂] [SmallCategory E₂]

theorem compCell_comp_app {M : Cᵒᵖ ⥤ D ⥤ Type u} {M₁ : C₁ᵒᵖ ⥤ D₁ ⥤ Type u}
    {M₂ : C₂ᵒᵖ ⥤ D₂ ⥤ Type u} {M' : Dᵒᵖ ⥤ E ⥤ Type u} {M'₁ : D₁ᵒᵖ ⥤ E₁ ⥤ Type u}
    {M'₂ : D₂ᵒᵖ ⥤ E₂ ⥤ Type u}
    (f : C ⥤ C₁) (g : D ⥤ D₁) (k : E ⥤ E₁) (f' : C₁ ⥤ C₂) (g' : D₁ ⥤ D₂) (k' : E₁ ⥤ E₂)
    (α : M ⟶ Prof.pull f g M₁) (α' : M' ⟶ Prof.pull g k M'₁)
    (α₂ : M₁ ⟶ Prof.pull f' g' M₂) (α'₂ : M'₁ ⟶ Prof.pull g' k' M'₂) (c : Cᵒᵖ) :
    (compCell (f ⋙ f') (g ⋙ g') (k ⋙ k') (α ≫ Prof.pullMap f g α₂)
        (α' ≫ Prof.pullMap g k α'₂)).app c =
      (compCell f g k α α' ≫ Prof.pullMap f k (compCell f' g' k' α₂ α'₂)).app c := by
  let Lx := (coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M'
  let Lx₁ := (coyoneda : D₁ᵒᵖ ⥤ D₁ ⥤ Type u).lan.obj M'₁
  let Φ := (Functor.whiskeringLeft E E₁ (Type u)).obj k
  let Ψ := (Functor.whiskeringLeft E₁ E₂ (Type u)).obj k'
  let K := M₂.obj (op (f'.obj (f.obj c.unop)))
  let κ : M₁.obj (op (f.obj c.unop)) ⟶ g' ⋙ K := α₂.app (op (f.obj c.unop))
  have e1 : lanCell ((Functor.whiskeringLeft E E₂ (Type u)).obj (k ⋙ k')) (g ⋙ g') M' M'₂
        (α' ≫ Prof.pullMap g k α'₂) K =
      lanCell Φ g M' M'₁ α' (g' ⋙ K) ≫ Φ.map (lanCell Ψ g' M'₁ M'₂ α'₂ K) :=
    lanCell_comp Φ Ψ g g' M' M'₁ M'₂ α' α'₂ K
  have e2 : Lx.map (Functor.whiskerLeft g κ) ≫ lanCell Φ g M' M'₁ α' (g' ⋙ K) =
      lanCell Φ g M' M'₁ α' (M₁.obj (op (f.obj c.unop))) ≫ Φ.map (Lx₁.map κ) :=
    lanCell_nat Φ g M' M'₁ α' κ
  have hL : (compCell (f ⋙ f') (g ⋙ g') (k ⋙ k') (α ≫ Prof.pullMap f g α₂)
        (α' ≫ Prof.pullMap g k α'₂)).app c =
      Lx.map (α.app c) ≫ (Lx.map (Functor.whiskerLeft g κ) ≫
        lanCell ((Functor.whiskeringLeft E E₂ (Type u)).obj (k ⋙ k')) (g ⋙ g') M' M'₂
          (α' ≫ Prof.pullMap g k α'₂) K) :=
    (congrArg (· ≫ lanCell ((Functor.whiskeringLeft E E₂ (Type u)).obj (k ⋙ k')) (g ⋙ g') M' M'₂
          (α' ≫ Prof.pullMap g k α'₂) K) (Lx.map_comp (α.app c) (Functor.whiskerLeft g κ))).trans
      (Category.assoc _ _ _)
  have hR : (compCell f g k α α' ≫ Prof.pullMap f k (compCell f' g' k' α₂ α'₂)).app c =
      Lx.map (α.app c) ≫ (lanCell Φ g M' M'₁ α' (M₁.obj (op (f.obj c.unop))) ≫
        (Φ.map (Lx₁.map κ) ≫ Φ.map (lanCell Ψ g' M'₁ M'₂ α'₂ K))) := by
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (Lx.map (α.app c) ≫ ·) ?_
    refine congrArg (lanCell Φ g M' M'₁ α' (M₁.obj (op (f.obj c.unop))) ≫ ·) ?_
    exact Φ.map_comp _ _
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine congrArg (Lx.map (α.app c) ≫ ·) ?_
  rw [e1, ← Category.assoc]
  exact (congrArg (· ≫ Φ.map (lanCell Ψ g' M'₁ M'₂ α'₂ K)) e2).trans (Category.assoc _ _ _)

end

/-- `obj` field of `Comp3Obj.pairL`. -/
noncomputable abbrev pairLObj (X : Comp3Obj.{u}) : CompObj.{u} :=
  ⟨X.C, X.E, X.T, compM X.M X.M', X.N, X.alg⟩

/-- `map` field of `Comp3Obj.pairL`. -/
noncomputable abbrev pairLMap {X Y : Comp3Obj.{u}} (φ : X ⟶ Y) : pairLObj X ⟶ pairLObj Y :=
  ⟨φ.f, φ.k, φ.h, compCell φ.f φ.g φ.k φ.α φ.α', φ.β⟩

theorem pairL_map_id (X : Comp3Obj.{u}) : pairLMap (𝟙 X) = 𝟙 (pairLObj X) :=
  CompHom.ext' rfl rfl rfl (heq_of_eq (compCell_id X.M X.M')) HEq.rfl

theorem eqToHom_pull_comp {𝒞 𝒞' 𝒞'' 𝒟 𝒟' 𝒟'' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞']
    [SmallCategory 𝒞''] [SmallCategory 𝒟] [SmallCategory 𝒟'] [SmallCategory 𝒟'']
    (f : 𝒞 ⥤ 𝒞') (f' : 𝒞' ⥤ 𝒞'') (g : 𝒟 ⥤ 𝒟') (g' : 𝒟' ⥤ 𝒟'') (P : 𝒞''ᵒᵖ ⥤ 𝒟'' ⥤ Type u) :
    eqToHom (Prof.pull_comp f f' g g' P) = 𝟙 (Prof.pull (f ⋙ f') (g ⋙ g') P) :=
  eqToHom_refl _ _

theorem pairL_map_comp {X Y Z : Comp3Obj.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    pairLMap (φ ≫ ψ) = pairLMap φ ≫ pairLMap ψ := by
  refine CompHom.ext' rfl rfl rfl (heq_of_eq ?_) HEq.rfl
  show compCell (φ.f ⋙ ψ.f) (φ.g ⋙ ψ.g) (φ.k ⋙ ψ.k)
      (φ.α ≫ Prof.pullMap φ.f φ.g ψ.α ≫ eqToHom (Prof.pull_comp φ.f ψ.f φ.g ψ.g _))
      (φ.α' ≫ Prof.pullMap φ.g φ.k ψ.α' ≫ eqToHom (Prof.pull_comp φ.g ψ.g φ.k ψ.k _)) =
    compCell φ.f φ.g φ.k φ.α φ.α' ≫ Prof.pullMap φ.f φ.k (compCell ψ.f ψ.g ψ.k ψ.α ψ.α') ≫
      eqToHom (Prof.pull_comp φ.f ψ.f φ.k ψ.k _)
  rw [eqToHom_pull_comp, eqToHom_pull_comp, eqToHom_pull_comp]
  erw [Category.comp_id, Category.comp_id, Category.comp_id]
  apply NatTrans.ext
  funext c
  exact compCell_comp_app φ.f φ.g φ.k ψ.f ψ.g ψ.k φ.α φ.α' ψ.α ψ.α' c
end W3

/-- `(M ⊙ M', N)`. -/
noncomputable def Comp3Obj.pairL : Comp3Obj.{u} ⥤ CompObj.{u} where
  obj X := ⟨X.C, X.E, X.T, compM X.M X.M', X.N, X.alg⟩
  map φ := ⟨φ.f, φ.k, φ.h, compCell φ.f φ.g φ.k φ.α φ.α', φ.β⟩
  map_id X := pairL_map_id X
  map_comp φ ψ := pairL_map_comp φ ψ

/-- `(M, M' ⊗ N)`. -/
noncomputable def Comp3Obj.pairR : Comp3Obj.{u} ⥤ CompObj.{u} where
  obj X := ⟨X.C, X.D, X.T, X.M, (CompObj.tensor.obj ⟨X.D, X.E, X.T, X.M', X.N, X.alg⟩).M,
    (CompObj.tensor.obj ⟨X.D, X.E, X.T, X.M', X.N, X.alg⟩).alg⟩
  map φ := ⟨φ.f, φ.g, φ.h, φ.α,
    (CompObj.tensor.map (⟨φ.g, φ.k, φ.h, φ.α', φ.β⟩ :
      (⟨_, _, _, _, _, _⟩ : CompObj.{u}) ⟶ ⟨_, _, _, _, _, _⟩)).cell⟩
  map_id X := pairR_map_id X
  map_comp φ ψ := pairR_map_comp φ ψ


section W4
open CategoryTheory Limits Opposite

attribute [local instance] alg_hasColimits

section AssocGeneric

variable {D E : Type u} [SmallCategory D] [SmallCategory E]
  {A : Type (u + 1)} [Category.{u} A] [HasColimitsOfSize.{u, u} A]
  (M' : Dᵒᵖ ⥤ E ⥤ Type u) (N : Eᵒᵖ ⥤ A)

/-- Maps out of `Λ_N(Λ_{M'} K)` are determined by the composite legs. -/
theorem lan2_hom_ext {K : D ⥤ Type u} {B : A}
    {a b : ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N).obj
      (((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M').obj K) ⟶ B}
    (h : ∀ d y, ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N).map (lanLeg M' K d y) ≫ a =
      ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N).map (lanLeg M' K d y) ≫ b) : a = b := by
  apply ((LanCoyo.adj N).homEquiv _ B).injective
  apply lan_hom_ext
  intro d y
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, h d y]

/-- `Λ_{M' ⊙ N} K ⟶ Λ_N (Λ_{M'} K)`. -/
noncomputable def assocFwd (K : D ⥤ Type u) :
    ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N)).obj K ⟶
      ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N).obj
        (((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M').obj K) :=
  lanCell ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N) (𝟭 D)
    (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N) M' (𝟙 _) K

theorem lanLeg_assocFwd (K : D ⥤ Type u) (d : D) (y : K.obj d) :
    lanLeg (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N) K d y ≫ assocFwd M' N K =
      ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N).map (lanLeg M' K d y) := by
  unfold assocFwd
  refine (lanLeg_lanCell _ (𝟭 D) _ M' (𝟙 _) K d y).trans ?_
  exact Category.id_comp _

/-- The transpose defining `assocBwd`. -/
noncomputable def assocBwdTr (K : D ⥤ Type u) :
    K ⟶ (LanCoyo.nerve M').obj ((LanCoyo.nerve N).obj
      (((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj
        (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N)).obj K)) where
  app d := TypeCat.ofHom (fun y => (LanCoyo.adj N).homEquiv (M'.obj (op d)) _
    (lanLeg (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N) K d y))
  naturality := by
    intro d d' f
    ext y
    change (LanCoyo.adj N).homEquiv (M'.obj (op d')) _
        (lanLeg (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N) K d' (K.map f y)) =
      M'.map f.op ≫ (LanCoyo.adj N).homEquiv (M'.obj (op d)) _
        (lanLeg (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N) K d y)
    rw [← lanLeg_map]
    exact (LanCoyo.adj N).homEquiv_naturality_left (M'.map f.op) _

/-- `Λ_N (Λ_{M'} K) ⟶ Λ_{M' ⊙ N} K`. -/
noncomputable def assocBwd (K : D ⥤ Type u) :
    ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N).obj
        (((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M').obj K) ⟶
      ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N)).obj K :=
  ((LanCoyo.adj N).homEquiv _ _).symm (((LanCoyo.adj M').homEquiv _ _).symm (assocBwdTr M' N K))

theorem lanLeg_assocBwd (K : D ⥤ Type u) (d : D) (y : K.obj d) :
    ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N).map (lanLeg M' K d y) ≫ assocBwd M' N K =
      lanLeg (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N) K d y := by
  unfold assocBwd
  rw [← Adjunction.homEquiv_naturality_left_symm, leg_homEquiv_symm]
  exact Equiv.symm_apply_apply _ _

/-- `Λ_{M' ⊙ N} K ≅ Λ_N (Λ_{M'} K)`. -/
noncomputable def assocIso (K : D ⥤ Type u) :
    ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N)).obj K ≅
      ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N).obj
        (((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M').obj K) where
  hom := assocFwd M' N K
  inv := assocBwd M' N K
  hom_inv_id := by
    apply lan_hom_ext
    intro d y
    rw [← Category.assoc, lanLeg_assocFwd, lanLeg_assocBwd, Category.comp_id]
  inv_hom_id := by
    apply lan2_hom_ext
    intro d y
    rw [← Category.assoc, lanLeg_assocBwd, lanLeg_assocFwd, Category.comp_id]

end AssocGeneric

theorem assocBwd_nat {D E : Type u} [SmallCategory D] [SmallCategory E]
    {A : Type (u + 1)} [Category.{u} A] [HasColimitsOfSize.{u, u} A]
    (M' : Dᵒᵖ ⥤ E ⥤ Type u) (N : Eᵒᵖ ⥤ A) {K K' : D ⥤ Type u} (κ : K ⟶ K') :
    ((coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N).map
        (((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M').map κ) ≫ assocBwd M' N K' =
      assocBwd M' N K ≫ ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj
        (M' ⋙ (coyoneda : Eᵒᵖ ⥤ E ⥤ Type u).lan.obj N)).map κ := by
  apply lan2_hom_ext
  intro d y
  rw [← Category.assoc, ← Functor.map_comp, lanLeg_nat, lanLeg_assocBwd, ← Category.assoc,
    lanLeg_assocBwd, lanLeg_nat]

/-- The inner pair `(M', N)` of a triple. -/
abbrev Comp3Obj.inner' (X : Comp3Obj.{u}) : CompObj.{u} := ⟨X.D, X.E, X.T, X.M', X.N, X.alg⟩

/-- The inner morphism `(α', β)` of a morphism of triples. -/
abbrev Comp3Hom.inner' {X Y : Comp3Obj.{u}} (φ : X ⟶ Y) : X.inner' ⟶ Y.inner' :=
  ⟨φ.g, φ.k, φ.h, φ.α', φ.β⟩

/-- The associator square, at the level of algebras, at `c`. -/
theorem assoc_key {X Y : Comp3Obj.{u}} (φ : X ⟶ Y) (c : X.Cᵒᵖ) :
    ((coyoneda : X.Eᵒᵖ ⥤ X.E ⥤ Type u).lan.obj (algOf X.N X.alg)).map
        ((compCell φ.f φ.g φ.k φ.α φ.α').app c) ≫
      lanCell (resAlg φ.h) φ.k (algOf X.N X.alg) (algOf Y.N Y.alg)
        (algCell φ.k φ.h X.alg Y.alg φ.β) ((compM Y.M Y.M').obj (op (φ.f.obj c.unop))) ≫
      (resAlg φ.h).map (assocBwd Y.M' (algOf Y.N Y.alg) (Y.M.obj (op (φ.f.obj c.unop)))) =
    assocBwd X.M' (algOf X.N X.alg) (X.M.obj c) ≫
      ((coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj
        (algOf X.inner'.tensorM X.inner'.tensor_alg)).map (φ.α.app c) ≫
      lanCell (resAlg φ.h) φ.g (algOf X.inner'.tensorM X.inner'.tensor_alg)
        (algOf Y.inner'.tensorM Y.inner'.tensor_alg)
        (algCell φ.g φ.h X.inner'.tensor_alg Y.inner'.tensor_alg
          (CompObj.tensorCell φ.inner')) (Y.M.obj (op (φ.f.obj c.unop))) := by
  let LNX := (coyoneda : X.Eᵒᵖ ⥤ X.E ⥤ Type u).lan.obj (algOf X.N X.alg)
  let LNY := (coyoneda : Y.Eᵒᵖ ⥤ Y.E ⥤ Type u).lan.obj (algOf Y.N Y.alg)
  let KY := Y.M.obj (op (φ.f.obj c.unop))
  apply lan2_hom_ext
  intro d y
  -- the common value
  let ℓY := lanLeg Y.M' KY (φ.g.obj d) ((φ.α.app c).app d y)
  have hL1 : lanLeg X.M' (X.M.obj c) d y ≫ (compCell φ.f φ.g φ.k φ.α φ.α').app c =
      φ.α'.app (op d) ≫ Functor.whiskerLeft φ.k ℓY := by
    change lanLeg X.M' (X.M.obj c) d y ≫
        (((coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj X.M').map (φ.α.app c) ≫
          lanCell ((Functor.whiskeringLeft X.E Y.E (Type u)).obj φ.k) φ.g X.M' Y.M' φ.α' KY) = _
    have h1 := lanLeg_nat X.M' (φ.α.app c) d y
    have h2 := lanLeg_lanCell ((Functor.whiskeringLeft X.E Y.E (Type u)).obj φ.k) φ.g X.M' Y.M'
      φ.α' KY d ((φ.α.app c).app d y)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫
      lanCell ((Functor.whiskeringLeft X.E Y.E (Type u)).obj φ.k) φ.g X.M' Y.M' φ.α' KY) h1).trans h2)
  have hL2 := lanCell_nat (resAlg φ.h) φ.k (algOf X.N X.alg) (algOf Y.N Y.alg)
    (algCell φ.k φ.h X.alg Y.alg φ.β) ℓY
  have hL3 : LNY.map ℓY ≫ assocBwd Y.M' (algOf Y.N Y.alg) KY =
      lanLeg (Y.M' ⋙ LNY) KY (φ.g.obj d) ((φ.α.app c).app d y) :=
    lanLeg_assocBwd Y.M' (algOf Y.N Y.alg) KY (φ.g.obj d) _
  have hR1 := lanLeg_assocBwd X.M' (algOf X.N X.alg) (X.M.obj c) d y
  have hR2 := lanLeg_nat (algOf X.inner'.tensorM X.inner'.tensor_alg) (φ.α.app c) d y
  have hR3 := lanLeg_lanCell (resAlg φ.h) φ.g (algOf X.inner'.tensorM X.inner'.tensor_alg)
    (algOf Y.inner'.tensorM Y.inner'.tensor_alg)
    (algCell φ.g φ.h X.inner'.tensor_alg Y.inner'.tensor_alg (CompObj.tensorCell φ.inner'))
    KY d ((φ.α.app c).app d y)
  -- LHS
  have eL : LNX.map (lanLeg X.M' (X.M.obj c) d y) ≫ LNX.map ((compCell φ.f φ.g φ.k φ.α φ.α').app c) ≫
      lanCell (resAlg φ.h) φ.k (algOf X.N X.alg) (algOf Y.N Y.alg)
        (algCell φ.k φ.h X.alg Y.alg φ.β) ((compM Y.M Y.M').obj (op (φ.f.obj c.unop))) ≫
      (resAlg φ.h).map (assocBwd Y.M' (algOf Y.N Y.alg) KY) =
      LNX.map (φ.α'.app (op d)) ≫
        lanCell (resAlg φ.h) φ.k (algOf X.N X.alg) (algOf Y.N Y.alg)
          (algCell φ.k φ.h X.alg Y.alg φ.β) (Y.M'.obj (op (φ.g.obj d))) ≫
        (resAlg φ.h).map (lanLeg (Y.M' ⋙ LNY) KY (φ.g.obj d) ((φ.α.app c).app d y)) := by
    erw [← Category.assoc, ← Functor.map_comp, hL1, Functor.map_comp, Category.assoc,
      ← Category.assoc (LNX.map (Functor.whiskerLeft φ.k ℓY))]
    erw [hL2]
    erw [Category.assoc, ← Functor.map_comp, hL3]
    rfl
  refine eL.trans ?_
  symm
  erw [← Category.assoc, hR1, ← Category.assoc, hR2, hR3]
  exact Category.assoc _ _ _

/-- The cell of the associator at a triple `X`, as an iso of profunctors. -/
noncomputable def assocCellIso (X : Comp3Obj.{u}) :
    (CompObj.tensor.obj (Comp3Obj.pairL.obj X)).M ≅ (CompObj.tensor.obj (Comp3Obj.pairR.obj X)).M :=
  NatIso.ofComponents
    (fun c => (IsAlg (List X.T.Srt)).ι.mapIso
      (assocIso X.M' (algOf X.N X.alg) (X.M.obj c)).symm)
    (by
      intro c c' u
      exact ((IsAlg (List X.T.Srt)).ι.map_comp _ _).symm.trans
        ((congrArg (IsAlg (List X.T.Srt)).ι.map
          (assocBwd_nat X.M' (algOf X.N X.alg) (X.M.map u))).trans
          ((IsAlg (List X.T.Srt)).ι.map_comp _ _)))

/-- The associator at a triple `X`, an iso in `Prof×` over `(𝟭, 𝟙)`. -/
noncomputable def assocObjIso (X : Comp3Obj.{u}) :
    (Comp3Obj.pairL ⋙ CompObj.tensor).obj X ≅ (Comp3Obj.pairR ⋙ CompObj.tensor).obj X where
  hom := ⟨𝟭 _, 𝟙 _, (assocCellIso X).hom⟩
  inv := ⟨𝟭 _, 𝟙 _, (assocCellIso X).inv⟩
  hom_inv_id := by
    refine ProfXHom.ext' rfl rfl (heq_of_eq ?_)
    exact (assocCellIso X).hom_inv_id
  inv_hom_id := by
    refine ProfXHom.ext' rfl rfl (heq_of_eq ?_)
    exact (assocCellIso X).inv_hom_id

theorem eqToHom_pull_comp' {𝒞 𝒞' 𝒞'' 𝒟 𝒟' 𝒟'' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞']
    [SmallCategory 𝒞''] [SmallCategory 𝒟] [SmallCategory 𝒟'] [SmallCategory 𝒟'']
    (f : 𝒞 ⥤ 𝒞') (f' : 𝒞' ⥤ 𝒞'') (g : 𝒟 ⥤ 𝒟') (g' : 𝒟' ⥤ 𝒟'') (P : 𝒞''ᵒᵖ ⥤ 𝒟'' ⥤ Type u) :
    eqToHom (Prof.pull_comp f f' g g' P) = 𝟙 (Prof.pull (f ⋙ f') (g ⋙ g') P) :=
  eqToHom_refl _ _

set_option maxHeartbeats 1000000 in
/-- The associator, natural on triples. -/
noncomputable def associatorIso :
    Comp3Obj.pairL ⋙ CompObj.tensor ≅ Comp3Obj.pairR ⋙ CompObj.tensor :=
  NatIso.ofComponents assocObjIso (by
    intro X Y φ
    refine ProfXHom.ext' rfl rfl (heq_of_eq ?_)
    change CompObj.tensorCell (Comp3Obj.pairL.map φ) ≫
        Prof.pullMap φ.f φ.h.F (assocCellIso Y).hom ≫
          eqToHom (Prof.pull_comp φ.f (𝟭 _) φ.h.F (ATheory.Hom.F (𝟙 Y.T)) _) =
      (assocCellIso X).hom ≫ Prof.pullMap (𝟭 _) (ATheory.Hom.F (𝟙 X.T)) (CompObj.tensorCell (Comp3Obj.pairR.map φ)) ≫
          eqToHom (Prof.pull_comp (𝟭 _) φ.f (ATheory.Hom.F (𝟙 X.T)) φ.h.F _)
    erw [eqToHom_refl, Category.comp_id, Category.comp_id]
    apply NatTrans.ext
    funext c
    erw [NatTrans.comp_app, NatTrans.comp_app]
    have hA : (CompObj.tensorCell (Comp3Obj.pairL.map φ)).app c = (IsAlg (List X.T.Srt)).ι.map
        (((coyoneda : X.Eᵒᵖ ⥤ X.E ⥤ Type u).lan.obj (algOf X.N X.alg)).map
          ((compCell φ.f φ.g φ.k φ.α φ.α').app c) ≫
        lanCell (resAlg φ.h) φ.k (algOf X.N X.alg) (algOf Y.N Y.alg)
          (algCell φ.k φ.h X.alg Y.alg φ.β) ((compM Y.M Y.M').obj (op (φ.f.obj c.unop)))) := rfl
    have hB : (Prof.pullMap φ.f φ.h.F (assocCellIso Y).hom).app c = (IsAlg (List X.T.Srt)).ι.map
        ((resAlg φ.h).map (assocBwd Y.M' (algOf Y.N Y.alg) (Y.M.obj (op (φ.f.obj c.unop))))) := rfl
    have hC : (assocCellIso X).hom.app c =
        (IsAlg (List X.T.Srt)).ι.map (assocBwd X.M' (algOf X.N X.alg) (X.M.obj c)) := rfl
    have hD : (Prof.pullMap (𝟭 (Comp3Obj.pairR.obj X).C) (ATheory.Hom.F (𝟙 X.T))
        (CompObj.tensorCell (Comp3Obj.pairR.map φ))).app c = (IsAlg (List X.T.Srt)).ι.map
        (((coyoneda : X.Dᵒᵖ ⥤ X.D ⥤ Type u).lan.obj
          (algOf X.inner'.tensorM X.inner'.tensor_alg)).map (φ.α.app c) ≫
        lanCell (resAlg φ.h) φ.g (algOf X.inner'.tensorM X.inner'.tensor_alg)
          (algOf Y.inner'.tensorM Y.inner'.tensor_alg)
          (algCell φ.g φ.h X.inner'.tensor_alg Y.inner'.tensor_alg
            (CompObj.tensorCell φ.inner')) (Y.M.obj (op (φ.f.obj c.unop)))) := rfl
    refine (congrArg₂ (· ≫ ·) hA hB).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) hC hD).symm
    refine ((IsAlg (List X.T.Srt)).ι.map_comp _ _).symm.trans ?_
    refine Eq.trans ?_ ((IsAlg (List X.T.Srt)).ι.map_comp _ _)
    exact congrArg (IsAlg (List X.T.Srt)).ι.map ((Category.assoc _ _ _).trans (assoc_key φ c)))

/-- Ready-to-paste body of `associator`. -/
theorem associator_w : Nonempty (Comp3Obj.pairL ⋙ CompObj.tensor ≅ Comp3Obj.pairR ⋙ CompObj.tensor) :=
  ⟨associatorIso⟩
end W4

/-- **Associator**: `(M ⊙ M') ⊗ N ≅ M ⊗ (M' ⊗ N)`, natural on the category of triples. -/
theorem associator : Nonempty (Comp3Obj.pairL ⋙ CompObj.tensor ≅ Comp3Obj.pairR ⋙ CompObj.tensor) :=
  ⟨associatorIso⟩

/-- `M ⊙ M'` (as `M ⋙ Λ_{M'}`) is Paper's `M ⊙ M'` (`Paper.tensor`, S2.5), via `bridgeHom`. -/
theorem compM_iso_tensor {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    (M : Cᵒᵖ ⥤ D ⥤ Type u) (M' : Dᵒᵖ ⥤ E ⥤ Type u) :
    Nonempty (AlgDB.Paper.tensor M M' ≅ compM M M') :=
  AlgDB.Paper.tensor_iso_lambda_paper M M'

end AlgDB
