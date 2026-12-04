import AlgDB.Paper.S8_29
import AlgDB.Paper.L8_7
import AlgDB.Paper.S2_5

/-!
# PA.1 sub-lemmas: presenting `Λ_N(I)` by the colimit over elements of `I`

`(M ⊙ N)(r) = Λ_N(M(r))` definitionally (`comp = postcomp _ Λ_N`). For any `I : S-Inst`,
`Λ_N I` is the colimit of `N(c)` over the elements `x ∈ I(c)` (`lamCocone`, P8.6); `leg I c x`
is the leg at `x`. From it:
* the entity part is the coend `∫^s I_e(s) × N_e(s, -)` (`kappa`, `lam_e_universal`), tested
  against the instance `[entity Q^{T_e(-,u)}, types 1]`;
* the type part is the pushout of A.1 in `𝒯-Alg` (`j1I`, `j2I`, `lam_t_universal`), tested
  against the instance `[entity Nat(T_o(-), A), types A]`.
-/

universe u

namespace AlgDB.Paper

open CategoryTheory Limits Opposite

/-- The coend injection `[x ⊗ y] ∈ (A ⊙ B)(c, e)` for `x ∈ A(c, d)`, `y ∈ B(d, e)`. -/
noncomputable def tensorIn {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    (A : Prof.{u} C D) (B : Prof.{u} D E) {c : C} {d : D} {e : E}
    (x : (A.obj (op c)).obj d) (y : (B.obj (op d)).obj e) : ((tensor A B).obj (op c)).obj e :=
  Quot.mk _ ⟨op d, (x, y)⟩

theorem tensorIn_mapE {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    (A : Prof.{u} C D) (B : Prof.{u} D E) {c : C} {d : D} {e e' : E} (h : e ⟶ e')
    (x : (A.obj (op c)).obj d) (y : (B.obj (op d)).obj e) :
    ((tensor A B).obj (op c)).map h (tensorIn A B x y) = tensorIn A B x ((B.obj (op d)).map h y) := by
  simp only [tensor, tensorIn, profEquiv]
  erw [Limits.chosenCoend.map_apply]
  simp
  rfl

theorem tensorIn_mapC {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    (A : Prof.{u} C D) (B : Prof.{u} D E) {c c' : C} {d : D} {e : E} (g : c' ⟶ c)
    (x : (A.obj (op c)).obj d) (y : (B.obj (op d)).obj e) :
    ((tensor A B).map g.op).app e (tensorIn A B x y) = tensorIn A B ((A.map g.op).app d x) y := by
  simp only [tensor, tensorIn, profEquiv]
  erw [Limits.chosenCoend.map_apply]
  simp
  rfl

end AlgDB.Paper

namespace AlgDB.Bimodule

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S T : Schema 𝒯}

attribute [local instance] instance_hasColimits

namespace PA1

variable (N : Bimodule S T)

/-! ### The colimit presentation of `Λ_N I` -/

/-- The colimit leg `N(c) ⟶ Λ_N I` at the element `x ∈ I(c)`. -/
noncomputable def leg (I : Instance S) (c : S.Collage) (x : I.obj.obj c) :
    N.M.obj (op c) ⟶ N.Lambda.obj I :=
  (lamCocone N I).ι.app (CostructuredArrow.mk ((yE (op c)).symm x))

/-- Legs are compatible along `f : c ⟶ c'`. -/
theorem leg_map (I : Instance S) {c c' : S.Collage} (f : c ⟶ c') (x : I.obj.obj c) :
    leg N I c' (I.obj.map f x) = N.M.map f.op ≫ leg N I c x := by
  have w : (yInst S).map f.op ≫ (yE (op c)).symm x = (yE (op c')).symm (I.obj.map f x) := by
    apply (yE (op c')).injective
    rw [yE_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  exact ((lamCocone N I).w (CostructuredArrow.homMk (f.op) w :
    CostructuredArrow.mk ((yE (op c')).symm (I.obj.map f x)) ⟶
      CostructuredArrow.mk ((yE (op c)).symm x))).symm

/-- Legs are natural in `I`. -/
theorem leg_nat {I I' : Instance S} (φ : I ⟶ I') (c : S.Collage) (x : I.obj.obj c) :
    leg N I' c (φ.hom.app c x) = leg N I c x ≫ N.Lambda.map φ := by
  have e : (yE (op c)).symm (φ.hom.app c x) = (yE (op c)).symm x ≫ φ := by
    apply (yE (op c)).injective
    rw [yE_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Eq.trans ?_ (lamCocone_ι_map N φ (CostructuredArrow.mk ((yE (op c)).symm x))).symm
  unfold leg
  rw [e]
  rfl

theorem leg_eq (I : Instance S) (k : CostructuredArrow (yInst S) I) :
    (lamCocone N I).ι.app k = leg N I k.left.unop (yE k.left k.hom) := by
  obtain ⟨⟨c⟩, ⟨⟨⟩⟩, hk⟩ := k
  unfold leg
  rw [Equiv.symm_apply_apply]
  rfl

/-- Maps out of `Λ_N I` are determined by the legs. -/
theorem leg_ext {I : Instance S} {J : Instance T} {f g : N.Lambda.obj I ⟶ J}
    (h : ∀ c x, leg N I c x ≫ f = leg N I c x ≫ g) : f = g := by
  refine (lamIsColimit N I).hom_ext fun k => ?_
  rw [leg_eq]
  exact h _ _

/-- A compatible family out of the `N(c)` induces a map out of `Λ_N I`. -/
theorem leg_desc {I : Instance S} {J : Instance T}
    (ψ : ∀ c, I.obj.obj c → (N.M.obj (op c) ⟶ J))
    (hψ : ∀ (c c' : S.Collage) (f : c ⟶ c') (x : I.obj.obj c),
      ψ c' (I.obj.map f x) = N.M.map f.op ≫ ψ c x) :
    ∃ φ : N.Lambda.obj I ⟶ J, ∀ c x, leg N I c x ≫ φ = ψ c x := by
  let cc : Cocone (CostructuredArrow.proj (yInst S) I ⋙ N.M) :=
    { pt := J
      ι :=
        { app := fun k => ψ k.left.unop (yE k.left k.hom)
          naturality := fun k k' a => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            have h1 : yE k.left k.hom = I.obj.map a.left.unop (yE k'.left k'.hom) := by
              rw [← yE_naturality_left, CostructuredArrow.w a]
            change N.M.map a.left ≫ ψ k'.left.unop (yE k'.left k'.hom) = _
            rw [h1, hψ]
            rfl } }
  refine ⟨(lamIsColimit N I).desc cc, fun c x => ?_⟩
  refine ((lamIsColimit N I).fac cc _).trans ?_
  change ψ c (yE (op c) ((yE (op c)).symm x)) = ψ c x
  rw [Equiv.apply_symm_apply]

/-! ### Entity part: the coend -/

/-- The wedge `κ : I_e(s) × N_e(s, u) → (Λ_N I)_e(u)`. -/
noncomputable def kappa (I : Instance S) (s : S.E) (u : T.E) (x : I.obj.obj (.ent s))
    (y : ((Mee N).obj (op s)).obj u) : (N.Lambda.obj I).obj.obj (.ent u) :=
  (leg N I (.ent s) x).hom.app (.ent u) y

theorem kappa_dinat (I : Instance S) {s s' : S.E} (u : T.E) (g : s ⟶ s')
    (x : I.obj.obj (.ent s)) (y : ((Mee N).obj (op s')).obj u) :
    kappa N I s' u (I.obj.map (S.ιE.map g) x) y = kappa N I s u x (((Mee N).map g.op).app u y) := by
  exact congrArg (fun k => k.hom.app (.ent u) y) (leg_map N I (S.ιE.map g) x)

theorem kappa_natU (I : Instance S) (s : S.E) {u u' : T.E} (h : u ⟶ u')
    (x : I.obj.obj (.ent s)) (y : ((Mee N).obj (op s)).obj u) :
    kappa N I s u' x (((Mee N).obj (op s)).map h y) =
      (N.Lambda.obj I).obj.map (T.ιE.map h) (kappa N I s u x y) := by
  exact NatTrans.naturality_apply (leg N I (.ent s) x).hom (T.ιE.map h) y

theorem kappa_natI {I I' : Instance S} (φ : I ⟶ I') (s : S.E) (u : T.E)
    (x : I.obj.obj (.ent s)) (y : ((Mee N).obj (op s)).obj u) :
    kappa N I' s u (φ.hom.app _ x) y = (N.Lambda.map φ).hom.app _ (kappa N I s u x y) := by
  unfold kappa
  rw [leg_nat]
  rfl

/-! #### The test instance `HQ = [entity Q^{T_e(-,u)}, types 1]` -/

instance pfpConstPUnit : PreservesFiniteProducts ((Functor.const 𝒯).obj PUnit.{u+1}) where
  preserves _ := ⟨fun {_} => ⟨fun {_} _ => ⟨{
    lift := fun _ => TypeCat.ofHom fun _ => PUnit.unit
    fac := fun _ _ => rfl
    uniq := fun _ _ _ => rfl }⟩⟩⟩

/-- Entity part of `HQ`: `u' ↦ ((u' ⟶ u) → Q)`. -/
def HQE (u : T.E) (Q : Type u) : T.E ⥤ Type u where
  obj u' := (u' ⟶ u) → Q
  map a := TypeCat.ofHom fun φ k => φ (a ≫ k)
  map_id _ := by ext φ k; simp
  map_comp _ _ := by ext φ k; simp

/-- The test instance `HQ`: maps `X ⟶ HQ` are functions `X_e(u) → Q`. -/
noncomputable def HQ (u : T.E) (Q : Type u) : Instance T :=
  Instance.mk' T (HQE u Q) ((Functor.const 𝒯).obj PUnit.{u+1}) (fun _ _ _ _ => PUnit.unit)
    (fun _ _ _ _ => rfl) (by intros; rfl)

/-- A map into `HQ` from its entity components. -/
noncomputable def toHQ (u : T.E) (Q : Type u) (X : Instance T) (g : ∀ u', X.obj.obj (.ent u') → (u' ⟶ u) → Q)
    (hg : ∀ {u' u'' : T.E} (a : u' ⟶ u'') (z : X.obj.obj (.ent u')) (k : u'' ⟶ u),
      g u'' (X.obj.map (T.ιE.map a) z) k = g u' z (a ≫ k)) :
    X ⟶ HQ u Q :=
  ObjectProperty.homMk {
    app := fun c => match c with
      | .ent u' => TypeCat.ofHom (g u')
      | .ty _ => TypeCat.ofHom fun _ => PUnit.unit
    naturality := by
      rintro (a | s) (b | t) f
      · ext z
        funext k
        exact hg f z k
      · rfl
      · exact PEmpty.elim f
      · rfl }

theorem hq_ext {u : T.E} {Q : Type u} {X : Instance T} {a b : X ⟶ HQ u Q}
    (h : ∀ u' z, a.hom.app (.ent u') z = b.hom.app (.ent u') z) : a = b := by
  ext c z
  rcases c with u' | t
  · exact h u' z
  · rfl

/-- `N(ty t)` has no entity rows (via `α_N`). -/
def noRows {t : 𝒯} {u' : T.E} (z : (N.M.obj (op (.ty t))).obj.obj (.ent u')) : PEmpty :=
  (N.α.hom.app (op t)).hom.app (.ent u') z

/-- The cocone `N(c) ⟶ HQ` at `x ∈ I(c)` induced by `f`. -/
noncomputable def psiQ (I : Instance S) (u : T.E) (Q : Type u)
    (f : ∀ s : S.E, I.obj.obj (.ent s) → ((Mee N).obj (op s)).obj u → Q) :
    ∀ c, I.obj.obj c → (N.M.obj (op c) ⟶ HQ u Q)
  | .ent s, x => toHQ u Q _ (fun _ z k => f s x ((N.M.obj (op (.ent s))).obj.map (T.ιE.map k) z))
      (fun a z k => congrArg (f s x)
        (Functor.map_comp_apply (N.M.obj (op (.ent s))).obj (T.ιE.map a) (T.ιE.map k) z).symm)
  | .ty _, _ => toHQ u Q _ (fun _ z => PEmpty.elim (noRows N z)) (fun _ z => PEmpty.elim (noRows N z))

/-- **Sub-lemma (e).** `κ` is a universal wedge: `(Λ_N I)_e(u) = ∫^s I_e(s) × N_e(s, u)`. -/
theorem lam_e_universal (I : Instance S) (u : T.E) (Q : Type u)
    (f : ∀ s : S.E, I.obj.obj (.ent s) → ((Mee N).obj (op s)).obj u → Q)
    (hf : ∀ (s s' : S.E) (g : s ⟶ s') (x : I.obj.obj (.ent s)) (y : ((Mee N).obj (op s')).obj u),
      f s' (I.obj.map (S.ιE.map g) x) y = f s x (((Mee N).map g.op).app u y)) :
    ∃! h : (N.Lambda.obj I).obj.obj (.ent u) → Q, ∀ s x y, h (kappa N I s u x y) = f s x y := by
  have hψ : ∀ (c c' : S.Collage) (g : c ⟶ c') (x : I.obj.obj c),
      psiQ N I u Q f c' (I.obj.map g x) = N.M.map g.op ≫ psiQ N I u Q f c x := by
    rintro (s | t) (s' | t') g x
    · apply hq_ext
      intro u' z
      funext k
      change f s' (I.obj.map (S.ιE.map g) x) _ =
        f s x ((N.M.obj (op (.ent s))).obj.map (T.ιE.map k) ((N.M.map g.op).hom.app (.ent u') z))
      exact (hf s s' g x _).trans
        (congrArg (f s x) (NatTrans.naturality_apply (N.M.map g.op).hom (T.ιE.map k) z))
    · exact hq_ext fun u' z => PEmpty.elim (noRows N z)
    · exact PEmpty.elim g
    · exact hq_ext fun u' z => PEmpty.elim (noRows N z)
  obtain ⟨φ, hφ⟩ := leg_desc N (psiQ N I u Q f) hψ
  refine ⟨fun w => (φ.hom.app (.ent u) w) (𝟙 u), fun s x y => ?_, fun h hh => ?_⟩
  · change ((leg N I (.ent s) x ≫ φ).hom.app (.ent u) y) (𝟙 u) = _
    rw [hφ]
    change f s x ((N.M.obj (op (.ent s))).obj.map (T.ιE.map (𝟙 u)) y) = f s x y
    exact congrArg (f s x) (Functor.map_id_apply (N.M.obj (op (.ent s))).obj (.ent u) y)
  · have e : toHQ u Q (N.Lambda.obj I) (fun _ w k => h ((N.Lambda.obj I).obj.map (T.ιE.map k) w))
        (fun a w k => congrArg h
          (Functor.map_comp_apply (N.Lambda.obj I).obj (T.ιE.map a) (T.ιE.map k) w).symm) = φ := by
      apply leg_ext
      intro c x
      rw [hφ]
      apply hq_ext
      intro u' z
      rcases c with s | t
      · funext k
        change h ((N.Lambda.obj I).obj.map (T.ιE.map k) ((leg N I (.ent s) x).hom.app (.ent u') z)) =
          f s x ((N.M.obj (op (.ent s))).obj.map (T.ιE.map k) z)
        exact (congrArg h (NatTrans.naturality_apply (leg N I (.ent s) x).hom (T.ιE.map k) z).symm).trans
          (hh s x _)
      · exact PEmpty.elim (noRows N z)
    funext w
    have := congrArg (fun φ' : N.Lambda.obj I ⟶ HQ u Q => φ'.hom.app (.ent u) w (𝟙 u)) e
    refine Eq.trans ?_ this
    change h w = h ((N.Lambda.obj I).obj.map (T.ιE.map (𝟙 u)) w)
    exact congrArg h (Functor.map_id_apply (N.Lambda.obj I).obj (.ent u) w).symm

/-! ### Type part: the pushout in `𝒯-Alg` -/

/-- Naturality of `α_N⁻¹` at the identity element (S8.29 `triple_key`). -/
theorem alpha_key {t t' : 𝒯} (g : t ⟶ t') :
    (N.M.map (S.ιT.map g).op).hom.app (.ty t')
        ((N.α.inv.app (op t')).hom.app (.ty t') (𝟙 (T.ιT.obj t'))) =
      (N.M.obj (op (.ty t))).obj.map (T.ιT.map g)
        ((N.α.inv.app (op t)).hom.app (.ty t) (𝟙 (T.ιT.obj t))) :=
  triple_key (BimTriple.ofBimodule.obj N) g

/-- `j1 : I_t ⟶ (Λ_N I)_t`, `a ↦ leg(a)(α_N⁻¹ id)`. -/
noncomputable def j1I (I : Instance S) : (restrictT S).obj I ⟶ (restrictT T).obj (N.Lambda.obj I) where
  app t := TypeCat.ofHom fun a =>
    (leg N I (.ty t) a).hom.app (.ty t) ((N.α.inv.app (op t)).hom.app (.ty t) (𝟙 (T.ιT.obj t)))
  naturality := by
    intro t t' g
    ext a
    change (leg N I (.ty t') (I.obj.map (S.ιT.map g) a)).hom.app (.ty t') _ =
      (N.Lambda.obj I).obj.map (T.ιT.map g) ((leg N I (.ty t) a).hom.app (.ty t) _)
    refine (congrArg (fun k : N.M.obj (op (.ty t')) ⟶ N.Lambda.obj I => k.hom.app (.ty t')
      ((N.α.inv.app (op t')).hom.app (.ty t') (𝟙 (T.ιT.obj t')))) (leg_map N I (S.ιT.map g) a)).trans ?_
    refine (congrArg (fun z => (leg N I (.ty t) a).hom.app (.ty t') z) (alpha_key N g)).trans ?_
    exact NatTrans.naturality_apply (leg N I (.ty t) a).hom (T.ιT.map g) _

/-- `j2(x) : N_t(s) ⟶ (Λ_N I)_t` for `x ∈ I_e(s)`: the type part of the leg at `x`. -/
noncomputable def j2I (I : Instance S) (s : S.E) (x : I.obj.obj (.ent s)) :
    (Met N).obj (op s) ⟶ (restrictT T).obj (N.Lambda.obj I) :=
  Functor.whiskerLeft T.ιT (leg N I (.ent s) x).hom

theorem j2I_dinat (I : Instance S) {s s' : S.E} (g : s ⟶ s') (x : I.obj.obj (.ent s)) :
    j2I N I s' (I.obj.map (S.ιE.map g) x) = (Met N).map g.op ≫ j2I N I s x := by
  exact congrArg (fun k => Functor.whiskerLeft T.ιT k.hom) (leg_map N I (S.ιE.map g) x)

theorem j2I_natI {I I' : Instance S} (φ : I ⟶ I') (s : S.E) (x : I.obj.obj (.ent s)) :
    j2I N I' s (φ.hom.app _ x) = j2I N I s x ≫ (restrictT T).map (N.Lambda.map φ) := by
  unfold j2I
  rw [leg_nat]
  rfl

theorem j1I_natI {I I' : Instance S} (φ : I ⟶ I') :
    (restrictT S).map φ ≫ j1I N I' = j1I N I ≫ (restrictT T).map (N.Lambda.map φ) := by
  ext t a
  exact congrArg (fun k => k.hom.app (.ty t) ((N.α.inv.app (op t)).hom.app (.ty t) (𝟙 (T.ιT.obj t))))
    (leg_nat N φ (.ty t) a)

/-- The square of A.1 commutes: `j1 ∘ M_o = j2 ∘ (M_e ⊗ N_r)`. -/
theorem j1I_attr (I : Instance S) (s : S.E) (t : 𝒯) (x : I.obj.obj (.ent s))
    (o : (S.O.obj (op s)).obj t) :
    (j1I N I).app t (I.obj.map (S.attr o) x) = (j2I N I s x).app t (((Mr N).app (op s)).app t o) := by
  change (leg N I (.ty t) (I.obj.map (S.attr o) x)).hom.app (.ty t) _ = _
  rw [leg_map]
  rfl

/-! #### `α_N` on rows, and the test instance `GA = [entity Nat(T_o(-), A), types A]` -/

/-- An element of `N(ty t)(c')` read through `α_N` as an arrow `ty t ⟶ c'`. -/
def aH {t : 𝒯} {c' : T.Collage} (z : (N.M.obj (op (.ty t))).obj.obj c') :
    (Schema.Collage.ty t : T.Collage) ⟶ c' :=
  (N.α.hom.app (op t)).hom.app c' z

/-- The type-side version of `aH`. -/
def aT {t t' : 𝒯} (z : (N.M.obj (op (.ty t))).obj.obj (.ty t')) : t ⟶ t' := aH N z

/-- The inverse of `aH`. -/
def aI {t : 𝒯} {c' : T.Collage} (g : (Schema.Collage.ty t : T.Collage) ⟶ c') :
    (N.M.obj (op (.ty t))).obj.obj c' :=
  (N.α.inv.app (op t)).hom.app c' g

theorem aI_aH {t : 𝒯} {c' : T.Collage} (z : (N.M.obj (op (.ty t))).obj.obj c') : aI N (aH N z) = z :=
  congrArg (fun k => k.hom.app c' z) (N.α.hom_inv_id_app (op t))

theorem aH_aI {t : 𝒯} {c' : T.Collage} (g : (Schema.Collage.ty t : T.Collage) ⟶ c') : aH N (aI N g) = g :=
  congrArg (fun k => k.hom.app c' g) (N.α.inv_hom_id_app (op t))

theorem aI_map {t : 𝒯} {c' c'' : T.Collage} (g : (Schema.Collage.ty t : T.Collage) ⟶ c') (h : c' ⟶ c'') :
    aI N (g ≫ h) = (N.M.obj (op (.ty t))).obj.map h (aI N g) :=
  NatTrans.naturality_apply (N.α.inv.app (op t)).hom h g

/-- Yoneda: every row of `N(ty t)` is a translate of `α_N⁻¹ id`. -/
theorem yon {t : 𝒯} {c' : T.Collage} (z : (N.M.obj (op (.ty t))).obj.obj c') :
    (N.M.obj (op (.ty t))).obj.map (aH N z) (aI N (𝟙 _)) = z := by
  rw [← aI_map, Category.id_comp, aI_aH]

theorem aT_natT {t t' t'' : 𝒯} (g : t ⟶ t') (z : (N.M.obj (op (.ty t'))).obj.obj (.ty t'')) :
    aT N ((N.M.map (S.ιT.map g).op).hom.app (.ty t'') z) = g ≫ aT N z :=
  congrArg (fun k => k.hom.app (.ty t'') z) (N.α.hom.naturality g.op)

theorem aT_natC {t t' t'' : 𝒯} (g : t' ⟶ t'') (z : (N.M.obj (op (.ty t))).obj.obj (.ty t')) :
    aT N ((N.M.obj (op (.ty t))).obj.map (T.ιT.map g) z) = aT N z ≫ g :=
  NatTrans.naturality_apply (N.α.hom.app (op t)).hom (T.ιT.map g) z

/-- Entity part of `GA`: `u' ↦ Nat(T_o(u', -), A)`. -/
def GAE (A : 𝒯 ⥤ Type u) : T.E ⥤ Type u where
  obj u' := T.O.obj (op u') ⟶ A
  map a := TypeCat.ofHom fun φ => T.O.map a.op ≫ φ
  map_id _ := by ext φ; simp
  map_comp _ _ := by ext φ; simp

/-- The test instance `GA`: maps `X ⟶ GA` are maps `X_t ⟶ A`. -/
noncomputable def GA (A : 𝒯 ⥤ Type u) [PreservesFiniteProducts A] : Instance T :=
  Instance.mk' T (GAE A) A (fun _ t o φ => φ.app t o) (by intros; rfl)
    (fun _ _ _ g o φ => NatTrans.naturality_apply φ g o)

/-- A map into `GA` from a map of type parts. -/
noncomputable def toGA (A : 𝒯 ⥤ Type u) [PreservesFiniteProducts A] (X : Instance T)
    (p : (restrictT T).obj X ⟶ A) : X ⟶ GA A :=
  ObjectProperty.homMk {
    app := fun c => match c with
      | .ent _ => TypeCat.ofHom fun z =>
          { app := fun t => TypeCat.ofHom fun o => p.app t (X.obj.map (T.attr o) z)
            naturality := fun t t' g => by
              ext o
              exact (congrArg (p.app t') (Functor.map_comp_apply X.obj (T.attr o) (T.ιT.map g) z)).trans
                (NatTrans.naturality_apply p g _) }
      | .ty t => p.app t
    naturality := by
      rintro (a | s) (b | t) f
      · ext z
        refine NatTrans.ext (funext fun t => ?_)
        ext o
        exact congrArg (p.app t) (Functor.map_comp_apply X.obj f (T.attr o) z).symm
      · rfl
      · exact PEmpty.elim f
      · exact p.naturality f }

theorem ga_ext {A : 𝒯 ⥤ Type u} [PreservesFiniteProducts A] {X : Instance T} {a b : X ⟶ GA A}
    (h : ∀ t z, a.hom.app (.ty t) z = b.hom.app (.ty t) z) : a = b := by
  ext c z
  rcases c with u' | t
  · refine NatTrans.ext (funext fun t => ?_)
    ext o
    have ha := NatTrans.naturality_apply a.hom (T.attr o) z
    have hb := NatTrans.naturality_apply b.hom (T.attr o) z
    exact ha.symm.trans ((h t _).trans hb)
  · exact h t z

/-- The type-part map `N(ty t)_t ⟶ A` at `a ∈ I_t(t)`: `z ↦ A(α z)(i1 a)`. -/
noncomputable def pA (A : 𝒯 ⥤ Type u) (I : Instance S) (i1 : (restrictT S).obj I ⟶ A) (t : 𝒯)
    (a : I.obj.obj (.ty t)) : (restrictT T).obj (N.M.obj (op (.ty t))) ⟶ A where
  app t'' := TypeCat.ofHom fun z => A.map (aT N z) (i1.app t a)
  naturality := fun t' t'' g => by
    ext z
    change A.map (aT N ((N.M.obj (op (.ty t))).obj.map (T.ιT.map g) z)) (i1.app t a) =
      A.map g (A.map (aT N z) (i1.app t a))
    exact (congrArg (fun k => A.map k (i1.app t a)) (aT_natC N g z)).trans
      (Functor.map_comp_apply A _ _ _)

/-- The cocone `N(c) ⟶ GA` at `x ∈ I(c)`. -/
noncomputable def psiA (A : 𝒯 ⥤ Type u) [PreservesFiniteProducts A] (I : Instance S)
    (i1 : (restrictT S).obj I ⟶ A) (i2 : ∀ s : S.E, I.obj.obj (.ent s) → ((Met N).obj (op s) ⟶ A)) :
    ∀ c, I.obj.obj c → (N.M.obj (op c) ⟶ GA A)
  | .ent s, x => toGA A _ (i2 s x)
  | .ty t, a => toGA A _ (pA N A I i1 t a)

/-- **Sub-lemma (t).** `(j1, j2)` is universal among cocones into a `𝒯`-algebra `A`. -/
theorem lam_t_universal (I : Instance S) (A : 𝒯 ⥤ Type u) [PreservesFiniteProducts A]
    (i1 : (restrictT S).obj I ⟶ A) (i2 : ∀ s : S.E, I.obj.obj (.ent s) → ((Met N).obj (op s) ⟶ A))
    (h1 : ∀ (s s' : S.E) (g : s ⟶ s') (x : I.obj.obj (.ent s)),
      i2 s' (I.obj.map (S.ιE.map g) x) = (Met N).map g.op ≫ i2 s x)
    (h3 : ∀ (s : S.E) (t : 𝒯) (x : I.obj.obj (.ent s)) (o : (S.O.obj (op s)).obj t),
      i1.app t (I.obj.map (S.attr o) x) = (i2 s x).app t (((Mr N).app (op s)).app t o)) :
    ∃! w : (restrictT T).obj (N.Lambda.obj I) ⟶ A, j1I N I ≫ w = i1 ∧ ∀ s x, j2I N I s x ≫ w = i2 s x := by
  have hψ : ∀ (c c' : S.Collage) (g : c ⟶ c') (x : I.obj.obj c),
      psiA N A I i1 i2 c' (I.obj.map g x) = N.M.map g.op ≫ psiA N A I i1 i2 c x := by
    rintro (s | t) (s' | t') g x
    · apply ga_ext
      intro t z
      exact congrArg (fun k => k.app t z) (h1 s s' g x)
    · apply ga_ext
      intro t'' z
      change A.map (aT N z) (i1.app t' (I.obj.map (S.attr g) x)) =
        (i2 s x).app t'' ((N.M.map (S.attr g).op).hom.app (.ty t'') z)
      refine (congrArg (A.map (aT N z)) (h3 s t' x g)).trans ?_
      refine (NatTrans.naturality_apply (i2 s x) (aT N z) _).symm.trans ?_
      refine congrArg ((i2 s x).app t'') ?_
      refine (NatTrans.naturality_apply (N.M.map (S.attr g).op).hom (aH N z) _).symm.trans ?_
      exact congrArg ((N.M.map (S.attr g).op).hom.app (.ty t'')) (yon N z)
    · exact PEmpty.elim g
    · apply ga_ext
      intro t'' z
      change A.map (aT N z) (i1.app t' (I.obj.map (S.ιT.map g) x)) =
        A.map (aT N ((N.M.map (S.ιT.map g).op).hom.app (.ty t'') z)) (i1.app t x)
      refine Eq.trans ?_ (congrArg (fun k => A.map k (i1.app t x)) (aT_natT N g z)).symm
      exact (congrArg (A.map (aT N z)) (NatTrans.naturality_apply i1 g x)).trans
        (Functor.map_comp_apply A g (aT N z) _).symm
  obtain ⟨φ, hφ⟩ := leg_desc N (psiA N A I i1 i2) hψ
  let w : (restrictT T).obj (N.Lambda.obj I) ⟶ A :=
    { app := fun t => φ.hom.app (.ty t)
      naturality := fun _ _ g => φ.hom.naturality (T.ιT.map g) }
  refine ⟨w, ⟨?_, fun s x => ?_⟩, fun w' hw' => ?_⟩
  · ext t a
    refine (congrArg (fun k => k.hom.app (.ty t) (aI N (𝟙 (Schema.Collage.ty t)))) (hφ (.ty t) a)).trans ?_
    change A.map (aT N (aI N (𝟙 (Schema.Collage.ty t)))) (i1.app t a) = i1.app t a
    unfold aT
    rw [aH_aI]
    exact Functor.map_id_apply A t _
  · ext t z
    exact congrArg (fun k => k.hom.app (.ty t) z) (hφ (.ent s) x)
  · obtain ⟨hw1, hw2⟩ := hw'
    have e : toGA A (N.Lambda.obj I) w' = φ := by
      apply leg_ext
      intro c x
      rw [hφ]
      apply ga_ext
      intro t'' z
      rcases c with s | t
      · exact congrArg (fun k => k.app t'' z) (hw2 s x)
      · change w'.app t'' ((leg N I (.ty t) x).hom.app (.ty t'') z) = A.map (aT N z) (i1.app t x)
        calc w'.app t'' ((leg N I (.ty t) x).hom.app (.ty t'') z)
            = w'.app t'' ((leg N I (.ty t) x).hom.app (.ty t'')
                ((N.M.obj (op (.ty t))).obj.map (aH N z) (aI N (𝟙 _)))) := by rw [yon]
          _ = w'.app t'' ((N.Lambda.obj I).obj.map (aH N z)
                ((leg N I (.ty t) x).hom.app (.ty t) (aI N (𝟙 _)))) :=
              congrArg (w'.app t'') (NatTrans.naturality_apply (leg N I (.ty t) x).hom (aH N z) _)
          _ = A.map (aT N z) (w'.app t ((leg N I (.ty t) x).hom.app (.ty t) (aI N (𝟙 _)))) :=
              NatTrans.naturality_apply w' (aT N z) _
          _ = A.map (aT N z) (i1.app t x) :=
              congrArg (A.map (aT N z)) (congrArg (fun k => k.app t x) hw1)
    ext t v
    exact congrArg (fun k : N.Lambda.obj I ⟶ GA A => k.hom.app (.ty t) v) e

end PA1

open PA1

/-! ### Bimodule level -/

/-- `j1 : M_t ⟶ (M ⊙ N)_t`, natural in `r`. -/
noncomputable def compJ1 (M : Bimodule R S) (N : Bimodule S T) : Met M ⟶ Met (M.comp N) where
  app r := j1I N (M.M.obj (op (R.ιE.obj r.unop)))
  naturality := by
    intro r r' f
    exact j1I_natI N (M.M.map (R.ιE.op.map f))

theorem PA1.lambdaUnit_eq (N : Bimodule S T) (c : S.Collage) :
    N.lambdaUnit.app (op c) = leg N ((yInst S).obj (op c)) c (𝟙 c) := by
  have e : (yE (X := (yInst S).obj (op c)) (op c)).symm (𝟙 c) = 𝟙 _ :=
    (Equiv.symm_apply_eq _).mpr rfl
  have h2 : (lamCocone N ((yInst S).obj (op c))).ι.app (CostructuredArrow.mk (𝟙 _)) =
      N.lambdaUnit.app (op c) ≫ N.Lambda.map (𝟙 _) := rfl
  unfold leg
  rw [e, h2]
  have h3 : N.Lambda.map (𝟙 ((yInst S).obj (op c))) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  erw [h3, Category.comp_id]

theorem comp_alpha_inv (M : Bimodule R S) (N : Bimodule S T) (t : 𝒯) :
    (M.comp N).α.inv.app (op t) =
      N.α.inv.app (op t) ≫ N.lambdaUnit.app (op (.ty t)) ≫ N.Lambda.map (M.α.inv.app (op t)) := by
  simp [Bimodule.comp, postcomp, lambdaTypeIso]
  rfl

/-- `(M ⊙ N)_r = M_r ; j1`. -/
theorem comp_Mr (M : Bimodule R S) (N : Bimodule S T) : Mr (M.comp N) = Mr M ≫ compJ1 M N := by
  ext ⟨r⟩ t o
  have key : (M.comp N).α.inv.app (op t) ≫ (M.comp N).M.map (R.attr o).op =
      N.α.inv.app (op t) ≫ leg N (M.M.obj (op (.ent r))) (.ty t) (MrElt M r t o) := by
    rw [comp_alpha_inv]
    change (N.α.inv.app (op t) ≫ N.lambdaUnit.app (op (.ty t)) ≫ N.Lambda.map (M.α.inv.app (op t))) ≫
      N.Lambda.map (M.M.map (R.attr o).op) = _
    have fact : N.lambdaUnit.app (op (.ty t)) ≫
        N.Lambda.map (M.α.inv.app (op t) ≫ M.M.map (R.attr o).op) =
          leg N (M.M.obj (op (.ent r))) (.ty t) (MrElt M r t o) := by
      rw [PA1.lambdaUnit_eq]
      exact (leg_nat N (M.α.inv.app (op t) ≫ M.M.map (R.attr o).op) (.ty t)
        (𝟙 (Schema.Collage.ty t) : ((yInst S).obj (op (.ty t))).obj.obj (.ty t))).symm
    exact (Category.assoc _ _ _).trans (congrArg (N.α.inv.app (op t) ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (N.Lambda.map_comp _ _).symm).trans fact)))
  exact congrArg (fun f => f.hom.app (.ty t) (𝟙 (T.ιT.obj t))) key

/-- `(M ⊙ N)_o(κ(x, y), o) = j2(x)(N_o(y, o))`. -/
theorem comp_Mo (M : Bimodule R S) (N : Bimodule S T) (r : R.E) (s : S.E) (u : T.E) (t : 𝒯)
    (x : ((Mee M).obj (op r)).obj s) (y : ((Mee N).obj (op s)).obj u)
    (o : (T.O.obj (op u)).obj t) :
    Mo (M.comp N) r u t (kappa N (M.M.obj (op (.ent r))) s u x y) o =
      (j2I N (M.M.obj (op (.ent r))) s x).app t (Mo N s u t y o) := by
  exact (NatTrans.naturality_apply (leg N _ _ x).hom (T.attr o) y).symm

/-- The entity half of A.1: a universal wedge `κ` presenting `(M ⊙ N)_e`. -/
theorem comp_e_wedge (M : Bimodule R S) (N : Bimodule S T) :
    ∃ (κ : ∀ (r : R.E) (s : S.E) (u : T.E), ((Mee M).obj (op r)).obj s →
          ((Mee N).obj (op s)).obj u → ((Mee (M.comp N)).obj (op r)).obj u),
      (∀ (r : R.E) (s s' : S.E) (u : T.E) (g : s ⟶ s') (x : ((Mee M).obj (op r)).obj s)
          (y : ((Mee N).obj (op s')).obj u),
        κ r s' u (((Mee M).obj (op r)).map g x) y = κ r s u x (((Mee N).map g.op).app u y)) ∧
      (∀ (r : R.E) (s : S.E) (u u' : T.E) (h : u ⟶ u') (x : ((Mee M).obj (op r)).obj s)
          (y : ((Mee N).obj (op s)).obj u),
        κ r s u' x (((Mee N).obj (op s)).map h y) = ((Mee (M.comp N)).obj (op r)).map h (κ r s u x y)) ∧
      (∀ (r r' : R.E) (g : r' ⟶ r) (s : S.E) (u : T.E) (x : ((Mee M).obj (op r)).obj s)
          (y : ((Mee N).obj (op s)).obj u),
        κ r' s u (((Mee M).map g.op).app s x) y = ((Mee (M.comp N)).map g.op).app u (κ r s u x y)) ∧
      (∀ (r : R.E) (u : T.E) (Q : Type u)
          (f : ∀ s : S.E, ((Mee M).obj (op r)).obj s → ((Mee N).obj (op s)).obj u → Q),
        (∀ (s s' : S.E) (g : s ⟶ s') (x : ((Mee M).obj (op r)).obj s)
            (y : ((Mee N).obj (op s')).obj u),
          f s' (((Mee M).obj (op r)).map g x) y = f s x (((Mee N).map g.op).app u y)) →
        ∃! h : ((Mee (M.comp N)).obj (op r)).obj u → Q, ∀ s x y, h (κ r s u x y) = f s x y) :=
  ⟨fun r s u x y => kappa N (M.M.obj (op (.ent r))) s u x y,
    fun _ _ _ u g x y => kappa_dinat N _ u g x y,
    fun _ s _ _ h x y => kappa_natU N _ s h x y,
    fun _ _ g s u x y => kappa_natI N (M.M.map (R.ιE.map g).op) s u x y,
    fun _ u Q f hf => lam_e_universal N _ u Q f hf⟩

/-- A profunctor with a universal wedge, natural in both ends, is the tensor `A ⊙ B` (S2.5). -/
theorem tensor_iso_of_wedge {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    (A : Paper.Prof.{u} C D) (B : Paper.Prof.{u} D E) (F : Paper.Prof.{u} C E)
    (κ : ∀ (c : C) (d : D) (e : E), (A.obj (op c)).obj d → (B.obj (op d)).obj e → (F.obj (op c)).obj e)
    (hdin : ∀ (c : C) (d d' : D) (e : E) (g : d ⟶ d') (x : (A.obj (op c)).obj d)
        (y : (B.obj (op d')).obj e),
      κ c d' e ((A.obj (op c)).map g x) y = κ c d e x ((B.map g.op).app e y))
    (hnatE : ∀ (c : C) (d : D) (e e' : E) (h : e ⟶ e') (x : (A.obj (op c)).obj d)
        (y : (B.obj (op d)).obj e),
      κ c d e' x ((B.obj (op d)).map h y) = (F.obj (op c)).map h (κ c d e x y))
    (hnatC : ∀ (c c' : C) (g : c' ⟶ c) (d : D) (e : E) (x : (A.obj (op c)).obj d)
        (y : (B.obj (op d)).obj e),
      κ c' d e ((A.map g.op).app d x) y = (F.map g.op).app e (κ c d e x y))
    (huniv : ∀ (c : C) (e : E) (Q : Type u)
        (f : ∀ d : D, (A.obj (op c)).obj d → (B.obj (op d)).obj e → Q),
      (∀ (d d' : D) (g : d ⟶ d') (x : (A.obj (op c)).obj d) (y : (B.obj (op d')).obj e),
        f d' ((A.obj (op c)).map g x) y = f d x ((B.map g.op).app e y)) →
      ∃! h : (F.obj (op c)).obj e → Q, ∀ d x y, h (κ c d e x y) = f d x y) :
    ∃ i : F ≅ Paper.tensor A B, ∀ (c : C) (d : D) (e : E) (x : (A.obj (op c)).obj d)
      (y : (B.obj (op d)).obj e), (i.hom.app (op c)).app e (κ c d e x y) = Paper.tensorIn A B x y := by
  -- the comparison `A ⊙ B ⟶ F`, out of the quotient
  let bk : ∀ (c : C) (e : E), ((Paper.tensor A B).obj (op c)).obj e → (F.obj (op c)).obj e :=
    fun c e => Quot.lift (fun p => κ c p.1.unop e p.2.1 p.2.2) (fun _ _ h => by
      cases h with
      | mk f z => exact hdin c _ _ e f.unop z.1 z.2)
  -- the comparison `F ⟶ A ⊙ B`, from the universal wedge
  have hdT : ∀ (c : C) (e : E) (d d' : D) (g : d ⟶ d') (x : (A.obj (op c)).obj d)
      (y : (B.obj (op d')).obj e),
      Paper.tensorIn A B ((A.obj (op c)).map g x) y = Paper.tensorIn A B x ((B.map g.op).app e y) :=
    fun c e _ _ g x y => Quot.sound (by
      exact Limits.Types.coendRel.mk
        (F := ((Paper.profEquiv C D).functor.obj A).compDiagram ((Paper.profEquiv D E).functor.obj B)
          (op c) (op e)) g.op (x, y))
  choose fw hfw using fun c e => (huniv c e _ (fun d x y => Paper.tensorIn A B x y) (hdT c e)).exists
  have bk_fw : ∀ c e z, bk c e (fw c e z) = z := by
    intro c e z
    have := (huniv c e _ (fun d x y => κ c d e x y) (fun d d' g x y => hdin c d d' e g x y)).unique
      (y₁ := fun z => bk c e (fw c e z)) (y₂ := id) (fun d x y => by
        change bk c e (fw c e (κ c d e x y)) = κ c d e x y
        rw [hfw]
        rfl) (fun _ _ _ => rfl)
    exact congrFun this z
  have fw_bk : ∀ c e t, fw c e (bk c e t) = t := by
    intro c e t
    revert t
    refine Quot.ind ?_
    rintro ⟨j, x, y⟩
    exact hfw c e j.unop x y
  let iC : ∀ X : Cᵒᵖ, (Paper.tensor A B).obj X ≅ F.obj X := fun X => NatIso.ofComponents
    (fun e =>
      { hom := TypeCat.ofHom (bk X.unop e)
        inv := TypeCat.ofHom (fw X.unop e)
        hom_inv_id := by
          ext t
          exact fw_bk X.unop e t
        inv_hom_id := by
          ext z
          exact bk_fw X.unop e z })
    (fun {e e'} h => by
      ext t
      revert t
      refine Quot.ind ?_
      rintro ⟨j, x, y⟩
      exact (congrArg (bk X.unop e') (Paper.tensorIn_mapE A B h x y)).trans
        (hnatE X.unop j.unop e e' h x y))
  let i' : Paper.tensor A B ≅ F := NatIso.ofComponents iC (fun {X X'} g => by
    ext e t
    revert t
    refine Quot.ind ?_
    rintro ⟨j, x, y⟩
    exact (congrArg (bk X'.unop e) (Paper.tensorIn_mapC A B g.unop x y)).trans
      (hnatC X.unop X'.unop g.unop j.unop e x y))
  exact ⟨i'.symm, fun c d e x y => hfw c e d x y⟩

end AlgDB.Bimodule
