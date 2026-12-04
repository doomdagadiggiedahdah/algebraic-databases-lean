import AlgDB.Paper.PA_1
import AlgDB.Paper.PA_1_parts
import AlgDB.Bicat.Horizontal

/-!
# Proposition A.3: horizontal composition of 2-cells in components

`ref/paper.txt` lines 6054-6100:

Proposition A.3. The horizontal composition of 2-cells in 𝔻ata, for θ : M ⇒ F M' G over R ⇸ S and φ : N ⇒ G N' H over S ⇸ T, is given by Proposition 8.22 as (θ ⊙ φ)_e = θ_e ⊙ φ_e, while (θ ⊙ φ)_t is induced by a diagram whose top row is M_t ←M_o− M_e ⊗ S_o −M_e⊗N_r→ M_e ⊗ N_t, whose bottom row is the same for M', N' (restricted along F̂_e), and whose vertical maps are θ_t, θ_e ⊗ G_o and θ_e ⊗ φ_t. Here (M ⊙ N)_t and (M′ ⊙ N′)_t are the pushouts of the top and bottom rows, by Proposition A.1.

Phase-1 encoding: **globular 2-cells only** (F, G, H identities), using the phase-1 bicategory
shortcut `HData.bicategory`, whose horizontal composite of `θ : M ⟶ M'`, `φ : N ⟶ N'` is
`θ ▷ N ≫ M' ◁ φ` (`hcomp`, via `Bimodule.whiskerRight`/`whiskerLeft`, cf. `HData.comp_eq`).
The framed version (general vertical boundaries F, G, H) is not formalised here; it depends on the framed `Double/` development.
* `eMap f`, `tMap f`: the `e`/`t` components `M_e ⟶ M'_e`, `M_t ⟶ M'_t` of a bimodule morphism
  (P8.22's `thetaE`/`thetaT` for identity boundaries), and `tensorMap` the ℙrof tensor `a ⊙ b`.
* `PA_3_e`: there is a family of isos `(M⊙N)_e ≅ M_e ⊙ N_e` (A.1) natural in both bimodules, i.e.
  under it `(θ⊙φ)_e` is `θ_e ⊙ φ_e`.
* `PA_3_t`: there are pushout legs `j1 M N : M_t ⟶ (M⊙N)_t`, `j2 M N x : N_t(s) ⟶ (M⊙N)_t(r)`
  exhibiting every `(M⊙N)_t` as the A.1 pushout (`IsTPushout`), such that `(θ⊙φ)_t` is the map
  induced on pushouts: `j1 ; (θ⊙φ)_t = θ_t ; j1'` and `j2 x ; (θ⊙φ)_t = φ_t ; j2' (θ_e x)`.
-/

universe u

namespace AlgDB.Bimodule

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S T : Schema 𝒯}

/-- Horizontal composite of globular 2-cells, `θ ⊙ φ := θ ▷ N ≫ M' ◁ φ`. -/
noncomputable def hcomp {M M' : Bimodule R S} {N N' : Bimodule S T} (θ : M ⟶ M') (φ : N ⟶ N') :
    M.comp N ⟶ M'.comp N' :=
  whiskerRight θ N ≫ whiskerLeft M' φ

/-- The entity component `f_e : M_e ⟶ M'_e` of a bimodule morphism. -/
noncomputable def eMap {M M' : Bimodule R S} (f : M ⟶ M') : Mee M ⟶ Mee M' :=
  Functor.whiskerRight (Functor.whiskerLeft R.ιE.op f.φ) (restrictE S)

/-- The type component `f_t : M_t ⟶ M'_t` of a bimodule morphism. -/
noncomputable def tMap {M M' : Bimodule R S} (f : M ⟶ M') : Met M ⟶ Met M' :=
  Functor.whiskerRight (Functor.whiskerLeft R.ιE.op f.φ) (restrictT S)

/-- The ℙrof tensor of 2-cells, `a ⊙ b : M ⊙ N ⟶ M' ⊙ N'`. -/
noncomputable def tensorMap {C D E : Type u} [SmallCategory C] [SmallCategory D]
    [SmallCategory E] {M M' : Paper.Prof.{u} C D} {N N' : Paper.Prof.{u} D E}
    (a : M ⟶ M') (b : N ⟶ N') : Paper.tensor M N ⟶ Paper.tensor M' N' :=
  (Paper.profEquiv C E).inverse.map
    (Profunctor.whiskerRight ((Paper.profEquiv D E).functor.obj N)
        ((Paper.profEquiv C D).functor.map a) ≫
      Profunctor.whiskerLeft ((Paper.profEquiv C D).functor.obj M')
        ((Paper.profEquiv D E).functor.map b))

/-- `(j1, j2)` exhibits `Met (M ⊙ N)` as the A.1 pushout of `M_t ← M_e ⊗ S_o → M_e ⊗ N_t` in
`[R_eᵒᵖ, Type-Alg]` (the cocone and universality clauses of `PA_1`). -/
def IsTPushout (M : Bimodule R S) (N : Bimodule S T) (j1 : Met M ⟶ Met (M.comp N))
    (j2 : ∀ (r : R.E) (s : S.E), ((Mee M).obj (op r)).obj s →
      ((Met N).obj (op s) ⟶ (Met (M.comp N)).obj (op r))) : Prop :=
  IsTCocone M N (Met (M.comp N)) j1 j2 ∧
  ∀ (P : R.Eᵒᵖ ⥤ 𝒯 ⥤ Type u), (∀ r, PreservesFiniteProducts (P.obj r)) →
    ∀ (i1 : Met M ⟶ P)
      (i2 : ∀ (r : R.E) (s : S.E), ((Mee M).obj (op r)).obj s →
        ((Met N).obj (op s) ⟶ P.obj (op r))),
      IsTCocone M N P i1 i2 →
      ∃! w : Met (M.comp N) ⟶ P, j1 ≫ w = i1 ∧ ∀ r s x, j2 r s x ≫ w.app (op r) = i2 r s x


/-! ### Proof infrastructure: the PA.1 legs are natural in `N` -/

namespace PA3

open PA1

attribute [local instance] instance_hasColimits

theorem leg_natN {N N' : Bimodule S T} (η : N ⟶ N') (I : Instance S) (c : S.Collage)
    (x : I.obj.obj c) : leg N I c x ≫ (lambdaMap η).app I = η.φ.app (op c) ≫ leg N' I c x := by
  change (N.lambdaUnit.app (op c) ≫ N.Lambda.map _) ≫ _ =
    _ ≫ (N'.lambdaUnit.app (op c) ≫ N'.Lambda.map _)
  rw [Category.assoc, (lambdaMap η).naturality, lambdaUnit_lambdaMap_app_assoc]

theorem kappa_natN {N N' : Bimodule S T} (η : N ⟶ N') (I : Instance S) (s : S.E) (u : T.E)
    (x : I.obj.obj (.ent s)) (y : ((Mee N).obj (op s)).obj u) :
    kappa N' I s u x (((eMap η).app (op s)).app u y) =
      ((lambdaMap η).app I).hom.app _ (kappa N I s u x y) := by
  have h := congrArg (fun f => f.hom.app (Schema.Collage.ent u) y) (leg_natN η I (.ent s) x)
  exact h.symm

theorem j2I_natN {N N' : Bimodule S T} (η : N ⟶ N') (I : Instance S) (s : S.E)
    (x : I.obj.obj (.ent s)) :
    j2I N I s x ≫ (restrictT T).map ((lambdaMap η).app I) = (tMap η).app (op s) ≫ j2I N' I s x := by
  have h := congrArg (fun f => Functor.whiskerLeft T.ιT f.hom) (leg_natN η I (.ent s) x)
  exact h

theorem j1I_natN {N N' : Bimodule S T} (η : N ⟶ N') (I : Instance S) :
    j1I N I ≫ (restrictT T).map ((lambdaMap η).app I) = j1I N' I := by
  have hα : N.α.inv ≫ Functor.whiskerLeft S.ιT.op η.φ = N'.α.inv := by
    rw [Iso.inv_comp_eq, ← η.comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  ext t a
  have h := congrArg (fun f => f.hom.app (Schema.Collage.ty t)
      ((N.α.inv.app (op t)).hom.app (.ty t) (𝟙 (T.ιT.obj t)))) (leg_natN η I (.ty t) a)
  have h2 := congrArg (fun f => (f.app (op t)).hom.app (Schema.Collage.ty t) (𝟙 (T.ιT.obj t))) hα
  simp only at h h2
  exact h.trans (congrArg (ConcreteCategory.hom ((leg N' I (.ty t) a).hom.app (.ty t))) h2)

theorem tensorMap_tensorIn {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {A A' : Paper.Prof.{u} C D} {B B' : Paper.Prof.{u} D E} (a : A ⟶ A') (b : B ⟶ B')
    {c : C} {d : D} {e : E} (x : (A.obj (op c)).obj d) (y : (B.obj (op d)).obj e) :
    ((tensorMap a b).app (op c)).app e (Paper.tensorIn A B x y) =
      Paper.tensorIn A' B' ((a.app (op c)).app d x) ((b.app (op d)).app e y) := by
  rfl

end PA3

open PA1 PA3

/-- **A.3, `e` component (globular).** `(θ ⊙ φ)_e = θ_e ⊙ φ_e` under a family of A.1 isos
`(M⊙N)_e ≅ M_e ⊙ N_e` natural in `M` and `N`. -/
theorem PA_3_e :
    ∃ e : ∀ (M : Bimodule R S) (N : Bimodule S T), Mee (M.comp N) ≅ Paper.tensor (Mee M) (Mee N),
      ∀ {M M' : Bimodule R S} {N N' : Bimodule S T} (θ : M ⟶ M') (φ : N ⟶ N'),
        eMap (hcomp θ φ) ≫ (e M' N').hom = (e M N).hom ≫ tensorMap (eMap θ) (eMap φ) := by
  have H : ∀ (M : Bimodule R S) (N : Bimodule S T),
      ∃ i : Mee (M.comp N) ≅ Paper.tensor (Mee M) (Mee N),
        ∀ (r : R.E) (s : S.E) (u : T.E) (x : ((Mee M).obj (op r)).obj s)
          (y : ((Mee N).obj (op s)).obj u),
          (i.hom.app (op r)).app u (kappa N (M.M.obj (op (R.ιE.obj r))) s u x y) =
            Paper.tensorIn (Mee M) (Mee N) x y :=
    fun M N => tensor_iso_of_wedge (Mee M) (Mee N) (Mee (M.comp N))
      (fun r s u x y => kappa N (M.M.obj (op (R.ιE.obj r))) s u x y)
      (fun _ _ _ u g x y => kappa_dinat N _ u g x y)
      (fun _ s _ _ h x y => kappa_natU N _ s h x y)
      (fun _ _ g s u x y => kappa_natI N (M.M.map (R.ιE.map g).op) s u x y)
      (fun _ u Q f hf => lam_e_universal N _ u Q f hf)
  choose e he using H
  refine ⟨e, ?_⟩
  intro M M' N N' θ φ
  apply NatTrans.ext; funext r
  apply NatTrans.ext; funext u
  obtain ⟨r⟩ := r
  let I := M.M.obj (op (R.ιE.obj r))
  let I' := M'.M.obj (op (R.ιE.obj r))
  let Q := ((Paper.tensor (Mee M') (Mee N')).obj (op r)).obj u
  let L : ((Mee (M.comp N)).obj (op r)).obj u → Q :=
    fun z => ((eMap (hcomp θ φ) ≫ (e M' N').hom).app (op r)).app u z
  let Rt : ((Mee (M.comp N)).obj (op r)).obj u → Q :=
    fun z => (((e M N).hom ≫ tensorMap (eMap θ) (eMap φ)).app (op r)).app u z
  have hk : ∀ s x y, L (kappa N I s u x y) =
      Paper.tensorIn (Mee M') (Mee N') (((eMap θ).app (op r)).app s x)
        (((eMap φ).app (op s)).app u y) := by
    intro s x y
    have e1 : ((eMap (hcomp θ φ)).app (op r)).app u (kappa N I s u x y) =
        kappa N' I' s u (((eMap θ).app (op r)).app s x) (((eMap φ).app (op s)).app u y) :=
      ((kappa_natN φ I' s u _ y).trans
        (congrArg (ConcreteCategory.hom (((lambdaMap φ).app I').hom.app _))
          (kappa_natI N (θ.φ.app (op (R.ιE.obj r))) s u x y))).symm
    exact (congrArg (ConcreteCategory.hom (((e M' N').hom.app (op r)).app u)) e1).trans
      (he M' N' r s u _ _)
  have hR : ∀ s x y, Rt (kappa N I s u x y) =
      Paper.tensorIn (Mee M') (Mee N') (((eMap θ).app (op r)).app s x)
        (((eMap φ).app (op s)).app u y) := by
    intro s x y
    exact (congrArg (ConcreteCategory.hom (((tensorMap (eMap θ) (eMap φ)).app (op r)).app u))
      (he M N r s u x y)).trans (tensorMap_tensorIn _ _ _ _)
  obtain ⟨h0, -, huniq⟩ := lam_e_universal N I u Q (fun s x y => L (kappa N I s u x y))
    (fun s s' g x y => congrArg L (kappa_dinat N I u g x y))
  have hLR : L = Rt := (huniq L (fun _ _ _ => rfl)).trans
    (huniq Rt (fun s x y => (hR s x y).trans (hk s x y).symm)).symm
  ext z
  exact congrFun hLR z

/-- **A.3, `t` component (globular).** `(θ ⊙ φ)_t` is the map induced on the A.1 pushouts by
`θ_t` and `θ_e ⊗ φ_t`. -/
theorem PA_3_t :
    ∃ (j1 : ∀ (M : Bimodule R S) (N : Bimodule S T), Met M ⟶ Met (M.comp N))
      (j2 : ∀ (M : Bimodule R S) (N : Bimodule S T) (r : R.E) (s : S.E),
        ((Mee M).obj (op r)).obj s → ((Met N).obj (op s) ⟶ (Met (M.comp N)).obj (op r))),
      (∀ M N, IsTPushout M N (j1 M N) (j2 M N)) ∧
      ∀ {M M' : Bimodule R S} {N N' : Bimodule S T} (θ : M ⟶ M') (φ : N ⟶ N'),
        j1 M N ≫ tMap (hcomp θ φ) = tMap θ ≫ j1 M' N' ∧
        ∀ (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s),
          j2 M N r s x ≫ (tMap (hcomp θ φ)).app (op r) =
            (tMap φ).app (op s) ≫ j2 M' N' r s (((eMap θ).app (op r)).app s x) := by
  refine ⟨fun M N => compJ1 M N, fun M N r s x => j2I N (M.M.obj (op (R.ιE.obj r))) s x, ?_, ?_⟩
  · intro M N
    have hcoc : IsTCocone M N (Met (M.comp N)) (compJ1 M N)
        (fun r s x => j2I N (M.M.obj (op (R.ιE.obj r))) s x) := by
      refine ⟨?_, ?_, ?_⟩
      · intro r s s' g x; exact j2I_dinat N _ g x
      · intro r r' g s x; exact j2I_natI N (M.M.map (R.ιE.map g).op) s x
      · intro r s t x o; exact j1I_attr N _ s t x o
    refine ⟨hcoc, ?_⟩
    intro P hP i1 i2 hi
    obtain ⟨hdin, hnat, hatt⟩ := hi
    have U : ∀ r : R.E, ∃! w : (restrictT T).obj (N.Lambda.obj (M.M.obj (op (R.ιE.obj r)))) ⟶
        P.obj (op r), j1I N _ ≫ w = i1.app (op r) ∧ ∀ s x, j2I N _ s x ≫ w = i2 r s x := by
      intro r
      have := hP (op r)
      exact lam_t_universal N _ (P.obj (op r)) (i1.app (op r)) (i2 r) (hdin r) (hatt r)
    choose w hw hwu using U
    have wnat : ∀ (r r' : R.E) (g : r' ⟶ r),
        (restrictT T).map (N.Lambda.map (M.M.map (R.ιE.map g).op)) ≫ w r' = w r ≫ P.map g.op := by
      intro r r' g
      have := hP (op r')
      obtain ⟨v, -, uniq⟩ := lam_t_universal N (M.M.obj (op (R.ιE.obj r))) (P.obj (op r'))
        (i1.app (op r) ≫ P.map g.op) (fun s x => i2 r s x ≫ P.map g.op)
        (fun s s' g' x => by erw [hdin r s s' g' x]; rw [Category.assoc])
        (fun s t x o => congrArg (ConcreteCategory.hom ((P.map g.op).app t)) (hatt r s t x o))
      refine (uniq _ ⟨?_, ?_⟩).trans (uniq _ ⟨?_, ?_⟩).symm
      · rw [← Category.assoc, ← j1I_natI, Category.assoc, (hw r').1]
        exact i1.naturality g.op
      · intro s x
        rw [← Category.assoc]
        exact (congrArg (· ≫ w r') (j2I_natI N (M.M.map (R.ιE.map g).op) s x).symm).trans
          (((hw r').2 s _).trans (hnat r r' g s x))
      · rw [← Category.assoc, (hw r).1]
      · intro s x; rw [← Category.assoc, (hw r).2 s x]
    let W : Met (M.comp N) ⟶ P :=
      { app := fun r => w r.unop
        naturality := by
          rintro ⟨r⟩ ⟨r'⟩ ⟨g⟩
          exact wnat r r' g }
    refine ⟨W, ⟨?_, fun r s x => (hw r).2 s x⟩, ?_⟩
    · apply NatTrans.ext; funext r; exact (hw r.unop).1
    · rintro w' ⟨h1, h2⟩
      apply NatTrans.ext; funext r
      exact hwu r.unop (w'.app r) ⟨congrArg (fun f => f.app r) h1, h2 r.unop⟩
  · intro M M' N N' θ φ
    refine ⟨?_, ?_⟩
    · apply NatTrans.ext; funext r
      change j1I N (M.M.obj (op (R.ιE.obj r.unop))) ≫ (restrictT T).map
          (N.Lambda.map (θ.φ.app (op (R.ιE.obj r.unop))) ≫
            (lambdaMap φ).app (M'.M.obj (op (R.ιE.obj r.unop)))) =
        (restrictT S).map (θ.φ.app (op (R.ιE.obj r.unop))) ≫
          j1I N' (M'.M.obj (op (R.ιE.obj r.unop)))
      rw [Functor.map_comp, ← Category.assoc, ← j1I_natI, Category.assoc, j1I_natN]
    · intro r s x
      change j2I N (M.M.obj (op (R.ιE.obj r))) s x ≫ (restrictT T).map
          (N.Lambda.map (θ.φ.app (op (R.ιE.obj r))) ≫
            (lambdaMap φ).app (M'.M.obj (op (R.ιE.obj r)))) =
        (tMap φ).app (op s) ≫ j2I N' (M'.M.obj (op (R.ιE.obj r))) s
          ((θ.φ.app (op (R.ιE.obj r))).hom.app _ x)
      rw [Functor.map_comp, ← Category.assoc]
      exact (congrArg (· ≫ _) (j2I_natI N (θ.φ.app (op (R.ιE.obj r))) s x).symm).trans
        (j2I_natN φ _ s _)

end AlgDB.Bimodule
