import AlgDB.Paper.D4_32
import AlgDB.Paper.R4_27_paper
import AlgDB.Paper.R4_34_paper
import AlgDB.Pres.Algebra

/-!
# Definition 4.32 for an arbitrary (possibly infinite) context `Γ`

Paper, Def 4.32, summary: let (Σ, E) present 𝒯. A 𝒯-algebra presentation is a pair (Γ, E′) with Γ a context over Σ and E′ a set of equations in Γ; it presents κ[Γ]/E′, the quotient of the free algebra κ[Γ] (Def 4.26) by E′, i.e. (κ[Γ]/E′)(Θ) = ≈_{E∪E′}-classes of context morphisms Γ → Θ. A morphism (Γ′, E′) → (Γ″, E″) (cf. Def 4.20) is a context morphism [x⃗ ≔ t⃗] : Γ″ → Γ′ (reversed direction) sending every equation Γ′ ⊢ u = v of E′ to a provable one: Γ″ ⊢ u[x⃗ ≔ t⃗] ≈_{E∪E″} v[x⃗ ≔ t⃗].
(`ref/paper.txt`, lines 2272-2283.) A context is any `S_Σ`-sorted set (Def 4.6, l.1944-1948;
Def 4.26, l.2171 takes `Γ ∈ Set^{S_Σ}`; Remark 4.34 uses `Γ = UA`).

The locked `AlgPresentation` (D4_32.lean) has a finite `Γ` (a list). The general version with
`Γ : S.Srt → Type u` is already in `R4_34_paper.lean` (all proved there):
* `IEqn Γ` (equations in `Γ`), `IAlgPres E` (presentations `(Γ, E')`, fields `gens`, `eqns`);
* `IProvX E E'`: `≈_{E∪E'}` on terms over `Γ` (substitution instances of `E`, plus the
  equations of `E'` as relations between the generators, not closed under substitution
  for the variables of `Γ`; Example 4.33);
* `IAlgPres.category`: morphisms of presentations (context morphisms `Γ'' → Γ'`, note the
  direction, respecting the equations);
* `IXE E Γ E' Θ = ICtxHom Γ Θ / ≈_{E∪E'}` and `ixKappa`, the functor `Θ ↦ IXE … Θ`;
* `IAlgPres.quotAlg`, `IAlgPres.toAlg`: `κ[Γ]/E'` by its universal property, and functoriality.

This file adds the clauses of Def 4.32 not stated there:
* `IAlgPres.ixAlg`: the algebra whose value at `Θ` is literally the set of `≈_{E∪E'}`-classes of
  context morphisms `Γ → Θ` ("concretely"), with `IAlgPres.ixAlg_iso` to `IAlgPres.quotAlg`;
* `IAlgPres.quotMap` from `κ[Γ]` (`kappaAlg`, Def 4.26) and `quotMap_surjective`,
  `quotMap_rel`, `quotMap_universal`: `κ[Γ]/E'` is the quotient of `κ[Γ]` by `E'`;
* `AlgPresentation.toI`, `AlgPresentation.quotAlg_iso_toI`: on finite `Γ` the locked list
  version agrees with this one.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

variable {S : Signature.{u}}

/-- The context morphism `Γ → (y : s)` given by one term `t` over `Γ`. -/
def ICtxHom.single {Γ : S.Srt → Type u} {s : S.Srt} (t : ITerm Γ s) : ICtxHom Γ [s] :=
  fun s' x =>
    match s', x with
    | _, .zero => t
    | _, .succ y => nomatch y

namespace IAlgPres

variable (E : Set (Equation S)) (P : IAlgPres E)

/-- **Def 4.32 (concrete description).** `κ[Γ]/E'` as a `𝒯`-algebra whose value at `Θ` is, by definition,
`IXE E Γ E' Θ`, the set of `≈_{E∪E'}`-classes of context morphisms `Γ → Θ`, with functoriality
by composition of context morphisms (`ixKappa`). -/
def ixAlg : Alg (CxtE E) :=
  ⟨ixKappa E P.gens P.eqns, ixKappa_preservesFiniteProducts E P.gens P.eqns⟩


/-- The generator point of `ixAlg`: `x ↦ [x]`. -/
def ixGen : envI E (P.ixAlg E) P.gens :=
  fun _ x => (Quotient.mk (IXsetoid E P.gens P.eqns [_]) (ICtxHom.single (ITerm.var x)) :
    IXE E P.gens P.eqns [_])

theorem D4_32_ixAlg_isPres : IsPresentedBy E P (P.ixAlg E) (P.ixGen E) := by
  let Bq : Alg (CxtE E) := P.ixAlg E
  let gX : ∀ {s : S.Srt}, ITerm P.gens s → Bq.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩) :=
    fun {s} t => (Quotient.mk _ (fun _ y =>
      match y with
      | .zero => t
      | .succ z => nomatch z) : IXE E P.gens P.eqns [s])
  let g : envI E Bq P.gens := fun _ x => gX (ITerm.var x)
  have hg : P.ixGen E = g := rfl
  rw [hg]
  have xproj : ∀ {Θ : Ctx S} (σ : ICtxHom P.gens Θ) {s : S.Srt} (y : Var Θ s),
      R427.envOf E Bq Θ (Quotient.mk (IXsetoid E P.gens P.eqns Θ) σ : IXE E P.gens P.eqns Θ) y
        = gX (σ y) := by
    intro Θ σ s y
    exact congrArg (Quotient.mk _) (funext fun s' => funext fun z => by
      match s', z with
      | _, .zero => rfl
      | _, .succ w => exact nomatch w)
  have xtauf : ∀ (f : S.Sym) (a : ICtxHom P.gens (S.dom f)),
      Bq.obj.map ((Quotient.functor (homRel E)).map (R427P.tauf f))
        (Quotient.mk (IXsetoid E P.gens P.eqns (S.dom f)) a : IXE E P.gens P.eqns (S.dom f)) =
        gX (ITerm.app f a) := by
    intro f a
    exact congrArg (Quotient.mk _) (funext fun s' => funext fun z => by
      match s', z with
      | _, .zero => rfl
      | _, .succ w => exact nomatch w)
  have hev : ∀ {s : S.Srt} (t : ITerm P.gens s), R427P.eval E Bq g t = gX t := by
    intro s t
    induction t with
    | var x => rfl
    | app f a ih =>
      rw [R427P.eval_app]
      have h1 : R427P.envInv E Bq (S.dom f) (fun ⦃_⦄ y => R427P.eval E Bq g (a y)) =
          (Quotient.mk (IXsetoid E P.gens P.eqns (S.dom f)) a : IXE E P.gens P.eqns (S.dom f)) := by
        apply (R427.envOf_bij E Bq (S.dom f)).1
        funext s' y
        refine (R427P.envOf_envInv E Bq (S.dom f) _ y).trans ?_
        exact (ih y).trans (xproj a y).symm
      rw [h1]
      exact xtauf f a
  refine ⟨?_, ?_⟩
  · intro e he
    rw [hev, hev]
    exact Quotient.sound (fun s' y => by
      match s', y with
      | _, .zero => exact IProvX.ax' e he
      | _, .succ z => exact nomatch z)
  · intro A v hv
    let α : Bq ⟶ A := ObjectProperty.homMk
      { app := fun X => TypeCat.ofHom (Quotient.lift (s := IXsetoid E P.gens P.eqns X.as.ctx)
          (fun σ => R427P.envInv E A X.as.ctx (fun ⦃_⦄ y => R427P.eval E A v (σ y)))
          (fun a b h => congrArg (R427P.envInv E A X.as.ctx)
            (funext fun _ => funext fun y => R4_34_eval_sound E A v hv (h y))))
        naturality := by
          intro X Y f
          ext q
          induction f using Quot.inductionOn with
          | _ τ =>
            obtain ⟨σ⟩ := q
            exact R427P.nat_core E A v τ σ }
    have hα : envMap E α g = v := by
      funext s x
      refine R4_34_envInv_single E A _ _ ?_
      rfl
    refine ⟨α, hα, ?_⟩
    intro α' hα'
    apply ObjectProperty.hom_ext
    ext X w
    obtain ⟨σ⟩ := w
    apply (R427.envOf_bij E A X.as.ctx).1
    funext s y
    refine Eq.trans ?_ (R427P.envOf_envInv E A X.as.ctx _ y).symm
    refine (R4_34_nat E α' ((Quotient.functor (homRel E)).map (Cxt.proj y)) _).symm.trans ?_
    refine (congrArg (fun z => α'.hom.app _ z) (xproj σ y)).trans ?_
    refine (congrArg (fun z => α'.hom.app _ z) (hev (σ y)).symm).trans ?_
    refine (R4_34_eval_map E α' g (σ y)).trans ?_
    rw [hα']

/-- The concrete `κ[Γ]/E'` is the algebra presented by `(Γ, E')` (`IAlgPres.quotAlg`). -/
theorem ixAlg_iso : Nonempty (P.ixAlg E ≅ IAlgPres.quotAlg E P) :=
  (D4_32_ixAlg_isPres E P).iso (IAlgPres.presented E P).isPres

/-- Passing from `≈_E`-classes to `≈_{E∪E'}`-classes (identity on representatives). -/
def toIXE (Θ : Ctx S) : ICtxHomE E P.gens Θ → IXE E P.gens P.eqns Θ :=
  @Quotient.lift _ _ (ICtxHom.setoid E P.gens Θ)
    (fun σ => (Quotient.mk (IXsetoid E P.gens P.eqns Θ) σ : IXE E P.gens P.eqns Θ))
    (fun _ _ h => Quotient.sound (fun _ x => IProvable.toX P.eqns (h x)))

theorem quotMap_naturality {X Y : CxtE E} (f : X ⟶ Y) (q : (kappa E P.gens).obj X) :
    P.toIXE E Y.as.ctx (((kappa E P.gens).map f).hom q) =
      ((ixKappa E P.gens P.eqns).map f).hom (P.toIXE E X.as.ctx q) := by
  induction f using Quot.inductionOn with
  | _ τ =>
    obtain ⟨σ⟩ := q
    rfl

/-- The quotient map `κ[Γ] → κ[Γ]/E'` (identity on representatives). -/
def quotMap : kappaAlg E P.gens ⟶ P.ixAlg E :=
  ObjectProperty.homMk
    { app X := TypeCat.ofHom (P.toIXE E X.as.ctx)
      naturality X Y f := by ext q; exact P.quotMap_naturality E f q }

/-- **Def 4.32 (quotient of `κ[Γ]`).** The quotient map is surjective in every sort. -/
theorem quotMap_surjective (X : CxtE E) : Function.Surjective ((P.quotMap E).hom.app X) := by
  intro q
  obtain ⟨σ⟩ := q
  exact ⟨Quotient.mk _ σ, rfl⟩

/-- **Def 4.32 (quotient by the equations `E'`).** The quotient map identifies both sides of every
equation of `E'`. -/
theorem quotMap_rel (e : IEqn P.gens) (he : e ∈ P.eqns) :
    (P.quotMap E).hom.app ((Quotient.functor (homRel E)).obj ⟨[e.srt]⟩)
        (Quotient.mk (ICtxHom.setoid E P.gens [e.srt]) (ICtxHom.single e.lhs)) =
      (P.quotMap E).hom.app ((Quotient.functor (homRel E)).obj ⟨[e.srt]⟩)
        (Quotient.mk (ICtxHom.setoid E P.gens [e.srt]) (ICtxHom.single e.rhs)) := by
  refine Quotient.sound (fun s' y => ?_)
  match s', y with
  | _, .zero => exact IProvX.ax' e he
  | _, .succ z => exact nomatch z

/-- **Def 4.32 (universal property of the quotient).** Every algebra map out of `κ[Γ]` that
identifies both sides of every equation of `E'` factors uniquely through `κ[Γ] → κ[Γ]/E'`. -/
theorem quotMap_universal (A : Alg (CxtE E)) (f : kappaAlg E P.gens ⟶ A)
    (hf : ∀ e ∈ P.eqns,
      f.hom.app ((Quotient.functor (homRel E)).obj ⟨[e.srt]⟩)
          (Quotient.mk (ICtxHom.setoid E P.gens [e.srt]) (ICtxHom.single e.lhs)) =
        f.hom.app ((Quotient.functor (homRel E)).obj ⟨[e.srt]⟩)
          (Quotient.mk (ICtxHom.setoid E P.gens [e.srt]) (ICtxHom.single e.rhs))) :
    ∃! g : P.ixAlg E ⟶ A, P.quotMap E ≫ g = f := by
  set v := freeAlgIEval E f with hvdef
  have hfv : f = R427P.algOf E A v := R427P.inj E A _ _ (funext fun s => funext fun x =>
    (R427P.gen E A v x).symm)
  have hgI : ∀ {s : S.Srt} (t : ITerm P.gens s),
      f.hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩)
        (Quotient.mk (ICtxHom.setoid E P.gens [s]) (ICtxHom.single t)) = R427P.eval E A v t := by
    intro s t
    rw [hfv]
    refine (R427P.algOf_app E A v (ICtxHom.single t)).trans ?_
    exact R4_34_envInv_single E A _ _ rfl
  have hsat : ISat E P A v := fun e he => by
    rw [← hgI, ← hgI]; exact hf e he
  have hpres := D4_32_ixAlg_isPres E P
  obtain ⟨α, hα, huniq⟩ := hpres.exists_unique A v hsat
  have key : ∀ γ : P.ixAlg E ⟶ A, P.quotMap E ≫ γ = f → envMap E γ (P.ixGen E) = v := by
    intro γ hγ
    funext s x
    have := congrArg (fun h => freeAlgIEval E h x) hγ
    exact this
  refine ⟨α, ?_, fun γ hγ => huniq γ (key γ hγ)⟩
  exact R427P.inj E A _ _ (by
    funext s x
    exact congrFun (congrFun hα s) x)

end IAlgPres

/-- A finite presentation (locked `AlgPresentation`) as a general one: `Γ` becomes the sorted set
of its variables, and each equation of `E'` is read over that set. -/
def AlgPresentation.toI (E : Set (Equation S)) (P : AlgPresentation S) : IAlgPres E where
  gens s := Var P.ctx s
  eqns := {ie | ∃ e ∈ P.eqns, ∃ h : e.ctx = P.ctx,
    ie = ⟨e.srt, (cast (congrArg (fun Δ => Term S Δ e.srt) h) e.lhs).toI,
      (cast (congrArg (fun Δ => Term S Δ e.srt) h) e.rhs).toI⟩}

theorem D4_32_toI_subst_var {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    t.toI.subst (fun _ y => ITerm.var y) = t.toI := by
  induction t with
  | var x => rfl
  | app f a ih =>
    exact congrArg (ITerm.app f) (funext fun _ => funext fun y => ih y)

/-- Evaluating `t.toI` at a point agrees with the finite-context evaluation `evT`. -/
theorem D4_32_eval_toI (E : Set (Equation S)) (A : Alg (CxtE E)) (P : AlgPresentation S) (v : envAt E A P.ctx)
    {s : S.Srt} (t : Term S P.ctx s) :
    R427P.eval E A (Γ := fun s => Var P.ctx s) v t.toI =
      AlgPresentation.evT (P := P) A (R427P.envInv E A P.ctx v) t := by
  have := R427P.eval_subst E A (Γ := fun s => Var P.ctx s) v t (fun _ y => ITerm.var y)
  rw [D4_32_toI_subst_var] at this
  rw [this]
  unfold AlgPresentation.evT
  rw [show AlgPresentation.singleTo t = R427P.sgl t from
    (by funext s' x; match s', x with | _, .zero => rfl)]
  rfl

/-- **Bridge.** On a finite context the locked `κ[Γ]/E'` (`AlgPresentation.quotAlg`) is
isomorphic to the general one. -/
theorem AlgPresentation.quotAlg_iso_toI (E : Set (Equation S)) (P : AlgPresentation S) :
    Nonempty (AlgPresentation.quotAlg E P ≅ IAlgPres.quotAlg E (P.toI E)) := by
  let Q1 := AlgPresentation.quotAlg E P
  let pres2 := IAlgPres.presented E (P.toI E)
  let Q2 := IAlgPres.quotAlg E (P.toI E)
  let gen2 : envAt E Q2 P.ctx := pres2.gen
  let gen1 := AlgPresentation.gen E P
  let a2 : Q2.obj.obj (AlgPresentation.genObj E P) := R427P.envInv E Q2 P.ctx gen2
  have hsat2 : ∀ e ∈ P.eqns, ∀ h : e.ctx = P.ctx,
      R427P.eval E Q2 (Γ := (P.toI E).gens) pres2.gen
          (cast (congrArg (fun Δ => Term S Δ e.srt) h) e.lhs).toI =
        R427P.eval E Q2 (Γ := (P.toI E).gens) pres2.gen
          (cast (congrArg (fun Δ => Term S Δ e.srt) h) e.rhs).toI :=
    fun e he h => pres2.isPres.sat _ ⟨e, he, h, rfl⟩
  have ha2 : a2 ∈ P.solSet E Q2 := by
    intro e he
    have h := P.inCtx e he
    have := hsat2 e he h
    exact (D4_32_eval_toI E Q2 P gen2 _).symm.trans (this.trans (D4_32_eval_toI E Q2 P gen2 _))
  obtain ⟨β, hβ, -⟩ := AlgPresentation.universal (E := E) (P := P) Q2 a2 ha2
  let v1 : envI E Q1 (P.toI E).gens := fun _ x => R427.envOf E Q1 P.ctx gen1 x
  have hsat1 : ISat E (P.toI E) Q1 v1 := by
    rintro ie ⟨e, he, h, rfl⟩
    have h1 := AlgPresentation.gen_mem_solSet E P e he
    have e1 : R427P.envInv E Q1 P.ctx (v1 : envAt E Q1 P.ctx) = gen1 := R427P.envInv_envOf E Q1 P.ctx gen1
    refine (D4_32_eval_toI E Q1 P v1 _).trans (Eq.trans ?_ (D4_32_eval_toI E Q1 P v1 _).symm)
    rw [e1]
    exact h1
  obtain ⟨α, hα, -⟩ := pres2.isPres.exists_unique Q1 v1 hsat1
  have hαenv : α.hom.app _ a2 = gen1 := by
    refine (R4_34_alpha_envInv E α P.ctx gen2).trans ?_
    have : (fun _ y => α.hom.app _ (gen2 y) : envAt E Q1 P.ctx) = (v1 : envAt E Q1 P.ctx) :=
      funext fun s => funext fun y => congrFun (congrFun hα s) y
    rw [this]
    exact R427P.envInv_envOf E Q1 P.ctx gen1
  refine ⟨⟨β, α, ?_, ?_⟩⟩
  · -- β ≫ α = 𝟙 on Q1
    have ha : gen1 ∈ P.solSet E Q1 := AlgPresentation.gen_mem_solSet E P
    obtain ⟨f, _, hu⟩ := AlgPresentation.universal (E := E) (P := P) Q1 gen1 ha
    refine (hu _ ?_).trans (hu _ rfl).symm
    show α.hom.app _ (β.hom.app _ gen1) = gen1
    rw [hβ]; exact hαenv
  · -- α ≫ β = 𝟙 on Q2
    refine pres2.isPres.hom_ext (A := Q2) ?_
    funext s x
    show β.hom.app _ (α.hom.app _ (pres2.gen x)) = pres2.gen x
    have e1 : α.hom.app _ (pres2.gen x) = v1 x := congrFun (congrFun hα s) x
    rw [e1]
    show β.hom.app _ (Q1.obj.map ((Quotient.functor (homRel E)).map (Cxt.proj x)) gen1) = _
    rw [R4_34_nat E β, hβ]
    exact R427P.envOf_envInv E Q2 P.ctx gen2 x

end AlgDB.Syntax
