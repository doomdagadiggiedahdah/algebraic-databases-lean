import AlgDB.Paper.E6_17_paper

/-!
# Fig. 6 / Example 7.7, route step 1: the type part `Mt' = presModel ES Jpres'`

`Jpres'` is `Jpres` (`x : Int`, `150 ≤ x = ⊤`) plus four fresh `Str` generators; `Mt'` presents it,
`iota : Mt58 ⟶ Mt'` is the inclusion, `cgen k` the fresh strings.  Everything is proved from a
generic hom-out-of-`presModel` construction (`presHom`) and its uniqueness (`hom_presElem`).
-/

namespace AlgDB.Paper.E7_7T

open AlgDB.Syntax AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith AlgDB.Paper.E6_17_paper
open AlgPresentation CategoryTheory

/-- Induction on closed terms over an arbitrary signature (avoids `induction` on a non-variable
signature argument). -/
theorem term_rec_closed {T : Signature.{0}} (P : ∀ s : T.Srt, Term T [] s → Prop)
    (h : ∀ (g : T.Sym) (a : CtxHom (S := T) [] (T.dom g)),
      (∀ (s : T.Srt) (y : Var (T.dom g) s), P s (a y)) → P (T.cod g) (Term.app g a))
    {s : T.Srt} (t : Term T [] s) : P s t := by
  induction t with
  | var x => exact nomatch x
  | app g a ih => exact h g a ih

section Generic
variable {S : Signature.{0}} (E : Set (Equation S)) (X : AlgPresentation S)

/-- The constant `c_x` of a generator `x`, as a ground term. -/
def cterm {s : S.Srt} (x : Var X.ctx s) : GroundTerm (S.withConsts X.ctx) s :=
  Term.toConst (S := S) (Γ := X.ctx) (Term.var x)

/-- `N` with the constants `c_x` interpreted by `ρ`. -/
def MGen {Γ : Ctx S} (N : Interp S) (ρ : Env N.car Γ) : Interp (S.withConsts Γ) where
  car := N.car
  op
    | .inl f, a => N.op f a
    | .inr ⟨_, x⟩, _ => ρ x

theorem eval_MGen_inclC {Γ : Ctx S} (N : Interp S) (ρ : Env N.car Γ) {Δ : Ctx S} {s : S.Srt}
    (t : Term S Δ s) (σ : Env N.car Δ) :
    (Term.inclC Γ t).eval (MGen N ρ) σ = t.eval N σ := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show N.op f _ = N.op f _
    congr 1; funext s y; exact ih y

theorem eval_MGen_toConst {Γ : Ctx S} (N : Interp S) (ρ : Env N.car Γ) {s : S.Srt} (t : Term S Γ s)
    (σ : Env N.car []) :
    (Term.toConst t).eval (MGen N ρ) σ = t.eval N ρ := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show N.op f _ = N.op f _
    congr 1; funext s y; exact ih y

/-- Every element of `presModel E X` is a `presElem`. -/
theorem presElem_surj {s : S.Srt} (m : (presModel E X).obj.car s) :
    ∃ t : Term (S.withConsts X.ctx) [] s, presElem E X t = m := by
  set I := (FE E).objObjPreimageIso (quotAlg E X)
  set c := (Quotient.functor (homRel E)).obj ⟨[s]⟩
  obtain ⟨y, rfl⟩ := (SchemaPres.envEquiv (car := (presModel E X).obj.car) s).surjective m
  have e1 : I.hom.hom.app c ≫ I.inv.hom.app c = 𝟙 _ := by
    have := congrArg (fun m => m.hom.app c) I.hom_inv_id
    simpa using this
  have key : I.inv.hom.app c (I.hom.hom.app c y) = y := ConcreteCategory.congr_hom e1 y
  obtain ⟨g0, hg0⟩ := (Quotient.functor (homRel (fullEqns E X))).map_surjective
    (X := (⟨[]⟩ : Cxt (S.withConsts X.ctx))) (Y := (⟨[s]⟩ : Cxt (S.withConsts X.ctx)))
    (I.hom.hom.app c y)
  refine ⟨g0 Var.zero, ?_⟩
  have h1 : presElem E X (g0 Var.zero) =
      SchemaPres.envEquiv (car := (presModel E X).obj.car) s (presEnv E X [s] g0) := by
    rw [presElem_eq]
    congr 2
    funext s' x; cases x with
    | zero => rfl
    | succ v => cases v
  rw [h1]
  unfold presEnv
  exact (congrArg (fun a => SchemaPres.envEquiv (car := (presModel E X).obj.car) s
    (I.inv.hom.app c a)) hg0).trans (congrArg _ key)


theorem env0_eq {car : S.Srt → Type} (σ σ' : Env car ([] : Ctx S)) : σ = σ' := by
  funext s v; exact nomatch v

/-- The empty environment. -/
abbrev env0 {car : S.Srt → Type} : Env car [] := fun _ v => nomatch v

variable {E X} in
/-- The underlying map of `presHom`: evaluate a chosen representing term. -/
noncomputable def presApp (N : Interp S) (ρ : Env N.car X.ctx) (s : S.Srt)
    (m : (presModel E X).obj.car s) : N.car s :=
  (Classical.choose (presElem_surj E X m)).eval (MGen N ρ) env0

theorem presApp_presElem (N : Interp S) (ρ : Env N.car X.ctx)
    (hs : (MGen N ρ).Sat (fullEqns E X)) {s : S.Srt} (t : Term (S.withConsts X.ctx) [] s) :
    presApp (E := E) (X := X) N ρ s (presElem E X t) = t.eval (MGen N ρ) env0 := by
  have h := Classical.choose_spec (presElem_surj E X (presElem E X t))
  exact Interp.eval_eq_of_provable hs (presElem_prov E X h) env0

/-- The hom `presModel E X ⟶ N` determined by values `ρ` of the generators satisfying the relations
(universal property of the presented model, in concrete form). -/
noncomputable def presHom (N : InterpE E) (ρ : Env N.obj.car X.ctx)
    (hs : (MGen N.obj ρ).Sat (fullEqns E X)) : presModel E X ⟶ N :=
  ObjectProperty.homMk
    (show Interp.Hom (presModel E X).obj N.obj from
      { app := presApp (E := E) (X := X) N.obj ρ
        comm := fun f a => by
          have hg : ∀ (s : S.Srt) (y : Var (S.dom f) s),
              ∃ t : Term (S.withConsts X.ctx) [] s, presElem E X t = a y :=
            fun s y => presElem_surj E X (a y)
          choose g hg using hg
          have ha : a = fun s y => presElem E X (g s y) := by
            funext s y; exact (hg s y).symm
          rw [ha]
          have h1 := op_presElem E X f (fun s y => g s y)
          refine (congrArg (presApp (E := E) (X := X) N.obj ρ _) h1).trans ?_
          refine (presApp_presElem E X N.obj ρ hs _).trans ?_
          show N.obj.op f _ = N.obj.op f _
          congr 1
          funext s y
          exact (presApp_presElem E X N.obj ρ hs (g s y)).symm })

theorem presHom_presElem (N : InterpE E) (ρ : Env N.obj.car X.ctx)
    (hs : (MGen N.obj ρ).Sat (fullEqns E X)) {s : S.Srt} (t : Term (S.withConsts X.ctx) [] s) :
    (presHom E X N ρ hs).hom.app s (presElem E X t) = t.eval (MGen N.obj ρ) env0 :=
  presApp_presElem E X N.obj ρ hs t

/-- Uniqueness: any hom out of `presModel E X` is determined by its values on the generators. -/
theorem hom_presElem {N : InterpE E} (f : presModel E X ⟶ N) {s : S.Srt}
    (t : Term (S.withConsts X.ctx) [] s) :
    f.hom.app s (presElem E X t) =
      t.eval (MGen (Γ := X.ctx) N.obj (fun s' x => f.hom.app s' (presElem E X (cterm X x)))) env0 := by
  refine term_rec_closed (T := S.withConsts X.ctx) (fun s t => f.hom.app s (presElem E X t) =
      t.eval (MGen (Γ := X.ctx) N.obj (fun s' x => f.hom.app s' (presElem E X (cterm X x)))) env0)
    ?_ t
  intro g a ih
  rcases g with g | ⟨s0, x⟩
  · have h1 := op_presElem E X g (fun s y => a y)
    refine (congrArg (f.hom.app _) h1.symm).trans ?_
    refine (f.hom.comm g _).trans ?_
    show N.obj.op g _ = N.obj.op g _
    congr 1
    funext s y
    exact ih s y
  · have hc : Term.app (S := S.withConsts X.ctx) (.inr ⟨s0, x⟩) a = cterm X x := by
      show _ = Term.app _ _
      congr 1; funext s y; exact nomatch y
    rw [hc]
    rfl

theorem hom_ext_of_const {N : InterpE E} (f f' : presModel E X ⟶ N)
    (h : ∀ (s : S.Srt) (x : Var X.ctx s),
      f.hom.app s (presElem E X (cterm X x)) = f'.hom.app s (presElem E X (cterm X x))) :
    f = f' := by
  refine ObjectProperty.hom_ext _ (Interp.Hom.ext ?_)
  funext s m
  obtain ⟨t, rfl⟩ := presElem_surj E X m
  rw [hom_presElem E X f t, hom_presElem E X f' t]
  have : (fun s' x => f.hom.app s' (presElem E X (cterm X x))) =
      (fun s' x => f'.hom.app s' (presElem E X (cterm X x))) := by
    funext s' x; exact h s' x
  rw [this]

variable {E X} in
theorem eval_closed_gen' {Γ : Ctx S} (g : CtxHom (S := S.withConsts X.ctx) [] Γ)
    (ρ : Env (presModel E X).obj.car Γ) (hρ : ∀ (s : S.Srt) (y : Var Γ s), ρ y = presElem E X (g y))
    {s : S.Srt} (t : Term S Γ s) :
    t.eval (presModel E X).obj ρ =
      presElem E X ((Term.inclC X.ctx t).subst (S := S.withConsts X.ctx) g) := by
  induction t with
  | var x => exact hρ _ x
  | app f a ih =>
    show (presModel E X).obj.op f _ = _
    refine Eq.trans (congrArg ((presModel E X).obj.op f) (funext fun s => funext fun y => ih y)) ?_
    exact op_presElem E X f (fun s y => ((Term.inclC X.ctx (a y)).subst (S := S.withConsts X.ctx) g))

variable {E X} in
theorem eval_closed' {s : S.Srt} (t : Term S [] s) :
    t.eval (presModel E X).obj env0 = presElem E X (Term.inclC X.ctx t) := by
  have h := eval_closed_gen' (E := E) (X := X) (CtxHom.id (S := S.withConsts X.ctx) []) env0
    (fun _ y => nomatch y) t
  exact h.trans (congrArg _ (Term.subst_id _))

end Generic


/-! ## The presentations `Jpres' = Jpres + 4 fresh Str generators` -/

/-- `κ[x : Int, Δ]/(150 ≤ x = ⊤)`: `Jpres` with extra generators `Δ`. -/
def JP (Δ : Ctx TypeSig) : AlgPresentation TypeSig where
  ctx := TSort.int :: Δ
  eqns := {⟨TSort.int :: Δ, TSort.bool, le (num 150) (.var .zero), top⟩}
  inCtx := by
    rintro e rfl
    exact Equation.inCtx_mk _ _

/-- `Jpres` plus four fresh generators of sort `Str`. -/
def Jpres' : AlgPresentation TypeSig := JP [TSort.str, TSort.str, TSort.str, TSort.str]

/-- The model of `ES` presenting `Jpres'`. -/
noncomputable abbrev Mt' : InterpE ES := presModel ES Jpres'

theorem JP_sat (Δ : Ctx TypeSig) (N : InterpE ES) (ρ : Env N.obj.car (JP Δ).ctx)
    (h : N.obj.op TSym.le (env2 ((num 150 : Term TypeSig [] TSort.int).eval N.obj env0)
        (ρ Var.zero)) = N.obj.op TSym.top env0) :
    (MGen N.obj ρ).Sat (AlgPresentation.fullEqns ES (JP Δ)) := by
  rintro e (⟨e0, he0, rfl⟩ | ⟨e0, he0, h0, rfl⟩) σ
  · exact (eval_MGen_inclC N.obj ρ e0.lhs σ).trans
      ((N.property e0 he0 σ).trans (eval_MGen_inclC N.obj ρ e0.rhs σ).symm)
  · have : e0 = ⟨TSort.int :: Δ, TSort.bool, le (num 150) (.var .zero), top⟩ := he0
    subst this
    have hσ : σ = env0 := by funext s v; exact nomatch v
    subst hσ
    show (Term.toConst (le (num 150) (.var .zero) : Term TypeSig (TSort.int :: Δ) TSort.bool)).eval
        (MGen N.obj ρ) env0 =
      (Term.toConst (top : Term TypeSig (TSort.int :: Δ) TSort.bool)).eval (MGen N.obj ρ) env0
    rw [toConst_le, toConst_num, toConst_top]
    have e1 : (Term.app (S := TypeSig.withConsts (JP Δ).ctx) (.inl TSym.le)
        (Term.args2 (Term.inclC (JP Δ).ctx (num 150))
          (Term.toConst (S := TypeSig) (Γ := (JP Δ).ctx) (.var .zero)))).eval
          (MGen N.obj ρ) env0 =
        N.obj.op TSym.le (env2 ((num 150 : Term TypeSig [] TSort.int).eval N.obj env0)
          (ρ Var.zero)) := by
      show N.obj.op TSym.le _ = _
      congr 1
      funext s v; cases v with
      | zero =>
        exact (eval_MGen_inclC N.obj ρ (num 150 : Term TypeSig [] TSort.int) _).trans
          (congrArg (fun σ => (num 150 : Term TypeSig [] TSort.int).eval N.obj σ) (env0_eq _ _))
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v
    have e2 : (Term.inclC (JP Δ).ctx (top : Term TypeSig [] TSort.bool)).eval
        (MGen N.obj ρ) env0 = N.obj.op TSym.top env0 := by
      refine (eval_MGen_inclC N.obj ρ (top : Term TypeSig [] TSort.bool) _).trans ?_
      show N.obj.op TSym.top _ = _
      congr 1; funext s v; cases v
    exact e1.trans (h.trans e2.symm)

/-- `row_le` for an arbitrary presentation. -/
theorem row_le' (X : AlgPresentation TypeSig) (t u : GroundTerm (TypeSig.withConsts X.ctx) TSort.int)
    (h : presElem ES X
      (Term.app (S := TypeSig.withConsts X.ctx) (.inl TSym.le) (Term.args2 t u)) =
      presElem ES X (Term.inclC X.ctx (top : Term TypeSig [] TSort.bool))) :
    (presModel ES X).obj.op TSym.le (env2 (presElem ES X t) (presElem ES X u)) =
      (presModel ES X).obj.op TSym.top env0 := by
  have h1 : (presModel ES X).obj.op TSym.le (env2 (presElem ES X t) (presElem ES X u)) =
      presElem ES X (Term.app (S := TypeSig.withConsts X.ctx) (.inl TSym.le) (Term.args2 t u)) := by
    rw [← op_presElem ES X TSym.le (Term.args2 t u)]
    congr 1
    funext s v; cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v
  have h2 : (presModel ES X).obj.op TSym.top env0 =
      presElem ES X (Term.inclC X.ctx (top : Term TypeSig [] TSort.bool)) := by
    have h2' := op_presElem ES X TSym.top (fun _ v => nomatch v)
    refine (congrArg ((presModel ES X).obj.op TSym.top) (funext fun s => funext fun v => nomatch v)).trans
      (h2'.trans ?_)
    congr 2
    funext s v; cases v
  rw [h1, h2]
  exact h

theorem aux150 (Δ : Ctx TypeSig) :
    presElem ES (JP Δ) (s := TSort.bool)
      (Term.app (S := TypeSig.withConsts (JP Δ).ctx) (.inl TSym.le)
        (Term.args2 (Term.inclC (JP Δ).ctx (num 150))
          (Term.toConst (S := TypeSig) (Γ := (JP Δ).ctx) (.var .zero)))) =
    presElem ES (JP Δ) (s := TSort.bool) (Term.inclC (JP Δ).ctx top) := by
  have hax : Provable (AlgPresentation.fullEqns ES (JP Δ))
      (Term.toConst (S := TypeSig) (Γ := (JP Δ).ctx) (le (num 150) (.var .zero)))
      (Term.toConst (S := TypeSig) (Γ := (JP Δ).ctx) top) :=
    Provable.ax (Equation.toConst (Γ := (JP Δ).ctx)
      (⟨TSort.int :: Δ, TSort.bool, le (num 150) (.var .zero), top⟩ : Equation TypeSig) rfl)
      (Or.inr ⟨⟨TSort.int :: Δ, TSort.bool, le (num 150) (.var .zero), top⟩, rfl, rfl, rfl⟩)
  rw [toConst_le, toConst_num, toConst_top] at hax
  exact presElem_congr ES (JP Δ) hax


/-! ## `iota`, `cgen`, extension -/

/-- The labelled null `x` of `Jpres'` (the image of `xnull` under `iota`). -/
noncomputable def xnull' : Mt'.obj.car TSort.int := presElem ES Jpres' (cterm Jpres' Var.zero)

/-- The `k`-th fresh generator of `Jpres'` (variable of sort `Str`). -/
def fresh : Fin 4 → Var Jpres'.ctx TSort.str :=
  ![Var.succ Var.zero, Var.succ (Var.succ Var.zero), Var.succ (Var.succ (Var.succ Var.zero)),
    Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))]

/-- The four fresh string elements of `Mt'`. -/
noncomputable def cgen (k : Fin 4) : Mt'.obj.car TSort.str :=
  presElem ES Jpres' (cterm Jpres' (fresh k))

/-- Environment of `Jpres'` from a value of `x` and four strings. -/
def extEnv {N : Interp TypeSig} (a : N.car TSort.int) (w : Fin 4 → N.car TSort.str) :
    Env N.car Jpres'.ctx :=
  fun _ v => match v with
    | .zero => a
    | .succ .zero => w 0
    | .succ (.succ .zero) => w 1
    | .succ (.succ (.succ .zero)) => w 2
    | .succ (.succ (.succ (.succ .zero))) => w 3

theorem extEnv_fresh {N : Interp TypeSig} (a : N.car TSort.int) (w : Fin 4 → N.car TSort.str)
    (k : Fin 4) : extEnv a w (fresh k) = w k := by
  fin_cases k <;> rfl

/-- Environment of `Jpres` sending `x` to `xnull'`. -/
noncomputable def rho0 : Env Mt'.obj.car Jpres.ctx := fun _ v => match v with
  | .zero => xnull'

theorem rho0_row :
    Mt'.obj.op TSym.le (env2 ((num 150 : Term TypeSig [] TSort.int).eval Mt'.obj env0)
        (rho0 Var.zero)) = Mt'.obj.op TSym.top env0 := by
  have h1 := eval_closed' (E := ES) (X := Jpres') (num 150 : Term TypeSig [] TSort.int)
  refine (congrArg (fun a => Mt'.obj.op TSym.le (env2 a (rho0 Var.zero))) h1).trans ?_
  exact row_le' Jpres' _ _ (aux150 [TSort.str, TSort.str, TSort.str, TSort.str])

/-- **The inclusion `Mt58 ⟶ Mt'`** of the type parts (`x ↦ x`), induced by the universal
property of `Mt58 = presModel ES Jpres`. -/
noncomputable def iota : Mt58 ⟶ Mt' :=
  presHom ES Jpres Mt' rho0 (JP_sat [] Mt' rho0 rho0_row)

theorem iota_xnull : iota.hom.app TSort.int xnull = xnull' :=
  presHom_presElem ES Jpres Mt' rho0 (JP_sat [] Mt' rho0 rho0_row) (cterm Jpres Var.zero)

theorem eval_num150_hom {N : InterpE ES} (f : Mt58 ⟶ N) :
    f.hom.app TSort.int (numC 150) = (num 150 : Term TypeSig [] TSort.int).eval N.obj env0 := by
  have h1 : numC 150 = (num 150 : Term TypeSig [] TSort.int).eval Mt58.obj env0 :=
    (eval_closed' (E := ES) (X := Jpres) (num 150)).symm
  rw [h1]
  refine (Term.eval_hom f.hom (num 150 : Term TypeSig [] TSort.int) env0).trans ?_
  congr 1
  exact env0_eq _ _

/-- The extension lemma (universal property of `Mt'`): a hom `f : Mt58 ⟶ N` together with values
`w : Fin 4 → N Str` extends to `Mt' ⟶ N` along `iota`, sending `cgen k` to `w k`. -/
theorem ext_exists (N : InterpE ES) (f : Mt58 ⟶ N) (w : Fin 4 → N.obj.car TSort.str) :
    ∃ h : Mt' ⟶ N, iota ≫ h = f ∧ ∀ k, h.hom.app TSort.str (cgen k) = w k := by
  let ρ : Env N.obj.car Jpres'.ctx := extEnv (f.hom.app TSort.int xnull) w
  have hrow : N.obj.op TSym.le (env2 ((num 150 : Term TypeSig [] TSort.int).eval N.obj env0)
      (ρ Var.zero)) = N.obj.op TSym.top env0 := by
    have e1 : (fun s x => f.hom.app s (env2 (numC 150) xnull x)) =
        env2 ((num 150 : Term TypeSig [] TSort.int).eval N.obj env0) (f.hom.app TSort.int xnull) := by
      funext s v; cases v with
      | zero => exact eval_num150_hom f
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v
    refine (congrArg (N.obj.op TSym.le) e1.symm).trans ?_
    refine (f.hom.comm TSym.le (env2 (numC 150) xnull)).symm.trans ?_
    have r150 : Mt58.obj.op TSym.le (env2 (numC 150) xnull) = Mt58.obj.op TSym.top env0 :=
      row_150x.trans (congrArg _ (env0_eq _ _))
    have k3 : f.hom.app TSort.bool (Mt58.obj.op TSym.top env0) =
        N.obj.op TSym.top (fun s x => f.hom.app s (env0 x)) := f.hom.comm TSym.top env0
    refine (congrArg (f.hom.app TSort.bool) r150).trans (k3.trans ?_)
    exact congrArg (N.obj.op TSym.top) (env0_eq _ _)
  let h : Mt' ⟶ N := presHom ES Jpres' N ρ (JP_sat _ N ρ hrow)
  have hcg : ∀ (s : TypeSig.Srt) (x : Var Jpres'.ctx s),
      h.hom.app s (presElem ES Jpres' (cterm Jpres' x)) = ρ x :=
    fun s x => presHom_presElem ES Jpres' N ρ _ (cterm Jpres' x)
  refine ⟨h, ?_, fun k => (hcg _ (fresh k)).trans (extEnv_fresh _ _ k)⟩
  refine hom_ext_of_const ES Jpres _ _ ?_
  intro s x
  cases x with
  | zero =>
    show h.hom.app _ (iota.hom.app _ xnull) = _
    rw [iota_xnull]
    exact hcg _ Var.zero
  | succ v => cases v

/-- Uniqueness half of the universal property of `Mt'`. -/
theorem ext_unique {N : InterpE ES} (h1 h2 : Mt' ⟶ N) (hi : iota ≫ h1 = iota ≫ h2)
    (hc : ∀ k, h1.hom.app TSort.str (cgen k) = h2.hom.app TSort.str (cgen k)) : h1 = h2 := by
  refine hom_ext_of_const ES Jpres' _ _ ?_
  intro s x
  cases x with
  | zero =>
    have := congrArg (fun m : Mt58 ⟶ N => m.hom.app TSort.int xnull) hi
    show h1.hom.app _ xnull' = h2.hom.app _ xnull'
    rw [← iota_xnull]
    exact this
  | succ v =>
    cases v with
    | zero => exact hc 0
    | succ v => cases v with
      | zero => exact hc 1
      | succ v => cases v with
        | zero => exact hc 2
        | succ v => cases v with
          | zero => exact hc 3
          | succ v => cases v

/-! ## Injectivity and freshness -/

/-- Two distinct string constants of `Mt58` (via the standard model). -/
theorem strC_HR_ne_Admin : strC "HR" ≠ strC "Admin" := by
  intro h
  let ρ0 : Env stdInterp.car [] := fun _ v => nomatch v
  have := (eval_MG_inclC (vN 301) (strT (Γ := []) (word "HR")) ρ00).symm.trans
    ((presElem_sound 301 (by norm_num) h ρ00).trans
      (eval_MG_inclC (vN 301) (strT (Γ := []) (word "Admin")) ρ00))
  have hab : String.ofList ((word "HR").map letterChar) ≠
      String.ofList ((word "Admin").map letterChar) := by decide +kernel
  exact hab (by rw [← eval_strT ρ0, ← eval_strT ρ0]; exact this)

/-- A retraction `Mt' ⟶ Mt58` of `iota` with `cgen k ↦ v k`. -/
theorem retr_exists (v : Fin 4 → Mt58.obj.car TSort.str) :
    ∃ r : Mt' ⟶ Mt58, iota ≫ r = 𝟙 Mt58 ∧ ∀ k, r.hom.app TSort.str (cgen k) = v k :=
  ext_exists Mt58 (𝟙 Mt58) v

theorem retr_iota {r : Mt' ⟶ Mt58} (hr : iota ≫ r = 𝟙 Mt58) (s : TypeSig.Srt)
    (a : Mt58.obj.car s) : r.hom.app s (iota.hom.app s a) = a :=
  congrArg (fun m : Mt58 ⟶ Mt58 => m.hom.app s a) hr

/-- `iota` is injective in every sort. -/
theorem iota_injective (s : TypeSig.Srt) : Function.Injective (iota.hom.app s) := by
  intro a b hab
  obtain ⟨r, hr, -⟩ := retr_exists (fun _ => strC "HR")
  rw [← retr_iota hr s a, ← retr_iota hr s b, hab]

/-- The four fresh elements are pairwise distinct. -/
theorem cgen_injective : Function.Injective cgen := by
  intro k l hkl
  by_contra hne
  obtain ⟨r, -, hr⟩ := retr_exists (fun j => if j = k then strC "HR" else strC "Admin")
  have := congrArg (r.hom.app TSort.str) hkl
  rw [hr k, hr l] at this
  simp only [↓reduceIte, if_neg (Ne.symm hne)] at this
  exact strC_HR_ne_Admin this

/-- The fresh elements are not in the image of `iota` (they are genuinely new). -/
theorem cgen_not_mem_range_iota (k : Fin 4) (m : Mt58.obj.car TSort.str) :
    cgen k ≠ iota.hom.app TSort.str m := by
  intro h
  obtain ⟨r1, hr1, hc1⟩ := retr_exists (fun _ => strC "HR")
  obtain ⟨r2, hr2, hc2⟩ := retr_exists (fun _ => strC "Admin")
  have a1 : m = strC "HR" := (retr_iota hr1 _ m).symm.trans
    ((congrArg (r1.hom.app TSort.str) h).symm.trans (hc1 k))
  have a2 : m = strC "Admin" := (retr_iota hr2 _ m).symm.trans
    ((congrArg (r2.hom.app TSort.str) h).symm.trans (hc2 k))
  exact strC_HR_ne_Admin (a1.symm.trans a2)

end AlgDB.Paper.E7_7T
