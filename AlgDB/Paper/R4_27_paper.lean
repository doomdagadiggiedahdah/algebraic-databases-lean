import AlgDB.Paper.R4_27
import AlgDB.Paper.D4_26_paper

/-!
# Remark 4.27 (paper-faithful): the adjunction (22) for arbitrary `Γ ∈ Set^{S_Σ}`

Paper, Remark 4.27, l.2250-2252 (paraphrased; `ref/paper.txt`). The adjunction
κ[–] : Set^{SΣ} ⇆ (CxtΣ/E)-Alg : U (22).

Definition 4.26 takes `Γ ∈ Set^{S_Σ}` arbitrary (not just a finite context), so (22) is stated
over the `ITerm` machinery of `D4_26_paper`: `κ[Γ]` is `kappaAlg E Γ` (the algebra `kappa E Γ`),
`U A` at sort `s` is `A((x : s))`, and the adjunction is the hom-bijection
`(κ[Γ] → A) ≅ Set^{S_Σ}(Γ, U A)` (`freeAlgIEval_bijective_paper`), natural in `A`
(`freeAlgIEval_comp_paper`) and in `Γ` along sorted maps (`freeAlgIEval_rename_paper`).
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

variable {S : Signature.{u}} (E : Set (Equation S))

/-- `κ[Γ]` as an object of `(Cxt_Σ/E)-Alg`, for arbitrary `Γ ∈ Set^{S_Σ}`. -/
def kappaAlg (Γ : S.Srt → Type u) : Alg (CxtE E) :=
  ⟨kappa E Γ, kappa_preservesFiniteProducts E Γ⟩

/-- `Set^{S_Σ}(Γ, U A)`: an element of `A(x : s)` for each `x ∈ Γ_s`. -/
def envI (A : Alg (CxtE E)) (Γ : S.Srt → Type u) : Type u :=
  ∀ ⦃s : S.Srt⦄, Γ s → A.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)

/-- The generator `x ∈ Γ_s` as an element of `κ[Γ](y : s)`. -/
def kappaGen {Γ : S.Srt → Type u} {s : S.Srt} (x : Γ s) : ICtxHomE E Γ [s] :=
  Quotient.mk _ (fun _ y =>
    match y with
    | .zero => .var x
    | .succ z => nomatch z)

/-- `α ↦ (x ↦ α(x))`: an algebra map out of `κ[Γ]` restricted to the generators. -/
def freeAlgIEval {Γ : S.Srt → Type u} {A : Alg (CxtE E)} (α : kappaAlg E Γ ⟶ A) : envI E A Γ :=
  fun _ x => α.hom.app _ (kappaGen E x)

namespace R427P


/-- Helper: a term `Θ ⊢ t : s` as a morphism `Θ → (y : s)`. -/
def sgl {Θ : Ctx S} {s : S.Srt} (t : Term S Θ s) : (⟨Θ⟩ : Cxt S) ⟶ ⟨[s]⟩ :=
  fun _ y =>
    match y with
    | .zero => t
    | .succ z => nomatch z

/-- Helper: the generic operation `f(x⃗) : dom f → (y : cod f)`. -/
def tauf (f : S.Sym) : (⟨S.dom f⟩ : Cxt S) ⟶ ⟨[S.cod f]⟩ :=
  sgl (Term.app f (fun _ x => Term.var x))

/-- Helper: an `ITerm` as an element of `κ[Γ](y : s)`. -/
def gI {Γ : S.Srt → Type u} {s : S.Srt} (t : ITerm Γ s) : ICtxHomE E Γ [s] :=
  Quotient.mk _ (fun _ y =>
    match y with
    | .zero => t
    | .succ z => nomatch z)

theorem sgl_var {Θ : Ctx S} {s : S.Srt} (x : Var Θ s) : sgl (Term.var x) = Cxt.proj x := by
  funext s' y
  match s', y with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

theorem comp_proj {Θ Θ' : Ctx S} (τ : (⟨Θ⟩ : Cxt S) ⟶ ⟨Θ'⟩) {s : S.Srt} (y : Var Θ' s) :
    τ ≫ Cxt.proj y = sgl (τ y) := by
  funext s' z
  match s', z with
  | _, .zero => rfl
  | _, .succ w => exact nomatch w

theorem comp_tauf {Θ : Ctx S} (f : S.Sym) (a : (⟨Θ⟩ : Cxt S) ⟶ ⟨S.dom f⟩) :
    a ≫ tauf f = sgl (Term.app f a) := by
  funext s' z
  match s', z with
  | _, .zero => rfl
  | _, .succ w => exact nomatch w

theorem sgl_ax (e : Equation S) (he : e ∈ E) : (Quotient.functor (homRel E)).map (sgl e.lhs) = (Quotient.functor (homRel E)).map (sgl e.rhs) :=
  CategoryTheory.Quotient.sound _ (fun s' x => by
    match s', x with
    | _, .zero => exact Provable.ax e he
    | _, .succ y => exact nomatch y)

theorem map_map (A : Alg (CxtE E)) {X Y Z : Cxt S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (w : A.obj.obj ((Quotient.functor (homRel E)).obj X)) :
    A.obj.map ((Quotient.functor (homRel E)).map g) (A.obj.map ((Quotient.functor (homRel E)).map f) w) = A.obj.map ((Quotient.functor (homRel E)).map (f ≫ g)) w := by
  rw [(Quotient.functor (homRel E)).map_comp]
  exact (ConcreteCategory.congr_hom (A.obj.map_comp _ _) w).symm

theorem envOf_map (A : Alg (CxtE E)) {Θ Θ' : Ctx S} (τ : (⟨Θ⟩ : Cxt S) ⟶ ⟨Θ'⟩)
    (w : A.obj.obj ((Quotient.functor (homRel E)).obj ⟨Θ⟩)) {s : S.Srt} (y : Var Θ' s) :
    R427.envOf E A Θ' (A.obj.map ((Quotient.functor (homRel E)).map τ) w) y = A.obj.map ((Quotient.functor (homRel E)).map (sgl (τ y))) w := by
  show A.obj.map ((Quotient.functor (homRel E)).map (Cxt.proj y)) (A.obj.map ((Quotient.functor (homRel E)).map τ) w) = _
  rw [map_map, comp_proj]

theorem nat_app {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (α : kappaAlg E Γ ⟶ A) {Θ Θ' : Ctx S}
    (τ : (⟨Θ⟩ : Cxt S) ⟶ ⟨Θ'⟩) (q : (kappaAlg E Γ).obj.obj ((Quotient.functor (homRel E)).obj ⟨Θ⟩)) :
    α.hom.app ((Quotient.functor (homRel E)).obj ⟨Θ'⟩) ((kappaAlg E Γ).obj.map ((Quotient.functor (homRel E)).map τ) q) =
      A.obj.map ((Quotient.functor (homRel E)).map τ) (α.hom.app ((Quotient.functor (homRel E)).obj ⟨Θ⟩) q) :=
  ConcreteCategory.congr_hom (α.hom.naturality ((Quotient.functor (homRel E)).map τ)) q

theorem map_proj {Γ : S.Srt → Type u} {Θ : Ctx S} (σ : ICtxHom Γ Θ) {s : S.Srt} (y : Var Θ s) :
    (kappaAlg E Γ).obj.map ((Quotient.functor (homRel E)).map (Cxt.proj y)) (Quotient.mk (ICtxHom.setoid E Γ Θ) σ) =
      gI E (σ y) :=
  congrArg (Quotient.mk _) (funext fun s' => funext fun z => by
    match s', z with
    | _, .zero => rfl
    | _, .succ w => exact nomatch w)

theorem map_tauf {Γ : S.Srt → Type u} (f : S.Sym) (a : ICtxHom Γ (S.dom f)) :
    (kappaAlg E Γ).obj.map ((Quotient.functor (homRel E)).map (tauf f)) (Quotient.mk (ICtxHom.setoid E Γ (S.dom f)) a) =
      gI E (ITerm.app f a) :=
  congrArg (Quotient.mk _) (funext fun s' => funext fun z => by
    match s', z with
    | _, .zero => rfl
    | _, .succ w => exact nomatch w)

theorem envOf_alpha {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (α : kappaAlg E Γ ⟶ A) {Θ : Ctx S}
    (σ : ICtxHom Γ Θ) {s : S.Srt} (y : Var Θ s) :
    R427.envOf E A Θ (α.hom.app ((Quotient.functor (homRel E)).obj ⟨Θ⟩) (Quotient.mk (ICtxHom.setoid E Γ Θ) σ)) y =
      α.hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩) (gI E (σ y)) := by
  show A.obj.map ((Quotient.functor (homRel E)).map (Cxt.proj y)) _ = _
  exact (nat_app E A α (Cxt.proj y) _).symm.trans
    (congrArg (fun q => α.hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩) q) (map_proj E σ y))

theorem agree {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (α β : kappaAlg E Γ ⟶ A)
    (h : ∀ ⦃s⦄ (x : Γ s), freeAlgIEval E α x = freeAlgIEval E β x) {s : S.Srt} (t : ITerm Γ s) :
    α.hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩) (gI E t) = β.hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩) (gI E t) := by
  induction t with
  | var x => exact h x
  | app f a ih =>
    have hm := map_tauf E f a
    have e : α.hom.app ((Quotient.functor (homRel E)).obj ⟨S.dom f⟩) (Quotient.mk (ICtxHom.setoid E Γ (S.dom f)) a) =
        β.hom.app ((Quotient.functor (homRel E)).obj ⟨S.dom f⟩) (Quotient.mk (ICtxHom.setoid E Γ (S.dom f)) a) := by
      apply (R427.envOf_bij E A (S.dom f)).1
      funext s' y
      exact (envOf_alpha E A α a y).trans ((ih y).trans (envOf_alpha E A β a y).symm)
    refine (congrArg (fun q => α.hom.app ((Quotient.functor (homRel E)).obj ⟨[S.cod f]⟩) q) hm.symm).trans ?_
    refine (nat_app E A α (tauf f) _).trans ?_
    refine (congrArg (fun q => A.obj.map ((Quotient.functor (homRel E)).map (tauf f)) q) e).trans ?_
    refine (nat_app E A β (tauf f) _).symm.trans ?_
    exact congrArg (fun q => β.hom.app ((Quotient.functor (homRel E)).obj ⟨[S.cod f]⟩) q) hm

theorem inj {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (α β : kappaAlg E Γ ⟶ A)
    (h : freeAlgIEval E α = freeAlgIEval E β) : α = β := by
  have hx : ∀ ⦃s⦄ (x : Γ s), freeAlgIEval E α x = freeAlgIEval E β x := fun s x => by rw [h]
  apply ObjectProperty.hom_ext
  ext X q
  obtain ⟨⟨Θ⟩⟩ := X
  obtain ⟨σ⟩ := q
  apply (R427.envOf_bij E A Θ).1
  funext s y
  exact (envOf_alpha E A α σ y).trans ((agree E A α β hx (σ y)).trans (envOf_alpha E A β σ y).symm)

/-- Helper: the inverse of `envOf`. -/
noncomputable def envInv (A : Alg (CxtE E)) (Θ : Ctx S) : envAt E A Θ → A.obj.obj ((Quotient.functor (homRel E)).obj ⟨Θ⟩) :=
  (Equiv.ofBijective _ (R427.envOf_bij E A Θ)).symm

theorem envOf_envInv (A : Alg (CxtE E)) (Θ : Ctx S) (w : envAt E A Θ) {s : S.Srt} (y : Var Θ s) :
    R427.envOf E A Θ (envInv E A Θ w) y = w y := by
  have : R427.envOf E A Θ (envInv E A Θ w) = w :=
    (Equiv.ofBijective _ (R427.envOf_bij E A Θ)).apply_symm_apply w
  rw [this]

theorem envInv_envOf (A : Alg (CxtE E)) (Θ : Ctx S) (a : A.obj.obj ((Quotient.functor (homRel E)).obj ⟨Θ⟩)) :
    envInv E A Θ (R427.envOf E A Θ a) = a :=
  (Equiv.ofBijective _ (R427.envOf_bij E A Θ)).symm_apply_apply a

/-- Helper: evaluation of terms over `Γ` in `A` at an environment `v`. -/
noncomputable def eval {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (v : envI E A Γ) :
    ∀ {s : S.Srt}, ITerm Γ s → A.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)
  | _, .var x => v x
  | _, .app f a => A.obj.map ((Quotient.functor (homRel E)).map (tauf f)) (envInv E A (S.dom f) (fun _ y => eval A v (a y)))

theorem eval_app {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (v : envI E A Γ) (f : S.Sym)
    (a : ∀ ⦃s : S.Srt⦄, Var (S.dom f) s → ITerm Γ s) :
    eval E A v (ITerm.app f a) =
      A.obj.map ((Quotient.functor (homRel E)).map (tauf f)) (envInv E A (S.dom f) (fun _ y => eval E A v (a y))) := by
  rw [eval]

theorem eval_subst {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (v : envI E A Γ) {Θ : Ctx S}
    {s : S.Srt} (t : Term S Θ s) (σ : ICtxHom Γ Θ) :
    eval E A v (t.toI.subst σ) =
      A.obj.map ((Quotient.functor (homRel E)).map (sgl t)) (envInv E A Θ (fun _ y => eval E A v (σ y))) := by
  induction t with
  | var x =>
    rw [sgl_var]
    exact (envOf_envInv E A Θ (fun _ y => eval E A v (σ y)) x).symm
  | app f a ih =>
    have e1 : (Term.app f a).toI.subst σ = ITerm.app f (fun _ y => (a y).toI.subst σ) := rfl
    rw [e1, eval_app]
    have h1 : (fun _ y => eval E A v ((a y).toI.subst σ) : envAt E A (S.dom f)) =
        R427.envOf E A (S.dom f) (A.obj.map ((Quotient.functor (homRel E)).map (show (⟨Θ⟩ : Cxt S) ⟶ ⟨S.dom f⟩ from a))
          (envInv E A Θ (fun _ y => eval E A v (σ y)))) := by
      funext s' y
      exact (ih y).trans (envOf_map E A _ _ y).symm
    rw [h1, envInv_envOf, map_map, comp_tauf]

theorem eval_sound {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (v : envI E A Γ) {s : S.Srt}
    {t t' : ITerm Γ s} (h : IProvable E t t') : eval E A v t = eval E A v t' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr f _ ih =>
    rw [eval_app, eval_app]
    congr 2
    funext s' y
    exact ih y
  | ax e he σ =>
    exact (eval_subst E A v e.lhs σ).trans
      ((congrArg (fun m => A.obj.map m (envInv E A e.ctx (fun _ y => eval E A v (σ y))))
        (sgl_ax E e he)).trans (eval_subst E A v e.rhs σ).symm)

theorem nat_core {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (v : envI E A Γ) {Θ Θ' : Ctx S}
    (τ : (⟨Θ⟩ : Cxt S) ⟶ ⟨Θ'⟩) (σ : ICtxHom Γ Θ) :
    envInv E A Θ' (fun _ y => eval E A v ((τ y).toI.subst σ)) =
      A.obj.map ((Quotient.functor (homRel E)).map τ) (envInv E A Θ (fun _ y => eval E A v (σ y))) := by
  apply (R427.envOf_bij E A Θ').1
  funext s y
  exact (envOf_envInv E A Θ' _ y).trans
    ((eval_subst E A v (τ y) σ).trans (envOf_map E A τ _ y).symm)

/-- Helper: the algebra map `κ[Γ] → A` induced by `v : Γ → U A`. -/
noncomputable def algOf {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (v : envI E A Γ) :
    kappaAlg E Γ ⟶ A :=
  ObjectProperty.homMk
    { app := fun X => TypeCat.ofHom (Quotient.lift (s := ICtxHom.setoid E Γ X.as.ctx)
        (fun σ => envInv E A X.as.ctx (fun _ y => eval E A v (σ y)))
        (fun a b h => congrArg (envInv E A X.as.ctx)
          (funext fun _ => funext fun y => eval_sound E A v (h y))))
      naturality := by
        intro X Y f
        ext q
        induction f using Quot.inductionOn with
        | _ τ =>
          obtain ⟨σ⟩ := q
          exact nat_core E A v τ σ }

theorem algOf_app {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (v : envI E A Γ) {Θ : Ctx S}
    (σ : ICtxHom Γ Θ) :
    (algOf E A v).hom.app ((Quotient.functor (homRel E)).obj ⟨Θ⟩) (Quotient.mk (ICtxHom.setoid E Γ Θ) σ) =
      envInv E A Θ (fun _ y => eval E A v (σ y)) := rfl

theorem gen {Γ : S.Srt → Type u} (A : Alg (CxtE E)) (v : envI E A Γ) {s : S.Srt} (x : Γ s) :
    freeAlgIEval E (algOf E A v) x = v x := by
  refine (algOf_app E A v (Θ := [s]) (fun _ y =>
    match y with
    | .zero => ITerm.var x
    | .succ z => nomatch z)).trans ?_
  apply (R427.envOf_bij E A [s]).1
  funext s' y
  match s', y with
  | _, .zero => exact (envOf_envInv E A [s] _ Var.zero).trans (R427.map_proj_zero E A s (v x)).symm
  | _, .succ z => exact nomatch z

end R427P

/-- **(22)**, hom-bijection: algebra maps `κ[Γ] → A` are sorted maps `Γ → U A`. -/
theorem freeAlgIEval_bijective_paper (Γ : S.Srt → Type u) (A : Alg (CxtE E)) :
    Function.Bijective (freeAlgIEval E (Γ := Γ) (A := A)) := by
  -- hint: as `freeAlgEval_bijective`; `[x⃗ ≔ σ] = ⟨proj x⟩_x` holds in `ICtxHomE`, and `α` at
  -- `Θ = [s₁,…,sₙ]` is determined by its components at `[sᵢ]` since `A` preserves products
  refine ⟨fun α β h => R427P.inj E A α β h, fun v => ⟨R427P.algOf E A v, ?_⟩⟩
  funext s x
  exact R427P.gen E A v x

/-- Naturality of (22) in `A`. -/
theorem freeAlgIEval_comp_paper {Γ : S.Srt → Type u} {A B : Alg (CxtE E)}
    (α : kappaAlg E Γ ⟶ A) (β : A ⟶ B) {s : S.Srt} (x : Γ s) :
    freeAlgIEval E (α ≫ β) x = β.hom.app _ (freeAlgIEval E α x) := by
  -- hint: `rfl`
  rfl

/-- `κ[ρ] : κ[Γ] → κ[Γ']` for a sorted map `ρ : Γ → Γ'` (renaming of variables). -/
def kappaRen {Γ Γ' : S.Srt → Type u} (ρ : ∀ ⦃s⦄, Γ s → Γ' s) (Θ : Ctx S) :
    ICtxHomE E Γ Θ → ICtxHomE E Γ' Θ :=
  Quotient.map (fun σ _ y => (σ y).subst (fun _ x => .var (ρ x)))
    (fun _ _ h _ y => (h y).subst_closure _)

theorem kappaRen_isAlgHom {Γ Γ' : S.Srt → Type u} (ρ : ∀ ⦃s⦄, Γ s → Γ' s) :
    ∃ κρ : kappaAlg E Γ ⟶ kappaAlg E Γ', ∀ (Θ : Ctx S) (q : ICtxHomE E Γ Θ),
      κρ.hom.app ((Quotient.functor (homRel E)).obj ⟨Θ⟩) q = kappaRen E ρ Θ q := by
  -- hint: naturality of `kappaRen` in `Θ` is `ITerm.subst_subst` (substitutions commute)
  refine ⟨ObjectProperty.homMk
    { app := fun X => TypeCat.ofHom (kappaRen E ρ X.as.ctx)
      naturality := ?_ }, fun Θ q => rfl⟩
  intro X Y f
  ext q
  induction f using Quot.inductionOn with
  | _ τ =>
    obtain ⟨σ⟩ := q
    exact congrArg (Quotient.mk _) (funext fun _ => funext fun y => ITerm.subst_subst _ _ _)

/-- Naturality of (22) in `Γ`: precomposing with `κ[ρ]` restricts along `ρ`. -/
theorem freeAlgIEval_rename_paper {Γ Γ' : S.Srt → Type u} (ρ : ∀ ⦃s⦄, Γ s → Γ' s)
    {A : Alg (CxtE E)} (κρ : kappaAlg E Γ ⟶ kappaAlg E Γ')
    (hκρ : ∀ (Θ : Ctx S) (q : ICtxHomE E Γ Θ),
      κρ.hom.app ((Quotient.functor (homRel E)).obj ⟨Θ⟩) q = kappaRen E ρ Θ q)
    (α : kappaAlg E Γ' ⟶ A) {s : S.Srt} (x : Γ s) :
    freeAlgIEval E (κρ ≫ α) x = freeAlgIEval E α (ρ x) := by
  have hk : kappaRen E ρ [s] (kappaGen E x) = kappaGen E (ρ x) :=
    congrArg (Quotient.mk _) (funext fun _ => funext fun y => by
      cases y with
      | zero => rfl
      | succ z => exact nomatch z)
  show α.hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩)
    (κρ.hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩) (kappaGen E x)) = _
  rw [hκρ [s] (kappaGen E x), hk]
  rfl

end AlgDB.Syntax
