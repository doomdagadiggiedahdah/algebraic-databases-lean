import AlgDB.Paper.D4_26
import AlgDB.Paper.D4_26_paper
import AlgDB.Paper.D4_31

/-!
# Definition 4.32 (algebra presentations `(Γ, E')` and `κ[Γ]/E'`)

Paper, Def 4.32, summary: let (Σ, E) present 𝒯. A 𝒯-algebra presentation is a pair (Γ, E′) with Γ a context over Σ and E′ a set of equations in Γ; it presents κ[Γ]/E′, the quotient of the free algebra κ[Γ] (Def 4.26) by E′, i.e. (κ[Γ]/E′)(Θ) = ≈_{E∪E′}-classes of context morphisms Γ → Θ. A morphism (Γ′, E′) → (Γ″, E″) (cf. Def 4.20) is a context morphism [x⃗ ≔ t⃗] : Γ″ → Γ′ (reversed direction) sending every equation Γ′ ⊢ u = v of E′ to a provable one: Γ″ ⊢ u[x⃗ ≔ t⃗] ≈_{E∪E″} v[x⃗ ≔ t⃗].
(`ref/paper.txt`, lines 2272-2283)

Formalisation choice: in `≈_{E∪E'}` the equations of `E'` must NOT be closed under substitution
for the variables of `Γ` (else `x³ = y²` in `ℤ[x, y]` would give `y³ = y²`, Example 4.33). The
variables of `Γ` are generators, i.e. constants: we pass to the signature `Σ + Γ`
(`Signature.withConsts`), where `E` acts through the inclusion (`Term.inclC`) and `E'` becomes
a set of ground equations (`Term.toConst`). Then `(κ[Γ]/E')(Θ) = (Cxt_{Σ+Γ}/E⁺)(∅, Θ)`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Opposite

variable {S : Signature.{u}}

/-- `Σ + Γ`: `Σ` with one new constant `c_x : s` for each variable `x : s` of `Γ`. -/
def Signature.withConsts (S : Signature.{u}) (Γ : Ctx S) : Signature.{u} where
  Srt := S.Srt
  Sym := S.Sym ⊕ (Σ s : S.Srt, Var Γ s)
  dom
    | .inl f => S.dom f
    | .inr _ => []
  cod
    | .inl f => S.cod f
    | .inr c => c.1

/-- A term over `Σ` as a term over `Σ + Γ` (same context). -/
def Term.inclC (Γ : Ctx S) {Δ : Ctx S} : {s : S.Srt} → Term S Δ s →
    Term (S.withConsts Γ) Δ s
  | _, .var x => .var x
  | _, .app f a => Term.app (S := S.withConsts Γ) (.inl f) (fun _ y => Term.inclC Γ (a y))

/-- A term in context `Γ` as a ground term over `Σ + Γ` (`x ↦ c_x`). -/
def Term.toConst {Γ : Ctx S} : {s : S.Srt} → Term S Γ s → GroundTerm (S.withConsts Γ) s
  | _, .var x => Term.app (S := S.withConsts Γ) (.inr ⟨_, x⟩) (fun _ y => nomatch y)
  | _, .app f a => Term.app (S := S.withConsts Γ) (.inl f) (fun _ y => Term.toConst (a y))

/-- An equation over `Σ` as an equation over `Σ + Γ`. -/
def Equation.inclC (Γ : Ctx S) (e : Equation S) : Equation (S.withConsts Γ) :=
  ⟨e.ctx, e.srt, e.lhs.inclC Γ, e.rhs.inclC Γ⟩

/-- An equation in `Γ` as a ground equation over `Σ + Γ`. -/
def Equation.toConst {Γ : Ctx S} (e : Equation S) (h : e.ctx = Γ) :
    Equation (S.withConsts Γ) :=
  ⟨[], e.srt, (cast (congrArg (fun Δ => Term S Δ e.srt) h) e.lhs).toConst,
    (cast (congrArg (fun Δ => Term S Δ e.srt) h) e.rhs).toConst⟩

/-- `inclC` commutes with substitution. -/
theorem Term.inclC_subst (Γ : Ctx S) {Δ Θ : Ctx S} {s : S.Srt} (t : Term S Θ s)
    (σ : CtxHom Δ Θ) :
    (t.subst σ).inclC Γ = (t.inclC Γ).subst (S := S.withConsts Γ) (fun _ y => (σ y).inclC Γ) := by
  induction t with
  | var x => rfl
  | app f a ih =>
    exact congrArg (Term.app (S := S.withConsts Γ) (.inl f)) (funext fun _ => funext fun y => ih y)

/-- `Σ`-provability transfers to `Σ + Γ` along `inclC`. -/
theorem Provable.inclC {E : Set (Equation S)} (Γ : Ctx S) {F : Set (Equation (S.withConsts Γ))}
    (hF : ∀ e ∈ E, e.inclC Γ ∈ F) {Δ : Ctx S} {s : S.Srt} {t t' : Term S Δ s}
    (h : Provable E t t') : Provable F (t.inclC Γ) (t'.inclC Γ) := by
  induction h with
  | refl t => exact .refl _
  | symm _ ih => exact Provable.symm ih
  | trans _ _ ih ih' => exact Provable.trans ih ih'
  | ax e he => exact .ax (e.inclC Γ) (hF e he)
  | congr f _ ih => exact Provable.congr (S := S.withConsts Γ) (Sum.inl f) fun _ x => ih x
  | subst _ σ ih => rw [Term.inclC_subst, Term.inclC_subst]; exact ih.subst _

/-- Interpreting `Σ + Γ`-terms in `Σ`: constants `c_x ↦ c x`, variables `y ↦ v y`. -/
def Term.elimC {Γ Ψ : Ctx S} (c : CtxHom Ψ Γ) {Δ : Ctx S} (v : CtxHom Ψ Δ) :
    {s : S.Srt} → Term (S.withConsts Γ) Δ s → Term S Ψ s
  | _, .var x => v x
  | _, .app f a =>
    match f, a with
    | .inl f, a => .app f (fun _ y => Term.elimC c v (a y))
    | .inr ⟨_, x⟩, _ => c x

theorem Term.elimC_inclC {Γ Ψ Δ : Ctx S} (c : CtxHom Ψ Γ) (v : CtxHom Ψ Δ) {s : S.Srt}
    (t : Term S Δ s) : (t.inclC Γ).elimC c v = t.subst v := by
  induction t with
  | var x => rfl
  | app f a ih => exact congrArg (Term.app f) (funext fun _ => funext fun y => ih y)

theorem Term.elimC_subst {Γ Ψ : Ctx S} {Δ Θ : Ctx (S.withConsts Γ)} (c : CtxHom Ψ Γ)
    (v : CtxHom Ψ Δ) (ρ : CtxHom (S := S.withConsts Γ) Δ Θ) :
    ∀ {s : S.Srt} (t : Term (S.withConsts Γ) Θ s),
      (t.subst ρ).elimC c v = t.elimC c (fun _ z => (ρ z).elimC c v)
  | _, .var _ => rfl
  | _, .app (Sum.inl f) a =>
    congrArg (Term.app f) (funext fun _ => funext fun y => Term.elimC_subst c v ρ (a y))
  | _, .app (Sum.inr ⟨_, _⟩) _ => rfl

theorem Term.elimC_toConst {Γ Ψ : Ctx S} (c : CtxHom Ψ Γ) (v : CtxHom Ψ []) {s : S.Srt}
    (w : Term S Γ s) : w.toConst.elimC c v = w.subst c := by
  induction w with
  | var x => rfl
  | app f a ih => exact congrArg (Term.app f) (funext fun _ => funext fun y => ih y)

theorem Provable.elimC {E : Set (Equation S)} {Γ Ψ : Ctx S} {F : Set (Equation (S.withConsts Γ))}
    (hF : ∀ e ∈ F, ∃ e₀ ∈ E, e = e₀.inclC Γ) (c : CtxHom Ψ Γ) {Δ : Ctx (S.withConsts Γ)}
    {s : S.Srt}
    {t t' : Term (S.withConsts Γ) Δ s} (h : Provable F t t') :
    ∀ v : CtxHom Ψ Δ, Provable E (t.elimC c v) (t'.elimC c v) := by
  induction h with
  | refl t => exact fun _ => .refl _
  | symm _ ih => exact fun v => Provable.symm (ih v)
  | trans _ _ ih ih' => exact fun v => Provable.trans (ih v) (ih' v)
  | ax e he =>
    intro v
    obtain ⟨e₀, he₀, rfl⟩ := hF e he
    exact (congrArg₂ (fun a b => Provable E a b) (Term.elimC_inclC c v e₀.lhs)
      (Term.elimC_inclC c v e₀.rhs)).mpr ((Provable.ax e₀ he₀).subst v)
  | congr f _ ih =>
    intro v
    cases f with
    | inl f => exact Provable.congr f fun _ x => ih x v
    | inr x => obtain ⟨_, x⟩ := x; exact .refl _
  | subst _ σ ih =>
    intro v
    exact (congrArg₂ (fun a b => Provable E a b) (Term.elimC_subst c v σ _)
      (Term.elimC_subst c v σ _)).mpr (ih _)

/-- Ground `Σ + Γ`-terms back to terms in context `Γ` (`c_x ↦ x`). -/
def Term.fromConst {Γ : Ctx S} {s : S.Srt} (g : GroundTerm (S.withConsts Γ) s) : Term S Γ s :=
  Term.elimC (Δ := []) (CtxHom.id Γ) (fun _ x => nomatch x) g

theorem Term.fromConst_toConst {Γ : Ctx S} {s : S.Srt} (w : Term S Γ s) :
    w.toConst.fromConst = w :=
  (Term.elimC_toConst _ _ w).trans (Term.subst_id w)

theorem Term.toConst_fromConst {Γ : Ctx S} {s : S.Srt} (g : GroundTerm (S.withConsts Γ) s) :
    g.fromConst.toConst = g :=
  match s, g with
  | _, .var x => nomatch x
  | _, .app (Sum.inl f) a =>
    congrArg (Term.app (S := S.withConsts Γ) (.inl f))
      (funext fun _ => funext fun y => Term.toConst_fromConst (a y))
  | _, .app (Sum.inr ⟨_, x⟩) _ =>
    congrArg (Term.app (S := S.withConsts Γ) (.inr ⟨_, x⟩))
      (funext fun _ => funext fun y => nomatch y)

/-- `(w.inclC[σ]).fromConst = w[y ↦ (σ y).fromConst]`. -/
theorem Term.fromConst_inclC_subst {Γ Δ : Ctx S} {s : S.Srt} (w : Term S Δ s)
    (σ : CtxHom (S := S.withConsts Γ) [] Δ) :
    ((w.inclC Γ).subst σ).fromConst = w.subst (fun _ y => (σ y).fromConst) :=
  (Term.elimC_subst _ _ σ _).trans (Term.elimC_inclC _ _ w)

/-- `(w[τ]).toConst = w.inclC[y ↦ (τ y).toConst]`. -/
theorem Term.toConst_subst {Γ Γ' : Ctx S} {s : S.Srt} (w : Term S Γ' s) (τ : CtxHom Γ Γ') :
    (w.subst τ).toConst =
      (w.inclC Γ).subst (S := S.withConsts Γ) (Γ := []) (fun _ y => (τ y).toConst) := by
  induction w with
  | var x => rfl
  | app f a ih =>
    exact congrArg (Term.app (S := S.withConsts Γ) (.inl f)) (funext fun _ => funext fun y => ih y)

/-- `t.toConst = t.inclC[x ↦ c_x]`. -/
theorem Term.toConst_eq {Γ : Ctx S} {s : S.Srt} (w : Term S Γ s) :
    w.toConst = (w.inclC Γ).subst (S := S.withConsts Γ) (Γ := [])
      (fun _ x => (Term.var x).toConst) :=
  (congrArg Term.toConst (Term.subst_id w).symm).trans (Term.toConst_subst w (CtxHom.id Γ))

/-- Kleisli action of `c_y ↦ c y` from `Σ + Γ'` to `Σ + Γ''`. -/
def Term.elimK {Γ' Γ'' Ψ : Ctx S} (c : CtxHom (S := S.withConsts Γ'') Ψ Γ') {Δ : Ctx S}
    (v : CtxHom (S := S.withConsts Γ'') Ψ Δ) :
    {s : S.Srt} → Term (S.withConsts Γ') Δ s → Term (S.withConsts Γ'') Ψ s
  | _, .var x => v x
  | _, .app f a =>
    match f, a with
    | .inl f, a => Term.app (S := S.withConsts Γ'') (.inl f) (fun _ y => Term.elimK c v (a y))
    | .inr ⟨_, x⟩, _ => c x

theorem Term.elimK_inclC {Γ' Γ'' Ψ Δ : Ctx S} (c : CtxHom (S := S.withConsts Γ'') Ψ Γ')
    (v : CtxHom (S := S.withConsts Γ'') Ψ Δ) {s : S.Srt} (t : Term S Δ s) :
    (t.inclC Γ').elimK c v = (t.inclC Γ'').subst (S := S.withConsts Γ'') v := by
  induction t with
  | var x => rfl
  | app f a ih =>
    exact congrArg (Term.app (S := S.withConsts Γ'') (.inl f))
      (funext fun _ => funext fun y => ih y)

theorem Term.elimK_subst {Γ' Γ'' Ψ : Ctx S} {Δ Θ : Ctx (S.withConsts Γ')}
    (c : CtxHom (S := S.withConsts Γ'') Ψ Γ') (v : CtxHom (S := S.withConsts Γ'') Ψ Δ)
    (ρ : CtxHom (S := S.withConsts Γ') Δ Θ) :
    ∀ {s : S.Srt} (t : Term (S.withConsts Γ') Θ s),
      (t.subst ρ).elimK c v = t.elimK c (fun _ z => (ρ z).elimK c v)
  | _, .var _ => rfl
  | _, .app (Sum.inl f) a =>
    congrArg (Term.app (S := S.withConsts Γ'') (.inl f))
      (funext fun _ => funext fun y => Term.elimK_subst c v ρ (a y))
  | _, .app (Sum.inr ⟨_, _⟩) _ => rfl

theorem Term.elimK_toConst {Γ' Γ'' Ψ : Ctx S} (c : CtxHom (S := S.withConsts Γ'') Ψ Γ')
    (v : CtxHom (S := S.withConsts Γ'') Ψ []) {s : S.Srt} (w : Term S Γ' s) :
    w.toConst.elimK c v = (w.inclC Γ'').subst (S := S.withConsts Γ'') c := by
  induction w with
  | var x => rfl
  | app f a ih =>
    exact congrArg (Term.app (S := S.withConsts Γ'') (.inl f))
      (funext fun _ => funext fun y => ih y)

theorem Provable.elimK {Γ' Γ'' Ψ : Ctx S} {F : Set (Equation (S.withConsts Γ'))}
    {G : Set (Equation (S.withConsts Γ''))} (c : CtxHom (S := S.withConsts Γ'') Ψ Γ')
    (hax : ∀ e ∈ F, ∀ v : CtxHom (S := S.withConsts Γ'') Ψ e.ctx,
      Provable G (e.lhs.elimK c v) (e.rhs.elimK c v))
    {Δ : Ctx (S.withConsts Γ')} {s : S.Srt} {t t' : Term (S.withConsts Γ') Δ s}
    (h : Provable F t t') :
    ∀ v : CtxHom (S := S.withConsts Γ'') Ψ Δ, Provable G (t.elimK c v) (t'.elimK c v) := by
  induction h with
  | refl t => exact fun _ => .refl _
  | symm _ ih => exact fun v => Provable.symm (ih v)
  | trans _ _ ih ih' => exact fun v => Provable.trans (ih v) (ih' v)
  | ax e he => exact hax e he
  | congr f _ ih =>
    intro v
    cases f with
    | inl f => exact Provable.congr (S := S.withConsts Γ'') (Sum.inl f) fun _ x => ih x v
    | inr x => obtain ⟨_, x⟩ := x; exact .refl _
  | subst _ σ ih =>
    intro v
    exact (congrArg₂ (fun a b => Provable G a b) (Term.elimK_subst c v σ _)
      (Term.elimK_subst c v σ _)).mpr (ih _)

/-- A `𝒯`-algebra presentation `(Γ, E')` (paper Def 4.32). -/
structure AlgPresentation (S : Signature.{u}) where
  /-- the generating context `Γ` -/
  ctx : Ctx S
  /-- the relations `E'` -/
  eqns : Set (Equation S)
  /-- `E'` is a set of equations in `Γ` (Def 4.31) -/
  inCtx : Equation.SetInCtx eqns ctx

namespace AlgPresentation

variable (E : Set (Equation S))

/-- `E⁺ = E ∪ E'` over `Σ + Γ`: `E` included, `E'` as ground equations. -/
def fullEqns (P : AlgPresentation S) : Set (Equation (S.withConsts P.ctx)) :=
  Equation.inclC P.ctx '' E ∪ {g | ∃ e ∈ P.eqns, ∃ h : e.ctx = P.ctx, g = e.toConst h}

/-- `Cxt_Σ ⥤ Cxt_{Σ+Γ}`, the identity on contexts. -/
def inclCxt (Γ : Ctx S) : Cxt S ⥤ Cxt (S.withConsts Γ) where
  obj Θ := ⟨Θ.ctx⟩
  map σ := fun _ y => (σ y).inclC Γ
  map_id _ := rfl
  map_comp σ τ := funext fun _ => funext fun y => Term.inclC_subst Γ (τ y) σ

theorem inclCxt_quot_eq (P : AlgPresentation S) : ∀ (Θ Ψ : Cxt S) (σ τ : Θ ⟶ Ψ), homRel E σ τ →
    (inclCxt P.ctx ⋙ Quotient.functor (homRel (fullEqns E P))).map σ =
      (inclCxt P.ctx ⋙ Quotient.functor (homRel (fullEqns E P))).map τ := by
  intro Θ Ψ σ τ h
  exact CategoryTheory.Quotient.sound _ fun _ y =>
    Provable.inclC P.ctx (fun e he => Or.inl ⟨e, he, rfl⟩) (h y)

/-- The functor `κ[Γ]/E' : Cxt_Σ/E ⥤ Set`, `Θ ↦ (Cxt_{Σ+Γ}/E⁺)(∅, Θ)`. -/
def quotAlgFunctor (P : AlgPresentation S) : CxtE E ⥤ Type u :=
  CategoryTheory.Quotient.lift (homRel E)
      (inclCxt P.ctx ⋙ Quotient.functor (homRel (fullEqns E P))) (inclCxt_quot_eq E P) ⋙
    coyoneda.obj (op ((Quotient.functor (homRel (fullEqns E P))).obj ⟨[]⟩))

/-- The lifted inclusion `Cxt_Σ/E ⥤ Cxt_{Σ+Γ}/E⁺`. -/
abbrev quotLift (P : AlgPresentation S) :
    CxtE E ⥤ CategoryTheory.Quotient (homRel (fullEqns E P)) :=
  CategoryTheory.Quotient.lift (homRel E)
    (inclCxt P.ctx ⋙ Quotient.functor (homRel (fullEqns E P))) (inclCxt_quot_eq E P)

open Limits in
theorem quotLift_preservesFiniteProducts (P : AlgPresentation S) :
    PreservesFiniteProducts (quotLift E P) := by
  have : HasFiniteProducts (CxtE E) := CxtE.hasFiniteProducts E
  have : HasFiniteProducts (CxtE (fullEqns E P)) := CxtE.hasFiniteProducts _
  let Q := Quotient.functor (homRel E)
  let Q' := Quotient.functor (homRel (fullEqns E P))
  have hpair : ∀ X Y : CxtE E, PreservesLimit (pair X Y) (quotLift E P) := fun X Y =>
    preservesLimit_of_preserves_limit_cone (concatIsLimitE E X.as Y.as)
      ((isLimitMapConeBinaryFanEquiv (quotLift E P) _ _).symm
        (concatIsLimitE (fullEqns E P) ⟨X.as.ctx⟩ ⟨Y.as.ctx⟩))
  have hT : IsTerminal (Q.obj (⟨[]⟩ : Cxt S)) :=
    IsTerminal.ofUniqueHom (fun W => Q.map (Cxt.toNil W.as))
      fun W m => by
        obtain ⟨m, rfl⟩ : ∃ m₀, Q.map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
        rw [Cxt.toNil_unique m (Cxt.toNil W.as)]
  have hT' : IsTerminal ((quotLift E P).obj (Q.obj (⟨[]⟩ : Cxt S))) :=
    IsTerminal.ofUniqueHom (fun W => Q'.map (Cxt.toNil W.as))
      fun W m => by
        obtain ⟨m, rfl⟩ : ∃ m₀, Q'.map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
        rw [Cxt.toNil_unique m (Cxt.toNil W.as)]
  have : PreservesLimit (Functor.empty.{0} (CxtE E)) (quotLift E P) :=
    preservesTerminal_of_iso (quotLift E P)
      ((quotLift E P).mapIso (terminalIsTerminal.uniqueUpToIso hT) ≪≫
        hT'.uniqueUpToIso terminalIsTerminal)
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (quotLift E P) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  have : PreservesLimitsOfShape (Discrete WalkingPair) (quotLift E P) :=
    ⟨fun {K} => by
      have := hpair (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)
      exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

theorem quotAlgFunctor_isAlg (P : AlgPresentation S) : IsAlg (CxtE E) (quotAlgFunctor E P) := by
  have : Limits.PreservesFiniteProducts (quotLift E P) := quotLift_preservesFiniteProducts E P
  exact inferInstanceAs (Limits.PreservesFiniteProducts (quotLift E P ⋙ coyoneda.obj _))

/-- The algebra `κ[Γ]/E'` presented by `(Γ, E')` (paper Def 4.32). -/
def quotAlg (P : AlgPresentation S) : Alg (CxtE E) :=
  ⟨quotAlgFunctor E P, quotAlgFunctor_isAlg E P⟩

/-- Elements of `κ[Γ]/E'` of sort `s` are terms `Γ ⊢ t : s` modulo `≈_{E ∪ E'}` (Def 4.32,
"concretely"). -/
theorem quotAlg_sort_equiv (P : AlgPresentation S) (s : S.Srt) :
    Nonempty ((quotAlg E P).obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩) ≃
      Quot (fun t t' : Term S P.ctx s => Provable (fullEqns E P) t.toConst t'.toConst)) := by
  let F := fullEqns E P
  let ofT : GroundTerm (S.withConsts P.ctx) s → CtxHom (S := S.withConsts P.ctx) [] [s] :=
    fun t s' x =>
      match s', x with
      | _, .zero => t
      | _, .succ y => nomatch y
  have ofT_zero : ∀ σ : CtxHom (S := S.withConsts P.ctx) [] [s], ofT (σ Var.zero) = σ := by
    intro σ; funext s' x
    match s', x with
    | _, .zero => rfl
    | _, .succ y => exact nomatch y
  refine ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩
  · exact Quot.lift
      (fun σ : CtxHom (S := S.withConsts P.ctx) [] [s] => Quot.mk _ (σ Var.zero).fromConst)
      (fun a b h => by
        have h' : homRel F a b := (HomRel.compClosure_iff_self (homRel F) _ _).1 h
        apply Quot.sound
        exact (congrArg₂ (fun x y => Provable F x y) (Term.toConst_fromConst _)
          (Term.toConst_fromConst _)).mpr (h' Var.zero))
  · exact Quot.lift (fun t : Term S P.ctx s => (Quot.mk _ (ofT t.toConst) :
      (Quotient.functor (homRel F)).obj ⟨[]⟩ ⟶ (Quotient.functor (homRel F)).obj ⟨[s]⟩))
      (fun a b h => by
        apply Quot.sound
        apply HomRel.CompClosure.of
        intro s' x
        match s', x with
        | _, .zero => exact h
        | _, .succ y => exact nomatch y)
  · intro q
    induction q using Quot.inductionOn with
    | _ σ =>
      exact congrArg (Quot.mk _)
        ((congrArg ofT (Term.toConst_fromConst (σ Var.zero))).trans (ofT_zero σ))
  · intro q
    induction q using Quot.inductionOn with
    | _ t => exact congrArg (Quot.mk _) (Term.fromConst_toConst t)

/-- With no relations, `κ[Γ]/∅ ≅ κ[Γ]` (D4.26). -/
theorem quotAlg_empty (Γ : Ctx S) :
    Nonempty (quotAlg E ⟨Γ, ∅, fun _ h => False.elim h⟩ ≅ freeAlg E Γ) := by
  let P : AlgPresentation S := ⟨Γ, ∅, fun _ h => False.elim h⟩
  let F := fullEqns E P
  have hF : ∀ e ∈ F, ∃ e₀ ∈ E, e = e₀.inclC Γ := by
    rintro _ (⟨e₀, he₀, rfl⟩ | ⟨e, he, _⟩)
    · exact ⟨e₀, he₀, rfl⟩
    · exact False.elim he
  have hF' : ∀ e ∈ E, e.inclC Γ ∈ F := fun e he => Or.inl ⟨e, he, rfl⟩
  let eqv : ∀ X : CxtE E, (quotAlg E P).obj.obj X ≃ (freeAlg E Γ).obj.obj X := fun X =>
    { toFun := Quot.lift
        (fun σ : CtxHom (S := S.withConsts Γ) [] X.as.ctx =>
          (Quot.mk _ (fun _ y => (σ y).fromConst) :
            (Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ X))
        (fun a b h => by
          have h' : homRel F a b := (HomRel.compClosure_iff_self (homRel F) _ _).1 h
          apply Quot.sound
          apply HomRel.CompClosure.of
          intro _ y
          exact Provable.elimC hF (CtxHom.id Γ) (h' y) _)
      invFun := Quot.lift
        (fun τ : CtxHom Γ X.as.ctx =>
          (Quot.mk _ (fun _ y => (τ y).toConst) :
            (Quotient.functor (homRel F)).obj ⟨[]⟩ ⟶ (Quotient.functor (homRel F)).obj ⟨X.as.ctx⟩))
        (fun a b h => by
          have h' : homRel E a b := (HomRel.compClosure_iff_self (homRel E) _ _).1 h
          apply Quot.sound
          apply HomRel.CompClosure.of
          intro _ y
          exact (congrArg₂ (fun x z => Provable F x z) (Term.toConst_eq _) (Term.toConst_eq _)).mpr
            ((Provable.inclC Γ hF' (h' y)).subst _))
      left_inv := fun q => Quot.inductionOn q fun σ => congrArg (Quot.mk _)
        (funext fun _ => funext fun y => Term.toConst_fromConst (σ y))
      right_inv := fun q => Quot.inductionOn q fun τ => congrArg (Quot.mk _)
        (funext fun _ => funext fun y => Term.fromConst_toConst (τ y)) }
  refine ⟨ObjectProperty.isoMk _ (NatIso.ofComponents (fun X => (eqv X).toIso) ?_)⟩
  intro X Y f
  obtain ⟨f, rfl⟩ : ∃ f₀, (Quotient.functor (homRel E)).map f₀ = f := ⟨Quot.out f, Quot.out_eq f⟩
  ext q
  induction q using Quot.inductionOn with
  | _ σ =>
    exact congrArg (Quot.mk _) (funext fun _ => funext fun y =>
      Term.fromConst_inclC_subst (f y) σ)

/-- A morphism `(Γ', E') → (Γ'', E'')`: a context morphism `Γ'' → Γ'` (note the direction)
sending each relation of `E'` to a consequence of `E ∪ E''`. -/
def Hom (P P' : AlgPresentation S) : Type u :=
  { σ : CtxHom P'.ctx P.ctx // ∀ e ∈ P.eqns, ∀ h : e.ctx = P.ctx,
      Provable (fullEqns E P')
        ((cast (congrArg (fun Δ => Term S Δ e.srt) h) e.lhs).subst σ).toConst
        ((cast (congrArg (fun Δ => Term S Δ e.srt) h) e.rhs).subst σ).toConst }

theorem Hom.id_resp (P : AlgPresentation S) : ∀ e ∈ P.eqns, ∀ h : e.ctx = P.ctx,
    Provable (fullEqns E P)
      ((cast (congrArg (fun Δ => Term S Δ e.srt) h) e.lhs).subst (CtxHom.id P.ctx)).toConst
      ((cast (congrArg (fun Δ => Term S Δ e.srt) h) e.rhs).subst (CtxHom.id P.ctx)).toConst := by
  intro e he h
  rw [Term.subst_id, Term.subst_id]
  exact Provable.ax (e.toConst h) (Or.inr ⟨e, he, h, rfl⟩)

theorem Hom.comp_resp {P P' P'' : AlgPresentation S} (σ : Hom E P P') (τ : Hom E P' P'') :
    ∀ e ∈ P.eqns, ∀ h : e.ctx = P.ctx,
      Provable (fullEqns E P'')
        ((cast (congrArg (fun Δ => Term S Δ e.srt) h) e.lhs).subst (τ.1.comp σ.1)).toConst
        ((cast (congrArg (fun Δ => Term S Δ e.srt) h) e.rhs).subst (τ.1.comp σ.1)).toConst := by
  intro e he h
  -- `(u[σ][τ]).toConst = (u[σ]).toConst.elimK (c_y ↦ (τ y).toConst)`
  let c : CtxHom (S := S.withConsts P''.ctx) [] P'.ctx := fun _ y => (τ.1 y).toConst
  let v0 : CtxHom (S := S.withConsts P''.ctx) [] [] := fun _ x => nomatch x
  have key : ∀ u : Term S P.ctx e.srt,
      (u.subst (τ.1.comp σ.1)).toConst = ((u.subst σ.1).toConst).elimK c v0 := fun u => by
    rw [← Term.subst_subst, Term.toConst_subst]
    exact (Term.elimK_toConst c v0 (u.subst σ.1)).symm
  rw [key, key]
  refine Provable.elimK c ?_ (σ.2 e he h) v0
  rintro e' (⟨e₀, he₀, rfl⟩ | ⟨e₁, he₁, h₁, rfl⟩) v
  · exact (congrArg₂ (fun a b => Provable (fullEqns E P'') a b) (Term.elimK_inclC c v e₀.lhs)
      (Term.elimK_inclC c v e₀.rhs)).mpr
      ((Provable.ax (e₀.inclC P''.ctx) (Or.inl ⟨e₀, he₀, rfl⟩)).subst v)
  · have h2 := τ.2 e₁ he₁ h₁
    rw [Term.toConst_subst, Term.toConst_subst] at h2
    exact (congrArg₂ (fun a b => Provable (fullEqns E P'') a b) (Term.elimK_toConst c v _)
      (Term.elimK_toConst c v _)).mpr h2

end AlgPresentation

/-- The category of `𝒯`-algebra presentations over `(Σ, E)` (paper Def 4.32). -/
def AlgPres (_E : Set (Equation S)) : Type u := AlgPresentation S

instance AlgPres.category (E : Set (Equation S)) : Category.{u} (AlgPres E) where
  Hom P P' := AlgPresentation.Hom E P P'
  id P := ⟨CtxHom.id P.ctx, AlgPresentation.Hom.id_resp E P⟩
  comp σ τ := ⟨τ.1.comp σ.1, AlgPresentation.Hom.comp_resp E σ τ⟩
  id_comp _ := rfl
  comp_id σ := Subtype.ext (funext fun _ => funext fun y => Term.subst_id (σ.1 y))
  assoc σ τ υ := Subtype.ext (funext fun _ => funext fun y => Term.subst_subst (σ.1 y) τ.1 υ.1)

end AlgDB.Syntax
