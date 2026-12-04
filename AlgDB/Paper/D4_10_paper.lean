import AlgDB.Syntax.Term

/-!
# Definition 4.10 (substitution with a context frame)

Paper, Def 4.10, paraphrased: if (Θ, x : s, Ψ) ⊢ t : s′ and Γ ⊢ u : s, then Θ, Γ, Ψ ⊢ t[x ≔ u] : s′ is the term obtained by replacing every occurrence of x in t by u, following the usual recursive clauses (x[x≔u] = u, x′[x≔u] = x′ for x′ ≠ x, and substitution passes through function symbols). For several variables, t[x₁≔u₁,…,xₙ≔uₙ] denotes the simultaneous substitution.
(`ref/paper.txt`, lines 1988-2001)

de Bruijn reading (note `++` is left-assoc in Lean, so the frame is written `Θ ++ (Γ ++ Ψ)` explicitly): `u` lives in a separate context `Γ` and is weakened into `Θ ++ (Γ ++ Ψ)`;
variables of `Θ` and `Ψ` are kept (re-indexed).
-/

universe u

namespace AlgDB.Syntax

variable {S : Signature.{u}}

/-- Weaken `Γ ⊢ u : s` to `Θ, Γ, Ψ ⊢ u : s` (renaming; auxiliary to Def 4.10). -/
def Term.weakMid (Θ Ψ : Ctx S) {Γ : Ctx S} {s : S.Srt} (u : Term S Γ s) : Term S (Θ ++ (Γ ++ Ψ)) s :=
  u.subst (fun _ y => .var ((y.inl Ψ).inr Θ))

-- paper lines 1988-1997: t[x ≔ u], u in separate context Γ, result in (Θ, Γ, Ψ)
/-- `t[x ≔ u]` for `Θ, x : s, Ψ ⊢ t : s'` and `Γ ⊢ u : s`, by recursion on `t`. -/
def Term.substAt {Θ Ψ Γ : Ctx S} {s s' : S.Srt} (t : Term S (Θ ++ s :: Ψ) s') (u : Term S Γ s) :
    Term S (Θ ++ (Γ ++ Ψ)) s' :=
  match t with
  | .var x =>
    match Var.split Θ x with
    | .inl y => .var (y.inl (Γ ++ Ψ))
    | .inr z =>
      match z with
      | .zero => Term.weakMid Θ Ψ u
      | .succ w => .var ((w.inr Γ).inr Θ)
  | .app f a => .app f (fun _ x => (a x).substAt u)

-- paper lines 1998-2001: simultaneous form, substituted block in the middle
/-- `t[x⃗ ≔ u⃗]` for `Θ, Δ, Ψ ⊢ t : s'` and `σ = [x⃗ ≔ u⃗] : Γ → Δ`; result in `Θ, Γ, Ψ`. -/
def Term.substMid {Θ Δ Ψ Γ : Ctx S} {s' : S.Srt} (t : Term S (Θ ++ (Δ ++ Ψ)) s')
    (σ : CtxHom Γ Δ) : Term S (Θ ++ (Γ ++ Ψ)) s' :=
  match t with
  | .var x =>
    match Var.split Θ x with
    | .inl y => .var (y.inl (Γ ++ Ψ))
    | .inr z =>
      match Var.split Δ z with
      | .inl d => Term.weakMid Θ Ψ (σ d)
      | .inr w => .var ((w.inr Γ).inr Θ)
  | .app f a => .app f (fun _ x => (a x).substMid σ)

-- paper line 1992: x[x ≔ u] = u
theorem Term.substAt_var_hit {Θ Ψ Γ : Ctx S} {s : S.Srt} (u : Term S Γ s) :
    Term.substAt (Term.var ((Var.zero : Var (s :: Ψ) s).inr Θ)) u = Term.weakMid Θ Ψ u := by
  simp [Term.substAt, Var.split_inr]

-- paper line 1994: x′[x ≔ u] = x′ (x′ in Θ)
theorem Term.substAt_var_miss_left {Θ Ψ Γ : Ctx S} {s s' : S.Srt} (y : Var Θ s') (u : Term S Γ s) :
    Term.substAt (Term.var (y.inl (s :: Ψ))) u = Term.var (y.inl (Γ ++ Ψ)) := by
  simp [Term.substAt, Var.split_inl]

-- paper line 1994: x′[x ≔ u] = x′ (x′ in Ψ)
theorem Term.substAt_var_miss_right {Θ Ψ Γ : Ctx S} {s s' : S.Srt} (w : Var Ψ s') (u : Term S Γ s) :
    Term.substAt (Term.var ((Var.succ w : Var (s :: Ψ) s').inr Θ)) u
      = Term.var ((w.inr Γ).inr Θ) := by
  simp [Term.substAt, Var.split_inr]

-- paper line 1995: f(t₁,…,tₙ)[x ≔ u] = f(t₁[x ≔ u],…)
theorem Term.substAt_app {Θ Ψ Γ : Ctx S} {s : S.Srt} (f : S.Sym)
    (a : ∀ ⦃r : S.Srt⦄, Var (S.dom f) r → Term S (Θ ++ s :: Ψ) r) (u : Term S Γ s) :
    Term.substAt (Term.app f a) u = Term.app f (fun _ x => (a x).substAt u) := by
  simp [Term.substAt]

-- paper lines 1998-2001: clauses for the simultaneous form
theorem Term.substMid_var_left {Θ Δ Ψ Γ : Ctx S} {s : S.Srt} (y : Var Θ s) (σ : CtxHom Γ Δ) :
    Term.substMid (Term.var (y.inl (Δ ++ Ψ))) σ = Term.var (y.inl (Γ ++ Ψ)) := by
  simp [Term.substMid, Var.split_inl]

theorem Term.substMid_var_hit {Θ Δ Ψ Γ : Ctx S} {s : S.Srt} (d : Var Δ s) (σ : CtxHom Γ Δ) :
    Term.substMid (Term.var ((d.inl Ψ).inr Θ)) σ = Term.weakMid Θ Ψ (σ d) := by
  simp [Term.substMid, Var.split_inr, Var.split_inl]

theorem Term.substMid_var_right {Θ Δ Ψ Γ : Ctx S} {s : S.Srt} (w : Var Ψ s) (σ : CtxHom Γ Δ) :
    Term.substMid (Term.var ((w.inr Δ).inr Θ)) σ = Term.var ((w.inr Γ).inr Θ) := by
  simp [Term.substMid, Var.split_inr]

theorem Term.substMid_app {Θ Δ Ψ Γ : Ctx S} (f : S.Sym)
    (a : ∀ ⦃r : S.Srt⦄, Var (S.dom f) r → Term S (Θ ++ (Δ ++ Ψ)) r) (σ : CtxHom Γ Δ) :
    Term.substMid (Term.app f a) σ = Term.app f (fun _ x => (a x).substMid σ) := by
  simp [Term.substMid]

/-- The morphism `[id_Θ, σ, id_Ψ] : (Θ, Γ, Ψ) → (Θ, Δ, Ψ)`. -/
def midHom (Θ Ψ : Ctx S) {Δ Γ : Ctx S} (σ : CtxHom Γ Δ) : CtxHom (Θ ++ (Γ ++ Ψ)) (Θ ++ (Δ ++ Ψ)) :=
  fun _ x =>
    match Var.split Θ x with
    | .inl y => .var (y.inl (Γ ++ Ψ))
    | .inr z =>
      match Var.split Δ z with
      | .inl d => Term.weakMid Θ Ψ (σ d)
      | .inr w => .var ((w.inr Γ).inr Θ)

-- agreement with simultaneous substitution along a context morphism (Def 4.11 style)
theorem Term.substMid_eq_subst {Θ Δ Ψ Γ : Ctx S} {s' : S.Srt} (t : Term S (Θ ++ (Δ ++ Ψ)) s')
    (σ : CtxHom Γ Δ) : t.substMid σ = t.subst (midHom Θ Ψ σ) := by
  induction t with
  | var x =>
    rw [Term.substMid, Term.subst]; unfold midHom
    rcases h : Var.split Θ x with y | z
    · simp only [h]
    · simp only [h]
      rcases h2 : Var.split Δ z with d | w <;> simp only [h2]
  | app f a ih => rw [Term.substMid, Term.subst]; congr 1; funext r x; exact ih x

/-- The morphism `[id_Θ, x ≔ u, id_Ψ] : (Θ, Γ, Ψ) → (Θ, x : s, Ψ)`. -/
def atHom (Θ Ψ : Ctx S) {Γ : Ctx S} {s : S.Srt} (u : Term S Γ s) :
    CtxHom (Θ ++ (Γ ++ Ψ)) (Θ ++ s :: Ψ) :=
  fun _ x =>
    match Var.split Θ x with
    | .inl y => .var (y.inl (Γ ++ Ψ))
    | .inr z =>
      match z with
      | .zero => Term.weakMid Θ Ψ u
      | .succ w => .var ((w.inr Γ).inr Θ)

theorem Term.substAt_eq_subst {Θ Ψ Γ : Ctx S} {s s' : S.Srt} (t : Term S (Θ ++ s :: Ψ) s')
    (u : Term S Γ s) : t.substAt u = t.subst (atHom Θ Ψ u) := by
  induction t with
  | var x => rw [Term.substAt, Term.subst]; rfl
  | app f a ih => rw [Term.substAt, Term.subst]; congr 1; funext r x; exact ih x

/-- single substitution is the one-variable block case of `substMid`. -/
theorem Term.substAt_eq_substMid {Θ Ψ Γ : Ctx S} {s s' : S.Srt} (t : Term S (Θ ++ s :: Ψ) s')
    (u : Term S Γ s) :
    t.substAt u = Term.substMid (Δ := [s]) t (fun _ x => match x with | .zero => u) := by
  induction t with
  | var x =>
    simp only [Term.substAt, Term.substMid]
    rcases h : Var.split Θ x with y | z
    · simp [h]
    · simp only [h]
      cases z with
      | zero => rfl
      | succ w => rfl
  | app f a ih => rw [Term.substAt]; exact congrArg (Term.app f) (funext fun r => funext fun x => ih x)

end AlgDB.Syntax
