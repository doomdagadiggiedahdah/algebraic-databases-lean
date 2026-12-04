import AlgDB.Paper.E4_9
import AlgDB.Syntax.Equation

/-!
# Example 4.19 (equations for monoid actions)

Paper, Example 4.19, summary: the monoid-action signature of Example 4.4 (sorts m, s; symbols η, μ, α) becomes the theory of monoid actions on sets with four equations: x : m ⊢ μ(x, η) = x; x : m ⊢ μ(η, x) = x; x, y, z : m ⊢ μ(x, μ(y, z)) = μ(μ(x, y), z); x : m, y : m, p : s ⊢ α(x, α(y, p)) = α(μ(x, y), p).
(`ref/paper.txt`, lines 2079-2089)

Note (possible erratum): the paper lists no unit law `p : s ⊢ α(η, p) = p` for the action, so
the algebras of this presentation are the *non-unital* actions of monoids. We formalise the four
equations exactly as printed.
-/

namespace AlgDB.Syntax

open MonActSort MonActSym

/-- `η` in any context. -/
def MA.eta {Γ : Ctx monActSig} : Term monActSig Γ MonActSort.m :=
  Term.app (S := monActSig) MonActSym.η CtxHom.nil

/-- `μ(a, b)` in any context. -/
def MA.mu {Γ : Ctx monActSig} (a b : Term monActSig Γ MonActSort.m) :
    Term monActSig Γ MonActSort.m :=
  Term.app (S := monActSig) MonActSym.μ (CtxHom.cons a (CtxHom.cons b CtxHom.nil))

/-- `α(a, p)` in any context. -/
def MA.alpha {Γ : Ctx monActSig} (a : Term monActSig Γ MonActSort.m)
    (p : Term monActSig Γ MonActSort.s) : Term monActSig Γ MonActSort.s :=
  Term.app (S := monActSig) MonActSym.α (CtxHom.cons a (CtxHom.cons p CtxHom.nil))

/-- `x : m ⊢ μ(x, η) = x`. -/
def MA.eqRightUnit : Equation monActSig :=
  ⟨[MonActSort.m], MonActSort.m, MA.mu (.var .zero) MA.eta, .var .zero⟩

/-- `x, y, z : m ⊢ μ(x, μ(y, z)) = μ(μ(x, y), z)`. -/
def MA.eqAssoc : Equation monActSig :=
  ⟨[MonActSort.m, MonActSort.m, MonActSort.m], MonActSort.m,
    MA.mu (.var .zero) (MA.mu (.var (.succ .zero)) (.var (.succ (.succ .zero)))),
    MA.mu (MA.mu (.var .zero) (.var (.succ .zero))) (.var (.succ (.succ .zero)))⟩

/-- `x : m ⊢ μ(η, x) = x`. -/
def MA.eqLeftUnit : Equation monActSig :=
  ⟨[MonActSort.m], MonActSort.m, MA.mu MA.eta (.var .zero), .var .zero⟩

/-- `x : m, y : m, p : s ⊢ α(x, α(y, p)) = α(μ(x, y), p)`. -/
def MA.eqAct : Equation monActSig :=
  ⟨[MonActSort.m, MonActSort.m, MonActSort.s], MonActSort.s,
    MA.alpha (.var .zero) (MA.alpha (.var (.succ .zero)) (.var (.succ (.succ .zero)))),
    MA.alpha (MA.mu (.var .zero) (.var (.succ .zero))) (.var (.succ (.succ .zero)))⟩

universe u

/-- `(f(a₁,…))[σ] = f(a₁[σ],…)`: substitution commutes with function symbols (by `rfl`). -/
theorem subst_app' {S : Signature.{u}} {Γ Θ : Ctx S} (f : S.Sym)
    (a : ∀ ⦃s : S.Srt⦄, Var (S.dom f) s → Term S Θ s) (σ : CtxHom Γ Θ) :
    (Term.app (S := S) f a).subst σ = Term.app (S := S) f (fun _ x => (a x).subst σ) := rfl

/-- Pointwise equal argument maps give equal applications. -/
theorem app_congr_fun {S : Signature.{u}} {Γ : Ctx S} {f : S.Sym}
    {a b : ∀ ⦃s : S.Srt⦄, Var (S.dom f) s → Term S Γ s} (h : ∀ ⦃s : S.Srt⦄ (x : Var (S.dom f) s), a x = b x) :
    Term.app (S := S) f a = Term.app (S := S) f b := by
  congr 1
  funext t x
  exact h x


/-- The four equations `E` of paper Example 4.19. -/
def monActEqs : Set (Equation monActSig) :=
  {MA.eqRightUnit, MA.eqAssoc, MA.eqLeftUnit, MA.eqAct}

/-- In `Cxt_Σ/E`, the ground term `μ(η, μ(η, η))` of Example 4.9 equals `η`. -/
theorem exGround_provable_eta : Provable monActEqs exGround groundEta := by
  -- hint: `μ(η, η) ≈ η` is `Provable.subst (.ax MA.eqRightUnit (by simp [monActEqs]))
  -- (CtxHom.cons groundEta CtxHom.nil)` (unfold `Term.subst` to see both sides);
  -- then `Provable.congr` on the inner argument and the same step again, chained by `trans`
  have m1 : MA.eqLeftUnit ∈ monActEqs := by simp [monActEqs]
  have m2 : MA.eqRightUnit ∈ monActEqs := by simp [monActEqs]
  -- the two substitution instances; their ends agree with the ground terms only up to
  -- funext on the (empty-domain) argument maps, so we bridge by equalities
  have e1 : exGround = (MA.mu MA.eta (.var .zero)).subst
      (CtxHom.cons (groundMu groundEta groundEta) CtxHom.nil) := by
    unfold exGround groundMu groundEta MA.mu MA.eta
    refine Eq.trans ?_ (subst_app' (S := monActSig) MonActSym.μ _ _)
    apply app_congr_fun
    intro t x
    cases x with
    | zero =>
      show Term.app (S := monActSig) MonActSym.η CtxHom.nil =
        (Term.app (S := monActSig) MonActSym.η CtxHom.nil).subst _
      refine Eq.trans ?_ (subst_app' (S := monActSig) MonActSym.η _ _).symm
      exact app_congr_fun fun _ y => nomatch y
    | succ y =>
      cases y with
      | zero => rfl
      | succ z => cases z
  have e2 : (MA.mu (.var .zero) MA.eta).subst
      (CtxHom.cons groundEta CtxHom.nil) = groundMu groundEta groundEta := by
    unfold groundMu groundEta MA.mu MA.eta
    refine Eq.trans (subst_app' _ _ _) ?_
    apply app_congr_fun
    intro t x
    cases x with
    | zero => rfl
    | succ y =>
      cases y with
      | zero =>
        refine Eq.trans (subst_app' _ _ _) ?_
        exact app_congr_fun fun _ z => nomatch z
      | succ z => cases z
  have h1 : Provable monActEqs exGround (groundMu groundEta groundEta) := by
    rw [e1]
    exact Provable.subst (Provable.ax MA.eqLeftUnit m1)
      (CtxHom.cons (groundMu groundEta groundEta) CtxHom.nil)
  have h2 : Provable monActEqs (groundMu groundEta groundEta) groundEta := by
    rw [← e2]
    exact Provable.subst (Provable.ax MA.eqRightUnit m2) (CtxHom.cons groundEta CtxHom.nil)
  exact Provable.trans h1 h2

end AlgDB.Syntax
