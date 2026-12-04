import AlgDB.Paper.E4_9

/-!
# Example 4.12 (an example context morphism)

Paper, Example 4.12, continuing Examples 4.4 and 4.9: take contexts Γ = (x₁ : m, x₂ : m, p : s) and Θ = (y : m, q : s). A context morphism Γ → Θ is given by [y := x₁, q := α(μ(x₁, x₂), p)].
(`ref/paper.txt`, lines 2011-2020)
-/

namespace AlgDB.Syntax

open MonActSort MonActSym

/-- The context `y : m, q : s`. -/
abbrev ctxMS : Ctx monActSig := [MonActSort.m, MonActSort.s]

/-- The context morphism `[y := x₁, q := α(μ(x₁, x₂), p)] : Γ → Θ` (paper Example 4.12),
as a morphism of `Cxt_Σ`. -/
def exHom : (⟨ctxMMS⟩ : Cxt monActSig) ⟶ ⟨ctxMS⟩ :=
  CtxHom.cons (.var .zero) (CtxHom.cons exTerm CtxHom.nil)

/-- The term `y : m, q : s ⊢ α(y, q) : s`. -/
def termAlphaYQ : Term monActSig ctxMS MonActSort.s :=
  Term.app (S := monActSig) MonActSym.α
    (CtxHom.cons (.var .zero) (CtxHom.cons (.var (.succ .zero)) CtxHom.nil))

/-- Substituting along the example morphism: `α(y, q)[y := x₁, q := α(μ(x₁,x₂),p)]
= α(x₁, α(μ(x₁, x₂), p))`. -/
theorem termAlphaYQ_subst_exHom :
    termAlphaYQ.subst exHom =
      Term.app (S := monActSig) MonActSym.α
        (CtxHom.cons (.var .zero) (CtxHom.cons exTerm CtxHom.nil)) := by
  refine congrArg (Term.app (S := monActSig) MonActSym.α) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => nomatch z

end AlgDB.Syntax
