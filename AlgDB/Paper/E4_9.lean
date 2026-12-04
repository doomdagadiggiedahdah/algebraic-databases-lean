import AlgDB.Paper.E4_4
import AlgDB.Syntax.Term

/-!
# Example 4.9 (example terms)

Paper, Example 4.9, summary: over the monoid-action signature Σ of Example 4.4, a sample term is x₁ : m, x₂ : m, p : s ⊢ α(μ(x₁, x₂), p) : s and a sample ground term is ∅ ⊢ μ(η, μ(η, η)) : m.
(`ref/paper.txt`, lines 1981-1983)

Contexts are de Bruijn lists (`AlgDB.Syntax.Ctx`): `x₁ = Var.zero`, `x₂ = Var.zero.succ`,
`p = Var.zero.succ.succ`.
-/

universe u

namespace AlgDB.Syntax

open MonActSort MonActSym

variable {S : Signature.{u}}

/-- The empty context morphism `Γ → ()`. -/
def CtxHom.nil {Γ : Ctx S} : CtxHom Γ [] := fun _ x => nomatch x

/-- Extend a context morphism `Γ → Θ` by a term `Γ ⊢ t : s` to `Γ → (s, Θ)`. -/
def CtxHom.cons {Γ Θ : Ctx S} {s : S.Srt} (t : Term S Γ s) (σ : CtxHom Γ Θ) :
    CtxHom Γ (s :: Θ) := fun _ x =>
  match x with
  | .zero => t
  | .succ y => σ y

/-- The context `x₁ : m, x₂ : m, p : s`. -/
abbrev ctxMMS : Ctx monActSig := [MonActSort.m, MonActSort.m, MonActSort.s]

/-- `μ(x₁, x₂)` in context `x₁ : m, x₂ : m, p : s`. -/
def termMu12 : Term monActSig ctxMMS MonActSort.m :=
  Term.app (S := monActSig) MonActSym.μ
    (CtxHom.cons (.var .zero) (CtxHom.cons (.var (.succ .zero)) CtxHom.nil))

/-- `x₁ : m, x₂ : m, p : s ⊢ α(μ(x₁, x₂), p) : s` (paper Example 4.9). -/
def exTerm : Term monActSig ctxMMS MonActSort.s :=
  Term.app (S := monActSig) MonActSym.α
    (CtxHom.cons termMu12 (CtxHom.cons (.var (.succ (.succ .zero))) CtxHom.nil))

/-- The ground term `∅ ⊢ η : m`. -/
def groundEta : GroundTerm monActSig MonActSort.m :=
  Term.app (S := monActSig) MonActSym.η CtxHom.nil

/-- The ground term `μ(a, b)` for ground terms `a b : m`. -/
def groundMu (a b : GroundTerm monActSig MonActSort.m) : GroundTerm monActSig MonActSort.m :=
  Term.app (S := monActSig) MonActSym.μ (CtxHom.cons a (CtxHom.cons b CtxHom.nil))

/-- `∅ ⊢ μ(η, μ(η, η)) : m` (paper Example 4.9). -/
def exGround : GroundTerm monActSig MonActSort.m :=
  groundMu groundEta (groundMu groundEta groundEta)

/-- Sanity check on the example signature: there is no ground term of sort `s` (every term of
sort `s` contains a variable of sort `s`, since `α` is the only symbol into `s`). -/
-- Helper: every ground term has sort `m` (structural recursion; `Γ` is a parameter of `Term`).
theorem groundTerm_sort_m : ∀ {s : MonActSort} (t : Term monActSig [] s), s = MonActSort.m
  | _, .var x => nomatch x
  | _, .app MonActSym.η _ => rfl
  | _, .app MonActSym.μ _ => rfl
  | _, .app MonActSym.α a => groundTerm_sort_m (a (.succ .zero))

theorem groundTerm_s_isEmpty : IsEmpty (GroundTerm monActSig MonActSort.s) :=
  ⟨fun t => by have h := groundTerm_sort_m t; cases h⟩

end AlgDB.Syntax
