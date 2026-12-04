import AlgDB.Syntax.Equation

/-!
# Definition 4.31 (equations in a context)

Paper, Def 4.31, summary: for a signature Σ, a context Γ over it and an equation e over Σ, e lies in Γ when both sides are terms in context Γ; a set E′ of equations lies in Γ when each member does.
(`ref/paper.txt`, lines 2269-2271)

Contexts are finite here (project deviation: `Ctx S = List S.Srt`).
-/

universe u

namespace AlgDB.Syntax

variable {S : Signature.{u}}

/-- `e` is an equation in context `Γ`. -/
def Equation.InCtx (e : Equation S) (Γ : Ctx S) : Prop := e.ctx = Γ

/-- A set `E'` of equations is in context `Γ`. -/
def Equation.SetInCtx (E' : Set (Equation S)) (Γ : Ctx S) : Prop := ∀ e ∈ E', e.InCtx Γ

/-- An equation in `Γ`, built from two terms in `Γ`, is in `Γ`. -/
theorem Equation.inCtx_mk {Γ : Ctx S} {s : S.Srt} (t t' : Term S Γ s) :
    (⟨Γ, s, t, t'⟩ : Equation S).InCtx Γ := by
  -- hint: `rfl`
  rfl

end AlgDB.Syntax
