import AlgDB.Syntax.Equation

/-!
# Definition 4.40 (unary equations)

Paper, Def 4.40, paraphrased: for a signature Σ that need not be unary, an equation Γ ⊢ t = t′ over Σ is unary if the context Γ is a singleton. A set E of equations is unary if all its equations are unary.
(`ref/paper.txt`, lines 2323-2325)
-/

universe u

namespace AlgDB.Syntax

variable {S : Signature.{u}}

/-- An equation is unary if its context is a singleton `(x : a)`. -/
def Equation.IsUnary (e : Equation S) : Prop := ∃ a : S.Srt, e.ctx = [a]

/-- A set of equations is unary if each of its equations is. -/
def Equation.SetIsUnary (E : Set (Equation S)) : Prop := ∀ e ∈ E, e.IsUnary

/-- Unions of unary sets of equations are unary. -/
theorem Equation.SetIsUnary.union {E E' : Set (Equation S)} (h : Equation.SetIsUnary E)
    (h' : Equation.SetIsUnary E') : Equation.SetIsUnary (E ∪ E') := by
  -- hint: `rintro e (he | he)` then `h e he` / `h' e he`
  aesop_cat

end AlgDB.Syntax
