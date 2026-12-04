import AlgDB.Paper.D4_36
import AlgDB.Syntax.Term
import Mathlib.Combinatorics.Quiver.Path

/-!
# Remark 4.37 (unary terms are paths)

Paper, Remark 4.37, l.2309-2312 (paraphrased; `ref/paper.txt`). For a graph 𝐺 and nodes A, B,
terms (Definition 4.8) of sort B in the singleton context (x : A), over the unary signature of 𝐺,
correspond to paths from A to B in 𝐺. Since every function symbol is unary, each such term has the
form x : A ⊢ fₙ(… f₂(f₁(x))) : B for some n ≥ 0.
-/

universe u

namespace AlgDB.Syntax

variable {V : Type u} [Quiver.{u} V]

/-- The term `x : a ⊢ fₙ(… f₁(x)) : b` of a path `f₁ … fₙ : a → b`. -/
def pathToTerm {a : V} : {b : V} → Quiver.Path a b → Term (Signature.ofQuiver V) [a] b
  | _, .nil => .var .zero
  | _, .cons p e =>
    Term.app (S := Signature.ofQuiver V) ⟨_, _, e⟩ (fun _ x =>
      match x with
      | .zero => pathToTerm p
      | .succ z => nomatch z)

/-- The inverse: a term `x : a ⊢ t : b` is read off as a path `a → b`. -/
def termToPath {a : V} : {b : V} → Term (Signature.ofQuiver V) [a] b → Quiver.Path a b
  | _, .var .zero => .nil
  | _, .var (.succ z) => nomatch z
  | _, .app f args => (termToPath (args .zero)).cons f.2.2

theorem termToPath_pathToTerm {a : V} : {b : V} → (p : Quiver.Path a b) →
    termToPath (pathToTerm p) = p
  | _, .nil => rfl
  | _, .cons p e => by
    show (termToPath (pathToTerm p)).cons e = p.cons e
    rw [termToPath_pathToTerm p]

theorem pathToTerm_termToPath {a : V} : {b : V} → (t : Term (Signature.ofQuiver V) [a] b) →
    pathToTerm (termToPath t) = t
  | _, .var .zero => rfl
  | _, .var (.succ z) => nomatch z
  | _, .app f args => by
    rw [termToPath]
    simp only [pathToTerm]
    congr 1
    funext s x
    cases x with
    | zero => exact pathToTerm_termToPath (args .zero)
    | succ z => nomatch z

/-- Terms of sort `b` in the context `(x : a)` are exactly the paths `a → b` (Remark 4.37). -/
theorem pathToTerm_bijective (a b : V) : Function.Bijective (pathToTerm (a := a) (b := b)) := by
  refine ⟨fun p q h => ?_, fun t => ⟨termToPath t, pathToTerm_termToPath t⟩⟩
  calc p = termToPath (pathToTerm p) := (termToPath_pathToTerm p).symm
    _ = termToPath (pathToTerm q) := by rw [h]
    _ = q := termToPath_pathToTerm q

end AlgDB.Syntax
