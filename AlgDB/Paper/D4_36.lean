import AlgDB.Syntax.Signature
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.CategoryTheory.Iso

/-!
# Definition 4.36 (unary signatures = graphs)

Paper, Def 4.36, summary: a signature Σ is unary if all its function symbols have one argument; f : A → B abbreviates dom(f) = A, cod(f) = B. A graph G is henceforth read as the unary signature it determines.
(`ref/paper.txt`, lines 2305-2308; graphs as signatures: lines 2295-2304)

Graphs are Mathlib quivers `[Quiver.{u} V]` (edge types in `Type u`).
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

namespace Signature

/-- `Σ` is unary: every function symbol has exactly one input sort. -/
def IsUnary (S : Signature.{u}) : Prop := ∀ f : S.Sym, ∃ a : S.Srt, S.dom f = [a]

/-- The unary signature of a graph `G`: sorts are nodes, symbols are edges `e : a → b`. -/
def ofQuiver (V : Type u) [Quiver.{u} V] : Signature.{u} where
  Srt := V
  Sym := Σ (a b : V), a ⟶ b
  dom e := [e.1]
  cod e := e.2.1

theorem ofQuiver_isUnary (V : Type u) [Quiver.{u} V] : (ofQuiver V).IsUnary := by
  -- hint: `fun e => ⟨e.1, rfl⟩`
  aesop_cat

/-- The underlying graph of a signature: an edge `a ⟶ b` is a symbol `f` with `dom f = [a]` and
`cod f = b` (the non-unary symbols are dropped). -/
@[instance_reducible]
def toQuiver (S : Signature.{u}) : Quiver.{u} S.Srt where
  Hom a b := {f : S.Sym // S.dom f = [a] ∧ S.cod f = b}

/-- A unary signature is isomorphic in `ASig` to the signature of its underlying graph. -/
theorem ofQuiver_toQuiver_iso (S : Signature.{u}) (hS : S.IsUnary) :
    Nonempty (@ofQuiver S.Srt S.toQuiver ≅ S) := by
  -- forward map: a symbol `e : a → b` of the graph is the symbol `e.2.2.1` of `S`
  let F : Signature.Hom (@ofQuiver S.Srt S.toQuiver) S :=
    { onSrt := id
      onSym := fun e => e.2.2.1
      map_dom := fun e => e.2.2.2.1
      map_cod := fun e => e.2.2.2.2 }
  -- backward map: a symbol `f` of `S` is the edge `(hS f).choose → cod f` labelled by `f`
  let G : Signature.Hom S (@ofQuiver S.Srt S.toQuiver) :=
    { onSrt := id
      onSym := fun f => ⟨(hS f).choose, S.cod f, ⟨f, (hS f).choose_spec, rfl⟩⟩
      map_dom := fun f => by
        show [(hS f).choose] = (S.dom f).map id
        rw [List.map_id]
        exact (hS f).choose_spec.symm
      map_cod := fun _ => rfl }
  have hext : ∀ {A B : Signature.{u}} (X Y : Signature.Hom A B),
      X.onSrt = Y.onSrt → X.onSym = Y.onSym → X = Y := by
    intro A B X Y h1 h2
    cases X
    cases Y
    cases h1
    cases h2
    rfl
  refine ⟨{ hom := F, inv := G,
            hom_inv_id := hext _ _ rfl (funext fun e => ?_),
            inv_hom_id := hext _ _ rfl (funext fun _ => rfl) }⟩
  rcases e with ⟨a, b, f, hf1, hf2⟩
  have hc : (hS f).choose = a := by
    have h : [a] = [(hS f).choose] := hf1.symm.trans (hS f).choose_spec
    exact (List.cons.inj h).1.symm
  subst hc
  subst hf2
  rfl

end Signature

end AlgDB.Syntax
