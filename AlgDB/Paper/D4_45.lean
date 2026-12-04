import AlgDB.Paper.D4_36
import AlgDB.Syntax.Equation

/-!
# Definition 4.45 (profunctor signatures)

Paper, Def 4.45, paraphrased: let G = (G₀, G₁) be a graph (a unary signature) and Σ = (S_Σ, Φ_Σ) an algebraic signature. A profunctor signature Υ from G to Σ is a set of unary function symbols; each att ∈ Υ has a source sort a := dom(att) ∈ G₀ and a target sort τ := cod(att) ∈ S_Σ, and is written att : a → τ and called an attribute. Υ has an associated algebraic signature Υ̃ with sorts G₀ ⊔ S_Σ and function symbols G₁ ⊔ Υ ⊔ Φ_Σ. A set E_Υ of equations over Υ̃ is a set of profunctor equations when every equation Γ ⊢ (t₁ = t₁′) : s′ in E_Υ has a singleton context Γ = (x : s) with s ∈ G₀ and s′ ∈ S_Σ.
(`ref/paper.txt`, lines 2351-2370)

The graph `G` is a quiver (`Signature.ofQuiver`, Def 4.36).
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

/-- A profunctor signature `Υ` from a graph `G` to a signature `Σ`: attributes `att : a → τ`. -/
structure ProfSig (G : Type u) [Quiver.{u} G] (S : Signature.{u}) where
  /-- the attribute symbols -/
  Att : Type u
  /-- `dom(att) ∈ G₀` -/
  src : Att → G
  /-- `cod(att) ∈ S_Σ` -/
  tgt : Att → S.Srt

namespace ProfSig

variable {G : Type u} [Quiver.{u} G] {S : Signature.{u}} (P : ProfSig G S)

/-- The associated signature `Υ̃`: sorts `G₀ ⊔ S_Σ`, symbols `G₁ ⊔ Υ ⊔ Φ_Σ`. -/
def tilde : Signature.{u} where
  Srt := G ⊕ S.Srt
  Sym := (Σ (a b : G), a ⟶ b) ⊕ P.Att ⊕ S.Sym
  dom
    | .inl e => [.inl e.1]
    | .inr (.inl att) => [.inl (P.src att)]
    | .inr (.inr f) => (S.dom f).map .inr
  cod
    | .inl e => .inl e.2.1
    | .inr (.inl att) => .inr (P.tgt att)
    | .inr (.inr f) => .inr (S.cod f)

/-- The inclusion `G → Υ̃` in `ASig`. -/
def inclGraph : Signature.ofQuiver G ⟶ P.tilde where
  onSrt := .inl
  onSym := .inl
  map_dom _ := rfl
  map_cod _ := rfl

/-- The inclusion `Σ → Υ̃` in `ASig`. -/
def inclSig : S ⟶ P.tilde where
  onSrt := .inr
  onSym f := .inr (.inr f)
  map_dom _ := rfl
  map_cod _ := rfl

/-- `e` is a profunctor equation: context `(x : a)` with `a ∈ G₀`, sort in `S_Σ`. -/
def IsProfEquation (e : Equation P.tilde) : Prop :=
  (∃ a : G, e.ctx = [.inl a]) ∧ ∃ τ : S.Srt, e.srt = .inr τ

/-- A set of profunctor equations. -/
def IsProfEquations (E : Set (Equation P.tilde)) : Prop := ∀ e ∈ E, P.IsProfEquation e

/-- The associated signature `Υ̃` of a graph-and-attributes is not unary in general, but its
graph part is: every symbol of `G₁ ⊔ Υ` has a single input sort in `G₀`. -/
theorem dom_graph_or_att (f : P.tilde.Sym) (hf : ∀ g, f ≠ .inr (.inr g)) :
    ∃ a : G, P.tilde.dom f = [.inl a] := by
  rcases f with e | att | g
  · exact ⟨e.1, rfl⟩
  · exact ⟨P.src att, rfl⟩
  · exact absurd rfl (hf g)

end ProfSig

end AlgDB.Syntax
