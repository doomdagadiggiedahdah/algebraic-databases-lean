import AlgDB.Pres.Instance

/-!
# D9.2: queries (For-Where-Return)

`ref/paper.txt` lines 5555-5571 (§9.2):

Paper, item 9.2, summary: for a schema S presented by (Ξ, E) (Def 5.6), a query is a 4-tuple Q = (Q_f, Q_w, Q_a, Q_r): Q_f a context over Ξ̃, Q_w a set of equations in Q_f, Q_a a context over the Type signature, and Q_r : Q_f → Q_a a context morphism over Ξ̃. In For-Where-Return syntax: FOR: Q_f WHERE: Q_w RETURN: Q_r.

Formalisation ([PRES] layer).
* `S` is a presented schema `P : SchemaPres Σ` (Def 5.6) over a typeside signature `Σ`.
* `Q_a` is a context over `Σ`. It is viewed over `Ξ̃` along `Σ ⊆ Ξ̃`, that is as `Q_a.map Sum.inr`
  (the sorts of `Ξ̃` are `(G_Ξ)₀ ⊔ S_Σ`).
* `Q_r : Q_f → Q_a` is a `CtxHom Q_f (Q_a.map Sum.inr)`, i.e. one `Q_f`-term per return variable
  (Def 4.11; `CtxHom Γ Θ` is a morphism `Γ → Θ`).
* That Q_w is a set of equations in Q_f is Def 4.31's `Equation.SetInCtx`.

Derived data, used in §9.4:
* `frozen` is the presentation `⟨Q_f⟩/Q_w` (Def 4.32).
* `returnPres` is the free presentation `⟨Q_a⟩`.
* `MrHom` is the Def 4.32 morphism `⟨Q_a⟩ → ⟨Q_f⟩/Q_w` given by `Q_r`.
* `frozenInst` is the frozen instance `M_o = ⟨Q_f⟩/Q_w`, an S-instance (Def 6.13).
* `retElt` is the element `[Q_r(y)]` of `M_o` for a return variable `y : τ`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

variable {S : Signature.{u}}

/-- **Definition 9.2.** A query `Q = (Q_f, Q_w, Q_a, Q_r)` on the presented schema `P`. -/
structure Query (P : SchemaPres S) where
  /-- FOR: the context `Q_f` over `Ξ̃` -/
  Qf : Ctx P.sig
  /-- WHERE: the equations `Q_w` -/
  Qw : Set (Equation P.sig)
  /-- `Q_w` is a set of equations in `Q_f` (Def 4.31) -/
  inCtx : Equation.SetInCtx Qw Qf
  /-- the return context `Q_a` over the typeside signature -/
  Qa : Ctx S
  /-- RETURN: the context morphism `Q_r : Q_f → Q_a` over `Ξ̃` -/
  Qr : CtxHom Qf (Qa.map Sum.inr)

namespace Query

variable {P : SchemaPres S} (Q : Query P) (ES : Set (Equation S))

/-- The algebra presentation `⟨Q_f⟩/Q_w` of the FOR and WHERE clauses (Def 4.32). -/
def frozen : AlgPresentation P.sig := ⟨Q.Qf, Q.Qw, Q.inCtx⟩

/-- The free presentation `⟨Q_a⟩` on the return variables (type-sorted generators). -/
def returnPres : AlgPresentation P.sig := AlgPresentation.free (Q.Qa.map Sum.inr)

/-- `Q_r` as a morphism of presentations `⟨Q_a⟩ → ⟨Q_f⟩/Q_w` (Def 4.32). The condition on
relations is vacuous because `⟨Q_a⟩` has none. -/
def MrHom : AlgPresentation.Hom (P.Etot ES) Q.returnPres Q.frozen :=
  ⟨Q.Qr, fun _ he _ => False.elim he⟩

/-- The frozen instance `M_o = ⟨Q_f⟩/Q_w` (Def 6.13). -/
def frozenInst : Instance (P.schema ES) := P.instSem ES Q.frozen

/-- The return instance `⟨Q_a⟩ = Σ_{!S} κ[Q_a]`. -/
def returnInst : Instance (P.schema ES) := P.instSem ES Q.returnPres

/-- The element `[Q_r(y)]` of sort `τ` of the frozen instance, for a return variable `y : τ`. -/
def retElt {τ : S.Srt} (y : Var Q.Qa τ) : (Q.frozenInst ES).obj.obj (P.sortObj ES (.inr τ)) :=
  AlgPresentation.evT (AlgPresentation.quotAlg (P.Etot ES) Q.frozen)
    (AlgPresentation.gen (P.Etot ES) Q.frozen) (Q.Qr (Var.map Sum.inr y))

end Query

end AlgDB.Syntax
