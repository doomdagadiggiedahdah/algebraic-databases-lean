import AlgDB.Paper.D9_2
import AlgDB.Paper.D4_26
import AlgDB.Paper.P8_24
import AlgDB.Paper.S8_5
import AlgDB.Paper.S8_29
import AlgDB.Pres.Bimodule
import AlgDB.Pres.TypeSide
import AlgDB.Pres.Algebra
import AlgDB.Paper.PA_4
import AlgDB.Syntax.Conservative

/-!
# S9.4: query bimodules

Paper, Section 9.4, l.5594-5616 (paraphrased; `ref/paper.txt`). A query Q on a schema S gives a schema R and a
bimodule M : R ⇸ S. R is free on the signature (G, Υ), where G has one node ∗ and no edges, and Υ has one
generating attribute x : ∗ → τ for each variable x : τ of Q_a. The entity category R_e is terminal, so
R_o : R_e ⇸ Type is a single Type-algebra, the free algebra κ[Q_a]; R is the result schema. By Proposition 8.24,
M is equivalently one S-instance M_o(∗), written M_o, with a Type-algebra morphism M_r : κ[Q_a] → (M_o)_t; by
Σ_!S ⊣ Δ_!S this is a morphism of S-instances M_r : Σ_!S κ[Q_a] = ⟨Q_a⟩ → M_o. One takes M_o = ⟨Q_f⟩/Q_w,
presented by the first two clauses of the flower syntax, and M_r given by the context morphism Q_r of the last
clause (Definition 4.32). This M_o is the frozen instance of Q. The bimodule of Q determines Γ_M : S-Inst → R-Inst,
written Γ_Q; its output is a single table of query results, with one column per variable of Q_a.

Formalisation ([PRES] layer).
* `resultSchema` is the result schema R as a `SchemaPres`. It has one node `∗`, no edges, and
  one attribute `y : ∗ → τ` per variable `y : τ` of `Q_a`. It has no equations.
* The bimodule M is given by a bimodule presentation (Def 8.38, `BimodPres`), not by P8.24's
  pair `(M_o, M_r)`. P8.24 is not available constructively at the [PRES] layer.
  - One `Ω_e`/`Ω_o` generator `ω_v : ∗ → s` per FOR variable `v : s` of `Q_f`.
  - One equation `x.y = Q_r(y)[v ↦ x.ω_v]` per return variable `y`.
  - One equation `t[v ↦ x.ω_v] = t'[v ↦ x.ω_v]` per WHERE equation `t = t'`.
  The paper's description is then a theorem: `bimodule_obj_star` (`M(∗) ≅ M_o`, and the
  attribute `y` acts as `[Q_r(y)]`), proved (iso `fInst`, injectivity via the ground-term model).
* `Q.bimodule ES` uses `BimodPres.bimodule` with the canonical `alphaCanon`.
* `eval_table` is the "single table" reading: rows of `Γ_Q(J)` are transforms `M_o → J`, and
  the column `y` of a row `φ` is `φ([Q_r(y)])`. This is (37) with (49).
* For the semantic twin of §9.5 we also expose `StrictPair.toBimodule`: P8.24's direction
  pair ↦ bimodule, built from `tripleOfPair` and `BimTriple.toBimodule`.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

/-- P8.24, pair ↦ bimodule: the (weak) bimodule of a strict pair `(M_o, M_r)`. -/
noncomputable def StrictPair.toBimodule {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}
    (P : StrictPair R S) : Bimodule R S :=
  (tripleOfPair P).toBimodule

end AlgDB

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

/-- The single node `∗` of the result schema. -/
inductive ResNode : Type u
  | star

/-- The graph with one node and no edges. -/
instance ResNode.quiver : Quiver.{u} ResNode.{u} := ⟨fun _ _ => PEmpty⟩

/-- The presented entity category of R: one node `∗`, no edges, no path equations. -/
def ResNode.cat : CatPresentationSyn.{u} := ⟨ResNode, ∅, fun _ he => False.elim he⟩

variable {S : Signature.{u}}

theorem subst_castApp' {T : Signature.{u}} (f' : T.Sym) {L X Δ : _} (e1 : T.dom f' = L) (e2 : T.cod f' = X)
    (σ : CtxHom Δ L) :
    (cast (congrArg (Term T L) e2) (Term.app f' (fun s x => Term.var (cast (congrArg (fun l => Var l s) e1) x)))).subst σ
      = cast (congrArg (Term T Δ) e2) (Term.app f' (fun s x => σ (cast (congrArg (fun l => Var l s) e1) x))) := by
  subst e1 e2; rfl

theorem castVar_rt' {T : Signature.{u}} {A B : Ctx T} (h : A = B) {s : T.Srt} (x : Var B s) :
    cast (congrArg (fun l => Var l s) h) (cast (congrArg (fun l => Var l s) h.symm) x) = x := by
  subst h; rfl

theorem Provable.cast_srt {T : Signature.{u}} {E : Set (Equation T)} {Γ : Ctx T} {X Y : T.Srt} (h : X = Y)
    {t t' : Term T Γ X} (ht : Provable E t t') :
    Provable E (cast (congrArg (Term T Γ) h) t) (cast (congrArg (Term T Γ) h) t') := by
  subst h; exact ht

namespace Query

variable {P : SchemaPres S} (Q : Query P) (ES : Set (Equation S))

/-- The profunctor signature of R: one attribute `y : ∗ → τ` per return variable `y : τ`. -/
def resSig : ProfSig ResNode.{u} S where
  Att := Σ τ : S.Srt, Var Q.Qa τ
  src _ := ResNode.star
  tgt y := y.1

/-- **9.4.** The result schema R, free on `(G, Υ)` (no equations). -/
def resultSchema : SchemaPres S := ⟨ResNode.cat, ⟨Q.resSig, ∅, fun _ he => False.elim he⟩⟩

/-- The bimodule signature: a generator `ω_v : ∗ → s` for each FOR variable `v : s`. -/
def bimodSig : BimodSig Q.resultSchema P where
  Ωe := ⟨Σ a : P.V, Var Q.Qf (.inl a), fun _ => ResNode.star, fun v => v.1⟩
  Ωo := ⟨Σ τ : S.Srt, Var Q.Qf (.inr τ), fun _ => ResNode.star, fun v => v.1⟩

/-- The generic row `x : ∗`. -/
abbrev rowVar : Term Q.bimodSig.tilde [.inl ResNode.star] (.inl ResNode.star) := .var .zero

/-- `x.ω_v`, the value of the FOR variable `v` in the generic row `x`. -/
def genTerm : ∀ ⦃s : P.sig.Srt⦄, Var Q.Qf s →
    Term Q.bimodSig.tilde [.inl ResNode.star] (Q.bimodSig.inclRSrt s)
  | .inl a, v => Term.app (S := Q.bimodSig.tilde)
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, v⟩)))))) (Term.args1 Q.rowVar)
  | .inr τ, v => Term.app (S := Q.bimodSig.tilde)
      (.inr (.inr (.inr (.inr (.inr (.inr ⟨τ, v⟩)))))) (Term.args1 Q.rowVar)

/-- `t[v ↦ x.ω_v]`: a `Q_f`-term over `Ξ̃` read in the generic row. -/
def rowTerm {s : P.sig.Srt} (t : Term P.sig Q.Qf s) :
    Term Q.bimodSig.tilde [.inl ResNode.star] (Q.bimodSig.inclRSrt s) :=
  t.translate (Signature.Hom.toKHom Q.bimodSig.inclR) Q.genTerm

/-- RETURN: `x : ∗ ⊢ x.y = Q_r(y)[v ↦ x.ω_v]`. -/
def retEqn {τ : S.Srt} (y : Var Q.Qa τ) : Equation Q.bimodSig.tilde :=
  ⟨[.inl ResNode.star], .inr (.inr τ),
    Term.app (S := Q.bimodSig.tilde) (.inr (.inr (.inr (.inl ⟨τ, y⟩)))) (Term.args1 Q.rowVar),
    Q.rowTerm (Q.Qr (Var.map Sum.inr y))⟩

/-- WHERE: `x : ∗ ⊢ t[v ↦ x.ω_v] = t'[v ↦ x.ω_v]` for `(Q_f ⊢ t = t') ∈ Q_w`. -/
def whereEqn (e : Equation P.sig) (h : e.ctx = Q.Qf) : Equation Q.bimodSig.tilde :=
  ⟨[.inl ResNode.star], Q.bimodSig.inclRSrt e.srt,
    Q.rowTerm (cast (congrArg (fun Δ => Term P.sig Δ e.srt) h) e.lhs),
    Q.rowTerm (cast (congrArg (fun Δ => Term P.sig Δ e.srt) h) e.rhs)⟩

/-- The bimodule equations. -/
def bimodEqns : Set (Equation Q.bimodSig.tilde) :=
  {g | (∃ (τ : S.Srt) (y : Var Q.Qa τ), g = Q.retEqn y) ∨
    ∃ e ∈ Q.Qw, ∃ h : e.ctx = Q.Qf, g = Q.whereEqn e h}

theorem inclRSrt_inr (s : P.sig.Srt) : ∃ s', Q.bimodSig.inclRSrt s = .inr s' := by
  rcases s with a | τ <;> exact ⟨_, rfl⟩

theorem bimodEqns_bimod : ∀ e ∈ Q.bimodEqns, Q.bimodSig.IsBimodEquation e := by
  rintro g (⟨τ, y, rfl⟩ | ⟨e, -, h, rfl⟩)
  · exact ⟨⟨ResNode.star, rfl⟩, ⟨_, rfl⟩⟩
  · exact ⟨⟨ResNode.star, rfl⟩, Q.inclRSrt_inr e.srt⟩

/-- The bimodule presentation `M : R ⇸ S` of the query (Def 8.38). -/
def bimodPres : BimodPres Q.resultSchema P := ⟨Q.bimodSig, Q.bimodEqns, Q.bimodEqns_bimod⟩

/-- **9.4.** The query bimodule `M : R ⇸ S`. -/
noncomputable def bimodule : AlgDB.Bimodule (Q.resultSchema.schema ES) (P.schema ES) :=
  Q.bimodPres.bimodule ES

/-- **9.4.** `Γ_Q := Γ_M : S-Inst → R-Inst`. -/
noncomputable def eval : Instance (P.schema ES) ⥤ Instance (Q.resultSchema.schema ES) :=
  (Q.bimodule ES).Gamma

/-- The collage arrow `y : ∗ → τ` of R, for a return variable `y : τ`. -/
def attArrow {τ : S.Srt} (y : Var Q.Qa τ) :
    Q.resultSchema.sortObj ES (.inl ResNode.star) ⟶ Q.resultSchema.sortObj ES (.inr τ) :=
  (Quotient.functor (homRel (Q.resultSchema.Etot ES))).map
    (AlgPresentation.singleTo (Term.app (S := Q.resultSchema.sig) (.inr (.inl ⟨τ, y⟩))
      (Term.args1 (.var .zero))))

/-! ### Helpers for `result_ent_terminal` and `result_obs_free` -/

theorem res_term_var : ∀ {Γ : Ctx (Signature.ofQuiver ResNode.{u})} {s} (t : Term _ Γ s), ∃ x : Var Γ s, t = .var x
  | _, _, .var x => ⟨x, rfl⟩
  | _, _, .app f a => (f.2.2.elim)

theorem res_term_sub (a : ResNode.{u}) {s} (t t' : Term (Signature.ofQuiver ResNode.{u}) [a] s) : t = t' := by
  obtain ⟨x, rfl⟩ := res_term_var t
  obtain ⟨x', rfl⟩ := res_term_var t'
  cases x with
  | zero => cases x' with
    | zero => rfl
    | succ y => exact nomatch y
  | succ y => exact nomatch y

theorem res_ent_sub (X Y : (ResNode.cat.{u}).Presented) (f g : X ⟶ Y) : f = g := by
  obtain ⟨⟨⟨ctx⟩⟩, a, ha⟩ := X
  obtain ⟨⟨⟨ctx'⟩⟩, b, hb⟩ := Y
  simp only at ha hb
  subst ha hb
  have key : ∀ (f g : (⟨⟨[a]⟩⟩ : CxtE (ResNode.cat.{u}).eqns) ⟶ ⟨⟨[b]⟩⟩), f = g := by
    intro f g
    induction f using Quot.ind with | _ σ => ?_
    induction g using Quot.ind with | _ τ => ?_
    have : σ = τ := by
      funext s y
      exact res_term_sub a _ _
    rw [this]
  exact InducedCategory.hom_ext (key f.hom g.hom)

theorem res_ent_term :
    Nonempty (Limits.IsTerminal (Q.resultSchema.entObj ResNode.star)) := by
  refine ⟨Limits.IsTerminal.ofUniqueHom (fun X => ?_) (fun X f => res_ent_sub _ _ _ _)⟩
  suffices h : Nonempty (X ⟶ Q.resultSchema.entObj ResNode.star) from h.some
  obtain ⟨⟨⟨ctx⟩⟩, a, ha⟩ := X
  simp only at ha
  subst ha
  let σ : CtxHom [a] [ResNode.star.{u}] := fun s y => by
    cases y with
    | zero => exact .var (by cases a; exact .zero)
    | succ z => exact nomatch z
  exact ⟨ObjectProperty.homMk ((Quotient.functor (homRel _)).map (X := ⟨[a]⟩) (Y := ⟨[ResNode.star]⟩) σ)⟩

def resCar : Q.resSig.tilde.Srt → Type u :=
  Sum.elim (fun _ => PUnit.{u + 1}) (fun s => Quotient (sigSetoid ES Q.Qa s))

noncomputable def resOp : (f : Q.resSig.tilde.Sym) →
    Env (Q.resCar ES) (Q.resSig.tilde.dom f) → Q.resCar ES (Q.resSig.tilde.cod f)
  | .inl _, _ => PUnit.unit
  | .inr (.inl att), _ => Quotient.mk (sigSetoid ES Q.Qa att.1) (Term.var att.2)
  | .inr (.inr f), ρ =>
    (Quotient.mk (sigSetoid ES Q.Qa (S.cod f))
      (Term.app f (fun s0 y =>
        Quotient.out (s := sigSetoid ES Q.Qa s0) (ρ (s := .inr s0) (Var.map Sum.inr y)))) :
      Quotient (sigSetoid ES Q.Qa (S.cod f)))

noncomputable def resModel : Interp Q.resSig.tilde := ⟨Q.resCar ES, Q.resOp ES⟩

noncomputable def resSubst {Δ : Ctx S} (ρ : Env (Q.resModel ES).car (Δ.map Sum.inr)) :
    CtxHom Q.Qa Δ := fun s0 y =>
  Quotient.out (s := sigSetoid ES Q.Qa s0) (ρ (s := .inr s0) (Var.map Sum.inr y))

theorem res_eval_embS {Δ : Ctx S} (ρ : Env (Q.resModel ES).car (Δ.map Sum.inr)) {s : S.Srt}
    (u : Term S Δ s) :
    (embS Q.resSig u).eval (Q.resModel ES) ρ =
      (Quotient.mk (sigSetoid ES Q.Qa s) (u.subst (Q.resSubst ES ρ)) :
        Quotient (sigSetoid ES Q.Qa s)) := by
  induction u with
  | var x =>
    show ρ (Var.map Sum.inr x) = Quotient.mk _ (Q.resSubst ES ρ x)
    exact (Quotient.out_eq (s := sigSetoid ES Q.Qa _) (ρ (Var.map Sum.inr x))).symm
  | app f a ih =>
    show Quotient.mk _ (Term.app f (fun s0 y => Quotient.out (s := sigSetoid ES Q.Qa s0)
        (Term.eval (Q.resModel ES) ρ
          (CtxHom.ofMap (T := Q.resSig.tilde) Sum.inr (S.dom f) (fun _ y => embS Q.resSig (a y))
            (Var.map Sum.inr y))))) =
      Quotient.mk _ (Term.app f (fun _ y => (a y).subst (Q.resSubst ES ρ)))
    apply Quotient.sound
    refine Provable.congr f (fun s0 y => ?_)
    have e1 : Term.eval (Q.resModel ES) ρ
        (CtxHom.ofMap (T := Q.resSig.tilde) Sum.inr (S.dom f) (fun _ y => embS Q.resSig (a y))
          (Var.map Sum.inr y)) =
        (Quotient.mk (sigSetoid ES Q.Qa s0) ((a y).subst (Q.resSubst ES ρ)) :
          Quotient (sigSetoid ES Q.Qa s0)) := by
      have h0 : CtxHom.ofMap (T := Q.resSig.tilde) Sum.inr (S.dom f) (fun _ y => embS Q.resSig (a y))
          (Var.map Sum.inr y) = embS Q.resSig (a y) := ofMap_map_var _ _ _ y
      exact (congrArg (fun t => Term.eval (Q.resModel ES) ρ t) h0).trans (ih y)
    show Provable ES (Quotient.out (s := sigSetoid ES Q.Qa s0) _) _
    rw [e1]
    exact Quotient.exact (Quotient.out_eq (s := sigSetoid ES Q.Qa s0) _)

theorem res_sat : (Q.resModel ES).Sat (Q.resultSchema.Etot ES) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he)
  · exact absurd (show e0 ∈ (∅ : Set _) from he0) (Set.notMem_empty _)
  · intro ρ
    have l1 := (congrArg (Term.eval (Q.resModel ES) ρ) (translateV_inclSig Q.resSig e0.lhs)).trans
      (Q.res_eval_embS ES ρ e0.lhs)
    have r1 := (congrArg (Term.eval (Q.resModel ES) ρ) (translateV_inclSig Q.resSig e0.rhs)).trans
      (Q.res_eval_embS ES ρ e0.rhs)
    exact l1.trans ((Quotient.sound (Provable.subst (Provable.ax e0 he0)
      (Q.resSubst ES ρ))).trans r1.symm)
  · exact absurd (show e ∈ (∅ : Set _) from he) (Set.notMem_empty _)


def attrTerm {τ : S.Srt} (y : Var Q.Qa τ) :
    Term Q.resSig.tilde [Sum.inl ResNode.star] (Sum.inr τ) :=
  Term.app (S := Q.resSig.tilde) (Sum.inr (Sum.inl ⟨τ, y⟩)) (Term.args1 (.var .zero))

def g0 : CtxHom (S := Q.resSig.tilde) [Sum.inl ResNode.star] (Q.Qa.map Sum.inr) :=
  CtxHom.ofMap (T := Q.resSig.tilde) Sum.inr Q.Qa (fun _ y => Q.attrTerm y)

noncomputable def rho0 : Env (Q.resModel ES).car [Sum.inl ResNode.star] :=
  Env.single (car := (Q.resModel ES).car) (s := Sum.inl ResNode.star) (PUnit.unit : PUnit.{u+1})

theorem res_ev_g0 {τ : S.Srt} (x : Var Q.Qa τ) :
    Term.eval (Q.resModel ES) (Q.rho0 ES) (Q.g0 (Var.map Sum.inr x)) =
      (Quotient.mk (sigSetoid ES Q.Qa τ) (Term.var x) : Quotient (sigSetoid ES Q.Qa τ)) := by
  have h : Q.g0 (Var.map Sum.inr x) = Q.attrTerm x := ofMap_map_var _ _ _ x
  rw [h]; rfl

theorem res_ev_emb {τ : S.Srt} (u : Term S Q.Qa τ) :
    Term.eval (Q.resModel ES) (Q.rho0 ES) ((embS Q.resSig u).subst Q.g0) =
      (Quotient.mk (sigSetoid ES Q.Qa τ) u : Quotient (sigSetoid ES Q.Qa τ)) := by
  refine (Term.eval_subst (Q.resModel ES) (embS Q.resSig u) Q.g0 (Q.rho0 ES)).trans ?_
  refine (Q.res_eval_embS ES _ u).trans ?_
  apply Quotient.sound
  have hσ : ∀ ⦃s0 : S.Srt⦄ (y : Var Q.Qa s0),
      Provable ES (Q.resSubst ES (fun _ y => Term.eval (Q.resModel ES) (Q.rho0 ES) (Q.g0 y)) y)
        (CtxHom.id Q.Qa y) := by
    intro s0 y
    show Provable ES (Quotient.out (s := sigSetoid ES Q.Qa s0)
      (Term.eval (Q.resModel ES) (Q.rho0 ES) (Q.g0 (Var.map Sum.inr y)))) (Term.var y)
    rw [Q.res_ev_g0 ES y]
    exact Quotient.exact (Quotient.out_eq (s := sigSetoid ES Q.Qa s0) _)
  have k := Provable.subst_right u hσ
  rw [Term.subst_id] at k
  exact k

theorem res_emb_prov {τ : S.Srt} {u u' : Term S Q.Qa τ} (h : Provable ES u u') :
    Provable (Q.resultSchema.Etot ES) (embS Q.resSig u) (embS Q.resSig u') := by
  have := Provable.translateV (ProfPresentation.inclSig_resp ES Q.resultSchema.prof) h
  rwa [translateV_inclSig, translateV_inclSig] at this

def Rp : (s : Q.resSig.tilde.Srt) → Term Q.resSig.tilde [Sum.inl ResNode.star] s → Prop
  | .inl _, _ => True
  | .inr τ, t => Provable (Q.resultSchema.Etot ES) t
      ((embS Q.resSig (Quotient.out (s := sigSetoid ES Q.Qa τ)
        (Term.eval (Q.resModel ES) (Q.rho0 ES) t))).subst Q.g0)


theorem res_inl_term_aux {s : Q.resSig.tilde.Srt}
    (t : Term Q.resSig.tilde [Sum.inl ResNode.star] s) (h : s = Sum.inl ResNode.star) :
    (h ▸ t : Term Q.resSig.tilde [Sum.inl ResNode.star] (Sum.inl ResNode.star)) =
      Term.var .zero := by
  cases t with
  | var x =>
    cases x with
    | zero => cases h; rfl
    | succ y => exact nomatch y
  | app f a =>
    rcases f with ⟨a', b', e⟩ | att | f
    · exact nomatch e
    · exact nomatch h
    · exact nomatch h

theorem res_inl_term
    (t : Term Q.resSig.tilde [Sum.inl ResNode.star] (Sum.inl ResNode.star)) :
    t = Term.var .zero := Q.res_inl_term_aux t rfl

theorem res_R : ∀ {s} (t : Term Q.resSig.tilde [Sum.inl ResNode.star] s), Q.Rp ES s t := by
  intro s t
  induction t with
  | var x =>
    cases x with
    | zero => trivial
    | succ y => exact nomatch y
  | app f a ih =>
    rcases f with ⟨a', b', e⟩ | ⟨τ, y⟩ | f
    · exact nomatch e
    · show Provable _ _ ((embS Q.resSig (Quotient.out (s := sigSetoid ES Q.Qa τ)
        (Quotient.mk _ (Term.var y)))).subst Q.g0)
      have h1 := Provable.subst (Q.res_emb_prov ES
        (Quotient.exact (Quotient.out_eq (s := sigSetoid ES Q.Qa τ)
          (Quotient.mk _ (Term.var y))))) Q.g0
      have h2 : (embS Q.resSig (Term.var y : Term S Q.Qa τ)).subst Q.g0 = Q.attrTerm y :=
        ofMap_map_var _ _ _ y
      refine Provable.trans ?_ (Provable.symm (h2 ▸ h1))
      refine Provable.congr (S := Q.resSig.tilde) (Sum.inr (Sum.inl ⟨τ, y⟩)) (fun s0 x => ?_)
      cases x with
      | zero =>
        have e : a Var.zero = Term.args1 (.var .zero) Var.zero :=
          (Q.res_inl_term _).trans (Q.res_inl_term _).symm
        exact e ▸ Provable.refl _
      | succ z => exact nomatch z
    · show Provable _ _ ((embS Q.resSig (Quotient.out (s := sigSetoid ES Q.Qa (S.cod f))
        (Quotient.mk _ (Term.app f (fun s0 y => Quotient.out (s := sigSetoid ES Q.Qa s0)
          (Term.eval (Q.resModel ES) (Q.rho0 ES) (a (Var.map Sum.inr y)))))))).subst Q.g0)
      have h1 := Provable.subst (Q.res_emb_prov ES
        (Quotient.exact (Quotient.out_eq (s := sigSetoid ES Q.Qa (S.cod f))
          (Quotient.mk _ (Term.app f (fun s0 y => Quotient.out (s := sigSetoid ES Q.Qa s0)
            (Term.eval (Q.resModel ES) (Q.rho0 ES) (a (Var.map Sum.inr y))))))))) Q.g0
      refine Provable.trans ?_ (Provable.symm h1)
      refine Provable.congr (S := Q.resSig.tilde) (Sum.inr (Sum.inr f)) (fun s0 x => ?_)
      obtain ⟨s1, y, rfl, rfl⟩ := Var.map_surj Sum.inr (S.dom f) x
      refine Provable.trans (ih (Var.map Sum.inr y)) ?_
      erw [ofMap_map_var]
      exact .refl _


/-- The comparison map `κ[Q_a](Θ) → R_o(Θ)`. -/
noncomputable def resPhi (Θ : CxtE ES) :
    ((Quotient.functor (homRel ES)).obj ⟨Q.Qa⟩ ⟶ Θ) →
      ((Quotient.functor (homRel (Q.resultSchema.Etot ES))).obj ⟨[Sum.inl ResNode.star]⟩ ⟶
        (Q.resultSchema.prof.sigIncl ES).obj Θ) :=
  fun f => (Quotient.functor (homRel (Q.resultSchema.Etot ES))).map
      (X := ⟨[Sum.inl ResNode.star]⟩) (Y := ⟨Q.Qa.map Sum.inr⟩) Q.g0 ≫
    (Q.resultSchema.prof.sigIncl ES).map f

theorem resPhi_eq {Δ : Ctx S} (σ : CtxHom Q.Qa Δ) :
    Q.resPhi ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)
      ((Quotient.functor (homRel ES)).map (X := ⟨Q.Qa⟩) (Y := ⟨Δ⟩) σ) =
    (Quotient.functor (homRel (Q.resultSchema.Etot ES))).map
      (X := ⟨[Sum.inl ResNode.star]⟩) (Y := ⟨Δ.map Sum.inr⟩)
      (CtxHom.comp Q.g0 (CtxHom.translate (Signature.Hom.toKHom Q.resSig.inclSig) σ)) := by
  unfold resPhi
  refine ((Quotient.functor (homRel (Q.resultSchema.Etot ES))).map_comp _ _).symm.trans ?_ |>.symm
  rfl


theorem res_transl_var {Δ Δ' : Ctx S} (σ : CtxHom Δ' Δ) {s : S.Srt} (x : Var Δ s) :
    (CtxHom.translate (Signature.Hom.toKHom Q.resSig.inclSig) σ) (Var.map Sum.inr x) =
      embS Q.resSig (σ x) :=
  (ofMap_map_var _ _ _ x).trans (translateV_inclSig Q.resSig (σ x))

theorem resPhi_inj (Θ : CxtE ES) : Function.Injective (Q.resPhi ES Θ) := by
  obtain ⟨⟨Δ⟩⟩ := Θ
  intro f g h
  obtain ⟨σ1, rfl⟩ : ∃ σ1 : (⟨Q.Qa⟩ : Cxt S) ⟶ ⟨Δ⟩,
      (Quotient.functor (homRel ES)).map σ1 = f := ⟨Quot.out f, Quot.out_eq f⟩
  obtain ⟨σ2, rfl⟩ : ∃ σ2 : (⟨Q.Qa⟩ : Cxt S) ⟶ ⟨Δ⟩,
      (Quotient.functor (homRel ES)).map σ2 = g := ⟨Quot.out g, Quot.out_eq g⟩
  have h' := (Quotient.functor_map_eq_iff (homRel (Q.resultSchema.Etot ES)) _ _).1
    ((Q.resPhi_eq ES σ1).symm.trans (h.trans (Q.resPhi_eq ES σ2)))
  refine (Quotient.functor_map_eq_iff (homRel ES) _ _).2 (fun s x => ?_)
  have h2 := h' (Var.map Sum.inr x)
  have h3 : Provable (Q.resultSchema.Etot ES)
      ((embS Q.resSig (σ1 x)).subst Q.g0) ((embS Q.resSig (σ2 x)).subst Q.g0) := by
    have e1 := Q.res_transl_var σ1 x
    have e2 := Q.res_transl_var σ2 x
    have h2' : Provable (Q.resultSchema.Etot ES)
        ((CtxHom.translate (Signature.Hom.toKHom Q.resSig.inclSig) σ1 (Var.map Sum.inr x)).subst Q.g0)
        ((CtxHom.translate (Signature.Hom.toKHom Q.resSig.inclSig) σ2 (Var.map Sum.inr x)).subst Q.g0) :=
      h2
    rw [e1, e2] at h2'
    exact h2'
  have h4 := Interp.eval_eq_of_provable (Q.res_sat ES) h3 (Q.rho0 ES)
  rw [Q.res_ev_emb ES, Q.res_ev_emb ES] at h4
  exact Quotient.exact h4

theorem resPhi_surj (Θ : CxtE ES) : Function.Surjective (Q.resPhi ES Θ) := by
  obtain ⟨⟨Δ⟩⟩ := Θ
  intro F
  obtain ⟨ψ, rfl⟩ : ∃ ψ : (⟨[Sum.inl ResNode.star]⟩ : Cxt Q.resSig.tilde) ⟶ ⟨Δ.map Sum.inr⟩,
      (Quotient.functor (homRel (Q.resultSchema.Etot ES))).map ψ = F :=
    ⟨Quot.out F, Quot.out_eq F⟩
  let σ : CtxHom Q.Qa Δ := fun s y => Quotient.out (s := sigSetoid ES Q.Qa s)
    (Term.eval (Q.resModel ES) (Q.rho0 ES) (ψ (Var.map Sum.inr y)))
  refine ⟨(Quotient.functor (homRel ES)).map (X := ⟨Q.Qa⟩) (Y := ⟨Δ⟩) σ, ?_⟩
  refine (Q.resPhi_eq ES σ).trans ?_
  refine (Quotient.functor_map_eq_iff (homRel (Q.resultSchema.Etot ES)) _ _).2 (fun s y => ?_)
  obtain ⟨s0, x, rfl, rfl⟩ := Var.map_surj Sum.inr Δ y
  show Provable _ ((CtxHom.translate (Signature.Hom.toKHom Q.resSig.inclSig) σ (Var.map Sum.inr x)).subst Q.g0) _
  rw [Q.res_transl_var σ x]
  exact Provable.symm (Q.res_R ES (ψ (Var.map Sum.inr x)))


theorem res_obs_free_aux :
    Nonempty ((Q.resultSchema.schema ES).O.obj (op (Q.resultSchema.entObj ResNode.star)) ≅
      (freeAlg ES Q.Qa).obj) := by
  refine ⟨(NatIso.ofComponents (fun Θ =>
    (Equiv.ofBijective (Q.resPhi ES Θ) ⟨Q.resPhi_inj ES Θ, Q.resPhi_surj ES Θ⟩).toIso) ?_).symm⟩
  intro Θ Θ' h
  ext f
  show Q.resPhi ES Θ' (f ≫ h) = Q.resPhi ES Θ f ≫ (Q.resultSchema.prof.sigIncl ES).map h
  unfold resPhi
  erw [Functor.map_comp, Category.assoc]
  rfl


/-- The row object `(x : ∗)` of `CxtE (B.Etot)`. -/
abbrev rowObj : CxtE (Q.bimodPres.Etot ES) :=
  (Quotient.functor (homRel (Q.bimodPres.Etot ES))).obj ⟨[.inl ResNode.star]⟩

/-- The `CxtE (P.Etot)`-algebra `ιR ⋙ Hom(x, -)`, the type-algebra underlying `M(∗)`. -/
noncomputable def A0 : Alg (CxtE (P.Etot ES)) :=
  ⟨(Q.bimodPres.ιR ES) ⋙ coyoneda.obj (op (Q.rowObj ES)), by
    have h2 : PreservesFiniteProducts (Q.bimodPres.ιR ES) := CxtE.mapK_preservesFiniteProducts _ _
    exact (inferInstance : PreservesFiniteProducts ((Q.bimodPres.ιR ES) ⋙ coyoneda.obj (op (Q.rowObj ES))))⟩

theorem M_star_obj :
    ((Q.bimodule ES).M.obj (op (Q.resultSchema.sortObj ES (.inl ResNode.star)))).obj =
      P.collageIncl ES ⋙ (Q.A0 ES).obj := rfl

/-- The generic row as a context morphism `x : ∗ ⊢ (x.ω_v)_v`. -/
noncomputable def genHom : CtxHom (S := Q.bimodSig.tilde) [.inl ResNode.star] (Q.Qf.map Q.bimodSig.inclRSrt) :=
  CtxHom.ofMap Q.bimodSig.inclRSrt Q.Qf (fun _ v => Q.genTerm v)

theorem genHom_single {s : P.sig.Srt} (t : Term P.sig Q.Qf s) :
    Term.subst (CtxHom.translate (Signature.Hom.toKHom Q.bimodSig.inclR)
      (AlgPresentation.singleTo t) .zero) Q.genHom = Q.rowTerm t := by
  unfold rowTerm
  exact (Term.translate_eq_subst _ _ t).symm

noncomputable def genPt : (Q.A0 ES).obj.obj (AlgPresentation.genObj (P.Etot ES) Q.frozen) :=
  (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map Q.genHom

theorem genPt_mem : Q.genPt ES ∈ Q.frozen.solSet (P.Etot ES) (Q.A0 ES) := by
  intro e he
  have hc : e.ctx = Q.Qf := Q.inCtx e he
  have hax := Provable.ax (E := Q.bimodPres.Etot ES) (Q.whereEqn e hc) (Or.inr (Or.inr ⟨e, he, hc, rfl⟩))
  let K := Signature.Hom.toKHom Q.bimodSig.inclR
  let l := cast (congrArg (fun Δ => Term P.sig Δ e.srt) hc) e.lhs
  let r := cast (congrArg (fun Δ => Term P.sig Δ e.srt) hc) e.rhs
  show (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map Q.genHom ≫
      (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map
        (CtxHom.translate K (AlgPresentation.singleTo l)) =
    (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map Q.genHom ≫
      (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map
        (CtxHom.translate K (AlgPresentation.singleTo r))
  erw [← (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map_comp, ← (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map_comp]
  refine CategoryTheory.Quotient.sound _ (fun s' x => ?_)
  match s', x with
  | _, .zero =>
    show Provable _ (Term.subst (CtxHom.translate K (AlgPresentation.singleTo l) .zero) Q.genHom)
      (Term.subst (CtxHom.translate K (AlgPresentation.singleTo r) .zero) Q.genHom)
    rw [Q.genHom_single, Q.genHom_single]
    exact hax

theorem rowTerm_app (g' : P.sig.Sym) (u : ∀ ⦃s⦄, Var (P.sig.dom g') s → Term P.sig Q.Qf s) :
    Q.rowTerm (Term.app g' u) =
      cast (congrArg (Term Q.bimodSig.tilde [.inl ResNode.star]) (Q.bimodSig.inclR.map_cod g'))
        (Term.app (Q.bimodSig.inclR.onSym g') (fun s x =>
          (CtxHom.ofMap Q.bimodSig.inclRSrt (P.sig.dom g') (fun _ y => Q.rowTerm (u y)))
            (cast (congrArg (fun l => Var l s) (Q.bimodSig.inclR.map_dom g')) x))) := by
  exact subst_castApp' (Q.bimodSig.inclR.onSym g') (Q.bimodSig.inclR.map_dom g')
    (Q.bimodSig.inclR.map_cod g') _

/-- Normal-form predicate on terms of the bimodule signature in the generic-row context. -/
def RpB : (σ : Q.bimodSig.tilde.Srt) → Term Q.bimodSig.tilde [.inl ResNode.star] σ → Prop
  | .inl _, _ => True
  | .inr (.inl a), t => ∃ u : Term P.sig Q.Qf (.inl a), Provable (Q.bimodPres.Etot ES) t (Q.rowTerm u)
  | .inr (.inr τ), t => ∃ u : Term P.sig Q.Qf (.inr τ), Provable (Q.bimodPres.Etot ES) t (Q.rowTerm u)

theorem RpB_incl (s : P.sig.Srt) (t : Term Q.bimodSig.tilde [.inl ResNode.star] (Q.bimodSig.inclRSrt s)) :
    Q.RpB ES _ t ↔ ∃ u : Term P.sig Q.Qf s, Provable (Q.bimodPres.Etot ES) t (Q.rowTerm u) := by
  rcases s with a | τ <;> exact Iff.rfl

theorem inl_term_aux {s : Q.bimodSig.tilde.Srt}
    (t : Term Q.bimodSig.tilde [Sum.inl ResNode.star] s) (h : s = Sum.inl ResNode.star) :
    (h ▸ t : Term Q.bimodSig.tilde [Sum.inl ResNode.star] (Sum.inl ResNode.star)) =
      Term.var .zero := by
  cases t with
  | var x =>
    cases x with
    | zero => cases h; rfl
    | succ y => exact nomatch y
  | app f a =>
    rcases f with e | e | f | f | f | f | f
    · exact nomatch e
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h

theorem inl_term (t : Term Q.bimodSig.tilde [Sum.inl ResNode.star] (Sum.inl ResNode.star)) :
    t = Term.var .zero := Q.inl_term_aux t rfl


theorem RpB_img (g' : P.sig.Sym)
    (a : ∀ ⦃s⦄, Var (Q.bimodSig.tilde.dom (Q.bimodSig.inclRSym g')) s →
      Term Q.bimodSig.tilde [.inl ResNode.star] s)
    (ih : ∀ s (x : Var (Q.bimodSig.tilde.dom (Q.bimodSig.inclRSym g')) s), Q.RpB ES s (a x)) :
    ∃ u : Term P.sig Q.Qf (P.sig.cod g'),
      Provable (Q.bimodPres.Etot ES)
        (cast (congrArg (Term Q.bimodSig.tilde [.inl ResNode.star]) (Q.bimodSig.inclR.map_cod g'))
          (Term.app (Q.bimodSig.inclRSym g') a))
        (Q.rowTerm u) := by
  have key : ∀ (s : P.sig.Srt) (y : Var (P.sig.dom g') s),
      ∃ u : Term P.sig Q.Qf s, Provable (Q.bimodPres.Etot ES)
        (a (cast (congrArg (fun l => Var l (Q.bimodSig.inclRSrt s)) (Q.bimodSig.inclR.map_dom g').symm)
          (Var.map Q.bimodSig.inclRSrt y))) (Q.rowTerm u) :=
    fun s y => (Q.RpB_incl ES s _).1 (ih _ _)
  choose u hu using key
  refine ⟨Term.app g' (fun s y => u s y), ?_⟩
  rw [rowTerm_app]
  refine Provable.cast_srt (Q.bimodSig.inclR.map_cod g') ?_
  refine Provable.congr (S := Q.bimodSig.tilde) (Q.bimodSig.inclRSym g') (fun s0 x => ?_)
  obtain ⟨s1, y, rfl, hx⟩ := Var.map_surj Q.bimodSig.inclRSrt (P.sig.dom g')
    (cast (congrArg (fun l => Var l s0) (Q.bimodSig.inclR.map_dom g')) x)
  have hx' : Var.map Q.bimodSig.inclRSrt y =
      cast (congrArg (fun l => Var l (Q.bimodSig.inclRSrt s1)) (Q.bimodSig.inclR.map_dom g')) x := hx
  have hxx : x = cast (congrArg (fun l => Var l (Q.bimodSig.inclRSrt s1))
      (Q.bimodSig.inclR.map_dom g').symm) (Var.map Q.bimodSig.inclRSrt y) := by
    rw [hx']
    exact (castVar_rt' (Q.bimodSig.inclR.map_dom g').symm x).symm
  have h1 : Provable (Q.bimodPres.Etot ES) (a x) (Q.rowTerm (u s1 y)) := by
    rw [hxx]; exact hu s1 y
  refine h1.trans ?_
  erw [← hx', ofMap_map_var]
  exact .refl _


theorem args_rowVar {f : Q.bimodSig.tilde.Sym}
    (a : ∀ ⦃s⦄, Var (Q.bimodSig.tilde.dom f) s → Term Q.bimodSig.tilde [.inl ResNode.star] s)
    (hf : Q.bimodSig.tilde.dom f = [.inl ResNode.star]) : True := trivial

theorem RpB_all : ∀ {s} (t : Term Q.bimodSig.tilde [Sum.inl ResNode.star] s), Q.RpB ES s t := by
  intro s t
  induction t with
  | var x =>
    cases x with
    | zero => trivial
    | succ y => exact nomatch y
  | app f a ih =>
    rcases f with e | e | f | ⟨τ, y⟩ | att | ⟨a0, v⟩ | ⟨τ0, v⟩
    · exact nomatch e
    · exact (Q.RpB_img ES (.inl e) a ih)
    · exact (Q.RpB_img ES (.inr (.inr f)) a ih)
    · refine ⟨Q.Qr (Var.map Sum.inr y), ?_⟩
      refine Provable.trans ?_ (Provable.ax (Q.retEqn y) (Or.inr (Or.inl ⟨τ, y, rfl⟩)))
      refine Provable.congr (S := Q.bimodSig.tilde) (.inr (.inr (.inr (.inl ⟨τ, y⟩)))) (fun s0 x => ?_)
      cases x with
      | zero =>
        have e : a Var.zero = Term.args1 (S := Q.bimodSig.tilde) Q.rowVar Var.zero :=
          (Q.inl_term _).trans (Q.inl_term _).symm
        exact e ▸ Provable.refl _
      | succ z => exact nomatch z
    · exact (Q.RpB_img ES (.inr (.inl att)) a ih)
    · refine ⟨Term.var v, ?_⟩
      refine Provable.congr (S := Q.bimodSig.tilde) (.inr (.inr (.inr (.inr (.inr (.inl ⟨a0, v⟩)))))) (fun s0 x => ?_)
      cases x with
      | zero =>
        have e : a Var.zero = Term.args1 (S := Q.bimodSig.tilde) Q.rowVar Var.zero :=
          (Q.inl_term _).trans (Q.inl_term _).symm
        exact e ▸ Provable.refl _
      | succ z => exact nomatch z
    · refine ⟨Term.var v, ?_⟩
      refine Provable.congr (S := Q.bimodSig.tilde) (.inr (.inr (.inr (.inr (.inr (.inr ⟨τ0, v⟩)))))) (fun s0 x => ?_)
      cases x with
      | zero =>
        have e : a Var.zero = Term.args1 (S := Q.bimodSig.tilde) Q.rowVar Var.zero :=
          (Q.inl_term _).trans (Q.inl_term _).symm
        exact e ▸ Provable.refl _
      | succ z => exact nomatch z


theorem collage_sortObj (s : P.sig.Srt) :
    (P.collageIncl ES).obj (P.sortObj ES s) = (Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩ := by
  rcases s with a | τ <;> rfl

theorem f_surj (s : P.sig.Srt) :
    Function.Surjective ((AlgPresentation.toAlgHom (Q.A0 ES) (Q.genPt ES) (Q.genPt_mem ES)).hom.app
      ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩)) := by
  intro h
  obtain ⟨σ, rfl⟩ : ∃ σ : (⟨[Sum.inl ResNode.star]⟩ : Cxt Q.bimodSig.tilde) ⟶
      ⟨[Q.bimodSig.inclRSrt s]⟩,
      (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map σ = h := ⟨Quot.out h, Quot.out_eq h⟩
  obtain ⟨u, hu⟩ := (Q.RpB_incl ES s _).1 (Q.RpB_all ES (σ .zero))
  let gg : CtxHom (S := P.sig.withConsts Q.Qf) [] [s] := fun s' x => match s', x with | _, .zero => u.toConst
  refine ⟨Quot.mk _ gg, ?_⟩
  have hsig : AlgPresentation.sigmaOf (P := Q.frozen) gg
      = AlgPresentation.singleTo u := by
    funext s' y
    cases y with
    | zero => exact Term.fromConst_toConst u
    | succ z => exact nomatch z
  show (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map Q.genHom ≫
      (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map (CtxHom.translate
        (Signature.Hom.toKHom Q.bimodSig.inclR)
        (AlgPresentation.sigmaOf (P := Q.frozen) gg)) = _
  rw [hsig]
  erw [← (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map_comp]
  refine CategoryTheory.Quotient.sound _ (fun s' x => ?_)
  match s', x with
  | _, .zero =>
    show Provable _ (Term.subst (CtxHom.translate (Signature.Hom.toKHom Q.bimodSig.inclR)
      (AlgPresentation.singleTo u) .zero) Q.genHom) _
    rw [Q.genHom_single]
    exact hu.symm


/-- **9.4.** The entity category `R_e` is terminal. -/
theorem result_ent_terminal : Nonempty (IsTerminal (Q.resultSchema.entObj ResNode.star)) :=
  Q.res_ent_term

/-- **9.4.** `R_o` is the free algebra `κ[Q_a]`. -/
theorem result_obs_free :
    Nonempty ((Q.resultSchema.schema ES).O.obj (op (Q.resultSchema.entObj ResNode.star)) ≅
      (freeAlg ES Q.Qa).obj) :=
  Q.res_obs_free_aux ES

theorem natTrans_bij_of_sorts {T : Signature.{u}} {A B : Alg (Cxt T)} (φ : A.obj ⟶ B.obj)
    (h : ∀ s, Function.Bijective (φ.app ⟨[s]⟩)) (Γ : Ctx T) :
    Function.Bijective (φ.app ⟨Γ⟩) := by
  have hnat : ∀ a, eComp B Γ (φ.app ⟨Γ⟩ a) = fun s x => φ.app ⟨[s]⟩ (eComp A Γ a x) := by
    intro a
    funext s x
    exact (NatTrans.naturality_apply φ (show (⟨Γ⟩ : Cxt T) ⟶ ⟨[s]⟩ from CtxHom.proj x) a).symm
  have iA := (eComp_bij A Γ)
  have iB := (eComp_bij B Γ)
  constructor
  · intro a b hab
    apply iA.1
    have := congrArg (eComp B Γ) hab
    rw [hnat, hnat] at this
    funext s x
    exact (h s).1 (congrFun (congrFun this s) x)
  · intro b
    choose g hg using fun s => (h s).2
    obtain ⟨a, ha⟩ := iA.2 (fun s x => g s (eComp B Γ b x))
    refine ⟨a, iB.1 ?_⟩
    rw [hnat, ha]
    funext s x
    exact hg s _


/-! ### The ground-term model of `B.tilde` -/

/-- `≈` on ground `Q_f`-constant terms: provability from `fullEqns (P.Etot) Q.frozen`. -/
def gmSetoid (s : P.sig.Srt) : Setoid (Term (P.sig.withConsts Q.Qf) [] s) :=
  ⟨fun t t' => Provable (AlgPresentation.fullEqns (P.Etot ES) Q.frozen) t t',
    ⟨fun t => .refl t, .symm, .trans⟩⟩

/-- Ground terms over `Q_f`-constants modulo provability. -/
abbrev gmN (s : P.sig.Srt) : Type u := Quotient (Q.gmSetoid ES s)

/-- Carriers: `PUnit` on the row sorts, `gmN` on the `Ξ̃`-sorts. -/
def gmCar : Q.bimodSig.tilde.Srt → Type u :=
  Sum.elim (fun _ => PUnit.{u + 1}) (Q.gmN ES)

/-- Read an element of an image sort as a ground-term class. -/
def toN : (s : P.sig.Srt) → Q.gmCar ES (Q.bimodSig.inclRSrt s) → Q.gmN ES s
  | .inl _, x => x
  | .inr _, x => x

/-- A ground-term class as an element of an image sort. -/
def ofN : (s : P.sig.Srt) → Q.gmN ES s → Q.gmCar ES (Q.bimodSig.inclRSrt s)
  | .inl _, x => x
  | .inr _, x => x

theorem toN_ofN (s : P.sig.Srt) (x : Q.gmN ES s) : Q.toN ES s (Q.ofN ES s x) = x := by
  rcases s with a | τ <;> rfl

theorem ofN_toN (s : P.sig.Srt) (x : Q.gmCar ES (Q.bimodSig.inclRSrt s)) :
    Q.ofN ES s (Q.toN ES s x) = x := by
  rcases s with a | τ <;> rfl

theorem toN_inj (s : P.sig.Srt) {x y : Q.gmCar ES (Q.bimodSig.inclRSrt s)}
    (h : Q.toN ES s x = Q.toN ES s y) : x = y := by
  rw [← Q.ofN_toN ES s x, h, Q.ofN_toN]

/-- Operation of the model on an image symbol `inclR g`. -/
noncomputable def gmOpImg (g : P.sig.Sym)
    (ρ : Env (Q.gmCar ES) (Q.bimodSig.tilde.dom (Q.bimodSig.inclR.onSym g))) :
    Q.gmCar ES (Q.bimodSig.tilde.cod (Q.bimodSig.inclR.onSym g)) :=
  cast (congrArg (Q.gmCar ES) (Q.bimodSig.inclR.map_cod g).symm)
    (Q.ofN ES (P.sig.cod g) (Quotient.mk (Q.gmSetoid ES (P.sig.cod g))
      (Term.app (S := P.sig.withConsts Q.Qf) (.inl g) (fun s0 y =>
        Quotient.out (s := Q.gmSetoid ES s0) (Q.toN ES s0
          (ρ (cast (congrArg (fun l => Var l (Q.bimodSig.inclR.onSrt s0))
            (Q.bimodSig.inclR.map_dom g).symm) (Var.map Q.bimodSig.inclR.onSrt y))))))))

/-- Operations: image symbols by `gmOpImg`, `R`-attributes by `Q_r`, `ω_v` by the constant
`c_v`, and the (non-existent) `R`-edges into `PUnit`. -/
noncomputable def gmOp : (f : Q.bimodSig.tilde.Sym) →
    Env (Q.gmCar ES) (Q.bimodSig.tilde.dom f) → Q.gmCar ES (Q.bimodSig.tilde.cod f)
  | .inl _, _ => PUnit.unit
  | .inr (.inl e), ρ => Q.gmOpImg ES (.inl e) ρ
  | .inr (.inr (.inl f)), ρ => Q.gmOpImg ES (.inr (.inr f)) ρ
  | .inr (.inr (.inr (.inl att))), _ =>
    (Quotient.mk (Q.gmSetoid ES (.inr att.1)) (Q.Qr (Var.map Sum.inr att.2)).toConst :
      Q.gmN ES (.inr att.1))
  | .inr (.inr (.inr (.inr (.inl att)))), ρ => Q.gmOpImg ES (.inr (.inl att)) ρ
  | .inr (.inr (.inr (.inr (.inr (.inl ω))))), _ =>
    (Quotient.mk (Q.gmSetoid ES (.inl ω.1)) (Term.var ω.2).toConst : Q.gmN ES (.inl ω.1))
  | .inr (.inr (.inr (.inr (.inr (.inr ω))))), _ =>
    (Quotient.mk (Q.gmSetoid ES (.inr ω.1)) (Term.var ω.2).toConst : Q.gmN ES (.inr ω.1))

/-- The ground-term model of `B.tilde`. -/
noncomputable def gmModel : Interp Q.bimodSig.tilde := ⟨Q.gmCar ES, Q.gmOp ES⟩

theorem gm_op_img (g : P.sig.Sym)
    (ρ : Env (Q.gmCar ES) (Q.bimodSig.tilde.dom (Q.bimodSig.inclR.onSym g))) :
    Q.gmOp ES (Q.bimodSig.inclR.onSym g) ρ = Q.gmOpImg ES g ρ := by
  rcases g with e | att | f <;> rfl

/-- The ground substitution read off an environment on an image context. -/
noncomputable def gmSubst {Δ : Ctx P.sig}
    (ρ : Env (Q.gmModel ES).car (Δ.map Q.bimodSig.inclR.onSrt)) :
    CtxHom (S := P.sig.withConsts Q.Qf) [] Δ :=
  fun s0 y => Quotient.out (s := Q.gmSetoid ES s0) (Q.toN ES s0 (ρ (Var.map _ y)))

theorem gm_eval_translateV {Δ : Ctx P.sig}
    (ρ : Env (Q.gmModel ES).car (Δ.map Q.bimodSig.inclR.onSrt)) {s : P.sig.Srt}
    (u : Term P.sig Δ s) :
    Q.toN ES s (Term.eval (Q.gmModel ES) ρ
        (u.translateV (Signature.Hom.toKHom Q.bimodSig.inclR))) =
      Quotient.mk (Q.gmSetoid ES s) ((u.inclC Q.Qf).subst (Q.gmSubst ES ρ)) := by
  induction u with
  | var x =>
    show Q.toN ES _ (ρ (Var.map Q.bimodSig.inclR.onSrt x)) = Quotient.mk _ (Q.gmSubst ES ρ x)
    exact (Quotient.out_eq _).symm
  | app g a ih =>
    show Q.toN ES _ (Term.eval (Q.gmModel ES) ρ (Term.subst
      (cast (congrArg (Term Q.bimodSig.tilde ((P.sig.dom g).map Q.bimodSig.inclR.onSrt))
          (Q.bimodSig.inclR.map_cod g))
        (Term.app (Q.bimodSig.inclR.onSym g) (fun s x => .var
          (cast (congrArg (fun l => Var l s) (Q.bimodSig.inclR.map_dom g)) x))))
      (CtxHom.ofMap Q.bimodSig.inclR.onSrt (P.sig.dom g)
        (fun _ y => (a y).translateV (Signature.Hom.toKHom Q.bimodSig.inclR))))) = _
    erw [Term.eval_subst (Q.gmModel ES)]
    erw [eval_castApp (Q.gmModel ES) (Q.bimodSig.inclR.onSym g) (Q.bimodSig.inclR.map_dom g)
      (Q.bimodSig.inclR.map_cod g)]
    change Q.toN ES _ (cast _ (Q.gmOp ES (Q.bimodSig.inclR.onSym g) _)) = _
    erw [Q.gm_op_img]
    unfold gmOpImg
    erw [cast_cast, cast_eq, toN_ofN]
    refine Quotient.sound (Provable.congr (S := P.sig.withConsts Q.Qf) (Sum.inl g) fun s0 y => ?_)
    have h1 : cast (congrArg (fun l => Var l (Q.bimodSig.inclR.onSrt s0))
          (Q.bimodSig.inclR.map_dom g))
        (cast (congrArg (fun l => Var l (Q.bimodSig.inclR.onSrt s0))
          (Q.bimodSig.inclR.map_dom g).symm) (Var.map Q.bimodSig.inclR.onSrt y))
        = Var.map Q.bimodSig.inclR.onSrt y := castVar_rt (Q.bimodSig.inclR.map_dom g) _
    beta_reduce
    erw [h1]
    refine Quotient.exact (Eq.trans ?_ (ih y))
    erw [ofMap_map_var]
    exact Quotient.out_eq _

/-- The row context. -/
abbrev rowCtx : Ctx Q.bimodSig.tilde := [.inl ResNode.star]

theorem gm_eval_genTerm (ρ : Env (Q.gmModel ES).car Q.rowCtx) {s : P.sig.Srt}
    (v : Var Q.Qf s) :
    Q.toN ES s (Term.eval (Q.gmModel ES) ρ (Q.genTerm v)) =
      Quotient.mk (Q.gmSetoid ES s) (Term.var v).toConst := by
  rcases s with a | τ <;> rfl

theorem gm_eval_gen (ρ : Env (Q.gmModel ES).car Q.rowCtx) {s : P.sig.Srt}
    (u : Term P.sig Q.Qf s) :
    Q.toN ES s (Term.eval (Q.gmModel ES) ρ
        ((u.translateV (Signature.Hom.toKHom Q.bimodSig.inclR)).subst Q.genHom)) =
      Quotient.mk (Q.gmSetoid ES s) u.toConst := by
  erw [Term.eval_subst, Q.gm_eval_translateV]
  rw [Term.toConst_eq]
  refine Quotient.sound (Provable.subst_right _ (fun s0 x => ?_))
  have := Q.gm_eval_genTerm ES ρ x
  rw [← ofMap_map_var Q.bimodSig.inclRSrt Q.Qf (fun _ v => Q.genTerm v) x] at this
  refine Quotient.exact (Eq.trans ?_ this)
  exact Quotient.out_eq _

theorem gm_eval_rowTerm (ρ : Env (Q.gmModel ES).car Q.rowCtx) {s : P.sig.Srt}
    (t : Term P.sig Q.Qf s) :
    Q.toN ES s (Term.eval (Q.gmModel ES) ρ (Q.rowTerm t)) =
      Quotient.mk (Q.gmSetoid ES s) t.toConst := by
  unfold rowTerm
  erw [Term.translate_eq_subst]
  exact Q.gm_eval_gen ES ρ t

theorem gm_sat_R (e : Equation P.sig) (he : e ∈ P.Etot ES)
    (ρ : Env (Q.gmModel ES).car (e.ctx.map Q.bimodSig.inclR.onSrt)) :
    Term.eval (Q.gmModel ES) ρ (e.lhs.translateV (Signature.Hom.toKHom Q.bimodSig.inclR)) =
      Term.eval (Q.gmModel ES) ρ (e.rhs.translateV (Signature.Hom.toKHom Q.bimodSig.inclR)) := by
  apply Q.toN_inj ES e.srt
  erw [Q.gm_eval_translateV, Q.gm_eval_translateV]
  exact Quotient.sound (Provable.subst (Provable.ax (e.inclC Q.Qf) (Or.inl ⟨e, he, rfl⟩)) _)

/-- Ground-term model of `B.tilde`: `PUnit` on `inl` sorts, `Quot` of ground `P.sig`-terms over
the constants `Q_f` modulo `Provable (fullEqns (P.Etot ES) Q.frozen)` on image sorts;
`ω_v ↦ [var v]`, `y ↦ [Q_r y]`, `P`-symbols by `[app g (out ∘ ρ)]`. Stated existentially. -/
theorem gm_sat : (Q.gmModel ES).Sat (Q.bimodPres.Etot ES) := by
  intro q hq ρ
  rcases hq with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | hq
  · rcases he with (⟨e0, h0, rfl⟩ | ⟨e0, h0, rfl⟩) | ho
    · exact False.elim h0
    · have h1 : e0.translateK (Signature.Hom.toKHom P.prof.sig.inclSig) ∈ P.Etot ES :=
        Or.inl (Or.inr ⟨e0, h0, rfl⟩)
      have h2 := (sat_reduct_iff Q.bimodSig.inclR (Q.gmModel ES)
        (e0.translateK (Signature.Hom.toKHom P.prof.sig.inclSig))).1
        (fun ρ => Q.gm_sat_R ES _ h1 ρ)
      have h3 := (sat_reduct_iff P.prof.sig.inclSig ((Q.gmModel ES).reduct Q.bimodSig.inclR) e0).1 h2
      have hEq : ((Q.gmModel ES).reduct Q.bimodSig.inclL).reduct Q.resultSchema.prof.sig.inclSig =
          ((Q.gmModel ES).reduct Q.bimodSig.inclR).reduct P.prof.sig.inclSig := by
        rw [Interp.reduct_comp, Interp.reduct_comp]
        congr 1
      refine (sat_reduct_iff Q.bimodSig.inclL (Q.gmModel ES) _).2 ?_ ρ
      refine (sat_reduct_iff Q.resultSchema.prof.sig.inclSig
        ((Q.gmModel ES).reduct Q.bimodSig.inclL) e0).2 ?_
      rw [hEq]; exact h3
    · exact False.elim ho
  · exact Q.gm_sat_R ES e he ρ
  · rcases hq with ⟨τ, y, rfl⟩ | ⟨e, he, h, rfl⟩
    · refine Q.toN_inj ES (.inr τ) ?_
      refine Eq.trans ?_ (Q.gm_eval_rowTerm ES ρ _).symm
      rfl
    · exact Q.toN_inj ES e.srt ((Q.gm_eval_rowTerm ES ρ _).trans
        ((Quotient.sound (Provable.ax (e.toConst h) (Or.inr ⟨e, he, h, rfl⟩))).trans
          (Q.gm_eval_rowTerm ES ρ _).symm))

theorem exists_groundModel :
    ∃ (M : Interp Q.bimodSig.tilde), M.Sat (Q.bimodPres.Etot ES) := ⟨_, Q.gm_sat ES⟩

theorem gm_eval_comp {Θ : Ctx P.sig} (g : CtxHom (S := P.sig.withConsts Q.Qf) [] Θ) {s : P.sig.Srt}
    (y : Var Θ s) (ρ : Env (Q.gmModel ES).car Q.rowCtx) :
    Q.toN ES s (Term.eval (Q.gmModel ES) ρ
      (Term.subst (CtxHom.translate (Signature.Hom.toKHom Q.bimodSig.inclR)
        (AlgPresentation.sigmaOf (P := Q.frozen) g) (Var.map Q.bimodSig.inclRSrt y)) Q.genHom)) =
      Quotient.mk (Q.gmSetoid ES s) (g y) := by
  have e1 : CtxHom.translate (Signature.Hom.toKHom Q.bimodSig.inclR)
        (AlgPresentation.sigmaOf (P := Q.frozen) g) (Var.map Q.bimodSig.inclRSrt y) =
      (AlgPresentation.sigmaOf (P := Q.frozen) g y).translateV
        (Signature.Hom.toKHom Q.bimodSig.inclR) :=
    ofMap_map_var Q.bimodSig.inclRSrt Θ _ y
  rw [e1]
  refine (Q.gm_eval_gen ES ρ _).trans ?_
  show Quotient.mk _ (Term.toConst (Term.fromConst (g y))) = _
  rw [Term.toConst_fromConst]

/-- Parametric injectivity: for any generic point `gp` equal to the image of `genHom`. -/
theorem toA_inj_of
    (gp : (Q.A0 ES).obj.obj (AlgPresentation.genObj (P.Etot ES) Q.frozen))
    (hgp : gp = (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map Q.genHom)
    (hmem : gp ∈ Q.frozen.solSet (P.Etot ES) (Q.A0 ES)) (Θ : CxtE (P.Etot ES)) :
    Function.Injective (AlgPresentation.toA (Q.A0 ES) gp hmem Θ) := by
  intro x y h
  obtain ⟨g, rfl⟩ := Quot.exists_rep x
  obtain ⟨g', rfl⟩ := Quot.exists_rep y
  subst hgp
  let K := Signature.Hom.toKHom Q.bimodSig.inclR
  have e : ∀ g'' : CtxHom (S := P.sig.withConsts Q.Qf) [] Θ.as.ctx,
      AlgPresentation.toA (Q.A0 ES) _ hmem Θ (Quot.mk _ g'') =
      (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map Q.genHom ≫
        (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map
          (show (⟨Q.Qf.map Q.bimodSig.inclRSrt⟩ : Cxt Q.bimodSig.tilde) ⟶
              ⟨Θ.as.ctx.map Q.bimodSig.inclRSrt⟩ from
            CtxHom.translate K (AlgPresentation.sigmaOf (P := Q.frozen) g'')) := fun _ => rfl
  have h1 := ((e g).symm.trans (h.trans (e g')))
  have h2 := (Quotient.functor_map_eq_iff (homRel (Q.bimodPres.Etot ES)) _ _).1
    (((Quotient.functor (homRel (Q.bimodPres.Etot ES))).map_comp _ _).symm.trans
      (h1.trans ((Quotient.functor (homRel (Q.bimodPres.Etot ES))).map_comp _ _)))
  have hsat := Q.gm_sat ES
  refine Quot.sound ((HomRel.compClosure_iff_self
    (homRel (AlgPresentation.fullEqns (P.Etot ES) Q.frozen)) g g').2 (fun s0 y0 => ?_))
  let ρ0 : Env (Q.gmModel ES).car Q.rowCtx := fun _ x => match x with | .zero => PUnit.unit
  have h3 := Interp.eval_eq_of_provable hsat (h2 (Var.map Q.bimodSig.inclRSrt y0)) ρ0
  have h4 := congrArg (Q.toN ES s0) h3
  exact Quotient.exact ((Q.gm_eval_comp ES g y0 ρ0).symm.trans
    (h4.trans (Q.gm_eval_comp ES g' y0 ρ0)))

/-- Parametric form of the frozen-row injectivity: instantiate `gp` at `genPt` (whose definition is
`(Quotient.functor _).map genHom`, with `genHom = genHom` definitionally) with `hgp := rfl`. -/
theorem frozen_row_inj_of
    (gp : (Q.A0 ES).obj.obj (AlgPresentation.genObj (P.Etot ES) Q.frozen))
    (hgp : gp = (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map Q.genHom)
    (hmem : gp ∈ Q.frozen.solSet (P.Etot ES) (Q.A0 ES)) (s : P.V ⊕ S.Srt) :
    Function.Injective
      ((AlgPresentation.toAlgHom (Q.A0 ES) gp hmem).hom.app
        ((P.collageIncl ES).obj (P.sortObj ES s))) :=
  Q.toA_inj_of ES gp hgp hmem _

/-- INJECTIVITY of the map `⟨Q_f⟩/Q_w → M(∗)` induced by the generic point (from `frozen_row_inj_of`). -/
theorem frozen_row_inj (s : P.V ⊕ S.Srt) :
    Function.Injective
      ((AlgPresentation.toAlgHom (Q.A0 ES) (Q.genPt ES) (Q.genPt_mem ES)).hom.app
        ((P.collageIncl ES).obj (P.sortObj ES s))) :=
  Q.frozen_row_inj_of ES (Q.genPt ES) rfl (Q.genPt_mem ES) s

noncomputable def fInst : Q.frozenInst ES ⟶
    (Q.bimodule ES).M.obj (op (Q.resultSchema.sortObj ES (.inl ResNode.star))) :=
  ObjectProperty.homMk (Functor.whiskerLeft (P.collageIncl ES)
    (AlgPresentation.toAlgHom (Q.A0 ES) (Q.genPt ES) (Q.genPt_mem ES)).hom)

theorem f_sort_bij (s : P.sig.Srt) :
    Function.Bijective ((AlgPresentation.toAlgHom (Q.A0 ES) (Q.genPt ES) (Q.genPt_mem ES)).hom.app
      ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩)) :=
  ⟨by
    have := Q.frozen_row_inj ES s
    rcases s with a | τ <;> exact this, Q.f_surj ES s⟩

theorem fInst_bij (X : (P.schema ES).Collage) :
    Function.Bijective ((Q.fInst ES).hom.app X) := by
  rcases X with c | t
  · obtain ⟨⟨⟨Γ⟩⟩, a, ha⟩ := c
    change Γ = [a] at ha
    subst ha
    exact Q.f_sort_bij ES (.inl a)
  · obtain ⟨⟨Δ⟩⟩ := t
    exact natTrans_bij_of_sorts (A := SchemaPres.Aq_aux ES P (AlgPresentation.quotAlg (P.Etot ES) Q.frozen)) (B := SchemaPres.Aq_aux ES P (Q.A0 ES))
      (Functor.whiskerLeft _ (AlgPresentation.toAlgHom (Q.A0 ES) (Q.genPt ES) (Q.genPt_mem ES)).hom)
      (fun s => Q.f_sort_bij ES s) (Δ.map Sum.inr)

instance fInst_isIso : IsIso (Q.fInst ES) := by
  have h1 : IsIso (Q.fInst ES).hom := by
    have : ∀ X, IsIso ((Q.fInst ES).hom.app X) := fun X => by
      rw [isIso_iff_bijective]; exact Q.fInst_bij ES X
    exact NatIso.isIso_of_isIso_app _
  have h2 : IsIso ((IsInstance (P.schema ES)).ι.map (Q.fInst ES)) := h1
  exact isIso_of_reflects_iso (Q.fInst ES) (IsInstance (P.schema ES)).ι


theorem mpr_iso_hom_app_elt {C D E : Type*} [Category C] [Category D] [Category E]
    (F F' : C ⥤ D) (G : E ⥤ D) (h : F = F') (W : Cᵒᵖ ⥤ (E ⥤ Type _))
    (ee : (fun a : C ⥤ D => a.op ⋙ coyoneda ⋙ (Functor.whiskeringLeft E D (Type _)).obj G) F' ≅ W)
    (t : C) (X : E) (z : F.obj t ⟶ G.obj X) :
    ((Eq.mpr (congrArg (fun a : C ⥤ D => (fun a : C ⥤ D => a.op ⋙ coyoneda ⋙
        (Functor.whiskeringLeft E D (Type _)).obj G) a ≅ W) h) ee).hom.app (op t)).app X z =
      (ee.hom.app (op t)).app X (eqToHom (Functor.congr_obj h t).symm ≫ z) := by
  subst h; simp

theorem pre_app {𝒯 : Type u} [SmallCategory 𝒯] {T : Schema 𝒯} {J : Type*} [Category J] (X Y : J ⥤ Instance T)
    (k : ((Functor.whiskeringRight J _ _).obj (IsInstance T).ι).obj X ≅
      ((Functor.whiskeringRight J _ _).obj (IsInstance T).ι).obj Y) (t : J) (Z : T.Collage)
    (z : (X.obj t).obj.obj Z) :
    (((((IsInstance T).fullyFaithfulι.whiskeringRight J).preimageIso k).hom.app t).hom.app Z) z =
      (k.hom.app t).app Z z := by
  have h2 := NatTrans.congr_app
    (((IsInstance T).fullyFaithfulι.whiskeringRight J).map_preimage k.hom) t
  exact congr_fun (congr_arg (fun n => n.app Z) h2) z


open BimodPres in
theorem alpha_hom_z1 (t : CxtE ES) :
    ((Q.bimodPres.alphaCanon ES).hom.app (op t)).hom.app (Schema.Collage.ty t)
      (eqToHom (Functor.congr_obj (Q.bimodPres.theta_eq ES) t)) = 𝟙 _ := by
  unfold BimodPres.alphaCanon
  dsimp only
  refine (pre_app _ _ _ _ _ _).trans ?_
  refine (mpr_iso_hom_app_elt _ _ _ (Q.bimodPres.theta_eq ES) _ _ t _ _).trans ?_
  erw [eqToHom_trans, eqToHom_refl]
  exact Functor.FullyFaithful.preimage_id _


theorem alpha_inv_z1 (t : CxtE ES) :
    ((Q.bimodPres.alphaCanon ES).inv.app (op t)).hom.app (Schema.Collage.ty t) (𝟙 _) =
      eqToHom (Functor.congr_obj (Q.bimodPres.theta_eq ES) t) := by
  have h := Q.alpha_hom_z1 ES t
  have hh := congr_arg (fun m => m.hom) (Iso.hom_inv_id_app (Q.bimodPres.alphaCanon ES) (op t))
  have e := congr_fun (congr_arg (fun n => n.app (Schema.Collage.ty t)) hh)
    (eqToHom (Functor.congr_obj (Q.bimodPres.theta_eq ES) t))
  refine Eq.trans (congr_arg _ h.symm) ?_
  exact e

theorem MrElt_explore {τ : S.Srt} (y : Var Q.Qa τ) :
    Bimodule.MrElt (Q.bimodule ES) (Q.resultSchema.entObj ResNode.star)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (Q.attArrow ES y) = 
    (Q.bimodPres.ιL ES).map ((Quotient.functor (homRel (Q.resultSchema.Etot ES))).map (AlgPresentation.singleTo (Term.app (S := Q.resultSchema.sig) (.inr (.inl ⟨τ, y⟩))
      (Term.args1 (.var .zero))))) ≫ eqToHom (Functor.congr_obj (Q.bimodPres.theta_eq ES) ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)) := by
  unfold Bimodule.MrElt
  simp only [BimTriple.ofBimodule]
  show _ = _
  refine (congr_arg _ (Q.alpha_inv_z1 ES ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩))).trans ?_
  rfl


theorem fRet {τ : S.Srt} (y : Var Q.Qa τ) :
    (Q.fInst ES).hom.app (P.sortObj ES (.inr τ)) (Q.retElt ES y) =
      (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map Q.genHom ≫
        (Q.bimodPres.ιR ES).map ((Quotient.functor (homRel (P.Etot ES))).map
          (AlgPresentation.singleTo (Q.Qr (Var.map Sum.inr y)))) := by
  have h := AlgPresentation.toA_nat (Q.A0 ES) (Q.genPt ES) (Q.genPt_mem ES)
    (AlgPresentation.singleTo (Q.Qr (Var.map Sum.inr y))) (AlgPresentation.genHom Q.frozen)
  have h0 := AlgPresentation.toA_gen (Q.A0 ES) (Q.genPt ES) (Q.genPt_mem ES)
  exact h.trans (congrArg _ h0)

theorem MrElt_eq_fRet {τ : S.Srt} (y : Var Q.Qa τ) :
    Bimodule.MrElt (Q.bimodule ES) (Q.resultSchema.entObj ResNode.star)
         ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (Q.attArrow ES y) =
    (Q.fInst ES).hom.app (P.sortObj ES (.inr τ)) (Q.retElt ES y) := by
  rw [Q.MrElt_explore ES y, Q.fRet ES y]
  show (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map (CtxHom.translate
      (Signature.Hom.toKHom Q.bimodSig.inclL) (AlgPresentation.singleTo
        (Term.app (S := Q.resultSchema.sig) (.inr (.inl ⟨τ, y⟩)) (Term.args1 (.var .zero)) :
          Term Q.resultSchema.sig [.inl ResNode.star] (.inr τ)))) ≫ _ =
    (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map Q.genHom ≫
      (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map (CtxHom.translate
        (Signature.Hom.toKHom Q.bimodSig.inclR) (AlgPresentation.singleTo (Q.Qr (Var.map Sum.inr y))))
  erw [eqToHom_refl, Category.comp_id]
  erw [← (Quotient.functor (homRel (Q.bimodPres.Etot ES))).map_comp]
  refine CategoryTheory.Quotient.sound _ (fun s' x => ?_)
  match s', x with
  | _, .zero =>
    show Provable _ _ (Term.subst (CtxHom.translate (Signature.Hom.toKHom Q.bimodSig.inclR)
      (AlgPresentation.singleTo (Q.Qr (Var.map Sum.inr y))) .zero) Q.genHom)
    erw [Q.genHom_single]
    refine Provable.trans ?_ (Provable.ax (E := Q.bimodPres.Etot ES) (Q.retEqn y) (Or.inr (Or.inl ⟨τ, y, rfl⟩)))
    refine Provable.congr (S := Q.bimodSig.tilde) (.inr (.inr (.inr (.inl ⟨τ, y⟩)))) (fun s0 x => ?_)
    cases x with
    | zero => exact Provable.refl _
    | succ z => exact nomatch z


/-- **9.4.** `M_o = M(∗)` is the frozen instance `⟨Q_f⟩/Q_w`, and `M_r` is given by `Q_r`:
the attribute `y` of R acts on the generic row as `[Q_r(y)]`. -/
theorem bimodule_obj_star :
    ∃ e : (Q.bimodule ES).M.obj (op (Q.resultSchema.sortObj ES (.inl ResNode.star))) ≅
        Q.frozenInst ES,
      ∀ (τ : S.Srt) (y : Var Q.Qa τ),
        e.hom.hom.app (P.sortObj ES (.inr τ))
          (Bimodule.MrElt (Q.bimodule ES) (Q.resultSchema.entObj ResNode.star)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (Q.attArrow ES y)) =
        Q.retElt ES y := by
  refine ⟨(asIso (Q.fInst ES)).symm, fun τ y => ?_⟩
  rw [Q.MrElt_eq_fRet ES y]
  show ((Q.fInst ES).hom.app _ ≫ (inv (Q.fInst ES)).hom.app _) _ = _
  rw [← NatTrans.comp_app, ← InducedCategory.comp_hom, IsIso.hom_inv_id]
  rfl

/-- **9.4 with (37), (49).** `Γ_Q(J)` is a single table. Its rows are the transforms
`M_o = ⟨Q_f⟩/Q_w → J`, and the column `y : τ` of a row `φ` is `φ([Q_r(y)]) ∈ J_t(τ)`
(read through (38), `gammaTypeIso`). -/
theorem eval_table (J : Instance (P.schema ES)) :
    ∃ e : ((Q.eval ES).obj J).obj.obj (Q.resultSchema.sortObj ES (.inl ResNode.star)) ≃
        (Q.frozenInst ES ⟶ J),
      ∀ (row : ((Q.eval ES).obj J).obj.obj (Q.resultSchema.sortObj ES (.inl ResNode.star)))
        (τ : S.Srt) (y : Var Q.Qa τ),
        ((Q.bimodule ES).gammaTypeIso.hom.app J).app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
            (((Q.eval ES).obj J).obj.map (Q.attArrow ES y) row) =
          (e row).hom.app (P.sortObj ES (.inr τ)) (Q.retElt ES y) := by
  refine ⟨⟨fun row => Q.fInst ES ≫ (show (Q.bimodule ES).M.obj (op (Q.resultSchema.sortObj ES (.inl ResNode.star))) ⟶ J from row), fun g => (show _ ⟶ J from inv (Q.fInst ES) ≫ g), ?_, ?_⟩, fun row τ y => ?_⟩
  · intro row; exact IsIso.inv_hom_id_assoc (Q.fInst ES) (show (Q.bimodule ES).M.obj (op (Q.resultSchema.sortObj ES (.inl ResNode.star))) ⟶ J from row)
  · intro g; exact IsIso.hom_inv_id_assoc (Q.fInst ES) g
  · erw [AlgDB.Bimodule.pa4_gammaTypeIso_app]
    refine Eq.trans ?_ (congrArg (fun z => (show (Q.bimodule ES).M.obj (op (Q.resultSchema.sortObj ES (.inl ResNode.star))) ⟶ J from row).hom.app (P.sortObj ES (.inr τ)) z) (Q.MrElt_eq_fRet ES y)).symm.symm
    rfl

end Query

end AlgDB.Syntax
