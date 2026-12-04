import AlgDB.Paper.E9_9
import AlgDB.Paper.E9_5_paper
import AlgDB.Paper.E8_39_paper
import AlgDB.Paper.E8_40_paper
import AlgDB.Paper.E7_7_types

/-!
# Example 9.9, faithful statements (proved)

`ref/paper.txt` l.5728 onward: the uber-query `A' --f--> A` written in For-Where-Keys-Return
syntax, and its result `Γ_N(J)` on the instance `J` of Example 6.3.

The repo has no uber-query SYNTAX (`S9_8.lean` only has the semantic `UberQuery := Bimodule`).
Here the syntax of 9.8 is added in this file, in the same [PRES] style as `S9_4` (single query):

* `E9_9_paper_UQ P N`: a diagram of queries on `P`: a graph `N` of result entities, one `Query P`
  per node (FOR, WHERE, RETURN), and for every edge `k : n ⟶ m` a KEYS context morphism
  `CtxHom (node n).Qf (node m).Qf` (the variables of `m` expressed by terms over `n`).
* `E9_9_paper_UQ.resultSchema`: the result schema `L` (nodes `N`, edges `N`, one attribute
  `y : n → τ` per return variable `y : τ` of `node n`, no equations).
* `E9_9_paper_UQ.bimodPres`: the bimodule presentation (Def 8.38): generators `ω_{n,v}` for the FOR
  variables, equations RETURN `x.y = Q_r(y)[v ↦ x.ω_v]`, WHERE `t[v ↦ x.ω_v] = t'[v ↦ x.ω_v]`,
  and KEYS `ω_{m,v}(k(x)) = keys_k(v)[w ↦ x.ω_w]`, for every edge `k : n → m`.
* `E9_9_paper_uber`: THE paper's uber-query, with `node A' = QA'`, `node A = QA` and
  `keys f = keys` of `E9_9.lean` (reused by import).

PAPER ISSUES (kept literal; see also the doc of `E9_9.lean`):
* DIRECTION. The text says `N(f) : I' → I`; `f : A' → A` is a morphism of `L` and `N` is
  contravariant, so `N(f) : N(A) → N(A')` i.e. `I → I'`. The KEYS clause
  `[e := e', d := e'.wrk]` presents `I → I'` (Def 4.32). Formalised as `I → I'`.
* `dept_name := e.wrk.name` in the paper contradicts its own table (it would be `Admin` in every
  row since `WHERE e.wrk.name = Admin`); `QA` (reused) has `dept_name := d.name`.
* `WHERE e'.sal ≤ e'.wrk.sec.sal` is read as `(…) = ⊤`.
* The paper gives no ids for the printed rows beyond `A' : 0`, `A : 1, 2, 3`, `f = 3`. Row order is
  not content, so the enumerations are existential; `f` of the `A'` row points to the row printed
  `(Admin, 0)`.
* As in 9.5 the typeside is the corrected `ES` (`E6_17_paper`), Fig. 2 being inconsistent.
-/

universe u

namespace AlgDB.Paper.E9_9_paper

open CategoryTheory Opposite AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.TypeSide
  AlgDB.Paper.E9_3 AlgDB.Paper.E6_17_paper

/-! ### Syntax of uber-queries (9.8): For-Where-Keys-Return -/

/-- **9.8.** An uber-query on the schema presentation `P`: a diagram of queries. One query per
result entity `n` (FOR, WHERE, RETURN), and for each arrow `k : n ⟶ m` of the result graph a
KEYS context morphism, `m`'s FOR variables as terms over `n`'s FOR context. -/
structure E9_9_paper_UQ {S : Signature.{0}} (P : SchemaPres S) (N : Type) [Quiver.{0} N] where
  node : N → Query P
  keys : ∀ {n m : N}, (n ⟶ m) → CtxHom (node n).Qf (node m).Qf

namespace E9_9_paper_UQ

variable {S : Signature.{0}} {P : SchemaPres S} {N : Type} [Quiver.{0} N] (U : E9_9_paper_UQ P N)
  (ES : Set (Equation S))


/-- The result category presentation: the graph `N`, no equations. -/
def catRes (_U : E9_9_paper_UQ P N) : CatPresentationSyn.{0} := ⟨N, ∅, fun _ he => False.elim he⟩

/-- The profunctor signature of the result schema: one attribute `y : n → τ` per return variable
`y : τ` of `node n`. -/
def resSig : ProfSig N S where
  Att := Σ n : N, Σ τ : S.Srt, Var (U.node n).Qa τ
  src y := y.1
  tgt y := y.2.1

/-- **9.9.** The result schema `L`: free on `(N, resSig)`, no equations. -/
def resultSchema : SchemaPres S := ⟨U.catRes, ⟨U.resSig, ∅, fun _ he => False.elim he⟩⟩

/-- The bimodule signature: generators `ω_{n,v} : n → s` for each FOR variable `v : s` of
`node n`. -/
def bimodSig : BimodSig U.resultSchema P where
  Ωe := ⟨Σ n : N, Σ a : P.V, Var (U.node n).Qf (.inl a), fun v => v.1, fun v => v.2.1⟩
  Ωo := ⟨Σ n : N, Σ τ : S.Srt, Var (U.node n).Qf (.inr τ), fun v => v.1, fun v => v.2.1⟩

/-- The generic row `x : n`. -/
abbrev rowVar (n : N) : Term U.bimodSig.tilde [.inl n] (.inl n) := .var .zero

/-- `x.ω_v`: the value of the FOR variable `v` of `node n` in the generic row `x : n`. -/
def genTerm (n : N) : ∀ ⦃s : P.sig.Srt⦄, Var (U.node n).Qf s →
    Term U.bimodSig.tilde [.inl n] (U.bimodSig.inclRSrt s)
  | .inl a, v => Term.app (S := U.bimodSig.tilde)
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, a, v⟩)))))) (Term.args1 (U.rowVar n))
  | .inr τ, v => Term.app (S := U.bimodSig.tilde)
      (.inr (.inr (.inr (.inr (.inr (.inr ⟨n, τ, v⟩)))))) (Term.args1 (U.rowVar n))

/-- `t[v ↦ x.ω_v]`. -/
def rowTerm (n : N) {s : P.sig.Srt} (t : Term P.sig (U.node n).Qf s) :
    Term U.bimodSig.tilde [.inl n] (U.bimodSig.inclRSrt s) :=
  t.translate (Signature.Hom.toKHom U.bimodSig.inclR) (U.genTerm n)

/-- RETURN: `x : n ⊢ x.y = Q_r(y)[v ↦ x.ω_v]`. -/
def retEqn (n : N) {τ : S.Srt} (y : Var (U.node n).Qa τ) : Equation U.bimodSig.tilde :=
  ⟨[.inl n], .inr (.inr τ),
    Term.app (S := U.bimodSig.tilde) (.inr (.inr (.inr (.inl ⟨n, τ, y⟩)))) (Term.args1 (U.rowVar n)),
    U.rowTerm n ((U.node n).Qr (Var.map Sum.inr y))⟩

/-- WHERE: `x : n ⊢ t[v ↦ x.ω_v] = t'[v ↦ x.ω_v]` for `((node n).Qf ⊢ t = t') ∈ (node n).Qw`. -/
def whereEqn (n : N) (e : Equation P.sig) (h : e.ctx = (U.node n).Qf) :
    Equation U.bimodSig.tilde :=
  ⟨[.inl n], U.bimodSig.inclRSrt e.srt,
    U.rowTerm n (cast (congrArg (fun Δ => Term P.sig Δ e.srt) h) e.lhs),
    U.rowTerm n (cast (congrArg (fun Δ => Term P.sig Δ e.srt) h) e.rhs)⟩

/-- KEYS: for `k : n ⟶ m` and a FOR variable `v : s` of `node m`,
`x : n ⊢ ω_{m,v}(k(x)) = keys_k(v)[w ↦ x.ω_w]`. -/
def keyEqn {n m : N} (k : n ⟶ m) {s : P.sig.Srt} (v : Var (U.node m).Qf s) :
    Equation U.bimodSig.tilde :=
  ⟨[.inl n], U.bimodSig.inclRSrt s,
    (match s, v with
      | .inl a, v => Term.app (S := U.bimodSig.tilde)
          (.inr (.inr (.inr (.inr (.inr (.inl ⟨m, a, v⟩))))))
          (Term.args1 (Term.app (S := U.bimodSig.tilde) (.inl ⟨n, m, k⟩) (Term.args1 (U.rowVar n))))
      | .inr τ, v => Term.app (S := U.bimodSig.tilde)
          (.inr (.inr (.inr (.inr (.inr (.inr ⟨m, τ, v⟩))))))
          (Term.args1 (Term.app (S := U.bimodSig.tilde) (.inl ⟨n, m, k⟩) (Term.args1 (U.rowVar n))))),
    U.rowTerm n (U.keys k v)⟩

/-- The bimodule equations: RETURN, WHERE and KEYS. -/
def bimodEqns : Set (Equation U.bimodSig.tilde) :=
  {g | (∃ (n : N) (τ : S.Srt) (y : Var (U.node n).Qa τ), g = U.retEqn n y) ∨
    (∃ (n : N), ∃ e ∈ (U.node n).Qw, ∃ h : e.ctx = (U.node n).Qf, g = U.whereEqn n e h) ∨
    ∃ (n m : N) (k : n ⟶ m) (s : P.sig.Srt) (v : Var (U.node m).Qf s), g = U.keyEqn k v}

theorem inclRSrt_inr (s : P.sig.Srt) : ∃ s', U.bimodSig.inclRSrt s = .inr s' := by
  rcases s with a | τ <;> exact ⟨_, rfl⟩

theorem bimodEqns_bimod : ∀ e ∈ U.bimodEqns, U.bimodSig.IsBimodEquation e := by
  rintro g (⟨n, τ, y, rfl⟩ | ⟨n, e, -, h, rfl⟩ | ⟨n, m, k, s, v, rfl⟩)
  · exact ⟨⟨n, rfl⟩, ⟨_, rfl⟩⟩
  · exact ⟨⟨n, rfl⟩, U.inclRSrt_inr e.srt⟩
  · exact ⟨⟨n, rfl⟩, U.inclRSrt_inr s⟩

/-- The bimodule presentation `N : L ⇸ S` of the uber-query (Def 8.38). -/
def bimodPres : BimodPres U.resultSchema P := ⟨U.bimodSig, U.bimodEqns, U.bimodEqns_bimod⟩

/-- **9.8.** The bimodule of the uber-query. -/
noncomputable def bimodule : AlgDB.Bimodule (U.resultSchema.schema ES) (P.schema ES) :=
  U.bimodPres.bimodule ES

/-- **9.8.** `Γ_N : S-Inst → L-Inst`. -/
noncomputable def eval : Instance (P.schema ES) ⥤ Instance (U.resultSchema.schema ES) :=
  (U.bimodule ES).Gamma

/-- The collage arrow `y : n → τ` of `L`, for a return variable `y : τ` of `node n`. -/
def attArrow (n : N) {τ : S.Srt} (y : Var (U.node n).Qa τ) :
    U.resultSchema.sortObj ES (.inl n) ⟶ U.resultSchema.sortObj ES (.inr τ) :=
  (Quotient.functor (homRel (U.resultSchema.Etot ES))).map
    (AlgPresentation.singleTo (Term.app (S := U.resultSchema.sig) (.inr (.inl ⟨n, τ, y⟩))
      (Term.args1 (.var .zero))))

/-- The collage arrow `k : n → m` of `L`, for an edge `k` of the result graph. -/
def edgeArrow {n m : N} (k : n ⟶ m) :
    U.resultSchema.sortObj ES (.inl n) ⟶ U.resultSchema.sortObj ES (.inl m) :=
  ObjectProperty.homMk ((Quotient.functor (homRel U.resultSchema.cat.eqns)).map
    (AlgPresentation.singleTo (Term.app (S := Signature.ofQuiver N) ⟨n, m, k⟩
      (Term.args1 (.var .zero)))))

end E9_9_paper_UQ

/-! ### The paper's uber-query -/

/-- Result entities: `A′` and `A`. -/
inductive E9_9_paper_Node : Type
  | Ap
  | A

/-- The single `Keys` arrow `f : A′ → A`. -/
inductive E9_9_paper_Edge : E9_9_paper_Node → E9_9_paper_Node → Type
  | f : E9_9_paper_Edge .Ap .A

instance : Quiver.{0} E9_9_paper_Node := ⟨E9_9_paper_Edge⟩

/-- **9.9.** The uber-query of the paper: `A′ = QA'`, `A = QA`, `f := keys`
(`FOR e' : Emp WHERE … KEYS f := Emp[e := e', d := e'.wrk] RETURN last := e'.last`
and `FOR e : Emp, d : Dept WHERE … RETURN dept_name, diff`). -/
def E9_9_paper_uber : E9_9_paper_UQ E58 E9_9_paper_Node where
  node
    | .Ap => AlgDB.Paper.E9_9.QA'
    | .A => AlgDB.Paper.E9_9.QA
  keys {n m} k :=
    match n, m, k with
    | _, _, .f => AlgDB.Paper.E9_9.keys

/-- The component query of `A′`. -/
theorem E9_9_paper_uber_Ap : E9_9_paper_uber.node .Ap = AlgDB.Paper.E9_9.QA' := rfl

/-- The component query of `A`. -/
theorem E9_9_paper_uber_A : E9_9_paper_uber.node .A = AlgDB.Paper.E9_9.QA := rfl

/-- The KEYS clause of `f`. -/
theorem E9_9_paper_uber_keys : E9_9_paper_uber.keys (E9_9_paper_Edge.f : E9_9_paper_Node.Ap ⟶ .A) =
    AlgDB.Paper.E9_9.keys := rfl

/-! ### E9_9p helpers: comparison `QA.bimodSig.tilde → uber.bimodSig.tilde` (node `∗ ↦ A`) -/

/-- The comparison of signatures `QA.bimodSig.tilde → uber.bimodSig.tilde` (node `∗ ↦ A`). -/
def E9_9p_PhiSym : (AlgDB.Paper.E9_9.QA.bimodSig).tilde.Sym → (E9_9_paper_uber.bimodSig).tilde.Sym
  | .inl ⟨_, _, e⟩ => nomatch e
  | .inr (.inl e) => .inr (.inl e)
  | .inr (.inr (.inl f)) => .inr (.inr (.inl f))
  | .inr (.inr (.inr (.inl att))) => .inr (.inr (.inr (.inl ⟨.A, att.1, att.2⟩)))
  | .inr (.inr (.inr (.inr (.inl att)))) => .inr (.inr (.inr (.inr (.inl att))))
  | .inr (.inr (.inr (.inr (.inr (.inl ω))))) => .inr (.inr (.inr (.inr (.inr (.inl ⟨.A, ω.1, ω.2⟩)))))
  | .inr (.inr (.inr (.inr (.inr (.inr ω))))) => .inr (.inr (.inr (.inr (.inr (.inr ⟨.A, ω.1, ω.2⟩)))))

/-- sort map -/
def E9_9p_PhiSrt : (AlgDB.Paper.E9_9.QA.bimodSig).tilde.Srt → (E9_9_paper_uber.bimodSig).tilde.Srt
  | .inl _ => .inl .A
  | .inr x => .inr x

def E9_9p_Phi : Signature.Hom (AlgDB.Paper.E9_9.QA.bimodSig).tilde (E9_9_paper_uber.bimodSig).tilde where
  onSrt := E9_9p_PhiSrt
  onSym := E9_9p_PhiSym
  map_dom f := by
    rcases f with ⟨_, _, e⟩ | f | f | f | f | f | f
    · exact nomatch e
    all_goals first | rfl | (show List.map (fun τ => (Sum.inr (Sum.inr τ) : (E9_9_paper_uber.bimodSig).tilde.Srt)) _ = List.map E9_9p_PhiSrt (List.map (fun τ => Sum.inr (Sum.inr τ)) _); generalize TypeSig.dom f = l; induction l with | nil => rfl | cons a l ih => exact congrArg (List.cons _) ih)
  map_cod f := by
    rcases f with ⟨_, _, e⟩ | f | f | f | f | f | f
    · exact nomatch e
    all_goals rfl

/-! ### E9_9p step (a): `Φ` respects equations -/

open AlgDB.Paper.E9_9 in
theorem E9_9p_resp_L (e1 : Equation TypeSig) :
    ((e1.translateK (Signature.Hom.toKHom QA.resultSchema.prof.sig.inclSig)).translateK
        (Signature.Hom.toKHom QA.bimodSig.inclL)).translateK (Signature.Hom.toKHom E9_9p_Phi) =
      (e1.translateK (Signature.Hom.toKHom E9_9_paper_uber.resultSchema.prof.sig.inclSig)).translateK
        (Signature.Hom.toKHom E9_9_paper_uber.bimodSig.inclL) := by
  rw [AlgDB.Syntax.E8_39.E8_39_translateK_comp, AlgDB.Syntax.E8_39.E8_39_translateK_comp,
    AlgDB.Syntax.E8_39.E8_39_translateK_comp, BimodPres.toKHom_comp', BimodPres.toKHom_comp']
  rw [BimodPres.toKHom_comp' E9_9_paper_uber.resultSchema.prof.sig.inclSig
    E9_9_paper_uber.bimodSig.inclL]
  congr 2


theorem E9_9p_homExt {S T : Signature.{0}} (F G : Signature.Hom S T) (h1 : F.onSrt = G.onSrt)
    (h2 : F.onSym = G.onSym) : F = G := by
  cases F; cases G; cases h1; cases h2; rfl

open AlgDB.Paper.E9_9 in
theorem E9_9p_inclR : (QA.bimodSig.inclR ≫ E9_9p_Phi : _ ⟶ E9_9_paper_uber.bimodSig.tilde) =
    E9_9_paper_uber.bimodSig.inclR := by
  refine E9_9p_homExt _ _ ?_ ?_
  · funext s; rcases s with a | τ <;> rfl
  · funext f; rcases f with e | att | f <;> rfl

open AlgDB.Paper.E9_9 in
theorem E9_9p_genTerm {s : E58.sig.Srt} (v : Var QA.Qf s) :
    HEq ((QA.genTerm v).translateV (Signature.Hom.toKHom E9_9p_Phi))
      (E9_9_paper_uber.genTerm .A v) := by
  rcases s with a | τ
  · refine heq_of_eq ?_
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ x => cases x
  · refine heq_of_eq ?_
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ x => cases x

theorem E9_9p_translate_congr {S T : Signature.{0}} (F G : KHom S T) (h : F = G)
    {Γ : Ctx S} {Δ : Ctx T} (ρ1 : ∀ ⦃s : S.Srt⦄, Var Γ s → Term T Δ (F.onSrt s))
    (ρ2 : ∀ ⦃s : S.Srt⦄, Var Γ s → Term T Δ (G.onSrt s))
    (hρ : ∀ (s : S.Srt) (y : Var Γ s), HEq (ρ1 y) (ρ2 y)) {s : S.Srt} (t : Term S Γ s) :
    HEq (t.translate F ρ1) (t.translate G ρ2) := by
  subst h
  have h2 : @ρ1 = @ρ2 := by funext s y; exact eq_of_heq (hρ s y)
  subst h2; exact HEq.rfl

open AlgDB.Paper.E9_9 in
theorem E9_9p_rowTerm {s : E58.sig.Srt} (t : Term E58.sig QA.Qf s) :
    HEq ((QA.rowTerm t).translateV (Signature.Hom.toKHom E9_9p_Phi))
      (E9_9_paper_uber.rowTerm .A t) := by
  unfold Query.rowTerm E9_9_paper_UQ.rowTerm Term.translateV
  refine (heq_of_eq (KHom.translate_translate _ _ _ _ _)).trans ?_
  refine E9_9p_translate_congr _ _ ?_ _ _ (fun s y => E9_9p_genTerm y) t
  rw [BimodPres.toKHom_comp', E9_9p_inclR]

open AlgDB.Paper.E9_9 in
theorem E9_9p_resp_R (e1 : Equation E58.sig) :
    ((e1.translateK (Signature.Hom.toKHom QA.bimodSig.inclR)).translateK
        (Signature.Hom.toKHom E9_9p_Phi)) =
      e1.translateK (Signature.Hom.toKHom E9_9_paper_uber.bimodSig.inclR) := by
  rw [AlgDB.Syntax.E8_39.E8_39_translateK_comp, BimodPres.toKHom_comp', E9_9p_inclR]

open AlgDB.Paper.E9_9 in
theorem E9_9p_ret {τ : TypeSig.Srt} (y : Var QA.Qa τ) :
    (QA.retEqn y).translateK (Signature.Hom.toKHom E9_9p_Phi) =
      E9_9_paper_uber.retEqn .A y := by
  have h1 := E9_9p_rowTerm (QA.Qr (Var.map Sum.inr y))
  unfold Equation.translateK
  congr 1
  · refine eq_of_heq ?_
    refine HEq.trans (heq_of_eq ?_) HEq.rfl
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ x => cases x
  · exact eq_of_heq h1

open AlgDB.Paper.E9_9 in
theorem E9_9p_where (c : Ctx E58.sig) (s : E58.sig.Srt) (l r : Term E58.sig c s) (h : c = QA.Qf) :
    (QA.whereEqn ⟨c, s, l, r⟩ h).translateK (Signature.Hom.toKHom E9_9p_Phi) =
      E9_9_paper_uber.whereEqn .A ⟨c, s, l, r⟩ h := by
  subst h
  have h1 := E9_9p_rowTerm l
  have h2 := E9_9p_rowTerm r
  rcases s with a | τ
  · exact congrArg₂ (fun x y => (⟨_, _, x, y⟩ : Equation _)) (eq_of_heq h1) (eq_of_heq h2)
  · exact congrArg₂ (fun x y => (⟨_, _, x, y⟩ : Equation _)) (eq_of_heq h1) (eq_of_heq h2)

/-- `Provable` transport along an equality of equations. -/
theorem E9_9p_prov_of_eq {T : Signature.{0}} {E : Set (Equation T)} {q q' : Equation T}
    (h : q = q') (hq : q' ∈ E) : Provable E q.lhs q.rhs := by
  subst h; exact Provable.ax q hq

open AlgDB.Paper.E9_9 in
theorem E9_9p_resp (ES : Set (Equation TypeSig)) :
    (Signature.Hom.toKHom E9_9p_Phi).Resp (QA.bimodPres.Etot ES)
      (E9_9_paper_uber.bimodPres.Etot ES) := by
  rintro q ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | hq)
  · rcases he0 with (⟨e1, h1, rfl⟩ | ⟨e1, h1, rfl⟩) | ⟨e1, h1, rfl⟩
    · exact h1.elim
    · refine E9_9p_prov_of_eq (q := ((e1.translateK (Signature.Hom.toKHom QA.resultSchema.prof.sig.inclSig)).translateK
        (Signature.Hom.toKHom QA.bimodSig.inclL)).translateK (Signature.Hom.toKHom E9_9p_Phi))
        (E9_9p_resp_L e1) ?_
      exact Or.inl (Or.inl ⟨_, Or.inl (Or.inr ⟨e1, h1, rfl⟩), rfl⟩)
  · refine E9_9p_prov_of_eq (q := (e0.translateK (Signature.Hom.toKHom QA.bimodSig.inclR)).translateK
        (Signature.Hom.toKHom E9_9p_Phi)) (E9_9p_resp_R e0) ?_
    exact Or.inl (Or.inr ⟨e0, he0, rfl⟩)
  · rcases hq with ⟨τ, y, rfl⟩ | ⟨e, he, h, rfl⟩
    · refine E9_9p_prov_of_eq (q := (QA.retEqn y).translateK (Signature.Hom.toKHom E9_9p_Phi))
        (E9_9p_ret y) ?_
      exact Or.inr (Or.inl ⟨.A, τ, y, rfl⟩)
    · obtain ⟨c, s, l, r⟩ := e
      refine E9_9p_prov_of_eq (q := (QA.whereEqn ⟨c, s, l, r⟩ h).translateK (Signature.Hom.toKHom E9_9p_Phi))
        (E9_9p_where c s l r h) ?_
      exact Or.inr (Or.inr (Or.inl ⟨.A, _, he, h, rfl⟩))

/-! ### E9_9p step (b): `Φ` is full and faithful on contexts (conservativity) -/

open AlgDB.Paper.E9_9 in
/-- sort splitting of `uber.bimodSig.tilde` along `Φ`; the extra sort is `Ap`. -/
def E9_9p_sp : (E9_9_paper_uber.bimodSig).tilde.Srt ≃ (QA.bimodSig).tilde.Srt ⊕ Unit where
  toFun
    | .inl .A => .inl (.inl ResNode.star)
    | .inl .Ap => .inr ()
    | .inr x => .inl (.inr x)
  invFun
    | .inl (.inl _) => .inl .A
    | .inr _ => .inl .Ap
    | .inl (.inr x) => .inr x
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

theorem E9_9p_hsp : ∀ s, E9_9p_sp (E9_9p_Phi.onSrt s) = Sum.inl s := by
  rintro (_ | _) <;> rfl

open AlgDB.Paper.E9_9 in
theorem E9_9p_hsym : Function.Injective E9_9p_Phi.onSym := by
  intro a b h
  rcases a with ⟨_, _, e⟩ | a | a | a | a | a | a <;>
  rcases b with ⟨_, _, e'⟩ | b | b | b | b | b | b <;>
  first | exact PEmpty.elim e | exact PEmpty.elim e' |
    (simp only [E9_9p_Phi, E9_9p_PhiSym] at h; first | (cases h <;> rfl) | (rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases h; rfl))

open AlgDB.Paper.E9_9 in
theorem E9_9p_hleft : ∀ f : (E9_9_paper_uber.bimodSig).tilde.Sym, (∀ g, E9_9p_Phi.onSym g ≠ f) →
    ∃ (n : Unit) (_ : Var ((E9_9_paper_uber.bimodSig).tilde.dom f) (E9_9p_sp.symm (Sum.inr n))), True := by
  intro f hf
  rcases f with ⟨n, m, k⟩ | e | f | ⟨n, τ, y⟩ | att | ⟨n, a, v⟩ | ⟨n, τ, v⟩
  · cases k; exact ⟨(), Var.zero, trivial⟩
  · exact absurd rfl (hf (.inr (.inl e)))
  · exact absurd rfl (hf (.inr (.inr (.inl f))))
  · cases n
    · exact ⟨(), Var.zero, trivial⟩
    · exact absurd rfl (hf (.inr (.inr (.inr (.inl ⟨τ, y⟩)))))
  · exact absurd rfl (hf (.inr (.inr (.inr (.inr (.inl att))))))
  · cases n
    · exact ⟨(), Var.zero, trivial⟩
    · exact absurd rfl (hf (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, v⟩)))))))
  · cases n
    · exact ⟨(), Var.zero, trivial⟩
    · exact absurd rfl (hf (.inr (.inr (.inr (.inr (.inr (.inr ⟨τ, v⟩)))))))

open AlgDB.Paper.E9_9 in
noncomputable def E9_9p_zop (Q : (QA.bimodSig).tilde.Srt → Type)
    (f : (E9_9_paper_uber.bimodSig).tilde.Sym) (hf : ∀ g, E9_9p_Phi.onSym g ≠ f)
    (ρ : Env (conservMix E9_9p_sp Q (fun _ : Unit => PEmpty)) ((E9_9_paper_uber.bimodSig).tilde.dom f)) :
    conservMix E9_9p_sp Q (fun _ : Unit => PEmpty) ((E9_9_paper_uber.bimodSig).tilde.cod f) := by
  rcases f with ⟨n, m, k⟩ | e | f | ⟨n, τ, y⟩ | att | ⟨n, a, v⟩ | ⟨n, τ, v⟩
  · cases k; exact (ρ (Var.zero) : PEmpty).elim
  · exact absurd rfl (hf (.inr (.inl e)))
  · exact absurd rfl (hf (.inr (.inr (.inl f))))
  · cases n
    · exact (ρ (Var.zero) : PEmpty).elim
    · exact absurd rfl (hf (.inr (.inr (.inr (.inl ⟨τ, y⟩)))))
  · exact absurd rfl (hf (.inr (.inr (.inr (.inr (.inl att))))))
  · cases n
    · exact (ρ (Var.zero) : PEmpty).elim
    · exact absurd rfl (hf (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, v⟩)))))))
  · cases n
    · exact (ρ (Var.zero) : PEmpty).elim
    · exact absurd rfl (hf (.inr (.inr (.inr (.inr (.inr (.inr ⟨τ, v⟩)))))))

open AlgDB.Paper.E9_9 in
theorem E9_9p_pure (Γ : Ctx (QA.bimodSig).tilde) (s : (QA.bimodSig).tilde.Srt)
    (t : Term (E9_9_paper_uber.bimodSig).tilde (Γ.map E9_9p_Phi.onSrt) (E9_9p_Phi.onSrt s)) :
    ∃ u : Term (QA.bimodSig).tilde Γ s, u.translateV (Signature.Hom.toKHom E9_9p_Phi) = t :=
  (pure_general E9_9p_Phi E9_9p_sp E9_9p_hsp E9_9p_hleft t s rfl).imp fun _ h => eq_of_heq h

open AlgDB.Paper.E9_9 in
theorem E9_9p_good (ES : Set (Equation TypeSig)) :
    ∀ q ∈ E9_9_paper_uber.bimodPres.Etot ES,
      (∃ n, E9_9p_sp q.srt = Sum.inr n ∧ Subsingleton ((fun _ : Unit => PEmpty) n)) ∨
      (∃ (n : Unit) (_ : Var q.ctx (E9_9p_sp.symm (Sum.inr n))), IsEmpty ((fun _ : Unit => PEmpty) n)) ∨
      ∃ e0 ∈ QA.bimodPres.Etot ES, q = e0.translateK (Signature.Hom.toKHom E9_9p_Phi) := by
  rintro q ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | hq)
  · rcases he0 with (⟨e1, h1, rfl⟩ | ⟨e1, h1, rfl⟩) | ⟨e1, h1, rfl⟩
    · exact h1.elim
    · exact Or.inr (Or.inr ⟨_, Or.inl (Or.inl ⟨_, Or.inl (Or.inr ⟨e1, h1, rfl⟩), rfl⟩),
        (E9_9p_resp_L e1).symm⟩)
  · exact Or.inr (Or.inr ⟨_, Or.inl (Or.inr ⟨e0, he0, rfl⟩), (E9_9p_resp_R e0).symm⟩)
  · rcases hq with ⟨n, τ, y, rfl⟩ | ⟨n, e, he, h, rfl⟩ | ⟨n, m, k, s, v, rfl⟩
    · cases n
      · exact Or.inr (Or.inl ⟨(), Var.zero, inferInstance⟩)
      · exact Or.inr (Or.inr ⟨_, Or.inr (Or.inl ⟨τ, y, rfl⟩), (E9_9p_ret y).symm⟩)
    · obtain ⟨c, s, l, r⟩ := e
      cases n
      · exact Or.inr (Or.inl ⟨(), Var.zero, inferInstance⟩)
      · exact Or.inr (Or.inr ⟨_, Or.inr (Or.inr ⟨_, he, h, rfl⟩), (E9_9p_where c s l r h).symm⟩)
    · cases k
      exact Or.inr (Or.inl ⟨(), Var.zero, inferInstance⟩)

open AlgDB.Paper.E9_9 in
theorem E9_9p_FF (ES : Set (Equation TypeSig)) :
    (CxtE.mapK (Signature.Hom.toKHom E9_9p_Phi) (E9_9p_resp ES)).Full ∧
      (CxtE.mapK (Signature.Hom.toKHom E9_9p_Phi) (E9_9p_resp ES)).Faithful :=
  conservative_mapK_fullyFaithful E9_9p_Phi (E9_9p_resp ES) E9_9p_sp E9_9p_hsp E9_9p_hsym
    (fun _ : Unit => PEmpty) E9_9p_zop E9_9p_pure (E9_9p_good ES)


/-! ### Step (d): instance iso from a fully faithful comparison -/

section Miso

variable {S : Signature.{0}} (ES : Set (Equation S))

theorem E9_9p_coyIso {K C D : Type*} [Category K] [Category C] [Category D]
    (F : C ⥤ D) (ff : F.FullyFaithful) (G1 : K ⥤ C) (G2 : K ⥤ D) (hG : G1 ⋙ F = G2)
    (a : C) (b : D) (hab : F.obj a = b) :
    ∃ e : G1 ⋙ coyoneda.obj (op a) ≅ G2 ⋙ coyoneda.obj (op b),
      ∀ (X : K) (g : a ⟶ G1.obj X),
        (e.hom.app X) g = eqToHom hab.symm ≫ F.map g ≫ eqToHom (Functor.congr_obj hG X) := by
  subst hG; subst hab
  refine ⟨NatIso.ofComponents (fun X => (ff.homEquiv (X := a) (Y := G1.obj X)).toIso) ?_, ?_⟩
  · intro X Y f
    ext g
    simp
  · intro X g
    simp

theorem E9_9p_Miso {P1 P2 P' : SchemaPres S} (B1 : BimodPres P1 P') (B2 : BimodPres P2 P')
    (F : CxtE (B1.Etot ES) ⥤ CxtE (B2.Etot ES)) (ff : F.FullyFaithful)
    (hR : (P'.collageIncl ES ⋙ B1.ιR ES) ⋙ F = P'.collageIncl ES ⋙ B2.ιR ES)
    (r1 : (P1.schema ES).Collageᵒᵖ) (r2 : (P2.schema ES).Collageᵒᵖ)
    (hL : F.obj ((B1.ιL ES).obj ((P1.collageIncl ES).obj r1.unop)) =
      (B2.ιL ES).obj ((P2.collageIncl ES).obj r2.unop)) :
    ∃ e : (B1.M ES).obj r1 ≅ (B2.M ES).obj r2,
      ∀ (X : (P'.schema ES).Collage)
        (g : (B1.ιL ES).obj ((P1.collageIncl ES).obj r1.unop) ⟶
          (B1.ιR ES).obj ((P'.collageIncl ES).obj X)),
        e.hom.hom.app X g = eqToHom hL.symm ≫ F.map g ≫
          eqToHom (Functor.congr_obj hR X) := by
  obtain ⟨e, he⟩ := E9_9p_coyIso F ff (P'.collageIncl ES ⋙ B1.ιR ES) (P'.collageIncl ES ⋙ B2.ιR ES)
    hR _ _ hL
  refine ⟨ObjectProperty.isoMk _ e, fun X g => ?_⟩
  exact he X g

theorem E9_9p_iotaR_comp {P1 P2 P' : SchemaPres S} (B1 : BimodPres P1 P') (B2 : BimodPres P2 P')
    (Φ : Signature.Hom B1.sig.tilde B2.sig.tilde)
    (hres : (Signature.Hom.toKHom Φ).Resp (B1.Etot ES) (B2.Etot ES))
    (hI : B1.sig.inclR ≫ Φ = B2.sig.inclR) :
    B1.ιR ES ⋙ CxtE.mapK (Signature.Hom.toKHom Φ) hres = B2.ιR ES := by
  let X2 : APr.{0} := ⟨P'.sig, P'.Etot ES⟩
  let C1 : APr.{0} := ⟨B1.sig.tilde, B1.Etot ES⟩
  let C2 : APr.{0} := ⟨B2.sig.tilde, B2.Etot ES⟩
  let g1 : X2 ⟶ C1 := ⟨_, B1.respects_R ES⟩
  let g2 : X2 ⟶ C2 := ⟨_, B2.respects_R ES⟩
  let h : C1 ⟶ C2 := ⟨_, hres⟩
  have e : g1 ≫ h = g2 := by
    refine PresHom.ext ?_
    show (Signature.Hom.toKHom B1.sig.inclR).comp (Signature.Hom.toKHom Φ) =
      Signature.Hom.toKHom B2.sig.inclR
    rw [BimodPres.toKHom_comp', hI]
  exact (cxtMap_comp g1 h).symm.trans (congrArg cxtMap e)

end Miso

theorem E9_9p_eq3 {C : Type*} [Category C] {a c d e : C} (h1 : a = a) (X : a ⟶ c) (h2 : c = d)
    (h3 : d = e) (h4 : c = e) :
    eqToHom h1 ≫ ((X ≫ eqToHom h2) ≫ eqToHom h3) = X ≫ eqToHom h4 := by
  simp

open AlgDB.Paper.E9_9 AlgDB.Bimodule in
theorem E9_9p_A_iso (ES : Set (Equation TypeSig)) :
    ∃ e : (QA.bimodule ES).M.obj (op (QA.resultSchema.sortObj ES (.inl ResNode.star))) ≅
        (E9_9_paper_uber.bimodule ES).M.obj (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A))),
      ∀ (τ : TypeSig.Srt) (y : Var QA.Qa τ),
        e.hom.hom.app (E58.sortObj ES (.inr τ))
          (MrElt (QA.bimodule ES) (QA.resultSchema.entObj ResNode.star)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (QA.attArrow ES y)) =
        MrElt (E9_9_paper_uber.bimodule ES) (E9_9_paper_uber.resultSchema.entObj .A)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (E9_9_paper_uber.attArrow ES .A y) := by
  haveI := (E9_9p_FF ES).1
  haveI := (E9_9p_FF ES).2
  have hR := E9_9p_iotaR_comp ES QA.bimodPres E9_9_paper_uber.bimodPres E9_9p_Phi (E9_9p_resp ES) E9_9p_inclR
  obtain ⟨e, he⟩ := E9_9p_Miso ES QA.bimodPres E9_9_paper_uber.bimodPres
    (CxtE.mapK (Signature.Hom.toKHom E9_9p_Phi) (E9_9p_resp ES))
    (Functor.FullyFaithful.ofFullyFaithful (CxtE.mapK (Signature.Hom.toKHom E9_9p_Phi) (E9_9p_resp ES)))
    (congrArg (fun K => E58.collageIncl ES ⋙ K) hR)
    (op (QA.resultSchema.sortObj ES (.inl ResNode.star)))
    (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A))) rfl
  refine ⟨e, fun τ y => ?_⟩
  erw [he]
  erw [AlgDB.Syntax.E8_39.E8_39_MrElt QA.bimodPres ES, AlgDB.Syntax.E8_39.E8_39_MrElt E9_9_paper_uber.bimodPres ES]
  have key : (CxtE.mapK (Signature.Hom.toKHom E9_9p_Phi) (E9_9p_resp ES)).map
      ((BimodPres.ιL ES QA.bimodPres).map ((SchemaPres.collageIncl ES QA.resultSchema).map (QA.attArrow ES y))) =
      (BimodPres.ιL ES E9_9_paper_uber.bimodPres).map
        ((SchemaPres.collageIncl ES E9_9_paper_uber.resultSchema).map
          (E9_9_paper_uber.attArrow ES E9_9_paper_Node.A y)) := by
    have h : CtxHom.translate (Signature.Hom.toKHom E9_9p_Phi)
      (CtxHom.translate (Signature.Hom.toKHom QA.bimodSig.inclL) (AlgPresentation.singleTo
        (Term.app (S := QA.resultSchema.sig) (.inr (.inl ⟨τ, y⟩)) (Term.args1 (.var .zero)) :
          Term QA.resultSchema.sig [.inl ResNode.star] (.inr τ)))) =
      CtxHom.translate (Signature.Hom.toKHom E9_9_paper_uber.bimodSig.inclL)
        (AlgPresentation.singleTo
        (Term.app (S := E9_9_paper_uber.resultSchema.sig) (.inr (.inl ⟨.A, τ, y⟩)) (Term.args1 (.var .zero)) :
          Term E9_9_paper_uber.resultSchema.sig [.inl .A] (.inr τ))) := by
      funext s x
      cases x with
      | zero =>
        show Term.app _ _ = Term.app _ _
        congr 1
        funext s x
        cases x with
        | zero => rfl
        | succ x => cases x
      | succ z => exact nomatch z
    exact congrArg (fun m => (Quotient.functor (homRel (E9_9_paper_uber.bimodPres.Etot ES))).map m) h
  erw [Functor.map_comp, key, eqToHom_map]
  exact E9_9p_eq3 _ _ _ _ _

open AlgDB.Paper.E9_9 AlgDB.Bimodule in
theorem E9_9p_A_frozen (ES : Set (Equation TypeSig)) :
    ∃ e : (E9_9_paper_uber.bimodule ES).M.obj
        (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A))) ≅ QA.frozenInst ES,
      ∀ (τ : TypeSig.Srt) (y : Var QA.Qa τ),
        e.hom.hom.app (E58.sortObj ES (.inr τ))
          (MrElt (E9_9_paper_uber.bimodule ES) (E9_9_paper_uber.resultSchema.entObj .A)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (E9_9_paper_uber.attArrow ES .A y)) =
        QA.retElt ES y := by
  obtain ⟨e1, h1⟩ := E9_9p_A_iso ES
  obtain ⟨e2, h2⟩ := QA.bimodule_obj_star ES
  refine ⟨e1.symm ≪≫ e2, fun τ y => ?_⟩
  rw [← h2 τ y, ← h1 τ y]
  have hh := congr_arg (fun m => m.hom) e1.hom_inv_id
  have hx := congr_fun (congr_arg (fun n => n.app (E58.sortObj ES (.inr τ))) hh)
    (MrElt (QA.bimodule ES) (QA.resultSchema.entObj ResNode.star)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (QA.attArrow ES y))
  exact congr_arg (fun z => e2.hom.hom.app (E58.sortObj ES (.inr τ)) z) hx
section E9_9p_psi_sec
open CategoryTheory Opposite AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.TypeSide
  AlgDB.Paper.E9_3 AlgDB.Paper.E6_17_paper AlgDB.Paper.E9_9

abbrev E9_9p_TU := E9_9_paper_uber.bimodSig.tilde
abbrev E9_9p_TQ' := QA'.bimodSig.tilde

def E9_9p_psiSrt : E9_9p_TU.Srt → E9_9p_TQ'.Srt
  | .inl _ => .inl ResNode.star
  | .inr x => .inr x

theorem E9_9p_dom3 (l : List TypeSig.Srt) :
    (l.map (fun τ => (Sum.inr (Sum.inr τ) : E9_9p_TU.Srt))).map E9_9p_psiSrt =
      l.map (fun τ => (Sum.inr (Sum.inr τ) : E9_9p_TQ'.Srt)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons _) ih

def E9_9p_castV (f : TypeSig.Sym) (s : E9_9p_TQ'.Srt)
    (x : Var (E9_9p_TQ'.dom (Sum.inr (Sum.inr (Sum.inl f)))) s) :
    Var ((E9_9p_TU.dom (Sum.inr (Sum.inr (Sum.inl f)))).map E9_9p_psiSrt) s :=
  cast (congrArg (fun l => Var l s) (E9_9p_dom3 (TypeSig.dom f)).symm) x

def E9_9p_psiSym : (g : E9_9p_TU.Sym) →
    Term E9_9p_TQ' ((E9_9p_TU.dom g).map E9_9p_psiSrt) (E9_9p_psiSrt (E9_9p_TU.cod g))
  | .inl ⟨_, _, .f⟩ => .var .zero
  | .inr (.inl e) => Term.app (S := E9_9p_TQ') (.inr (.inl e)) (fun _ x => .var x)
  | .inr (.inr (.inl f)) => Term.app (S := E9_9p_TQ') (.inr (.inr (.inl f)))
      (fun s x => .var (E9_9p_castV f s x))
  | .inr (.inr (.inr (.inl ⟨.Ap, τ, y⟩))) =>
      Term.app (S := E9_9p_TQ') (.inr (.inr (.inr (.inl ⟨τ, y⟩)))) (fun _ x => .var x)
  | .inr (.inr (.inr (.inl ⟨.A, τ, y⟩))) =>
      QA'.rowTerm ((QA.Qr (Var.map Sum.inr y)).subst keys)
  | .inr (.inr (.inr (.inr (.inl att)))) => Term.app (S := E9_9p_TQ') (.inr (.inr (.inr (.inr (.inl att))))) (fun _ x => .var x)
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨.Ap, a, v⟩))))) =>
      Term.app (S := E9_9p_TQ') (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, v⟩)))))) (fun _ x => .var x)
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨.A, a, v⟩))))) => QA'.rowTerm (keys v)
  | .inr (.inr (.inr (.inr (.inr (.inr ⟨.Ap, τ, v⟩))))) =>
      Term.app (S := E9_9p_TQ') (.inr (.inr (.inr (.inr (.inr (.inr ⟨τ, v⟩)))))) (fun _ x => .var x)
  | .inr (.inr (.inr (.inr (.inr (.inr ⟨.A, τ, v⟩))))) => QA'.rowTerm (keys v)
/-! ### E9_9p helpers: comparison `QA'.bimodSig.tilde → uber.bimodSig.tilde` (node `∗ ↦ A`) -/

/-- The comparison of signatures `QA'.bimodSig.tilde → uber.bimodSig.tilde` (node `∗ ↦ A`). -/
def E9_9q_PhiSym : (AlgDB.Paper.E9_9.QA'.bimodSig).tilde.Sym → (E9_9_paper_uber.bimodSig).tilde.Sym
  | .inl ⟨_, _, e⟩ => nomatch e
  | .inr (.inl e) => .inr (.inl e)
  | .inr (.inr (.inl f)) => .inr (.inr (.inl f))
  | .inr (.inr (.inr (.inl att))) => .inr (.inr (.inr (.inl ⟨.Ap, att.1, att.2⟩)))
  | .inr (.inr (.inr (.inr (.inl att)))) => .inr (.inr (.inr (.inr (.inl att))))
  | .inr (.inr (.inr (.inr (.inr (.inl ω))))) => .inr (.inr (.inr (.inr (.inr (.inl ⟨.Ap, ω.1, ω.2⟩)))))
  | .inr (.inr (.inr (.inr (.inr (.inr ω))))) => .inr (.inr (.inr (.inr (.inr (.inr ⟨.Ap, ω.1, ω.2⟩)))))

/-- sort map -/
def E9_9q_PhiSrt : (AlgDB.Paper.E9_9.QA'.bimodSig).tilde.Srt → (E9_9_paper_uber.bimodSig).tilde.Srt
  | .inl _ => .inl .Ap
  | .inr x => .inr x

def E9_9q_Phi : Signature.Hom (AlgDB.Paper.E9_9.QA'.bimodSig).tilde (E9_9_paper_uber.bimodSig).tilde where
  onSrt := E9_9q_PhiSrt
  onSym := E9_9q_PhiSym
  map_dom f := by
    rcases f with ⟨_, _, e⟩ | f | f | f | f | f | f
    · exact nomatch e
    all_goals first | rfl | (show List.map (fun τ => (Sum.inr (Sum.inr τ) : (E9_9_paper_uber.bimodSig).tilde.Srt)) _ = List.map E9_9q_PhiSrt (List.map (fun τ => Sum.inr (Sum.inr τ)) _); generalize TypeSig.dom f = l; induction l with | nil => rfl | cons a l ih => exact congrArg (List.cons _) ih)
  map_cod f := by
    rcases f with ⟨_, _, e⟩ | f | f | f | f | f | f
    · exact nomatch e
    all_goals rfl

/-! ### E9_9p step (a): `Φ` respects equations -/

open AlgDB.Paper.E9_9 in
theorem E9_9q_resp_L (e1 : Equation TypeSig) :
    ((e1.translateK (Signature.Hom.toKHom QA'.resultSchema.prof.sig.inclSig)).translateK
        (Signature.Hom.toKHom QA'.bimodSig.inclL)).translateK (Signature.Hom.toKHom E9_9q_Phi) =
      (e1.translateK (Signature.Hom.toKHom E9_9_paper_uber.resultSchema.prof.sig.inclSig)).translateK
        (Signature.Hom.toKHom E9_9_paper_uber.bimodSig.inclL) := by
  rw [AlgDB.Syntax.E8_39.E8_39_translateK_comp, AlgDB.Syntax.E8_39.E8_39_translateK_comp,
    AlgDB.Syntax.E8_39.E8_39_translateK_comp, BimodPres.toKHom_comp', BimodPres.toKHom_comp']
  rw [BimodPres.toKHom_comp' E9_9_paper_uber.resultSchema.prof.sig.inclSig
    E9_9_paper_uber.bimodSig.inclL]
  congr 2


open AlgDB.Paper.E9_9 in
theorem E9_9q_inclR : (QA'.bimodSig.inclR ≫ E9_9q_Phi : _ ⟶ E9_9_paper_uber.bimodSig.tilde) =
    E9_9_paper_uber.bimodSig.inclR := by
  refine E9_9p_homExt _ _ ?_ ?_
  · funext s; rcases s with a | τ <;> rfl
  · funext f; rcases f with e | att | f <;> rfl

open AlgDB.Paper.E9_9 in
theorem E9_9q_genTerm {s : E58.sig.Srt} (v : Var QA'.Qf s) :
    HEq ((QA'.genTerm v).translateV (Signature.Hom.toKHom E9_9q_Phi))
      (E9_9_paper_uber.genTerm .Ap v) := by
  rcases s with a | τ
  · refine heq_of_eq ?_
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ x => cases x
  · refine heq_of_eq ?_
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ x => cases x

open AlgDB.Paper.E9_9 in
theorem E9_9q_rowTerm {s : E58.sig.Srt} (t : Term E58.sig QA'.Qf s) :
    HEq ((QA'.rowTerm t).translateV (Signature.Hom.toKHom E9_9q_Phi))
      (E9_9_paper_uber.rowTerm .Ap t) := by
  unfold Query.rowTerm E9_9_paper_UQ.rowTerm Term.translateV
  refine (heq_of_eq (KHom.translate_translate _ _ _ _ _)).trans ?_
  refine E9_9p_translate_congr _ _ ?_ _ _ (fun s y => E9_9q_genTerm y) t
  rw [BimodPres.toKHom_comp', E9_9q_inclR]

open AlgDB.Paper.E9_9 in
theorem E9_9q_resp_R (e1 : Equation E58.sig) :
    ((e1.translateK (Signature.Hom.toKHom QA'.bimodSig.inclR)).translateK
        (Signature.Hom.toKHom E9_9q_Phi)) =
      e1.translateK (Signature.Hom.toKHom E9_9_paper_uber.bimodSig.inclR) := by
  rw [AlgDB.Syntax.E8_39.E8_39_translateK_comp, BimodPres.toKHom_comp', E9_9q_inclR]

open AlgDB.Paper.E9_9 in
theorem E9_9q_ret {τ : TypeSig.Srt} (y : Var QA'.Qa τ) :
    (QA'.retEqn y).translateK (Signature.Hom.toKHom E9_9q_Phi) =
      E9_9_paper_uber.retEqn .Ap y := by
  have h1 := E9_9q_rowTerm (QA'.Qr (Var.map Sum.inr y))
  unfold Equation.translateK
  congr 1
  · refine eq_of_heq ?_
    refine HEq.trans (heq_of_eq ?_) HEq.rfl
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ x => cases x
  · exact eq_of_heq h1

open AlgDB.Paper.E9_9 in
theorem E9_9q_where (c : Ctx E58.sig) (s : E58.sig.Srt) (l r : Term E58.sig c s) (h : c = QA'.Qf) :
    (QA'.whereEqn ⟨c, s, l, r⟩ h).translateK (Signature.Hom.toKHom E9_9q_Phi) =
      E9_9_paper_uber.whereEqn .Ap ⟨c, s, l, r⟩ h := by
  subst h
  have h1 := E9_9q_rowTerm l
  have h2 := E9_9q_rowTerm r
  rcases s with a | τ
  · exact congrArg₂ (fun x y => (⟨_, _, x, y⟩ : Equation _)) (eq_of_heq h1) (eq_of_heq h2)
  · exact congrArg₂ (fun x y => (⟨_, _, x, y⟩ : Equation _)) (eq_of_heq h1) (eq_of_heq h2)

open AlgDB.Paper.E9_9 in
theorem E9_9q_resp (ES : Set (Equation TypeSig)) :
    (Signature.Hom.toKHom E9_9q_Phi).Resp (QA'.bimodPres.Etot ES)
      (E9_9_paper_uber.bimodPres.Etot ES) := by
  rintro q ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | hq)
  · rcases he0 with (⟨e1, h1, rfl⟩ | ⟨e1, h1, rfl⟩) | ⟨e1, h1, rfl⟩
    · exact h1.elim
    · refine E9_9p_prov_of_eq (q := ((e1.translateK (Signature.Hom.toKHom QA'.resultSchema.prof.sig.inclSig)).translateK
        (Signature.Hom.toKHom QA'.bimodSig.inclL)).translateK (Signature.Hom.toKHom E9_9q_Phi))
        (E9_9q_resp_L e1) ?_
      exact Or.inl (Or.inl ⟨_, Or.inl (Or.inr ⟨e1, h1, rfl⟩), rfl⟩)
  · refine E9_9p_prov_of_eq (q := (e0.translateK (Signature.Hom.toKHom QA'.bimodSig.inclR)).translateK
        (Signature.Hom.toKHom E9_9q_Phi)) (E9_9q_resp_R e0) ?_
    exact Or.inl (Or.inr ⟨e0, he0, rfl⟩)
  · rcases hq with ⟨τ, y, rfl⟩ | ⟨e, he, h, rfl⟩
    · refine E9_9p_prov_of_eq (q := (QA'.retEqn y).translateK (Signature.Hom.toKHom E9_9q_Phi))
        (E9_9q_ret y) ?_
      exact Or.inr (Or.inl ⟨.Ap, τ, y, rfl⟩)
    · obtain ⟨c, s, l, r⟩ := e
      refine E9_9p_prov_of_eq (q := (QA'.whereEqn ⟨c, s, l, r⟩ h).translateK (Signature.Hom.toKHom E9_9q_Phi))
        (E9_9q_where c s l r h) ?_
      exact Or.inr (Or.inr (Or.inl ⟨.Ap, _, he, h, rfl⟩))


def E9_9p_psi : KHom E9_9p_TU E9_9p_TQ' := ⟨E9_9p_psiSrt, E9_9p_psiSym⟩

theorem E9_9p_KHom_ext {S T : Signature.{0}} (F G : KHom S T) (hs : F.onSrt = G.onSrt)
    (hy : ∀ f, HEq (F.onSym f) (G.onSym f)) : F = G := by
  cases F; cases G; cases hs
  congr; funext f; exact eq_of_heq (hy f)

theorem E9_9p_app_heq {T : Signature.{0}} {Γ1 Γ2 : Ctx T} (hΓ : Γ1 = Γ2) (g : T.Sym)
    (a1 : ∀ ⦃s⦄, Var (T.dom g) s → Term T Γ1 s) (a2 : ∀ ⦃s⦄, Var (T.dom g) s → Term T Γ2 s)
    (h : ∀ s (y : Var (T.dom g) s), HEq (a1 y) (a2 y)) :
    HEq (Term.app g a1) (Term.app g a2) := by
  subst hΓ; congr 1; funext s y; exact eq_of_heq (h s y)

def E9_9p_idx {α : Type} : {l : List α} → {s : α} → Var l s → Nat
  | _, _, .zero => 0
  | _, _, .succ x => E9_9p_idx x + 1

theorem E9_9p_heq_of_idx {α : Type} : ∀ {l1 l2 : List α} {s1 s2 : α} (a : Var l1 s1) (b : Var l2 s2),
    l1 = l2 → s1 = s2 → E9_9p_idx a = E9_9p_idx b → HEq a b := by
  intro l1 l2 s1 s2 a b hl hs hi
  subst hl hs
  induction l1 with
  | nil => cases a
  | cons c l ih =>
    cases a with
    | zero => cases b with
      | zero => rfl
      | succ b => simp [E9_9p_idx] at hi
    | succ a => cases b with
      | zero => simp [E9_9p_idx] at hi
      | succ b => 
        have := ih a b (by simpa [E9_9p_idx] using hi)
        rw [eq_of_heq this]

theorem E9_9p_idx_cast {α : Type} {l1 l2 : List α} {s : α} (h : l1 = l2) (x : Var l1 s) :
    E9_9p_idx (cast (congrArg (fun l => Var l s) h) x) = E9_9p_idx x := by subst h; rfl

theorem E9_9p_idx_map {α β : Type} (g : α → β) : ∀ {l : List α} {s : α} (x : Var l s),
    E9_9p_idx (Var.map g x) = E9_9p_idx x
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ x => by simp [Var.map, E9_9p_idx, E9_9p_idx_map g x]

theorem E9_9p_idx_mapComp {α β γ : Type} (F : α → β) (G : β → γ) : ∀ (l : List α) {s : β}
    (x : Var (l.map F) s), E9_9p_idx (Var.mapComp F G l x) = E9_9p_idx x
  | [], _, x => nomatch x
  | _ :: _, _, .zero => rfl
  | _ :: l, _, .succ x => by simp [Var.mapComp, E9_9p_idx, E9_9p_idx_mapComp F G l x]

theorem E9_9q_comp_id : KHom.comp (Signature.Hom.toKHom E9_9q_Phi) E9_9p_psi = KHom.id E9_9p_TQ' := by
  refine E9_9p_KHom_ext _ _ ?_ ?_
  · funext s; rcases s with a | x <;> rfl
  · intro g
    rcases g with ⟨_, _, e⟩ | e | f | att | att | ω | ω
    · exact nomatch e
    · refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    · show HEq (Term.app _ _) (Term.app _ _)
      have hctx : List.map (E9_9p_psi.onSrt ∘ E9_9q_Phi.toKHom.onSrt) (QA'.bimodSig.tilde.dom (Sum.inr (Sum.inr (Sum.inl f)))) =
          List.map id (E9_9p_TQ'.dom (Sum.inr (Sum.inr (Sum.inl f)))) := by
        apply List.map_congr_left
        intro a _
        rcases a with a | x <;> rfl
      refine E9_9p_app_heq hctx _ _ _ ?_
      intro s y
      show HEq (Term.subst (Term.var _) _) _
      erw [Term.subst_var]
      have hz : E9_9p_idx (E9_9p_castV f s y) = E9_9p_idx y := E9_9p_idx_cast (E9_9p_dom3 (TypeSig.dom f)).symm y
      show HEq (CtxHom.ofMap _ _ _ (E9_9p_castV f s y)) _
      obtain ⟨s0, x0, h0, hx⟩ := Var.map_surj _ _ (E9_9p_castV f s y)
      subst h0
      rw [← hx] at hz ⊢
      change E9_9p_idx (Var.map E9_9p_psiSrt x0) = _ at hz
      change HEq (CtxHom.ofMap _ _ _ (Var.map E9_9p_psiSrt x0)) _
      refine HEq.trans (heq_of_eq (ofMap_map_var _ _ _ x0)) ?_
      show HEq (Term.var _) _
      refine heq_termVar hctx ?_
      refine E9_9p_heq_of_idx _ _ ?_ ?_ ?_
      · exact hctx
      · rfl
      · exact (E9_9p_idx_mapComp _ _ _ _).trans ((E9_9p_idx_cast (show E9_9p_TU.dom (Sum.inr (Sum.inr (Sum.inl f))) = List.map E9_9q_Phi.toKHom.onSrt (QA'.bimodSig.tilde.dom (Sum.inr (Sum.inr (Sum.inl f)))) from (List.map_map (f := fun τ : TypeSig.Srt => (Sum.inr (Sum.inr τ) : E9_9p_TQ'.Srt)) (g := E9_9q_Phi.toKHom.onSrt) (l := TypeSig.dom f)).symm) _).trans
          ((E9_9p_idx_map _ x0).symm.trans (hz.trans (E9_9p_idx_map id y).symm)))
    · refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    · refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    · rcases ω with ⟨a, v⟩
      refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    · rcases ω with ⟨a, v⟩
      refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
theorem E9_9p_prov_heq {T : Signature.{0}} {E : Set (Equation T)} {Γ1 Γ2 : Ctx T} (hΓ : Γ1 = Γ2)
    {s : T.Srt} {a b : Term T Γ1 s} {a' b' : Term T Γ2 s} (ha : HEq a a') (hb : HEq b b')
    (h : Provable E a' b') : Provable E a b := by
  subst hΓ; cases ha; cases hb; exact h

theorem E9_9p_psi_img (ES : Set (Equation TypeSig)) (q0 : Equation E9_9p_TQ')
    (h : q0 ∈ QA'.bimodPres.Etot ES) :
    Provable (QA'.bimodPres.Etot ES)
      ((q0.translateK (Signature.Hom.toKHom E9_9q_Phi)).lhs.translateV E9_9p_psi)
      ((q0.translateK (Signature.Hom.toKHom E9_9q_Phi)).rhs.translateV E9_9p_psi) := by
  have e := AlgDB.Syntax.E8_39.E8_39_translateK_comp (Signature.Hom.toKHom E9_9q_Phi) E9_9p_psi q0
  rw [E9_9q_comp_id] at e
  show Provable _ (((q0.translateK (Signature.Hom.toKHom E9_9q_Phi)).translateK E9_9p_psi).lhs)
    (((q0.translateK (Signature.Hom.toKHom E9_9q_Phi)).translateK E9_9p_psi).rhs)
  rw [e]
  obtain ⟨c, s, l, r⟩ := q0
  exact E9_9p_prov_heq (List.map_id c) (AlgDB.Syntax.E8_40.E8_40_translateV_id_heq l)
    (AlgDB.Syntax.E8_40.E8_40_translateV_id_heq r) (Provable.ax _ h)

theorem E9_9p_inclR' : KHom.comp (Signature.Hom.toKHom E9_9_paper_uber.bimodSig.inclR) E9_9p_psi =
    Signature.Hom.toKHom QA'.bimodSig.inclR := by
  rw [← E9_9q_inclR, ← BimodPres.toKHom_comp', KHom.assoc, E9_9q_comp_id, KHom.comp_id]

theorem E9_9p_psi_row (n : E9_9_paper_Node) {s : E58.sig.Srt} (t : Term E58.sig (E9_9_paper_uber.node n).Qf s)
    (ρ : ∀ ⦃s : E58.sig.Srt⦄, Var (E9_9_paper_uber.node n).Qf s →
      Term E9_9p_TQ' [.inl ResNode.star] (QA'.bimodSig.inclRSrt s))
    (hρ : ∀ s (v : Var (E9_9_paper_uber.node n).Qf s),
      HEq ((E9_9_paper_uber.genTerm n v).translateV E9_9p_psi) (ρ v)) :
    HEq ((E9_9_paper_uber.rowTerm n t).translateV E9_9p_psi)
      (t.translate (Signature.Hom.toKHom QA'.bimodSig.inclR) ρ) := by
  unfold E9_9_paper_UQ.rowTerm Term.translateV
  refine (heq_of_eq (KHom.translate_translate _ _ _ _ _)).trans ?_
  exact E9_9p_translate_congr _ _ E9_9p_inclR' _ _ hρ t

theorem E9_9p_subst1 {s : E9_9p_TQ'.Srt} (u : Term E9_9p_TQ' [.inl ResNode.star] s)
    (σ : CtxHom ([.inl ResNode.star] : Ctx E9_9p_TQ') [.inl ResNode.star]) (hσ : σ .zero = .var .zero) :
    u.subst σ = u := by
  have : σ = CtxHom.id _ := by
    funext s x
    cases x with
    | zero => exact hσ
    | succ x => cases x
  rw [this, Term.subst_id]

theorem E9_9p_genA {s : E58.sig.Srt} (v : Var QA.Qf s) :
    HEq ((E9_9_paper_uber.genTerm .A v).translateV E9_9p_psi) (QA'.rowTerm (keys v)) := by
  rcases s with a | τ
  · exact heq_of_eq (E9_9p_subst1 _ _ rfl)
  · exact heq_of_eq (E9_9p_subst1 _ _ rfl)

theorem E9_9p_genAp {s : E58.sig.Srt} (v : Var QA'.Qf s) :
    HEq ((E9_9_paper_uber.genTerm .Ap v).translateV E9_9p_psi) (QA'.genTerm v) := by
  rcases s with a | τ
  · refine heq_of_eq ?_
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ x => cases x
  · refine heq_of_eq ?_
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ x => cases x

theorem E9_9p_rowA {s : E58.sig.Srt} (t : Term E58.sig QA.Qf s) :
    HEq ((E9_9_paper_uber.rowTerm .A t).translateV E9_9p_psi) (QA'.rowTerm (t.subst keys)) := by
  refine (E9_9p_psi_row .A t (fun _ v => QA'.rowTerm (keys v)) (fun _ v => E9_9p_genA v)).trans ?_
  unfold Query.rowTerm
  exact heq_of_eq (KHom.translate_subst _ _ t keys).symm

theorem E9_9p_rowAp {s : E58.sig.Srt} (t : Term E58.sig QA'.Qf s) :
    HEq ((E9_9_paper_uber.rowTerm .Ap t).translateV E9_9p_psi) (QA'.rowTerm t) :=
  E9_9p_psi_row .Ap t (fun _ v => QA'.genTerm v) (fun _ v => E9_9p_genAp v)

theorem E9_9p_psi_img' (ES : Set (Equation TypeSig)) (q0 : Equation E9_9p_TQ') (q : Equation E9_9p_TU)
    (hq : q0.translateK (Signature.Hom.toKHom E9_9q_Phi) = q) (h : q0 ∈ QA'.bimodPres.Etot ES) :
    Provable (QA'.bimodPres.Etot ES) (q.lhs.translateV E9_9p_psi) (q.rhs.translateV E9_9p_psi) := by
  subst hq; exact E9_9p_psi_img ES q0 h

theorem E9_9p_psi_resp (ES : Set (Equation TypeSig)) :
    E9_9p_psi.Resp (E9_9_paper_uber.bimodPres.Etot ES) (QA'.bimodPres.Etot ES) := by
  rintro q ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | hq)
  · rcases he0 with (⟨e1, h1, rfl⟩ | ⟨e1, h1, rfl⟩) | ⟨e1, h1, rfl⟩
    · exact h1.elim
    · exact E9_9p_psi_img' ES _ _ (E9_9q_resp_L e1) (Or.inl (Or.inl ⟨_, Or.inl (Or.inr ⟨e1, h1, rfl⟩), rfl⟩))
  · exact E9_9p_psi_img' ES _ _ (E9_9q_resp_R e0) (Or.inl (Or.inr ⟨e0, he0, rfl⟩))
  · rcases hq with ⟨n, τ, y, rfl⟩ | ⟨n, e, he, h, rfl⟩ | ⟨n, m, k, s, v, rfl⟩
    · cases n
      · exact E9_9p_psi_img' ES _ _ (E9_9q_ret y) (Or.inr (Or.inl ⟨τ, y, rfl⟩))
      · exact E9_9p_prov_heq rfl (heq_of_eq (E9_9p_subst1 _ _ rfl)) (E9_9p_rowA _)
          (Provable.refl _)
    · cases n
      · obtain ⟨c, s, l, r⟩ := e
        exact E9_9p_psi_img' ES _ _ (E9_9q_where c s l r h) (Or.inr (Or.inr ⟨_, he, h, rfl⟩))
      · rcases he with rfl | rfl
        · refine E9_9p_prov_heq rfl ((E9_9p_rowA _).trans ?_) ((E9_9p_rowA _).trans ?_)
            (Provable.ax (QA'.whereEqn whereAdmin' rfl) (Or.inr (Or.inr ⟨whereAdmin', Or.inl rfl, rfl, rfl⟩)))
          · exact heq_of_eq (congrArg QA'.rowTerm ((nameT_subst _ _).trans (congrArg nameT (fkT_subst _ _ _))))
          · exact heq_of_eq (congrArg QA'.rowTerm (adminT_subst _))
        · refine E9_9p_prov_heq rfl ((E9_9p_rowA _).trans ?_) ((E9_9p_rowA _).trans ?_)
            (Provable.ax (QA'.whereEqn whereSal' rfl) (Or.inr (Or.inr ⟨whereSal', Or.inr rfl, rfl, rfl⟩)))
          · exact heq_of_eq (congrArg QA'.rowTerm ((leT_subst _ _ _).trans (congrArg₂ E9_3.leT (salT_subst _ _)
              ((salT_subst _ _).trans (congrArg E9_3.salT (fkT_subst _ _ _))))))
          · exact heq_of_eq (congrArg QA'.rowTerm (topT_subst _))
    · cases k
      rcases s with a | τ
      · exact E9_9p_prov_heq rfl (heq_of_eq (E9_9p_subst1 _ _ rfl)) (E9_9p_rowAp _) (Provable.refl _)
      · exact E9_9p_prov_heq rfl (heq_of_eq (E9_9p_subst1 _ _ rfl)) (E9_9p_rowAp _) (Provable.refl _)


/-! ### Full for `Φ'`: the correction `θ := ψ ; Φ'` is provably the identity up to `f` -/

def E9_9r_th : KHom E9_9p_TU E9_9p_TU := KHom.comp E9_9p_psi (Signature.Hom.toKHom E9_9q_Phi)

def E9_9r_corr {Δ : Ctx E9_9p_TU} : (s : E9_9p_TU.Srt) → Term E9_9p_TU Δ (E9_9r_th.onSrt s) →
    Term E9_9p_TU Δ s
  | .inl .A, u => Term.app (S := E9_9p_TU) (.inl ⟨.Ap, .A, E9_9_paper_Edge.f⟩) (Term.args1 u)
  | .inl .Ap, u => u
  | .inr _, u => u

theorem E9_9r_corr_subst {Δ Δ' : Ctx E9_9p_TU} (s : E9_9p_TU.Srt) (u : Term E9_9p_TU Δ (E9_9r_th.onSrt s))
    (κ : CtxHom Δ' Δ) : (E9_9r_corr s u).subst κ = E9_9r_corr s (u.subst κ) := by
  rcases s with n | x
  · cases n
    · rfl
    · show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
  · rfl

def E9_9r_SL (ES : Set (Equation TypeSig)) (g : E9_9p_TU.Sym) : Prop :=
  Provable (E9_9_paper_uber.bimodPres.Etot ES) (E9_9r_corr (E9_9p_TU.cod g) (E9_9r_th.onSym g))
    (Term.app g (fun s y => E9_9r_corr s (Term.var (Var.map E9_9r_th.onSrt y))))

theorem E9_9r_main (ES : Set (Equation TypeSig)) (hSL : ∀ g, E9_9r_SL ES g) {Δ Δ' : Ctx E9_9p_TU}
    (ρ : ∀ ⦃s⦄, Var Δ s → Term E9_9p_TU Δ' (E9_9r_th.onSrt s)) (σ : CtxHom Δ' Δ)
    (hρ : ∀ s (x : Var Δ s), Provable (E9_9_paper_uber.bimodPres.Etot ES) (E9_9r_corr s (ρ x)) (σ x))
    {s : E9_9p_TU.Srt} (t : Term E9_9p_TU Δ s) :
    Provable (E9_9_paper_uber.bimodPres.Etot ES) (E9_9r_corr s (t.translate E9_9r_th ρ)) (t.subst σ) := by
  induction t with
  | var x => rw [Term.subst_var]; exact hρ _ x
  | app g a ih =>
    have h1 := Provable.subst (hSL g)
      (CtxHom.ofMap E9_9r_th.onSrt (E9_9p_TU.dom g) (fun _ y => (a y).translate E9_9r_th ρ))
    erw [E9_9r_corr_subst] at h1
    refine Provable.trans h1 ?_
    show Provable _ (Term.app g fun s y => (E9_9r_corr s (Term.var (Var.map E9_9r_th.onSrt y))).subst _)
      (Term.app g fun _ y => (a y).subst σ)
    refine Provable.congr g (fun s y => ?_)
    erw [E9_9r_corr_subst, Term.subst_var]
    erw [ofMap_map_var]
    exact ih y

theorem E9_9r_tr_congr {S T : Signature.{0}} (K : KHom S T) {E : Set (Equation T)} {Γ : Ctx S} {Δ : Ctx T}
    (ρ1 ρ2 : ∀ ⦃s : S.Srt⦄, Var Γ s → Term T Δ (K.onSrt s))
    (h : ∀ ⦃s : S.Srt⦄ (y : Var Γ s), Provable E (ρ1 y) (ρ2 y)) {s : S.Srt} (t : Term S Γ s) :
    Provable E (t.translate K ρ1) (t.translate K ρ2) := by
  rw [Term.translate_eq_subst, Term.translate_eq_subst]
  exact Provable.subst_right _ (fun _ z => ofMap_provable K.onSrt Γ _ _ h z)

/-- `x : A′ ⊢ f(x) : A`, as a context morphism `[A′] → [A]`. -/
def E9_9r_σ0 : CtxHom ([.inl .Ap] : Ctx E9_9p_TU) [.inl .A] :=
  Term.args1 (Term.app (S := E9_9p_TU) (.inl ⟨.Ap, .A, E9_9_paper_Edge.f⟩) (Term.args1 (Term.var .zero)))

theorem E9_9r_keyA (ES : Set (Equation TypeSig)) {s : E58.sig.Srt} (v : Var QA.Qf s) :
    Provable (E9_9_paper_uber.bimodPres.Etot ES) ((E9_9_paper_uber.genTerm .A v).subst E9_9r_σ0)
      (E9_9_paper_uber.rowTerm .Ap (keys v)) := by
  have hm : E9_9_paper_uber.keyEqn (E9_9_paper_Edge.f : E9_9_paper_Node.Ap ⟶ .A) v ∈
      E9_9_paper_uber.bimodPres.Etot ES := Or.inr (Or.inr (Or.inr ⟨E9_9_paper_Node.Ap, E9_9_paper_Node.A, E9_9_paper_Edge.f, s, v, rfl⟩))
  have h := Provable.ax _ hm
  rcases s with a | τ
  · refine E9_9p_prov_heq rfl (heq_of_eq ?_) HEq.rfl h
    show Term.app _ _ = Term.app _ _
    congr 1; funext s y
    cases y with
    | zero => rfl
    | succ y => cases y
  · refine E9_9p_prov_heq rfl (heq_of_eq ?_) HEq.rfl h
    show Term.app _ _ = Term.app _ _
    congr 1; funext s y
    cases y with
    | zero => rfl
    | succ y => cases y

theorem E9_9r_retA (ES : Set (Equation TypeSig)) {τ : TypeSig.Srt} (y : Var QA.Qa τ) :
    Provable (E9_9_paper_uber.bimodPres.Etot ES)
      ((E9_9_paper_uber.retEqn .A y).lhs.subst E9_9r_σ0)
      (E9_9_paper_uber.rowTerm .Ap ((QA.Qr (Var.map Sum.inr y)).subst keys)) := by
  have hm : E9_9_paper_uber.retEqn .A y ∈ E9_9_paper_uber.bimodPres.Etot ES :=
    Or.inr (Or.inl ⟨.A, τ, y, rfl⟩)
  refine Provable.trans (Provable.subst (Provable.ax _ hm) E9_9r_σ0) ?_
  show Provable _ ((E9_9_paper_uber.rowTerm .A (QA.Qr (Var.map Sum.inr y))).subst E9_9r_σ0) _
  unfold E9_9_paper_UQ.rowTerm
  erw [KHom.subst_translate]
  refine Provable.trans (E9_9r_tr_congr _ _ _ (fun s v => E9_9r_keyA ES v) _) ?_
  erw [KHom.translate_subst]
  exact Provable.refl _

theorem E9_9r_thA {s : E58.sig.Srt} (T : Term E58.sig QA'.Qf s)
    (ρ : ∀ ⦃s : E9_9p_TQ'.Srt⦄, Var [Sum.inl ResNode.star] s →
      Term E9_9p_TU [Sum.inl E9_9_paper_Node.Ap] (E9_9q_Phi.onSrt s))
    (hρ : ρ .zero = Term.var .zero) :
    HEq ((QA'.rowTerm T).translate (Signature.Hom.toKHom E9_9q_Phi) ρ) (E9_9_paper_uber.rowTerm .Ap T) := by
  have h := E9_9q_rowTerm T
  unfold Term.translateV at h
  refine (E9_9p_translate_congr _ _ rfl _ (fun _ y => Term.var (Var.map (Signature.Hom.toKHom E9_9q_Phi).onSrt y))
    (fun s y => ?_) _).trans h
  cases y with
  | zero => exact heq_of_eq hρ
  | succ y => cases y

theorem E9_9r_corr_heq {Δ : Ctx E9_9p_TU} (s : E9_9p_TU.Srt) (hs : s ≠ .inl .A)
    (u : Term E9_9p_TU Δ (E9_9r_th.onSrt s)) : HEq (E9_9r_corr s u) u := by
  rcases s with n | x
  · cases n
    · rfl
    · exact absurd rfl hs
  · rfl

theorem E9_9r_var_heq {T : Signature.{0}} {Δ : Ctx T} {s1 s2 : T.Srt} (a : Var Δ s1) (b : Var Δ s2)
    (hs : s1 = s2) (h : HEq a b) : HEq (Term.var a) (Term.var b) := by
  subst hs; cases h; rfl

theorem E9_9r_ofMap_var_idx {α : Type} {T : Signature.{0}} {Δ : Ctx T} (g : α → T.Srt) :
    ∀ (l : List α) (k : Nat) (V : ∀ ⦃s : α⦄, Var l s → Var Δ (g s))
      (_ : ∀ s (y : Var l s), E9_9p_idx (V y) = E9_9p_idx y + k) {s : T.Srt} (z : Var (l.map g) s),
      ∃ w : Var Δ s, CtxHom.ofMap g l (fun _ y => Term.var (V y)) z = Term.var w ∧
        E9_9p_idx w = E9_9p_idx z + k
  | [], _, _, _, _, z => nomatch z
  | _ :: _, _, V, hV, _, .zero => ⟨V .zero, rfl, hV _ _⟩
  | _ :: l, k, V, hV, _, .succ z => by
    obtain ⟨w, hw, hi⟩ := E9_9r_ofMap_var_idx g l (k + 1) (fun _ y => V y.succ)
      (fun s y => (hV s y.succ).trans (by simp only [E9_9p_idx]; omega)) z
    exact ⟨w, hw, hi.trans (by simp only [E9_9p_idx]; omega)⟩

theorem E9_9r_SL_all (ES : Set (Equation TypeSig)) : ∀ g, E9_9r_SL ES g := by
  intro g
  rcases g with ⟨n, m, k⟩ | e | f | ⟨n, τ, y⟩ | att | ⟨n, a, v⟩ | ⟨n, τ, v⟩
  · cases k
    refine E9_9p_prov_heq rfl (heq_of_eq ?_) HEq.rfl (Provable.refl _)
    show Term.app _ _ = Term.app _ _
    congr 1; funext s y
    cases y with
    | zero => rfl
    | succ y => cases y
  · refine E9_9p_prov_heq rfl (heq_of_eq ?_) HEq.rfl (Provable.refl _)
    show Term.app _ _ = Term.app _ _
    congr 1; funext s y
    cases y with
    | zero => rfl
    | succ y => cases y
  · refine E9_9p_prov_heq rfl ?_ HEq.rfl (Provable.refl _)
    show HEq (Term.app _ _) (Term.app _ _)
    refine E9_9p_app_heq rfl _ _ _ (fun s y => ?_)
    obtain ⟨s0, y0, h0, -⟩ := Var.map_surj (fun τ => (Sum.inr (Sum.inr τ) : E9_9p_TU.Srt)) (TypeSig.dom f) y
    have hs : E9_9r_th.onSrt s = s := by rw [← h0]; rfl
    refine HEq.trans ?_ (E9_9r_corr_heq s (by rw [← h0]; exact Sum.inr_ne_inl) _).symm
    show HEq ((Term.var _).subst _) _
    erw [Term.subst_var]
    obtain ⟨w, hw, hiw⟩ := E9_9r_ofMap_var_idx E9_9q_Phi.toKHom.onSrt _ 0
      (fun s y => Var.mapComp E9_9p_psi.onSrt E9_9q_Phi.toKHom.onSrt _ (E9_9p_castV f s y))
      (fun s y => by
        unfold E9_9p_castV
        exact (E9_9p_idx_mapComp _ _ _ _).trans (E9_9p_idx_cast (E9_9p_dom3 (TypeSig.dom f)).symm _))
      (cast (congrArg (fun l => Var l s) (E9_9q_Phi.map_dom (Sum.inr (Sum.inr (Sum.inl f))))) y)
    refine (heq_of_eq hw).trans (E9_9r_var_heq _ _ hs.symm (E9_9p_heq_of_idx _ _ rfl hs.symm ?_))
    exact hiw.trans ((E9_9p_idx_cast (E9_9q_Phi.map_dom (Sum.inr (Sum.inr (Sum.inl f)))) _).trans
      (E9_9p_idx_map _ _).symm)
  · cases n
    · refine E9_9p_prov_heq rfl (heq_of_eq ?_) HEq.rfl (Provable.refl _)
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    · refine E9_9p_prov_heq rfl (E9_9r_thA _ _ rfl) (heq_of_eq ?_) (Provable.symm (E9_9r_retA ES y))
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
  · refine E9_9p_prov_heq rfl (heq_of_eq ?_) HEq.rfl (Provable.refl _)
    show Term.app _ _ = Term.app _ _
    congr 1; funext s y
    cases y with
    | zero => rfl
    | succ y => cases y
  · cases n
    · refine E9_9p_prov_heq rfl (heq_of_eq ?_) HEq.rfl (Provable.refl _)
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    · refine E9_9p_prov_heq rfl (E9_9r_thA _ _ rfl) (heq_of_eq ?_) (Provable.symm (E9_9r_keyA ES v))
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
  · cases n
    · refine E9_9p_prov_heq rfl (heq_of_eq ?_) HEq.rfl (Provable.refl _)
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    · refine E9_9p_prov_heq rfl (E9_9r_thA _ _ rfl) (heq_of_eq ?_) (Provable.symm (E9_9r_keyA ES v))
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y

def E9_9r_back0 (a : E9_9p_TQ'.Srt) (Γ : Ctx E9_9p_TQ') :
    Var (a :: Γ) (E9_9p_psiSrt (E9_9q_Phi.onSrt a)) :=
  match a with
  | .inl .star => .zero
  | .inr _ => .zero

def E9_9r_back : {Γ : Ctx E9_9p_TQ'} → {s : E9_9p_TU.Srt} → Var (Γ.map E9_9q_Phi.onSrt) s →
    Var Γ (E9_9p_psiSrt s)
  | a :: Γ, _, .zero => E9_9r_back0 a Γ
  | _ :: _, _, .succ x => .succ (E9_9r_back x)

theorem E9_9r_back_idx : ∀ {Γ : Ctx E9_9p_TQ'} {s : E9_9p_TU.Srt} (x : Var (Γ.map E9_9q_Phi.onSrt) s),
    E9_9p_idx (E9_9r_back x) = E9_9p_idx x
  | a :: Γ, _, .zero => by rcases a with n | x <;> rfl
  | _ :: _, _, .succ x => congrArg (· + 1) (E9_9r_back_idx x)

/-- The preimage of a `U`-term over a `Φ'`-image context: translate along `ψ`. -/
def E9_9r_pre (Γ : Ctx E9_9p_TQ') : (s : E9_9p_TQ'.Srt) →
    Term E9_9p_TU (Γ.map E9_9q_Phi.onSrt) (E9_9q_Phi.onSrt s) → Term E9_9p_TQ' Γ s
  | .inl .star, t => t.translate E9_9p_psi (fun _ x => Term.var (E9_9r_back x))
  | .inr _, t => t.translate E9_9p_psi (fun _ x => Term.var (E9_9r_back x))

theorem E9_9r_hρ (ES : Set (Equation TypeSig)) (Γ : Ctx E9_9p_TQ') (s : E9_9p_TU.Srt)
    (x : Var (Γ.map E9_9q_Phi.onSrt) s) :
    Provable (E9_9_paper_uber.bimodPres.Etot ES)
      (E9_9r_corr s (Term.var (Var.map E9_9q_Phi.onSrt (E9_9r_back x)) :
        Term E9_9p_TU (Γ.map E9_9q_Phi.onSrt) (E9_9r_th.onSrt s)))
      (CtxHom.id _ x) := by
  obtain ⟨a, x0, ha, -⟩ := Var.map_surj E9_9q_Phi.onSrt Γ x
  have hs : E9_9r_th.onSrt s = s := by
    rw [← ha]; rcases a with n | y
    · cases n; rfl
    · rfl
  have hA : s ≠ .inl .A := by
    rw [← ha]; rcases a with n | y
    · cases n; intro h; cases h
    · intro h; cases h
  refine E9_9p_prov_heq rfl ((E9_9r_corr_heq s hA _).trans
    (E9_9r_var_heq _ _ hs (E9_9p_heq_of_idx _ _ rfl hs ?_))) HEq.rfl (Provable.refl _)
  exact (E9_9p_idx_map _ _).trans (E9_9r_back_idx x)

theorem E9_9r_pre_spec (ES : Set (Equation TypeSig)) (Γ : Ctx E9_9p_TQ') (s : E9_9p_TQ'.Srt)
    (t : Term E9_9p_TU (Γ.map E9_9q_Phi.onSrt) (E9_9q_Phi.onSrt s)) :
    Provable (E9_9_paper_uber.bimodPres.Etot ES)
      ((E9_9r_pre Γ s t).translateV (Signature.Hom.toKHom E9_9q_Phi)) t := by
  have hm := E9_9r_main ES (E9_9r_SL_all ES)
    (fun _ x => Term.var (Var.map E9_9q_Phi.onSrt (E9_9r_back x))) (CtxHom.id _)
    (E9_9r_hρ ES Γ) t
  rw [Term.subst_id] at hm
  rcases s with n | y
  · cases n
    unfold E9_9r_pre Term.translateV
    erw [KHom.translate_translate]
    exact hm
  · unfold E9_9r_pre Term.translateV
    erw [KHom.translate_translate]
    exact hm

theorem E9_9r_full (ES : Set (Equation TypeSig)) :
    (CxtE.mapK (Signature.Hom.toKHom E9_9q_Phi) (E9_9q_resp ES)).Full where
  map_surjective := fun {X Y} f => by
    obtain ⟨σ', rfl⟩ : ∃ σ' : (⟨X.as.ctx.map E9_9q_Phi.onSrt⟩ : Cxt E9_9p_TU) ⟶
        ⟨Y.as.ctx.map E9_9q_Phi.onSrt⟩,
        (Quotient.functor (homRel (E9_9_paper_uber.bimodPres.Etot ES))).map σ' = f :=
      ⟨Quot.out f, Quot.out_eq f⟩
    let τ : CtxHom X.as.ctx Y.as.ctx := fun s y => E9_9r_pre X.as.ctx s (σ' (Var.map E9_9q_Phi.onSrt y))
    refine ⟨(Quotient.functor (homRel (QA'.bimodPres.Etot ES))).map (X := X.as) (Y := Y.as) τ, ?_⟩
    show (Quotient.functor (homRel (E9_9_paper_uber.bimodPres.Etot ES))).map
      (CtxHom.translate (Signature.Hom.toKHom E9_9q_Phi) τ) = _
    refine (Quotient.functor_map_eq_iff _ _ _).2 ?_
    intro s z
    obtain ⟨s0, y, rfl, rfl⟩ := Var.map_surj E9_9q_Phi.onSrt Y.as.ctx z
    refine E9_9p_prov_heq rfl (heq_of_eq (ofMap_map_var _ _ _ y)) HEq.rfl ?_
    exact E9_9r_pre_spec ES X.as.ctx s0 _

theorem E9_9r_faithful (ES : Set (Equation TypeSig)) :
    (CxtE.mapK (Signature.Hom.toKHom E9_9q_Phi) (E9_9q_resp ES)).Faithful := by
  let X1 : APr.{0} := ⟨E9_9p_TQ', QA'.bimodPres.Etot ES⟩
  let X2 : APr.{0} := ⟨E9_9p_TU, E9_9_paper_uber.bimodPres.Etot ES⟩
  let g1 : X1 ⟶ X2 := ⟨_, E9_9q_resp ES⟩
  let g2 : X2 ⟶ X1 := ⟨E9_9p_psi, E9_9p_psi_resp ES⟩
  have e : g1 ≫ g2 = 𝟙 X1 := PresHom.ext E9_9q_comp_id
  have h : cxtMap g1 ⋙ cxtMap g2 = 𝟭 _ := (cxtMap_comp g1 g2).symm.trans
    ((congrArg cxtMap e).trans (cxtMap_id X1))
  exact Functor.Faithful.of_comp_eq h

end E9_9p_psi_sec

/-- The result `Γ_N(J)` of the uber-query, as one `L`-instance. -/
noncomputable abbrev E9_9_paper_Gamma : Instance (E9_9_paper_uber.resultSchema.schema ES) :=
  (E9_9_paper_uber.eval ES).obj J58

/-! ### E9_9p: the `A`-table (via `E9_9p_A_frozen` and the 9.5 computation) -/

section E9_9p_tabA_sec
open AlgDB.Paper.E9_9

theorem E9_9p_col (n : E9_9_paper_Node) {τ : TypeSide.TSort} (y : Var (E9_9_paper_uber.node n).Qa τ)
    (row : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl n))) :
    ((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
      ((E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES n y) row) =
    (show (E9_9_paper_uber.bimodule ES).M.obj (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl n))) ⟶ J58
      from row).hom.app (E58.sortObj ES (.inr τ))
      (AlgDB.Bimodule.MrElt (E9_9_paper_uber.bimodule ES) (E9_9_paper_uber.resultSchema.entObj n)
        ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (E9_9_paper_uber.attArrow ES n y)) := by
  erw [AlgDB.Bimodule.pa4_gammaTypeIso_app]

theorem E9_9p_evalA :
    ∃ e1 : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A)) ≃
        (QA.frozenInst ES ⟶ J58),
      ∀ (row : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A)))
        {τ : TypeSide.TSort} (y : Var QA.Qa τ),
        ((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
          ((E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES .A y) row) =
        (e1 row).hom.app (E58.sortObj ES (.inr τ)) (QA.retElt ES y) := by
  obtain ⟨e, he⟩ := E9_9p_A_frozen ES
  refine ⟨⟨fun row => e.inv ≫ (show (E9_9_paper_uber.bimodule ES).M.obj
      (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A))) ⟶ J58 from row),
    fun g => (show _ ⟶ J58 from e.hom ≫ g), fun row => e.hom_inv_id_assoc _,
    fun g => e.inv_hom_id_assoc g⟩, fun row τ y => ?_⟩
  rw [E9_9p_col .A y row, ← he τ y]
  show _ = ((e.hom ≫ e.inv ≫ _).hom.app _) _
  rw [e.hom_inv_id_assoc]

open AlgDB.Paper.E9_5_paper in
theorem E9_9p_colQ (g : QA.frozenInst ES ⟶ J58) {τ : TypeSide.TSort} (y : Var QA.Qa τ) :
    J58data.sortEquiv J58_sat (.inr τ) (g.hom.app (E58.sortObj ES (.inr τ)) (QA.retElt ES y)) =
      (QA.Qr (Var.map Sum.inr y)).eval J58data.interp (envOf (E9_5p_q g)) :=
  (E9_5p_compat_term Q93.frozen g _).trans
    (congrArg (fun ρ => (QA.Qr (Var.map Sum.inr y)).eval J58data.interp ρ) (E9_5p_ptEnv_eq g))

open AlgDB.Paper.E9_5_paper in
theorem E9_9p_tableA :
    ∃ (e1 : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A)) ≃
        (QA.frozenInst ES ⟶ J58))
      (eA : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A)) ≃ Fin 3),
      (∀ i : Fin 3,
        (J58data.sortEquiv J58_sat (.inr TSort.str)
          (((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app
            ((Quotient.functor (homRel ES)).obj ⟨[TSort.str]⟩)
            ((E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES .A
              (.zero : Var (E9_9_paper_uber.node .A).Qa TSort.str)) (eA.symm i))),
         J58data.sortEquiv J58_sat (.inr TSort.int)
          (((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app
            ((Quotient.functor (homRel ES)).obj ⟨[TSort.int]⟩)
            ((E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES .A
              (.succ .zero : Var (E9_9_paper_uber.node .A).Qa TSort.int)) (eA.symm i)))) =
          ![(strC "HR", numC 100), (strC "HR", numC 150), (strC "Admin", numC 0)] i) ∧
      (∀ row, E9_5p_q (e1 row) = (5, 1) → eA row = 2) := by
  obtain ⟨e1, he1⟩ := E9_9p_evalA
  let g : Fin 3 → Fin 7 × Fin 3 := ![(1, 0), (5, 0), (5, 1)]
  have hg : Function.Injective g := by decide
  have hr : Set.range E9_5p_q = Set.range g := by
    rw [E9_5p_range]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g]
  have hex : ∀ i, ∃ f : Q93.frozenInst ES ⟶ J58, E9_5p_q f = g i := fun i =>
    (Set.ext_iff.1 hr (g i)).2 ⟨i, rfl⟩
  choose F hF using hex
  have hFi : Function.Injective F := fun i j h => hg ((hF i).symm.trans ((congrArg E9_5p_q h).trans (hF j)))
  have hFs : Function.Surjective F := fun f => by
    obtain ⟨i, hi⟩ := (Set.ext_iff.1 hr (E9_5p_q f)).1 ⟨f, rfl⟩
    exact ⟨i, E9_5p_q_inj ((hF i).trans hi)⟩
  let e2 : (QA.frozenInst ES ⟶ J58) ≃ Fin 3 := (Equiv.ofBijective F ⟨hFi, hFs⟩).symm
  have hq : ∀ i, E9_5p_q (e2.symm i) = g i := fun i => hF i
  refine ⟨e1, e1.trans e2, fun i => ?_, fun row h => ?_⟩
  · have hc : ∀ {τ : TypeSide.TSort} (y : Var QA.Qa τ),
        J58data.sortEquiv J58_sat (.inr τ)
          (((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
            ((E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES .A y) ((e1.trans e2).symm i))) =
        (QA.Qr (Var.map Sum.inr y)).eval J58data.interp (envOf (g i)) := by
      intro τ y
      have hrow : e1 ((e1.trans e2).symm i) = e2.symm i := e1.apply_symm_apply _
      refine (congrArg (J58data.sortEquiv J58_sat (.inr τ)) ((he1 _ y).trans
        (congrArg (fun f : QA.frozenInst ES ⟶ J58 => f.hom.app (E58.sortObj ES (.inr τ)) (QA.retElt ES y)) hrow))).trans ?_
      exact (E9_9p_colQ _ y).trans (by rw [hq])
    have hs : ∀ a b : ℤ, ∀ (p : Fin 7 × Fin 3), (J58data.att Att58.sal p.1 = numC a) →
        (J58data.att Att58.sal (AlgDB.Tests.Ex.jsec p.2) = numC b) →
        (QA.Qr (Var.map Sum.inr (.succ .zero : Var QA.Qa TSort.int))).eval J58data.interp (envOf p) =
          numC (b - a) :=
      fun a b p h1 h2 => E9_5p_sub_eval _ _ _ b a h2 h1
    refine Prod.ext ((hc _).trans ?_) ((hc _).trans ?_)
    · fin_cases i <;> rfl
    · fin_cases i
      · exact (hs 200 300 (1, 0) rfl rfl).trans (congrArg numC (by norm_num))
      · exact (hs 150 300 (5, 0) rfl rfl).trans (congrArg numC (by norm_num))
      · exact (hs 150 150 (5, 1) rfl rfl).trans (congrArg numC (by norm_num))
  · show e2 (e1 row) = 2
    rw [← Equiv.eq_symm_apply]
    exact E9_5p_q_inj (h.trans (hq 2).symm)

end E9_9p_tabA_sec

section E9_9r_sec
open CategoryTheory Opposite AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.TypeSide AlgDB.Paper.E9_3 AlgDB.Paper.E6_17_paper AlgDB.Paper.E9_9


open AlgDB.Bimodule in
theorem E9_9r_colG (n : E9_9_paper_Node) {τ : TypeSide.TSort}
    (g : E9_9_paper_uber.resultSchema.sortObj ES (.inl n) ⟶ E9_9_paper_uber.resultSchema.sortObj ES (.inr τ))
    (row : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl n))) :
    ((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
      ((E9_9_paper_Gamma).obj.map g row) =
    (show (E9_9_paper_uber.bimodule ES).M.obj (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl n))) ⟶ J58
      from row).hom.app (E58.sortObj ES (.inr τ))
      (MrElt (E9_9_paper_uber.bimodule ES) (E9_9_paper_uber.resultSchema.entObj n)
        ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) g) := by
  erw [AlgDB.Bimodule.pa4_gammaTypeIso_app]

theorem E9_9r_fT (ES : Set (Equation TypeSig)) {τ : TypeSig.Srt} (t : Term E58.sig QA'.Qf (.inr τ)) :
    (QA'.fInst ES).hom.app (E58.sortObj ES (.inr τ))
      (AlgPresentation.evT (AlgPresentation.quotAlg (E58.Etot ES) QA'.frozen)
        (AlgPresentation.gen (E58.Etot ES) QA'.frozen) t) =
      (Quotient.functor (homRel (QA'.bimodPres.Etot ES))).map QA'.genHom ≫
        (QA'.bimodPres.ιR ES).map ((Quotient.functor (homRel (E58.Etot ES))).map
          (AlgPresentation.singleTo t)) := by
  have h := AlgPresentation.toA_nat (QA'.A0 ES) (QA'.genPt ES) (QA'.genPt_mem ES)
    (AlgPresentation.singleTo t) (AlgPresentation.genHom QA'.frozen)
  have h0 := AlgPresentation.toA_gen (QA'.A0 ES) (QA'.genPt ES) (QA'.genPt_mem ES)
  exact h.trans (congrArg _ h0)


theorem E9_9r_eq4 {C : Type*} [Category C] {W W1 Z Z1 Z2 : C} (h0 : W = W1) (h1 : W1 = W)
    (X : W ⟶ Z) (h2 : Z = Z1) (h3 : Z1 = Z2) (h4 : Z = Z2) :
    eqToHom h0 ≫ (eqToHom h1 ≫ X ≫ eqToHom h2) ≫ eqToHom h3 = X ≫ eqToHom h4 := by
  subst h0 h2 h3
  simp

theorem E9_9r_tv_subst {S T : Signature.{0}} (F : KHom S T) {Γ Θ : Ctx S} {s : S.Srt} (a : Term S Θ s)
    (σ : CtxHom Γ Θ) :
    (a.translateV F).subst (CtxHom.translate F σ) = (a.subst σ).translateV F := by
  unfold Term.translateV
  rw [KHom.subst_translate, KHom.translate_subst]
  congr 1
  funext s y
  exact ofMap_map_var _ _ _ y

/-- The collage arrow `f ; y : A′ → τ` (key `f`, then the `A`-attribute `y`). -/
def E9_9r_fa (ES : Set (Equation TypeSig)) {τ : TypeSig.Srt} (y : Var QA.Qa τ) :
    E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap) ⟶ E9_9_paper_uber.resultSchema.sortObj ES (.inr τ) :=
  E9_9_paper_uber.edgeArrow ES (E9_9_paper_Edge.f : E9_9_paper_Node.Ap ⟶ .A) ≫
    E9_9_paper_uber.attArrow ES .A y


open AlgDB.Paper.E9_9 AlgDB.Bimodule in
theorem E9_9r_Ap_iso (ES : Set (Equation TypeSig)) :
    ∃ e : (QA'.bimodule ES).M.obj (op (QA'.resultSchema.sortObj ES (.inl ResNode.star))) ≅
        (E9_9_paper_uber.bimodule ES).M.obj (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap))),
      (∀ (τ : TypeSig.Srt) (y : Var QA'.Qa τ),
        e.hom.hom.app (E58.sortObj ES (.inr τ))
          (MrElt (QA'.bimodule ES) (QA'.resultSchema.entObj ResNode.star)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (QA'.attArrow ES y)) =
        MrElt (E9_9_paper_uber.bimodule ES) (E9_9_paper_uber.resultSchema.entObj .Ap)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (E9_9_paper_uber.attArrow ES .Ap y)) ∧
      ∀ (τ : TypeSig.Srt) (y : Var QA.Qa τ),
        e.hom.hom.app (E58.sortObj ES (.inr τ))
          ((QA'.fInst ES).hom.app (E58.sortObj ES (.inr τ))
            (AlgPresentation.evT (AlgPresentation.quotAlg (E58.Etot ES) QA'.frozen)
              (AlgPresentation.gen (E58.Etot ES) QA'.frozen) ((QA.Qr (Var.map Sum.inr y)).subst keys))) =
        MrElt (E9_9_paper_uber.bimodule ES) (E9_9_paper_uber.resultSchema.entObj .Ap)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
            (E9_9r_fa ES y) := by
  have := E9_9r_full ES
  have := E9_9r_faithful ES
  have hR := E9_9p_iotaR_comp ES QA'.bimodPres E9_9_paper_uber.bimodPres E9_9q_Phi (E9_9q_resp ES) E9_9q_inclR
  obtain ⟨e, he⟩ := E9_9p_Miso ES QA'.bimodPres E9_9_paper_uber.bimodPres
    (CxtE.mapK (Signature.Hom.toKHom E9_9q_Phi) (E9_9q_resp ES))
    (Functor.FullyFaithful.ofFullyFaithful (CxtE.mapK (Signature.Hom.toKHom E9_9q_Phi) (E9_9q_resp ES)))
    (congrArg (fun K => E58.collageIncl ES ⋙ K) hR)
    (op (QA'.resultSchema.sortObj ES (.inl ResNode.star)))
    (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap))) rfl
  refine ⟨e, fun τ y => ?_, fun τ y => ?_⟩
  swap
  · erw [he, E9_9r_fT, AlgDB.Syntax.E8_39.E8_39_MrElt E9_9_paper_uber.bimodPres ES]
    have key2 : HEq ((CxtE.mapK (Signature.Hom.toKHom E9_9q_Phi) (E9_9q_resp ES)).map
          ((Quotient.functor (homRel (QA'.bimodPres.Etot ES))).map QA'.genHom ≫
            (QA'.bimodPres.ιR ES).map ((Quotient.functor (homRel (E58.Etot ES))).map
              (AlgPresentation.singleTo ((QA.Qr (Var.map Sum.inr y)).subst keys)))))
        ((BimodPres.ιL ES E9_9_paper_uber.bimodPres).map
          ((SchemaPres.collageIncl ES E9_9_paper_uber.resultSchema).map (E9_9r_fa ES y))) := by
      unfold E9_9r_fa
      rw [Functor.map_comp, Functor.map_comp]
      refine heq_of_eq ?_
      erw [Functor.map_comp]
      show (Quotient.functor (homRel (E9_9_paper_uber.bimodPres.Etot ES))).map
          (CtxHom.translate (Signature.Hom.toKHom E9_9q_Phi) QA'.genHom) ≫
        (Quotient.functor (homRel (E9_9_paper_uber.bimodPres.Etot ES))).map
          (CtxHom.translate (Signature.Hom.toKHom E9_9q_Phi)
            (CtxHom.translate (Signature.Hom.toKHom QA'.bimodSig.inclR)
              (AlgPresentation.singleTo ((QA.Qr (Var.map Sum.inr y)).subst keys)))) =
        (Quotient.functor (homRel (E9_9_paper_uber.bimodPres.Etot ES))).map
          (CtxHom.translate (Signature.Hom.toKHom E9_9_paper_uber.bimodSig.inclL)
            (AlgPresentation.singleTo (Term.app (S := E9_9_paper_uber.resultSchema.sig)
              (.inl ⟨.Ap, .A, E9_9_paper_Edge.f⟩) (Term.args1 (.var .zero)) :
                Term E9_9_paper_uber.resultSchema.sig [.inl .Ap] (.inl .A)))) ≫
        (Quotient.functor (homRel (E9_9_paper_uber.bimodPres.Etot ES))).map
          (CtxHom.translate (Signature.Hom.toKHom E9_9_paper_uber.bimodSig.inclL)
            (AlgPresentation.singleTo (Term.app (S := E9_9_paper_uber.resultSchema.sig)
              (.inr (.inl ⟨.A, τ, y⟩)) (Term.args1 (.var .zero)) :
                Term E9_9_paper_uber.resultSchema.sig [.inl .A] (.inr τ))))
      refine ((Quotient.functor _).map_comp _ _).symm.trans (Eq.trans ?_ ((Quotient.functor _).map_comp _ _))
      refine (Quotient.functor_map_eq_iff _ _ _).2 ?_
      intro s z
      cases z with
      | succ z => exact nomatch z
      | zero =>
        have h1 := E9_9r_tv_subst (Signature.Hom.toKHom E9_9q_Phi)
          (CtxHom.translate (Signature.Hom.toKHom QA'.bimodSig.inclR)
            (AlgPresentation.singleTo ((QA.Qr (Var.map Sum.inr y)).subst keys)) .zero) QA'.genHom
        refine E9_9p_prov_heq rfl ?_ ?_ (Provable.symm (E9_9r_retA ES y))
        · exact (heq_of_eq (h1.trans (congrArg (Term.translateV _) (QA'.genHom_single _)))).trans
            (E9_9q_rowTerm _)
        · refine heq_of_eq ((E9_9r_tv_subst _ _ _).trans ?_)
          show Term.app _ _ = Term.app _ _
          congr 1
          funext s x
          cases x with
          | succ x => cases x
          | zero =>
            show Term.app _ _ = Term.app _ _
            congr 1
            funext s x
            cases x with
            | zero => rfl
            | succ x => cases x
    erw [(conj_eqToHom_iff_heq _ _ rfl rfl).2 key2]
    exact E9_9r_eq4 (C := CxtE (E9_9_paper_uber.bimodPres.Etot ES)) _ _ _ _ _ _
  erw [he]
  erw [AlgDB.Syntax.E8_39.E8_39_MrElt QA'.bimodPres ES, AlgDB.Syntax.E8_39.E8_39_MrElt E9_9_paper_uber.bimodPres ES]
  have key : (CxtE.mapK (Signature.Hom.toKHom E9_9q_Phi) (E9_9q_resp ES)).map
      ((BimodPres.ιL ES QA'.bimodPres).map ((SchemaPres.collageIncl ES QA'.resultSchema).map (QA'.attArrow ES y))) =
      (BimodPres.ιL ES E9_9_paper_uber.bimodPres).map
        ((SchemaPres.collageIncl ES E9_9_paper_uber.resultSchema).map
          (E9_9_paper_uber.attArrow ES E9_9_paper_Node.Ap y)) := by
    have h : CtxHom.translate (Signature.Hom.toKHom E9_9q_Phi)
      (CtxHom.translate (Signature.Hom.toKHom QA'.bimodSig.inclL) (AlgPresentation.singleTo
        (Term.app (S := QA'.resultSchema.sig) (.inr (.inl ⟨τ, y⟩)) (Term.args1 (.var .zero)) :
          Term QA'.resultSchema.sig [.inl ResNode.star] (.inr τ)))) =
      CtxHom.translate (Signature.Hom.toKHom E9_9_paper_uber.bimodSig.inclL)
        (AlgPresentation.singleTo
        (Term.app (S := E9_9_paper_uber.resultSchema.sig) (.inr (.inl ⟨.Ap, τ, y⟩)) (Term.args1 (.var .zero)) :
          Term E9_9_paper_uber.resultSchema.sig [.inl .Ap] (.inr τ))) := by
      funext s x
      cases x with
      | zero =>
        show Term.app _ _ = Term.app _ _
        congr 1
        funext s x
        cases x with
        | zero => rfl
        | succ x => cases x
      | succ z => exact nomatch z
    exact congrArg (fun m => (Quotient.functor (homRel (E9_9_paper_uber.bimodPres.Etot ES))).map m) h
  erw [Functor.map_comp, key, eqToHom_map]
  exact E9_9p_eq3 _ _ _ _ _

open AlgDB.Paper.E9_9 AlgDB.Bimodule in
theorem E9_9r_Ap_frozen (ES : Set (Equation TypeSig)) :
    ∃ e : (E9_9_paper_uber.bimodule ES).M.obj
        (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap))) ≅ QA'.frozenInst ES,
      (∀ (τ : TypeSig.Srt) (y : Var QA'.Qa τ),
        e.hom.hom.app (E58.sortObj ES (.inr τ))
          (MrElt (E9_9_paper_uber.bimodule ES) (E9_9_paper_uber.resultSchema.entObj .Ap)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (E9_9_paper_uber.attArrow ES .Ap y)) =
        QA'.retElt ES y) ∧
      ∀ (τ : TypeSig.Srt) (y : Var QA.Qa τ),
        e.hom.hom.app (E58.sortObj ES (.inr τ))
          (MrElt (E9_9_paper_uber.bimodule ES) (E9_9_paper_uber.resultSchema.entObj .Ap)
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (E9_9r_fa ES y)) =
        AlgPresentation.evT (AlgPresentation.quotAlg (E58.Etot ES) QA'.frozen)
          (AlgPresentation.gen (E58.Etot ES) QA'.frozen) ((QA.Qr (Var.map Sum.inr y)).subst keys) := by
  obtain ⟨e1, h1, h1'⟩ := E9_9r_Ap_iso ES
  have back : ∀ X (v : (QA'.frozenInst ES).obj.obj X),
      (e1.symm ≪≫ (asIso (QA'.fInst ES)).symm).hom.hom.app X
        (e1.hom.hom.app X ((QA'.fInst ES).hom.app X v)) = v := by
    intro X v
    have hx := congr_fun (congr_arg (fun n => n.app X) (congr_arg (fun m => m.hom) e1.hom_inv_id))
      ((QA'.fInst ES).hom.app X v)
    refine (congr_arg (fun z => (inv (QA'.fInst ES)).hom.app X z) hx).trans ?_
    show ((QA'.fInst ES).hom.app X ≫ (inv (QA'.fInst ES)).hom.app X) v = v
    rw [← NatTrans.comp_app, ← InducedCategory.comp_hom, IsIso.hom_inv_id]
    rfl
  refine ⟨e1.symm ≪≫ (asIso (QA'.fInst ES)).symm, fun τ y => ?_, fun τ y => ?_⟩
  · rw [← h1 τ y, QA'.MrElt_eq_fRet ES y]
    exact back _ _
  · rw [← h1' τ y]
    exact back _ _


/-! ### E9_9r: the `A′`-rows are the transforms `⟨Q_f'⟩/Q_w' → J`; there is exactly one (e′ ↦ 5) -/

open AlgDB.Paper.E9_5_paper in
noncomputable def E9_9r_q (f : QA'.frozenInst ES ⟶ J58) : Fin 7 :=
  SchemaPres.ptEnv J58data J58_sat QA'.frozen f (s := .inl Ent58.emp) Var.zero

theorem E9_9r_ptEnv_eq (f : QA'.frozenInst ES ⟶ J58) :
    SchemaPres.ptEnv J58data J58_sat QA'.frozen f = envOf' (E9_9r_q f) := by
  funext s v
  cases v with
  | zero => rfl
  | succ v => cases v

theorem E9_9r_q_inj : Function.Injective E9_9r_q := fun f g h => by
  apply SchemaPres.instHom_inj J58data J58_sat QA'.frozen
  rw [E9_9r_ptEnv_eq, E9_9r_ptEnv_eq, h]

open AlgDB.Paper.E9_5_paper in
theorem E9_9r_adminE (ρ : Env J58data.interp.car GamI') :
    (E9_3.adminT (Γ := GamI')).eval J58data.interp ρ = strC "Admin" :=
  (Interp.eval_eq_of_provable J58_sat (E9_5p_admin_prov (Γ := GamI')) ρ).trans (adminT_eval' ρ)

theorem E9_9r_range_iff (ρ : Env J58data.interp.car GamI') :
    (∃ f : QA'.frozenInst ES ⟶ J58, SchemaPres.ptEnv J58data J58_sat QA'.frozen f = ρ) ↔
    ∃ f : I'58 ⟶ J58, SchemaPres.ptEnv J58data J58_sat presI' f = ρ := by
  refine (SchemaPres.instHom_range J58data J58_sat QA'.frozen ρ).trans
    (Iff.trans ?_ (SchemaPres.instHom_range J58data J58_sat presI' ρ).symm)
  constructor
  · intro H e he
    rcases he with rfl | rfl
    · exact (H whereAdmin' (Or.inl rfl)).trans ((E9_9r_adminE ρ).trans (adminT_eval' ρ).symm)
    · exact H whereSal' (Or.inr rfl)
  · intro H e he
    rcases he with rfl | rfl
    · exact (H _ (Or.inl rfl)).trans ((adminT_eval' ρ).trans (E9_9r_adminE ρ).symm)
    · exact H _ (Or.inr rfl)

theorem E9_9r_q_eq (f : QA'.frozenInst ES ⟶ J58) : E9_9r_q f = 5 := by
  obtain ⟨m, hm⟩ := (E9_9r_range_iff (envOf' (E9_9r_q f))).1 ⟨f, E9_9r_ptEnv_eq f⟩
  have h1 := congrFun (congrFun ((ptEnv_eq' m).symm.trans hm) (.inl Ent58.emp)) Var.zero
  obtain ⟨hw, hs⟩ := valid_of_exists' m
  change J58_emp _ = E9_9r_q f at h1
  rw [h1] at hw hs
  revert hw hs
  generalize E9_9r_q f = ε
  fin_cases ε <;> decide

theorem E9_9r_q_ex : ∃ f : QA'.frozenInst ES ⟶ J58, E9_9r_q f = 5 := by
  obtain ⟨m, hm⟩ := exists58
  obtain ⟨f, hf⟩ := (E9_9r_range_iff (envOf' 5)).2 ⟨m, (ptEnv_eq' m).trans (by rw [hm])⟩
  exact ⟨f, congrFun (congrFun ((E9_9r_ptEnv_eq f).symm.trans hf) (.inl Ent58.emp)) Var.zero⟩

noncomputable def E9_9r_homEquiv : (QA'.frozenInst ES ⟶ J58) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := E9_9r_q_ex.choose
  left_inv f := E9_9r_q_inj ((E9_9r_q_eq _).trans (E9_9r_q_eq f).symm)
  right_inv _ := Subsingleton.elim _ _

theorem E9_9r_last (f : QA'.frozenInst ES ⟶ J58) :
    J58data.sortEquiv J58_sat (.inr TSort.str)
      (f.hom.app (E58.sortObj ES (.inr TSort.str)) (QA'.retElt ES (.zero : Var QA'.Qa TSort.str))) =
      strC "Euclid" := by
  refine (AlgDB.Paper.E9_5_paper.E9_5p_compat_term QA'.frozen f _).trans ?_
  rw [E9_9r_ptEnv_eq, E9_9r_q_eq]
  rfl


theorem E9_9r_keys_eval :
    ((QA.Qr (Var.map Sum.inr (.zero : Var QA.Qa TSort.str))).subst keys).eval J58data.interp (envOf' 5) =
      strC "Admin" := by
  refine (Term.eval_subst J58data.interp _ keys _).trans ?_
  rfl

open AlgDB.Bimodule in
theorem E9_9r_rowAp (r : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap))) :
    J58data.sortEquiv J58_sat (.inr TSort.str)
      (((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app
        ((Quotient.functor (homRel ES)).obj ⟨[TSort.str]⟩)
        ((E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES .Ap
          (.zero : Var (E9_9_paper_uber.node .Ap).Qa TSort.str)) r)) = strC "Euclid" ∧
    J58data.sortEquiv J58_sat (.inr TSort.str)
      (((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app
        ((Quotient.functor (homRel ES)).obj ⟨[TSort.str]⟩)
        ((E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES .A
          (.zero : Var (E9_9_paper_uber.node .A).Qa TSort.str))
          ((E9_9_paper_Gamma).obj.map
            (E9_9_paper_uber.edgeArrow ES (E9_9_paper_Edge.f : E9_9_paper_Node.Ap ⟶ .A)) r))) =
      strC "Admin" := by
  obtain ⟨e, hattr, hedge⟩ := E9_9r_Ap_frozen ES
  let R : (E9_9_paper_uber.bimodule ES).M.obj (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap))) ⟶ J58 := r
  have hR : ∀ X v, R.hom.app X v = (e.inv ≫ R).hom.app X (e.hom.hom.app X v) := by
    intro X v
    show _ = ((e.hom ≫ e.inv ≫ R).hom.app X) v
    rw [e.hom_inv_id_assoc]
  constructor
  · erw [E9_9p_col .Ap _ r]
    erw [hR, hattr]
    exact E9_9r_last _
  · have hc : (E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES .A
          (.zero : Var (E9_9_paper_uber.node .A).Qa TSort.str))
          ((E9_9_paper_Gamma).obj.map
            (E9_9_paper_uber.edgeArrow ES (E9_9_paper_Edge.f : E9_9_paper_Node.Ap ⟶ .A)) r) =
        (E9_9_paper_Gamma).obj.map (E9_9r_fa ES (.zero : Var QA.Qa TSort.str)) r :=
      by unfold E9_9r_fa; erw [Functor.map_comp]; rfl
    rw [hc]; erw [E9_9r_colG .Ap _ r]
    erw [hR, hedge]
    refine (AlgDB.Paper.E9_5_paper.E9_5p_compat_term QA'.frozen (e.inv ≫ R) _).trans ?_
    erw [E9_9r_ptEnv_eq, E9_9r_q_eq]
    exact E9_9r_keys_eval

theorem E9_9r_eAp : Nonempty ((E9_9_paper_Gamma).obj.obj
    (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap)) ≃ Fin 1) := by
  obtain ⟨e, -, -⟩ := E9_9r_Ap_frozen ES
  exact ⟨(⟨fun row => e.inv ≫ (show (E9_9_paper_uber.bimodule ES).M.obj
      (op (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap))) ⟶ J58 from row),
    fun g => (show _ ⟶ J58 from e.hom ≫ g), fun row => e.hom_inv_id_assoc _,
    fun g => e.inv_hom_id_assoc g⟩ : _ ≃ (QA'.frozenInst ES ⟶ J58)).trans E9_9r_homEquiv⟩


end E9_9r_sec

/-- **9.9 (printed result).** `Γ_N(J)` on the instance `J` of Example 6.3: `A` has three rows and
`A′` has one; the `A`-columns `(dept_name, diff)` of the rows (read through `M_r`, i.e.
`gammaTypeIso` at the attribute arrows) are the printed `(HR, 100)`, `(HR, 150)`, `(Admin, 0)`;
the unique `A′`-row has `last = Euclid` and its key `f` is the `A`-row printed `(Admin, 0)`
(id 3, index 2 of the enumeration). -/
theorem E9_9_paper_table :
    ∃ (eA : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A)) ≃ Fin 3)
      (eAp : (E9_9_paper_Gamma).obj.obj
        (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap)) ≃ Fin 1),
      let col : ∀ {n : E9_9_paper_Node} {τ : TypeSide.TSort}, Var (E9_9_paper_uber.node n).Qa τ →
          (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl n)) →
          Mt58.obj.car τ := fun {n τ} y row =>
        J58data.sortEquiv J58_sat (.inr τ)
          (((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
            ((E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES n y) row))
      (∀ i : Fin 3,
        let row := eA.symm i
        (col (n := .A) (.zero : Var (E9_9_paper_uber.node .A).Qa TSort.str) row,
         col (n := .A) (.succ .zero : Var (E9_9_paper_uber.node .A).Qa TSort.int) row) =
          ![(strC "HR", numC 100), (strC "HR", numC 150), (strC "Admin", numC 0)] i) ∧
      (∀ r : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap)),
        col (n := .Ap) (.zero : Var (E9_9_paper_uber.node .Ap).Qa TSort.str) r = strC "Euclid" ∧
        eA ((E9_9_paper_Gamma).obj.map
          (E9_9_paper_uber.edgeArrow ES (E9_9_paper_Edge.f : E9_9_paper_Node.Ap ⟶ .A)) r) = 2) := by
  obtain ⟨_, eA, hcols, -⟩ := E9_9p_tableA
  obtain ⟨eAp⟩ := E9_9r_eAp
  refine ⟨eA, eAp, fun i => hcols i, fun r => ⟨(E9_9r_rowAp r).1, ?_⟩⟩
  have h2 := (E9_9r_rowAp r).2
  set row' := (E9_9_paper_Gamma).obj.map
    (E9_9_paper_uber.edgeArrow ES (E9_9_paper_Edge.f : E9_9_paper_Node.Ap ⟶ .A)) r with hrow'
  have h1 := congrArg Prod.fst (hcols (eA row'))
  rw [eA.symm_apply_apply] at h1
  simp only at h1
  rw [h2] at h1
  generalize eA row' = i at h1
  fin_cases i
  · exact absurd h1.symm AlgDB.Paper.E7_7T.strC_HR_ne_Admin
  · exact absurd h1.symm AlgDB.Paper.E7_7T.strC_HR_ne_Admin
  · rfl

end AlgDB.Paper.E9_9_paper
