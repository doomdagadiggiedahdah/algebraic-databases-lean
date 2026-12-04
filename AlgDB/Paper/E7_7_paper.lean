import AlgDB.Paper.E5_13_paper
import AlgDB.Paper.E6_17_paper
import AlgDB.Statements
import AlgDB.Paper.P7_12_unit
import AlgDB.Paper.R7_5
import AlgDB.Paper.E7_7_types

/-!
# Example 7.7 (Fig. 6): the left pushforward `Σ_H J`, the Team schema

**Fig. 2 erratum (all declarations below).** The typeside of Fig. 2 as printed is inconsistent
(`TypeSide.TypeEqs_inconsistent`); we use `TypeSide.TypeEqs_strict_paper`, as in
`AlgDB.Paper.E6_17_paper` (`ES`). The Team rows do not depend on the typeside; only the Emp/Dept
columns of `J` and the string constants do.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite TypeSide

namespace E77

/-- Entities of `L` (Example 7.7): those of `S` plus `Team`. -/
inductive Ent | emp | dept | team

/-- Foreign keys of `L`: `mgr, wrk, sec` of `S` plus `on : Emp → Team`, `bel : Team → Dept`. -/
inductive Edge : Ent → Ent → Type
  | mgr : Edge .emp .emp
  | wrk : Edge .emp .dept
  | sec : Edge .dept .emp
  | on : Edge .emp .team
  | bel : Edge .team .dept

instance : Quiver.{0} Ent := ⟨Edge⟩

/-- The graph signature of `L`. -/
abbrev Gsig := Signature.ofQuiver Ent

/-- Apply a foreign key to a path term. -/
def fkL {Γ : Ctx Gsig} {a b : Ent} (e : a ⟶ b) (t : Term Gsig Γ a) : Term Gsig Γ b :=
  Term.app (S := Gsig) ⟨a, b, e⟩ (Term.args1 t)

/-- Path equations of `L`: those of `S` (`mgr.mgr = mgr`, `mgr.wrk = wrk`, `sec.wrk = id`) plus
`mgr.on = on` and `on.bel = wrk` (diagrammatic order). -/
def EeL : Set (Equation Gsig) :=
  { ⟨[.emp], .emp, fkL Edge.mgr (fkL Edge.mgr (.var .zero)), fkL Edge.mgr (.var .zero)⟩,
    ⟨[.emp], .dept, fkL Edge.wrk (fkL Edge.mgr (.var .zero)), fkL Edge.wrk (.var .zero)⟩,
    ⟨[.dept], .dept, fkL Edge.wrk (fkL Edge.sec (.var .zero)), .var .zero⟩,
    ⟨[.emp], .team, fkL Edge.on (fkL Edge.mgr (.var .zero)), fkL Edge.on (.var .zero)⟩,
    ⟨[.emp], .dept, fkL Edge.bel (fkL Edge.on (.var .zero)), fkL Edge.wrk (.var .zero)⟩ }

theorem EeL_unary : Equation.SetIsUnary EeL := by
  rintro e (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- The graph part of `L`. -/
def catL : CatPresentationSyn.{0} := ⟨Ent, EeL, EeL_unary⟩

/-- Attributes of `L`: `sal, last, name` of `S` plus `col : Team → Str`. -/
inductive Att | sal | last | name | col

/-- The profunctor signature of `L`. -/
def sigL : ProfSig Ent TypeSig where
  Att := Att
  src | .sal | .last => .emp | .name => .dept | .col => .team
  tgt | .sal => TSort.int | .last | .name | .col => TSort.str

/-- The observable equation of `S` (23), `x : Emp ⊢ (x.sal ≤ x.mgr.sal) = ⊤`, over `Υ̃_L`. -/
def obsEqL : Equation sigL.tilde :=
  let x : Term sigL.tilde [.inl .emp] (.inl .emp) := .var .zero
  let mgrX : Term sigL.tilde [.inl .emp] (.inl .emp) :=
    Term.app (S := sigL.tilde) (.inl ⟨.emp, .emp, Edge.mgr⟩) (Term.args1 x)
  let sal (t : Term sigL.tilde [.inl .emp] (.inl .emp)) :
      Term sigL.tilde [.inl .emp] (.inr TSort.int) :=
    Term.app (S := sigL.tilde) (.inr (.inl Att.sal)) (Term.args1 t)
  ⟨[.inl .emp], .inr TSort.bool,
    Term.app (S := sigL.tilde) (.inr (.inr TSym.le)) (Term.args2 (sal x) (sal mgrX)),
    Term.app (S := sigL.tilde) (.inr (.inr TSym.top)) Term.args0⟩

/-- `E_o` of `L`: the equations from (23). -/
def EoL : Set (Equation sigL.tilde) := {obsEqL}

theorem EoL_isProf : sigL.IsProfEquations EoL := by
  rintro e (rfl)
  exact ⟨⟨.emp, rfl⟩, ⟨TSort.bool, rfl⟩⟩

/-- **Example 7.7**: the presentation of `L` (Fig. 6, left). Fig. 2 erratum: observable equations
are interpreted through the corrected typeside. -/
def L77 : SchemaPres TypeSig := ⟨catL, ⟨sigL, EoL, EoL_isProf⟩⟩

/-- Entity inclusion `S ⊆ L`. -/
def incEnt : E58.Ent58 → Ent | .emp => .emp | .dept => .dept

/-- Edge inclusion. -/
def incEdge : {a b : E58.Ent58} → E58.Edge58 a b → Edge (incEnt a) (incEnt b)
  | _, _, .mgr => .mgr | _, _, .wrk => .wrk | _, _, .sec => .sec

/-- Attribute inclusion. -/
def incAtt : E58.Att58 → Att | .sal => .sal | .last => .last | .name => .name

/-- Graph part of `H`. -/
def kgH : KHom (Signature.ofQuiver E58.Ent58) Gsig where
  onSrt := incEnt
  onSym := fun ⟨a, b, e⟩ => fkL (incEdge e) (.var .zero)

/-- Attribute images of `H`: `att ↦ x.att`. -/
def αH (att : E58.sig58.Att) :
    Term L77.sig [Sum.inl (kgH.onSrt (E58.sig58.src att))] (Sum.inr (E58.sig58.tgt att)) :=
  match att with
  | .sal => Term.app (S := L77.sig) (Sum.inr (Sum.inl Att.sal)) (Term.args1 (Term.var Var.zero))
  | .last => Term.app (S := L77.sig) (Sum.inr (Sum.inl Att.last)) (Term.args1 (Term.var Var.zero))
  | .name => Term.app (S := L77.sig) (Sum.inr (Sum.inl Att.name)) (Term.args1 (Term.var Var.zero))

theorem E7_7_tv_fk {Γ : Ctx (Signature.ofQuiver E58.Ent58)} {a b : E58.Ent58}
    (e : E58.Edge58 a b) (t : Term (Signature.ofQuiver E58.Ent58) Γ a) :
    (E58.fk e t).translateV kgH = fkL (incEdge e) (t.translateV kgH) := by
  unfold Term.translateV E58.fk
  show Term.subst (fkL (incEdge e) (Term.var Var.zero)) _ = _
  unfold fkL
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E7_7_tv_var {Γ : Ctx (Signature.ofQuiver E58.Ent58)} {a : E58.Ent58}
    (x : Var Γ a) : (Term.var x : Term _ Γ a).translateV kgH = Term.var (Var.map _ x) := rfl

theorem E7_7_ax1 : Provable L77.cat.eqns
    (fkL Edge.mgr (fkL Edge.mgr (Term.var Var.zero)) : Term Gsig [Ent.emp] Ent.emp)
    (fkL Edge.mgr (Term.var Var.zero)) :=
  Provable.ax (⟨[.emp], .emp, fkL Edge.mgr (fkL Edge.mgr (.var .zero)), fkL Edge.mgr (.var .zero)⟩ :
    Equation Gsig) (show _ ∈ EeL from Or.inl rfl)

theorem E7_7_ax2 : Provable L77.cat.eqns
    (fkL Edge.wrk (fkL Edge.mgr (Term.var Var.zero)) : Term Gsig [Ent.emp] Ent.dept)
    (fkL Edge.wrk (Term.var Var.zero)) :=
  Provable.ax (⟨[.emp], .dept, fkL Edge.wrk (fkL Edge.mgr (.var .zero)), fkL Edge.wrk (.var .zero)⟩ :
    Equation Gsig) (show _ ∈ EeL from Or.inr (Or.inl rfl))

theorem E7_7_ax3 : Provable L77.cat.eqns
    (fkL Edge.wrk (fkL Edge.sec (Term.var Var.zero)) : Term Gsig [Ent.dept] Ent.dept)
    (Term.var Var.zero) :=
  Provable.ax (⟨[.dept], .dept, fkL Edge.wrk (fkL Edge.sec (.var .zero)), .var .zero⟩ :
    Equation Gsig) (show _ ∈ EeL from Or.inr (Or.inr (Or.inl rfl)))

theorem H_respG : kgH.Resp E58.cat58.eqns L77.cat.eqns := by
  rintro e (rfl | rfl | rfl)
  · simp only [E7_7_tv_fk, E7_7_tv_var]
    exact E7_7_ax1
  · simp only [E7_7_tv_fk, E7_7_tv_var]
    exact E7_7_ax2
  · simp only [E7_7_tv_fk, E7_7_tv_var]
    exact E7_7_ax3

abbrev E7_7_T : KHom E58.sig58.tilde sigL.tilde := SchemaPres.buildKT (P := E58) (Q := L77) kgH αH

theorem E7_7_tv_mgr {Γ : Ctx E58.sig58.tilde} (t : Term E58.sig58.tilde Γ (.inl .emp)) :
    (Term.app (S := E58.sig58.tilde) (.inl ⟨.emp, .emp, E58.Edge58.mgr⟩) (Term.args1 t)).translateV
      E7_7_T =
    Term.app (S := sigL.tilde) (.inl ⟨.emp, .emp, Edge.mgr⟩) (Term.args1 (t.translateV E7_7_T)) := by
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E7_7_tv_sal {Γ : Ctx E58.sig58.tilde} (t : Term E58.sig58.tilde Γ (.inl .emp)) :
    (Term.app (S := E58.sig58.tilde) (.inr (.inl E58.Att58.sal)) (Term.args1 t)).translateV
      E7_7_T =
    Term.app (S := sigL.tilde) (.inr (.inl Att.sal)) (Term.args1 (t.translateV E7_7_T)) := by
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E7_7_tv_le {Γ : Ctx E58.sig58.tilde} (t u : Term E58.sig58.tilde Γ (.inr TSort.int)) :
    (Term.app (S := E58.sig58.tilde) (.inr (.inr TSym.le)) (Term.args2 t u)).translateV
      E7_7_T =
    Term.app (S := sigL.tilde) (.inr (.inr TSym.le))
      (Term.args2 (t.translateV E7_7_T) (u.translateV E7_7_T)) := by
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => exact nomatch z

theorem E7_7_obs_mem (ES : Set (Equation TypeSig)) :
    Provable (L77.Etot ES) obsEqL.lhs obsEqL.rhs :=
  Provable.ax obsEqL (show obsEqL ∈ L77.Etot ES from Or.inr rfl)

theorem H_respO (ES : Set (Equation TypeSig)) :
    ∀ e ∈ E58.prof.eqns, Provable (L77.Etot ES)
      (e.lhs.translateV (SchemaPres.buildKT (P := E58) (Q := L77) kgH αH))
      (e.rhs.translateV (SchemaPres.buildKT (P := E58) (Q := L77) kgH αH)) := by
  rintro e (rfl)
  have h1 : E58.obsEq.lhs.translateV (SchemaPres.buildKT (P := E58) (Q := L77) kgH αH) =
      obsEqL.lhs := by
    refine (E7_7_tv_le _ _).trans ?_
    unfold obsEqL
    refine congrArg (Term.app _) ?_
    funext s x
    cases x with
    | zero => exact E7_7_tv_sal (Term.var Var.zero)
    | succ y => cases y with
      | zero =>
        exact (E7_7_tv_sal (Term.app (S := E58.sig58.tilde) (.inl ⟨.emp, .emp, E58.Edge58.mgr⟩)
          (Term.args1 (Term.var Var.zero)))).trans
          (congrArg (fun u => Term.app (S := sigL.tilde) (.inr (.inl Att.sal)) (Term.args1 u))
            (E7_7_tv_mgr (Term.var Var.zero)))
      | succ z => exact nomatch z
  have h2 : E58.obsEq.rhs.translateV (SchemaPres.buildKT (P := E58) (Q := L77) kgH αH) =
      obsEqL.rhs := by
    refine congrArg (Term.app _) ?_
    funext s x
    exact nomatch x
  rw [h1, h2]
  exact E7_7_obs_mem ES

/-- **Example 7.7**: the label-preserving inclusion `H : S → L`. Fig. 2 erratum: any `ES`. -/
def H (ES : Set (Equation TypeSig)) : SchemaMapping (E58.schema ES) (L77.schema ES) :=
  (SchemaPres.PresMor.build kgH αH H_respG (H_respO ES)).toMapping

/-! ### Helpers for `H_fullyFaithful` -/

theorem E7_7_fkL_subst {Γ Θ : Ctx Gsig} {a b : Ent} (e : a ⟶ b) (t : Term Gsig Θ a)
    (σ : CtxHom Γ Θ) : (fkL e t).subst σ = fkL e (t.subst σ) := by
  unfold fkL
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E7_7_fkL_congr {E : Set (Equation Gsig)} {Γ : Ctx Gsig} {a b : Ent} (e : a ⟶ b)
    {t t' : Term Gsig Γ a} (h : Provable E t t') : Provable E (fkL e t) (fkL e t') := by
  refine Provable.congr _ fun s x => ?_
  cases x with
  | zero => exact h
  | succ y => exact nomatch y

theorem E7_7_single_zero {Γ : Ctx Gsig} {a : Ent} (u : Term Gsig Γ a) :
    (Term.var Var.zero : Term Gsig [a] a).subst (CtxHom.single u) = u := rfl

theorem E7_7_axI {Γ : Ctx Gsig} {a b : Ent} {l r : Term Gsig [a] b} {u : Term Gsig Γ a}
    (he : (⟨[a], b, l, r⟩ : Equation Gsig) ∈ EeL) :
    Provable L77.cat.eqns (l.subst (CtxHom.single u)) (r.subst (CtxHom.single u)) :=
  (Provable.ax _ he).subst (CtxHom.single u)

theorem E7_7_axL1 {Γ : Ctx Gsig} (u : Term Gsig Γ .emp) :
    Provable L77.cat.eqns (fkL Edge.mgr (fkL Edge.mgr u)) (fkL Edge.mgr u) := by
  have h := E7_7_axI (u := u) (l := fkL Edge.mgr (fkL Edge.mgr (.var .zero)))
    (r := fkL Edge.mgr (.var .zero)) (Or.inl rfl)
  simpa only [E7_7_fkL_subst, E7_7_single_zero] using h

theorem E7_7_axL2 {Γ : Ctx Gsig} (u : Term Gsig Γ .emp) :
    Provable L77.cat.eqns (fkL Edge.wrk (fkL Edge.mgr u)) (fkL Edge.wrk u) := by
  have h := E7_7_axI (u := u) (l := fkL Edge.wrk (fkL Edge.mgr (.var .zero)))
    (r := fkL Edge.wrk (.var .zero)) (Or.inr (Or.inl rfl))
  simpa only [E7_7_fkL_subst, E7_7_single_zero] using h

theorem E7_7_axL4 {Γ : Ctx Gsig} (u : Term Gsig Γ .emp) :
    Provable L77.cat.eqns (fkL Edge.on (fkL Edge.mgr u)) (fkL Edge.on u) := by
  have h := E7_7_axI (u := u) (l := fkL Edge.on (fkL Edge.mgr (.var .zero)))
    (r := fkL Edge.on (.var .zero)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  simpa only [E7_7_fkL_subst, E7_7_single_zero] using h

theorem E7_7_axL5 {Γ : Ctx Gsig} (u : Term Gsig Γ .emp) :
    Provable L77.cat.eqns (fkL Edge.bel (fkL Edge.on u)) (fkL Edge.wrk u) := by
  have h := E7_7_axI (u := u) (l := fkL Edge.bel (fkL Edge.on (.var .zero)))
    (r := fkL Edge.wrk (.var .zero)) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simpa only [E7_7_fkL_subst, E7_7_single_zero] using h

/-- The retraction `L → S` on the graph signature: `Team ↦ Dept`, `on ↦ wrk`, `bel ↦ id`. -/
def kgR : KHom Gsig E58.G where
  onSrt | .emp => .emp | .dept => .dept | .team => .dept
  onSym
    | ⟨.emp, .emp, .mgr⟩ => E58.fk E58.Edge58.mgr (Term.var Var.zero)
    | ⟨.emp, .dept, .wrk⟩ => E58.fk E58.Edge58.wrk (Term.var Var.zero)
    | ⟨.dept, .emp, .sec⟩ => E58.fk E58.Edge58.sec (Term.var Var.zero)
    | ⟨.emp, .team, .on⟩ => E58.fk E58.Edge58.wrk (Term.var Var.zero)
    | ⟨.team, .dept, .bel⟩ => Term.var Var.zero

theorem E7_7_tvR_mgr {Γ : Ctx Gsig} (t : Term Gsig Γ .emp) :
    (fkL Edge.mgr t).translateV kgR = E58.fk E58.Edge58.mgr (t.translateV kgR) := by
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E7_7_tvR_wrk {Γ : Ctx Gsig} (t : Term Gsig Γ .emp) :
    (fkL Edge.wrk t).translateV kgR = E58.fk E58.Edge58.wrk (t.translateV kgR) := by
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E7_7_tvR_sec {Γ : Ctx Gsig} (t : Term Gsig Γ .dept) :
    (fkL Edge.sec t).translateV kgR = E58.fk E58.Edge58.sec (t.translateV kgR) := by
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E7_7_tvR_on {Γ : Ctx Gsig} (t : Term Gsig Γ .emp) :
    (fkL Edge.on t).translateV kgR = E58.fk E58.Edge58.wrk (t.translateV kgR) := by
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E7_7_tvR_bel {Γ : Ctx Gsig} (t : Term Gsig Γ .team) :
    (fkL Edge.bel t).translateV kgR = t.translateV kgR := rfl

theorem E7_7_R_resp : kgR.Resp L77.cat.eqns E58.cat58.eqns := by
  rintro e (rfl | rfl | rfl | rfl | rfl)
  · simp only [E7_7_tvR_mgr]
    exact E58Twin.ax1 _
  · simp only [E7_7_tvR_mgr, E7_7_tvR_wrk]
    exact E58Twin.ax2 _
  · simp only [E7_7_tvR_sec, E7_7_tvR_wrk]
    exact E58Twin.ax3 _
  · simp only [E7_7_tvR_mgr, E7_7_tvR_on]
    exact E58Twin.ax2 _
  · simp only [E7_7_tvR_on, E7_7_tvR_bel, E7_7_tvR_wrk]
    exact Provable.refl _

theorem E7_7_fk_eta {Γ : Ctx E58.G} {a b : E58.Ent58} (e : E58.Edge58 a b)
    (args : ∀ ⦃s : E58.G.Srt⦄, Var (E58.G.dom ⟨a, b, e⟩) s → Term E58.G Γ s) :
    (Term.app (S := E58.G) ⟨a, b, e⟩ args : Term E58.G Γ b) = E58.fk e (args Var.zero) := by
  unfold E58.fk
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E7_7_RH : ∀ (a : E58.Ent58) {c : E58.G.Srt} (g : Term E58.G [a] c),
    HEq ((g.translateV kgH).translateV kgR) g := by
  intro a
  cases a <;>
  · intro c g
    induction g with
    | var x =>
      cases x with
      | zero => exact HEq.rfl
      | succ y => exact nomatch y
    | app f args ih =>
      rcases f with ⟨c1, c2, e⟩
      have ih0 := ih Var.zero
      cases e with
      | mgr =>
        rw [E7_7_fk_eta E58.Edge58.mgr args]
        have h1 : ((E58.fk E58.Edge58.mgr (args Var.zero)).translateV kgH) =
          fkL Edge.mgr ((args Var.zero).translateV kgH) := E7_7_tv_fk _ _
        have h2 := E7_7_tvR_mgr ((args Var.zero).translateV kgH)
        have ih1 := eq_of_heq ih0
        exact heq_of_eq ((congrArg (Term.translateV kgR) h1).trans
          (h2.trans (congrArg (E58.fk E58.Edge58.mgr) ih1)))
      | wrk =>
        rw [E7_7_fk_eta E58.Edge58.wrk args]
        have h1 : ((E58.fk E58.Edge58.wrk (args Var.zero)).translateV kgH) =
          fkL Edge.wrk ((args Var.zero).translateV kgH) := E7_7_tv_fk _ _
        have h2 := E7_7_tvR_wrk ((args Var.zero).translateV kgH)
        have ih1 := eq_of_heq ih0
        exact heq_of_eq ((congrArg (Term.translateV kgR) h1).trans
          (h2.trans (congrArg (E58.fk E58.Edge58.wrk) ih1)))
      | sec =>
        rw [E7_7_fk_eta E58.Edge58.sec args]
        have h1 : ((E58.fk E58.Edge58.sec (args Var.zero)).translateV kgH) =
          fkL Edge.sec ((args Var.zero).translateV kgH) := E7_7_tv_fk _ _
        have h2 := E7_7_tvR_sec ((args Var.zero).translateV kgH)
        have ih1 := eq_of_heq ih0
        exact heq_of_eq ((congrArg (Term.translateV kgR) h1).trans
          (h2.trans (congrArg (E58.fk E58.Edge58.sec) ih1)))

theorem E7_7_prov_of_eq {E : Set (Equation Gsig)} {Γ : Ctx Gsig} {s : Gsig.Srt}
    {t t' : Term Gsig Γ s} (h : t = t') : Provable E t t' := h ▸ Provable.refl _

theorem E7_7_fkL_eta {Γ : Ctx Gsig} {a b : Ent} (e : Edge a b)
    (args : ∀ ⦃s : Gsig.Srt⦄, Var (Gsig.dom ⟨a, b, e⟩) s → Term Gsig Γ s) :
    (Term.app (S := Gsig) ⟨a, b, e⟩ args : Term Gsig Γ b) = fkL e (args Var.zero) := by
  unfold fkL
  refine congrArg (Term.app _) ?_
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

/-- Faithfulness at the level of terms. -/
theorem E7_7_reflect (a b : E58.Ent58) (σ τ : Term E58.G [a] b)
    (h : Provable L77.cat.eqns (σ.translateV kgH) (τ.translateV kgH)) :
    Provable E58.cat58.eqns σ τ := by
  have h' := Provable.translateV E7_7_R_resp h
  have h1 := E7_7_RH a σ
  have h2 := E7_7_RH a τ
  cases a <;> cases b <;>
  · rw [eq_of_heq h1, eq_of_heq h2] at h'
    exact h'

/-- The motive for fullness. -/
def E7_7_FM (a : E58.Ent58) : (c : Ent) → Term Gsig [incEnt a] c → Prop
  | .emp, t => ∃ g : Term E58.G [a] E58.Ent58.emp, Provable L77.cat.eqns (g.translateV kgH) t
  | .dept, t => ∃ g : Term E58.G [a] E58.Ent58.dept, Provable L77.cat.eqns (g.translateV kgH) t
  | .team, t => ∃ g : Term E58.G [a] E58.Ent58.emp,
      Provable L77.cat.eqns (fkL Edge.on (g.translateV kgH)) t

theorem E7_7_full_aux (a : E58.Ent58) : ∀ {c : Gsig.Srt} (t : Term Gsig [incEnt a] c),
    E7_7_FM a c t := by
  intro c t
  induction t with
  | var x =>
    cases x with
    | zero => cases a <;> exact ⟨Term.var Var.zero, Provable.refl _⟩
    | succ y => exact nomatch y
  | app f args ih =>
    rcases f with ⟨c1, c2, e⟩
    have ih0 := ih Var.zero
    have hη := E7_7_fkL_eta e args
    cases e with
    | mgr =>
      obtain ⟨g, hg⟩ := ih0
      refine ⟨E58.fk E58.Edge58.mgr g, ?_⟩
      have h1 : ((E58.fk E58.Edge58.mgr g).translateV kgH) =
        fkL Edge.mgr (g.translateV kgH) := E7_7_tv_fk _ _
      exact (E7_7_prov_of_eq h1).trans ((E7_7_fkL_congr _ hg).trans (E7_7_prov_of_eq hη.symm))
    | wrk =>
      obtain ⟨g, hg⟩ := ih0
      refine ⟨E58.fk E58.Edge58.wrk g, ?_⟩
      have h1 : ((E58.fk E58.Edge58.wrk g).translateV kgH) =
        fkL Edge.wrk (g.translateV kgH) := E7_7_tv_fk _ _
      exact (E7_7_prov_of_eq h1).trans ((E7_7_fkL_congr _ hg).trans (E7_7_prov_of_eq hη.symm))
    | sec =>
      obtain ⟨g, hg⟩ := ih0
      refine ⟨E58.fk E58.Edge58.sec g, ?_⟩
      have h1 : ((E58.fk E58.Edge58.sec g).translateV kgH) =
        fkL Edge.sec (g.translateV kgH) := E7_7_tv_fk _ _
      exact (E7_7_prov_of_eq h1).trans ((E7_7_fkL_congr _ hg).trans (E7_7_prov_of_eq hη.symm))
    | on =>
      obtain ⟨g, hg⟩ := ih0
      exact ⟨g, (E7_7_fkL_congr _ hg).trans (E7_7_prov_of_eq hη.symm)⟩
    | bel =>
      obtain ⟨g, hg⟩ := ih0
      refine ⟨E58.fk E58.Edge58.wrk g, ?_⟩
      have h1 : ((E58.fk E58.Edge58.wrk g).translateV kgH) =
        fkL Edge.wrk (g.translateV kgH) := E7_7_tv_fk _ _
      exact (E7_7_prov_of_eq h1).trans ((E7_7_axL5 _).symm.trans
        ((E7_7_fkL_congr _ hg).trans (E7_7_prov_of_eq hη.symm)))

theorem E7_7_full_term (a b : E58.Ent58) (t : Term Gsig [incEnt a] (incEnt b)) :
    ∃ g : Term E58.G [a] b, Provable L77.cat.eqns (g.translateV kgH) t := by
  have := E7_7_full_aux a t
  cases b <;> exact this

theorem E7_7_E_faithful (ES : Set (Equation TypeSig)) : (H ES).E.Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨⟨⟨Γ⟩⟩, a, ha⟩ := X
    change Γ = [a] at ha
    subst ha
    obtain ⟨⟨⟨Θ⟩⟩, b, hb⟩ := Y
    change Θ = [b] at hb
    subst hb
    rcases f with ⟨φ⟩
    rcases g with ⟨ψ⟩
    obtain ⟨σ, rfl⟩ : ∃ σ : (⟨[a]⟩ : Cxt (Signature.ofQuiver E58.Ent58)) ⟶ ⟨[b]⟩,
        (Quotient.functor (homRel E58.cat58.eqns)).map σ = φ :=
      ⟨Quot.out φ, Quot.out_eq _⟩
    obtain ⟨τ, rfl⟩ : ∃ τ : (⟨[a]⟩ : Cxt (Signature.ofQuiver E58.Ent58)) ⟶ ⟨[b]⟩,
        (Quotient.functor (homRel E58.cat58.eqns)).map τ = ψ :=
      ⟨Quot.out ψ, Quot.out_eq _⟩
    have h'' : (Quotient.functor (homRel L77.cat.eqns)).map
        (CtxHom.translate kgH σ) =
        (Quotient.functor (homRel L77.cat.eqns)).map (CtxHom.translate kgH τ) :=
      congrArg (fun k => k.hom) h
    have hh := (Quotient.functor_map_eq_iff (homRel L77.cat.eqns) _ _).1 h'' Var.zero
    apply ObjectProperty.hom_ext
    refine (Quotient.functor_map_eq_iff (homRel E58.cat58.eqns) _ _).2 (fun s y => ?_)
    cases y with
    | zero => exact E7_7_reflect a b _ _ hh
    | succ z => exact nomatch z

theorem E7_7_E_full (ES : Set (Equation TypeSig)) : (H ES).E.Full where
  map_surjective {X Y} f := by
    obtain ⟨⟨⟨Γ⟩⟩, a, ha⟩ := X
    change Γ = [a] at ha
    subst ha
    obtain ⟨⟨⟨Θ⟩⟩, b, hb⟩ := Y
    change Θ = [b] at hb
    subst hb
    obtain ⟨σ', hσ'⟩ : ∃ σ' : (⟨[incEnt a]⟩ : Cxt Gsig) ⟶ ⟨[incEnt b]⟩,
        (Quotient.functor (homRel L77.cat.eqns)).map σ' = f.hom :=
      ⟨Quot.out f.hom, Quot.out_eq _⟩
    obtain ⟨g, hg⟩ := E7_7_full_term a b (σ' Var.zero)
    refine ⟨ObjectProperty.homMk
      ((Quotient.functor (homRel E58.cat58.eqns)).map
        (X := (⟨[a]⟩ : Cxt (Signature.ofQuiver E58.Ent58))) (Y := ⟨[b]⟩) (CtxHom.single g)), ?_⟩
    apply ObjectProperty.hom_ext
    change (Quotient.functor (homRel L77.cat.eqns)).map
        (CtxHom.translate kgH (CtxHom.single g)) = f.hom
    rw [← hσ']
    refine (Quotient.functor_map_eq_iff (homRel L77.cat.eqns) _ _).2 (fun s y => ?_)
    cases y with
    | zero => exact hg
    | succ z => exact nomatch z

/-- **Example 7.7** (paper l. 3796: "The functor H̃_e : S̃_e → L̃_e is an inclusion"): the entity
part `H_e` of `H` is fully faithful. (The collage functor of `H` is *not* full: `x.on.col` is an
observable `Emp → Str` of `L` with no preimage in `S`.) Full faithfulness of `H_e` is our reading of "inclusion";
the paper does not state it. Fig. 2 erratum: any `ES`. -/
theorem H_fullyFaithful (ES : Set (Equation TypeSig)) : Nonempty (H ES).E.FullyFaithful :=
  haveI := E7_7_E_full ES
  haveI := E7_7_E_faithful ES
  ⟨Functor.FullyFaithful.ofFullyFaithful (H ES).E⟩

/-- `H` preserves the labels on objects (`H(Emp) = Emp`, `H(Dept) = Dept`). Fig. 2 erratum: any
`ES`. -/
theorem H_obj (ES : Set (Equation TypeSig)) (a : E58.Ent58) :
    (H ES).collage.obj (E58.sortObj ES (.inl a)) = L77.sortObj ES (.inl (incEnt a)) := by
  cases a <;> rfl

/-- The generating foreign key `e : a → b` of `L` as a morphism of the collage. -/
def edgeMor (ES : Set (Equation TypeSig)) {a b : Ent} (e : a ⟶ b) :
    L77.sortObj ES (.inl a) ⟶ L77.sortObj ES (.inl b) :=
  ObjectProperty.homMk ((Quotient.functor (homRel L77.cat.eqns)).map
    (CtxHom.single (fkL e (Term.var Var.zero)) : CtxHom [a] [b]))

/-- The attribute `col : Team → Str` as a morphism of the collage. -/
def colMor (ES : Set (Equation TypeSig)) :
    L77.sortObj ES (.inl Ent.team) ⟶ L77.sortObj ES (.inr TSort.str) :=
  SchemaPres.obsClass (ES := ES) (P := L77) Ent.team TSort.str
    (SchemaPres.attGen (P := L77) Att.col)

/-! ### Route A, step 3: reduct of an interpretation along a `KHom` -/

section E7_7_Reduct

variable {U T : Signature.{u}}

/-- Reduct of an interpretation along a `KHom` (symbols to terms). -/
def E7_7_reductK (K : KHom U T) (M : Interp T) : Interp U where
  car s := M.car (K.onSrt s)
  op f ρ := Term.eval M (Env.ofMapC (car := M.car) K.onSrt (U.dom f) (fun _ y => ρ y)) (K.onSym f)

theorem E7_7_eval_ofMap (M : Interp T) (g : U.Srt → T.Srt) {Δ : Ctx T} (ρ : Env M.car Δ) :
    ∀ (l : List U.Srt) (h : ∀ ⦃s : U.Srt⦄, Var l s → Term T Δ (g s)),
    (fun _ y => Term.eval M ρ (CtxHom.ofMap g l h y) : Env M.car (l.map g)) =
      Env.ofMapC (car := M.car) g l (fun _ z => Term.eval M ρ (h z))
  | [], _ => by funext s y; exact nomatch y
  | _ :: l, h => by
    funext s y
    match s, y with
    | _, .zero => rfl
    | _, .succ y =>
      exact congrFun (congrFun (E7_7_eval_ofMap M g ρ l (fun _ z => h z.succ)) _) y

theorem E7_7_eval_translateV (K : KHom U T) (M : Interp T) {Δ : Ctx U}
    (ρ : Env M.car (Δ.map K.onSrt)) {s : U.Srt} (t : Term U Δ s) :
    Term.eval M ρ (t.translateV K) =
      Term.eval (E7_7_reductK K M) (fun _ y => ρ (Var.map K.onSrt y)) t := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show Term.eval M ρ ((K.onSym f).subst
      (CtxHom.ofMap K.onSrt (U.dom f) (fun _ y => (a y).translateV K))) = _
    rw [Term.eval_subst, E7_7_eval_ofMap]
    exact congrArg (fun r => Term.eval M (Env.ofMapC (car := M.car) K.onSrt (U.dom f) r)
      (K.onSym f)) (by funext s z; exact ih z)

/-- `Env (reductK K M).car Γ ≃ Env M.car (Γ.map K.onSrt)`. -/
def E7_7_envK (K : KHom U T) (M : Interp T) (Γ : Ctx U) :
    Env (E7_7_reductK K M).car Γ ≃ Env M.car (Γ.map K.onSrt) where
  toFun ρ := Env.ofMapC (car := M.car) K.onSrt Γ (fun _ y => ρ y)
  invFun ρ := fun _ y => ρ (Var.map K.onSrt y)
  left_inv ρ := by
    funext s y
    exact Env.ofMapC_map (car := M.car) K.onSrt Γ (fun _ y => ρ y) y
  right_inv ρ := by
    funext s y
    induction Γ with
    | nil => exact nomatch y
    | cons a l ih =>
      match s, y with
      | _, .zero => rfl
      | _, .succ y => exact ih (fun _ z => ρ z.succ) y

theorem E7_7_eval_translateV' (K : KHom U T) (M : Interp T) {Δ : Ctx U}
    (ρ : Env (E7_7_reductK K M).car Δ) {s : U.Srt} (t : Term U Δ s) :
    Term.eval M (E7_7_envK K M Δ ρ) (t.translateV K) = Term.eval (E7_7_reductK K M) ρ t := by
  rw [E7_7_eval_translateV]
  exact congrArg (fun r => Term.eval (E7_7_reductK K M) r t) ((E7_7_envK K M Δ).left_inv ρ)

theorem E7_7_sat_reductK (K : KHom U T) {E : Set (Equation U)} {E' : Set (Equation T)}
    (hK : K.Resp E E') {M : Interp T} (hM : M.Sat E') : (E7_7_reductK K M).Sat E := by
  intro e he ρ
  rw [← E7_7_eval_translateV', ← E7_7_eval_translateV']
  exact Interp.eval_eq_of_provable hM (hK e he) _

end E7_7_Reduct


/-! ### Route A, step 3a: reduct of models, and `Kstar ∘ FE ≅ FE ∘ reduct` -/

section E7_7_Step3

variable {U T : Signature.{u}}

theorem E7_7_hom_eval {M N : Interp T} (h : M ⟶ N) {Γ : Ctx T} (ρ : Env M.car Γ) {s : T.Srt}
    (t : Term T Γ s) : h.app s (Term.eval M ρ t) = Term.eval N (fun _ x => h.app _ (ρ x)) t := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show h.app _ (M.op f (fun _ y => Term.eval M ρ (a y))) =
      N.op f (fun _ y => Term.eval N (fun _ x => h.app _ (ρ x)) (a y))
    exact (h.comm f _).trans (congrArg (N.op f) (by funext s' y; exact ih y))

theorem E7_7_ofMapC_hom {M N : Interp T} (h : M ⟶ N) (g : U.Srt → T.Srt) :
    ∀ (l : List U.Srt) (v : ∀ ⦃s : U.Srt⦄, Var l s → M.car (g s)),
    (fun _ x => h.app _ (Env.ofMapC (car := M.car) g l v x) : Env N.car (l.map g)) =
      Env.ofMapC (car := N.car) g l (fun _ y => h.app _ (v y))
  | [], _ => by funext s y; exact nomatch y
  | _ :: l, v => by
    funext s y
    match s, y with
    | _, .zero => rfl
    | _, .succ y => exact congrFun (congrFun (E7_7_ofMapC_hom h g l (fun _ z => v z.succ)) _) y

/-- Reduct of a homomorphism along a `KHom`. -/
def E7_7_reductHom (K : KHom U T) {M N : Interp T} (h : M ⟶ N) :
    E7_7_reductK K M ⟶ E7_7_reductK K N where
  app s a := h.app (K.onSrt s) a
  comm f ρ := by
    show h.app _ (Term.eval M _ (K.onSym f)) = Term.eval N _ (K.onSym f)
    rw [E7_7_hom_eval]
    exact congrArg (fun r => Term.eval N r (K.onSym f)) (E7_7_ofMapC_hom h K.onSrt (U.dom f) _)

variable {P Q : APr.{u}}

/-- Reduct of models along an `APr` morphism. -/
def E7_7_reductE (F : P ⟶ Q) : InterpE Q.eqns ⥤ InterpE P.eqns where
  obj N := ⟨E7_7_reductK F.toKHom N.obj, E7_7_sat_reductK F.toKHom F.resp N.property⟩
  map h := ObjectProperty.homMk (E7_7_reductHom F.toKHom h.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Step 3a (functor level): `Cxt(F) ⋙ FE N ≅ FE (reduct N)`. -/
noncomputable def E7_7_step3aF (F : P ⟶ Q) (N : InterpE Q.eqns) :
    cxtMap F ⋙ ((FE Q.eqns).obj N).obj ≅ ((FE P.eqns).obj ((E7_7_reductE F).obj N)).obj :=
  NatIso.ofComponents (fun X => (E7_7_envK F.toKHom N.obj X.as.ctx).symm.toIso) (by
    intro X Y f
    obtain ⟨σ, rfl⟩ : ∃ σ : X.as ⟶ Y.as, (Quotient.functor (homRel P.eqns)).map σ = f :=
      ⟨Quot.out f, Quot.out_eq f⟩
    ext ρ
    change (E7_7_envK F.toKHom N.obj Y.as.ctx).symm
        (fun _ y => Term.eval N.obj ρ (CtxHom.translate F.toKHom σ y)) =
      fun _ y => Term.eval (E7_7_reductK F.toKHom N.obj)
        ((E7_7_envK F.toKHom N.obj X.as.ctx).symm ρ) (σ y)
    have e1 : (fun _ z => Term.eval N.obj ρ (CtxHom.translate F.toKHom σ z)) =
        Env.ofMapC (car := N.obj.car) F.toKHom.onSrt Y.as.ctx
          (fun _ y => Term.eval N.obj ρ ((σ y).translateV F.toKHom)) :=
      E7_7_eval_ofMap N.obj _ ρ _ _
    rw [e1]
    exact ((E7_7_envK F.toKHom N.obj Y.as.ctx).symm_apply_apply _).trans
      (by funext s y; exact E7_7_eval_translateV F.toKHom N.obj ρ (σ y)))

theorem E7_7_FE_map_app {S : Signature.{u}} (E : Set (Equation S)) {M N : InterpE E} (h : M ⟶ N)
    (Γ : Cxt S) (a : Env M.obj.car Γ.ctx) :
    ((FE E).map h).hom.app ((Quotient.functor (homRel E)).obj Γ) a =
      fun _ y => h.hom.app _ (a y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Phi_map_FEmap E h) Γ) a

theorem E7_7_step3aF_nat {P Q : APr.{u}} (F : P ⟶ Q) {N N' : InterpE Q.eqns} (h : N ⟶ N') :
    Functor.whiskerLeft (cxtMap F) ((FE Q.eqns).map h).hom ≫ (E7_7_step3aF F N').hom =
      (E7_7_step3aF F N).hom ≫ ((FE P.eqns).map ((E7_7_reductE F).map h)).hom := by
  ext X ρ
  obtain ⟨⟨Γ⟩⟩ := X
  have h1 := E7_7_FE_map_app Q.eqns h ⟨Γ.map F.toKHom.onSrt⟩ ρ
  have h2 := E7_7_FE_map_app P.eqns ((E7_7_reductE F).map h) ⟨Γ⟩
    ((E7_7_envK F.toKHom N.obj Γ).symm ρ)
  change (E7_7_envK F.toKHom N'.obj Γ).symm
      (((FE Q.eqns).map h).hom.app ((Quotient.functor (homRel Q.eqns)).obj
        ⟨Γ.map F.toKHom.onSrt⟩) ρ) =
    ((FE P.eqns).map ((E7_7_reductE F).map h)).hom.app
      ((Quotient.functor (homRel P.eqns)).obj ⟨Γ⟩) ((E7_7_envK F.toKHom N.obj Γ).symm ρ)
  rw [h1, h2]
  rfl

variable {S : Signature.{u}} {ES : Set (Equation S)} {P' Q' : SchemaPres S}

/-- Step 3a (algebra level): `Kstar (FE N) ≅ FE (reduct N)`. -/
noncomputable def E7_7_step3a (m : SchemaPres.PresMor ES P' Q') (N : InterpE (Q'.Etot ES)) :
    (SchemaPres.Kstar m).obj ((FE (Q'.Etot ES)).obj N) ≅
      (FE (P'.Etot ES)).obj ((E7_7_reductE m.KT).obj N) :=
  ObjectProperty.isoMk _ (E7_7_step3aF m.KT N)

theorem E7_7_step3a_nat (m : SchemaPres.PresMor ES P' Q') {N N' : InterpE (Q'.Etot ES)}
    (h : N ⟶ N') :
    (SchemaPres.Kstar m).map ((FE _).map h) ≫ (E7_7_step3a m N').hom =
      (E7_7_step3a m N).hom ≫ (FE _).map ((E7_7_reductE m.KT).map h) :=
  ObjectProperty.hom_ext _ (E7_7_step3aF_nat m.KT h)

/-- Instance level: `Δ_F (G_Q N) ≅ G_P (reduct N)`, with `G = FE ⋙ restr`. -/
noncomputable def E7_7_iota (m : SchemaPres.PresMor ES P' Q') (N : InterpE (Q'.Etot ES)) :
    (AlgDB.delta m.toMapping).obj ((Q'.R6_7_restr ES).obj ((FE _).obj N)) ≅
      (P'.R6_7_restr ES).obj ((FE _).obj ((E7_7_reductE m.KT).obj N)) :=
  ((SchemaPres.deltaRestrIso m).app _).symm ≪≫ (P'.R6_7_restr ES).mapIso (E7_7_step3a m N)

theorem E7_7_iota_nat (m : SchemaPres.PresMor ES P' Q') {N N' : InterpE (Q'.Etot ES)}
    (h : N ⟶ N') :
    (AlgDB.delta m.toMapping).map ((Q'.R6_7_restr ES).map ((FE _).map h)) ≫
        (E7_7_iota m N').hom =
      (E7_7_iota m N).hom ≫ (P'.R6_7_restr ES).map ((FE _).map ((E7_7_reductE m.KT).map h)) := by
  have e2 := (SchemaPres.deltaRestrIso m).inv.naturality ((FE (Q'.Etot ES)).map h)
  simp only [Functor.comp_map] at e2
  simp only [E7_7_iota, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv]
  rw [← Category.assoc, e2, Category.assoc, ← Functor.map_comp, E7_7_step3a_nat,
    Functor.map_comp, Category.assoc]

/-- A universal arrow `u : J ⟶ R K` identifies `L J` with `K`, compatibly with the unit. -/
theorem E7_7_univ {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {J : C} {K : D} (u : J ⟶ R.obj K)
    (hu : ∀ N : D, Function.Bijective (fun f : K ⟶ N => u ≫ R.map f)) :
    ∃ θ : L.obj J ≅ K, adj.unit.app J ≫ R.map θ.hom = u := by
  obtain ⟨g, hg⟩ := (hu (L.obj J)).2 (adj.unit.app J)
  have hg' : u ≫ R.map g = adj.unit.app J := hg
  have h1 : adj.unit.app J ≫ R.map ((adj.homEquiv J K).symm u) = u := by
    have := adj.homEquiv_unit J K ((adj.homEquiv J K).symm u)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨⟨(adj.homEquiv J K).symm u, g, ?_, ?_⟩, h1⟩
  · apply (adj.homEquiv J (L.obj J)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
      ← Category.assoc, h1, hg', CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  · apply (hu K).1
    show u ≫ R.map (g ≫ _) = u ≫ R.map (𝟙 K)
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hg', h1,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm

/-- Bijectivity of `f ↦ u ≫ R f` is invariant under isomorphism of the target. -/
theorem E7_7_bij_iso {C D : Type*} [Category C] [Category D] (R : D ⥤ C) {J : C} {K : D}
    (u : J ⟶ R.obj K) {N1 N2 : D} (φ : N1 ≅ N2)
    (h : Function.Bijective (fun f : K ⟶ N1 => u ≫ R.map f)) :
    Function.Bijective (fun f : K ⟶ N2 => u ≫ R.map f) := by
  have e : (fun f : K ⟶ N2 => u ≫ R.map f) = (fun g => g ≫ R.map φ.hom) ∘
      (fun f : K ⟶ N1 => u ≫ R.map f) ∘ (fun f => f ≫ φ.inv) := by
    funext f
    simp only [Function.comp_apply, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      Category.comp_id]
  rw [e]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp h ?_)
  · exact Function.bijective_iff_has_inverse.mpr ⟨fun g => g ≫ R.map φ.inv,
      fun g => by simp [← Functor.map_comp], fun g => by simp [← Functor.map_comp]⟩
  · exact Function.bijective_iff_has_inverse.mpr ⟨fun g => g ≫ φ.hom,
      fun g => by simp, fun g => by simp⟩

/-- Lemma U transferred from models to instances. -/
theorem E7_7_lemmaU_inst (m : SchemaPres.PresMor ES P' Q') (MJ : InterpE (P'.Etot ES))
    (MK : InterpE (Q'.Etot ES)) (uD : MJ ⟶ (E7_7_reductE m.KT).obj MK)
    (hU : ∀ N, Function.Bijective (fun h : MK ⟶ N => uD ≫ (E7_7_reductE m.KT).map h))
    {J : Instance (P'.schema ES)} (e : J ≅ (P'.R6_7_restr ES).obj ((FE _).obj MJ))
    (N' : Instance (Q'.schema ES)) :
    Function.Bijective (fun f : (Q'.R6_7_restr ES).obj ((FE _).obj MK) ⟶ N' =>
      (e.hom ≫ (P'.R6_7_restr ES).map ((FE _).map uD) ≫ (E7_7_iota m MK).inv) ≫
        (AlgDB.delta m.toMapping).map f) := by
  have := Q'.R6_7_essSurj'' ES
  let rQ := Q'.R6_7_restr ES
  let A := rQ.objPreimage N'
  let N := (FE (Q'.Etot ES)).objPreimage A
  let φ : rQ.obj ((FE _).obj N) ≅ N' :=
    rQ.mapIso ((FE _).objObjPreimageIso A) ≪≫ rQ.objObjPreimageIso N'
  refine E7_7_bij_iso (AlgDB.delta m.toMapping) _ φ ?_
  let FFQ := (Functor.FullyFaithful.ofFullyFaithful (FE (Q'.Etot ES))).comp
    (SchemaPres.rFF (ES := ES) Q')
  let FFP := (Functor.FullyFaithful.ofFullyFaithful (FE (P'.Etot ES))).comp
    (SchemaPres.rFF (ES := ES) P')
  have key : (fun f => (e.hom ≫ (P'.R6_7_restr ES).map ((FE _).map uD) ≫ (E7_7_iota m MK).inv) ≫
        (AlgDB.delta m.toMapping).map f) ∘ FFQ.homEquiv =
      (Iso.homCongr e.symm (E7_7_iota m N).symm) ∘ FFP.homEquiv ∘
        (fun h : MK ⟶ N => uD ≫ (E7_7_reductE m.KT).map h) := by
    funext h
    have hn := E7_7_iota_nat m h
    have hn' : (E7_7_iota m MK).inv ≫ (AlgDB.delta m.toMapping).map (rQ.map ((FE _).map h)) =
        (P'.R6_7_restr ES).map ((FE _).map ((E7_7_reductE m.KT).map h)) ≫
          (E7_7_iota m N).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    show (e.hom ≫ (P'.R6_7_restr ES).map ((FE _).map uD) ≫ (E7_7_iota m MK).inv) ≫
        (AlgDB.delta m.toMapping).map (rQ.map ((FE _).map h)) =
      e.symm.inv ≫ (P'.R6_7_restr ES).map ((FE _).map (uD ≫ (E7_7_reductE m.KT).map h)) ≫
        (E7_7_iota m N).symm.hom
    rw [Category.assoc, Category.assoc, hn']
    have hc : (FE (P'.Etot ES)).map (uD ≫ (E7_7_reductE m.KT).map h) =
        (FE _).map uD ≫ (FE _).map ((E7_7_reductE m.KT).map h) := (FE _).map_comp _ _
    rw [hc, (P'.R6_7_restr ES).map_comp, Iso.symm_inv, Iso.symm_hom, Category.assoc]
  have hb : Function.Bijective ((Iso.homCongr e.symm (E7_7_iota m N).symm) ∘ FFP.homEquiv ∘
      (fun h : MK ⟶ N => uD ≫ (E7_7_reductE m.KT).map h)) :=
    (Equiv.bijective _).comp ((Equiv.bijective _).comp (hU N))
  rw [← key] at hb
  exact (Function.Bijective.of_comp_iff _ (Equiv.bijective _)).1 hb

end E7_7_Step3

section E7_7_Model

open AlgDB.Paper.E6_17_paper AlgDB.Paper.E7_7T

set_option linter.unusedTactic false

theorem E7_7_env1_ext {S : Signature.{0}} {car : S.Srt → Type} {s : S.Srt} (ρ1 ρ2 : Env car [s])
    (h : ρ1 Var.zero = ρ2 Var.zero) : ρ1 = ρ2 := by
  funext s' x
  cases x with
  | zero => exact h
  | succ x => cases x

/-! ### TODO A: the Fig. 6 tables `K` over `Mt'` -/

def E7_7_teamOf : Fin 7 → Fin 4 := ![0, 1, 2, 1, 0, 3, 3]
def E7_7_rep : Fin 4 → Fin 7 := ![0, 3, 2, 6]
def E7_7_belF : Fin 4 → Fin 3 := ![2, 1, 0, 1]

/-- Fig. 6 as table data over `Mt'`. -/
noncomputable def E7_7_Kdata : L77.TableData ES Mt' where
  ent := fun a => match a with | Ent.emp => Fin 7 | Ent.dept => Fin 3 | Ent.team => Fin 4
  edge := fun {a b} e => match a, b, e with
    | _, _, Edge.mgr => fun x => AlgDB.Tests.Ex.jmgr x
    | _, _, Edge.wrk => fun x => AlgDB.Tests.Ex.jwrk x
    | _, _, Edge.sec => fun x => AlgDB.Tests.Ex.jsec x
    | _, _, Edge.on => fun x => E7_7_teamOf x
    | _, _, Edge.bel => fun x => E7_7_belF x
  att := fun α => match α with
    | Att.sal => fun i => iota.hom.app TSort.int (J58data.att E58.Att58.sal i)
    | Att.last => fun i => iota.hom.app TSort.str (J58data.att E58.Att58.last i)
    | Att.name => fun i => iota.hom.app TSort.str (J58data.att E58.Att58.name i)
    | Att.col => fun k => cgen k

theorem E7_7_iota_row {a b : Mt58.obj.car TSort.int}
    (h : Mt58.obj.op TSym.le (env2 a b) = Mt58.obj.op TSym.top (fun _ v => nomatch v)) :
    Mt'.obj.op TSym.le (env2 (iota.hom.app _ a) (iota.hom.app _ b)) =
      Mt'.obj.op TSym.top (fun _ v => nomatch v) := by
  have e1 : (fun s x => iota.hom.app s (env2 a b x)) =
      (env2 (iota.hom.app _ a) (iota.hom.app _ b) : Env Mt'.obj.car [TSort.int, TSort.int]) := by
    funext s v; cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v
  have e2 : (fun s x => iota.hom.app s (env0 (car := Mt58.obj.car) x)) =
      (env0 : Env Mt'.obj.car []) := by
    funext s v; cases v
  have c1 : iota.hom.app TSort.bool (Mt58.obj.op TSym.le (env2 a b)) =
      Mt'.obj.op TSym.le (env2 (iota.hom.app _ a) (iota.hom.app _ b)) :=
    (iota.hom.comm TSym.le (env2 a b)).trans (congrArg _ e1)
  have c2 : iota.hom.app TSort.bool (Mt58.obj.op TSym.top (fun _ v => nomatch v)) =
      Mt'.obj.op TSym.top (fun _ v => nomatch v) :=
    (iota.hom.comm TSym.top _).trans (congrArg _ (env0_eq _ _))
  exact c1.symm.trans ((congrArg (iota.hom.app TSort.bool) h).trans c2)

theorem E7_7_K_sat : E7_7_Kdata.interp.Sat (L77.Etot ES) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he) ρ
  · rcases he0 with rfl | rfl | rfl | rfl | rfl
    · show AlgDB.Tests.Ex.jmgr (AlgDB.Tests.Ex.jmgr (ρ Var.zero)) = AlgDB.Tests.Ex.jmgr (ρ Var.zero)
      exact (by decide : ∀ i : Fin 7, AlgDB.Tests.Ex.jmgr (AlgDB.Tests.Ex.jmgr i) =
        AlgDB.Tests.Ex.jmgr i) _
    · show AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jmgr (ρ Var.zero)) = AlgDB.Tests.Ex.jwrk (ρ Var.zero)
      exact (by decide : ∀ i : Fin 7, AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jmgr i) =
        AlgDB.Tests.Ex.jwrk i) _
    · show AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jsec (ρ Var.zero)) = ρ Var.zero
      exact (by decide : ∀ i : Fin 3, AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jsec i) = i) _
    · show E7_7_teamOf (AlgDB.Tests.Ex.jmgr (ρ Var.zero)) = E7_7_teamOf (ρ Var.zero)
      exact (by decide : ∀ i : Fin 7, E7_7_teamOf (AlgDB.Tests.Ex.jmgr i) = E7_7_teamOf i) _
    · show E7_7_belF (E7_7_teamOf (ρ Var.zero)) = AlgDB.Tests.Ex.jwrk (ρ Var.zero)
      exact (by decide : ∀ i : Fin 7, E7_7_belF (E7_7_teamOf i) = AlgDB.Tests.Ex.jwrk i) _
  · show (e0.lhs.translateV _).eval E7_7_Kdata.interp ρ =
      (e0.rhs.translateV _).eval E7_7_Kdata.interp ρ
    refine (congrArg (Term.eval E7_7_Kdata.interp ρ) (translateV_inclSig _ e0.lhs)).trans
      (Eq.trans ?_ (congrArg (Term.eval E7_7_Kdata.interp ρ) (translateV_inclSig _ e0.rhs)).symm)
    exact (eval_embS_T E7_7_Kdata e0.lhs ρ).trans ((Mt'.property e0 he0 _).trans
      (eval_embS_T E7_7_Kdata e0.rhs ρ).symm)
  · rcases he with rfl
    have key : ∀ i : Fin 7, Mt58.obj.op TSym.le
        (env2 (J58data.att E58.Att58.sal i)
          (J58data.att E58.Att58.sal (AlgDB.Tests.Ex.jmgr i))) =
        Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
      intro i
      fin_cases i
      · exact row_num 250 250 (by norm_num)
      · exact row_num 200 400 (by norm_num)
      · exact row_num 300 300 (by norm_num)
      · exact row_num 400 400 (by norm_num)
      · exact row_num 100 250 (by norm_num)
      · exact row_150x
      · exact row_xx
    show Mt'.obj.op TSym.le _ = Mt'.obj.op TSym.top _
    refine Eq.trans (congrArg _ ?_) (Eq.trans (E7_7_iota_row (key (ρ Var.zero))) (congrArg _ ?_))
    · funext s v; cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v
    · funext s v; cases v

/-! ### Lemma U data -/

abbrev E7_7_m : SchemaPres.PresMor ES E58 L77 :=
  SchemaPres.PresMor.build kgH αH H_respG (H_respO ES)

theorem E7_7_H_eq : H ES = E7_7_m.toMapping := rfl

noncomputable abbrev E7_7_MJ : InterpE (E58.Etot ES) := ⟨J58data.interp, J58_sat⟩
noncomputable abbrev E7_7_MK : InterpE (L77.Etot ES) := ⟨E7_7_Kdata.interp, E7_7_K_sat⟩

/-- The comparison `u_D : M_J ⟶ H^*(M_K)`: identity on entities, `iota` on types. -/
noncomputable def E7_7_uDhom :
    E7_7_MJ.obj ⟶ ((E7_7_reductE E7_7_m.KT).obj E7_7_MK).obj where
  app := fun s => match s with
    | .inl .emp => fun x => x
    | .inl .dept => fun x => x
    | .inr τ => fun x => iota.hom.app τ x
  comm := by
    rintro (⟨a, b, e⟩ | att | f) ρ
    · cases e <;> rfl
    · cases att <;> rfl
    · show iota.hom.app _ (Mt58.obj.op f _) = _
      refine (iota.hom.comm f _).trans ?_
      cases f <;>
      · show Mt'.obj.op _ _ = Mt'.obj.op _ _
        congr 1
        funext s x
        cases x <;> (try rfl) <;> rename_i x <;> cases x <;> (try rfl) <;> rename_i x <;> cases x

noncomputable def E7_7_uD : E7_7_MJ ⟶ (E7_7_reductE E7_7_m.KT).obj E7_7_MK :=
  ObjectProperty.homMk E7_7_uDhom

/-- The type-side inclusion `(TypeSig, ES) ⟶ (L̃, Etot)`. -/
def E7_7_fQ : (⟨TypeSig, ES⟩ : APr.{0}) ⟶ ⟨L77.sig, L77.Etot ES⟩ :=
  ⟨_, ProfPresentation.inclSig_resp ES L77.prof⟩

/-- Type part of an `L`-model. -/
noncomputable abbrev E7_7_tyQ : InterpE (L77.Etot ES) ⥤ InterpE ES := E7_7_reductE E7_7_fQ

/-- `Mt' ⟶ tyQ M_K` (identity components). -/
noncomputable def E7_7_phiK : Mt' ⟶ E7_7_tyQ.obj E7_7_MK :=
  ObjectProperty.homMk
    { app := fun _ x => x
      comm := by
        intro f ρ
        cases f <;>
        · show Mt'.obj.op _ _ = Mt'.obj.op _ _
          congr 1
          funext s x
          cases x <;> (try rfl) <;> rename_i x <;> cases x <;> (try rfl) <;> rename_i x <;>
            cases x }

section LemmaU
variable (N : InterpE (L77.Etot ES)) (g : E7_7_MJ ⟶ (E7_7_reductE E7_7_m.KT).obj N)

/-- The type part of `g`, as a hom `Mt58 ⟶ tyQ N`. -/
noncomputable def E7_7_gty : Mt58 ⟶ E7_7_tyQ.obj N :=
  ObjectProperty.homMk
    { app := fun τ x => g.hom.app (.inr τ) x
      comm := by
        intro f ρ
        have hc := g.hom.comm (.inr (.inr f))
          (Env.ofMapC (car := E7_7_MJ.obj.car) Sum.inr (TypeSig.dom f) (fun _ y => ρ y))
        have e : (fun _ x => Env.ofMapC (car := E7_7_MJ.obj.car) Sum.inr (TypeSig.dom f)
            (fun _ y => ρ y) (Var.map Sum.inr x)) = ρ := by
          funext s x
          exact Env.ofMapC_map (car := E7_7_MJ.obj.car) Sum.inr (TypeSig.dom f) _ x
        refine (congrArg (g.hom.app (.inr _)) (congrArg (Mt58.obj.op f) e.symm)).trans
          (hc.trans ?_)
        cases f <;>
        · show N.obj.op _ _ = N.obj.op _ _
          congr 1
          funext s x
          cases x <;> (try rfl) <;> rename_i x <;> cases x <;> (try rfl) <;> rename_i x <;>
            cases x }

/-- `N ⊨ mgr.on = on`. -/
theorem E7_7_N_on_mgr (y : N.obj.car (.inl Ent.emp)) :
    N.obj.op (.inl ⟨_, _, Edge.on⟩) (Env.single (N.obj.op (.inl ⟨_, _, Edge.mgr⟩) (Env.single y))) =
      N.obj.op (.inl ⟨_, _, Edge.on⟩) (Env.single y) := by
  have := N.property _ (Or.inl (Or.inl ⟨_, (Or.inr (Or.inr (Or.inr (Or.inl rfl))) :
    (⟨[.emp], .team, fkL Edge.on (fkL Edge.mgr (.var .zero)), fkL Edge.on (.var .zero)⟩ :
      Equation Gsig) ∈ EeL), rfl⟩)) (Env.single y)
  refine Eq.trans ?_ (this.trans ?_)
  · show N.obj.op _ _ = N.obj.op _ _
    congr 1; funext s x
    cases x with
    | zero =>
      show N.obj.op _ _ = N.obj.op _ _
      congr 1; funext s x
      cases x with
      | zero => rfl
      | succ x => cases x
    | succ x => cases x
  · show N.obj.op _ _ = N.obj.op _ _
    congr 1; funext s x
    cases x with
    | zero => rfl
    | succ x => cases x

/-- `N ⊨ on.bel = wrk`. -/
theorem E7_7_N_bel_on (y : N.obj.car (.inl Ent.emp)) :
    N.obj.op (.inl ⟨_, _, Edge.bel⟩) (Env.single (N.obj.op (.inl ⟨_, _, Edge.on⟩) (Env.single y))) =
      N.obj.op (.inl ⟨_, _, Edge.wrk⟩) (Env.single y) := by
  have := N.property _ (Or.inl (Or.inl ⟨_, (Or.inr (Or.inr (Or.inr (Or.inr rfl))) :
    (⟨[.emp], .dept, fkL Edge.bel (fkL Edge.on (.var .zero)), fkL Edge.wrk (.var .zero)⟩ :
      Equation Gsig) ∈ EeL), rfl⟩)) (Env.single y)
  refine Eq.trans ?_ (this.trans ?_)
  · show N.obj.op _ _ = N.obj.op _ _
    congr 1; funext s x
    cases x with
    | zero =>
      show N.obj.op _ _ = N.obj.op _ _
      congr 1; funext s x
      cases x with
      | zero => rfl
      | succ x => cases x
    | succ x => cases x
  · show N.obj.op _ _ = N.obj.op _ _
    congr 1; funext s x
    cases x with
    | zero => rfl
    | succ x => cases x

/-- The team of the `k`-th representative. -/
noncomputable def E7_7_tN (k : Fin 4) : N.obj.car (.inl Ent.team) :=
  N.obj.op (.inl ⟨_, _, Edge.on⟩)
    (Env.single (g.hom.app (.inl .emp) (E7_7_rep k)))

theorem E7_7_ext_spec : ∃ h : Mt' ⟶ E7_7_tyQ.obj N, iota ≫ h = E7_7_gty N g ∧
    ∀ k, h.hom.app TSort.str (cgen k) =
      N.obj.op (.inr (.inl Att.col)) (Env.single (E7_7_tN N g k)) :=
  ext_exists (E7_7_tyQ.obj N) (E7_7_gty N g) _

noncomputable def E7_7_ext : Mt' ⟶ E7_7_tyQ.obj N := Classical.choose (E7_7_ext_spec N g)

theorem E7_7_ext_iota (τ : TSort) (y : Mt58.obj.car τ) :
    (E7_7_ext N g).hom.app τ (iota.hom.app τ y) = g.hom.app (.inr τ) y :=
  congrArg (fun h => h.hom.app τ y) (Classical.choose_spec (E7_7_ext_spec N g)).1

theorem E7_7_ext_cgen (k : Fin 4) : (E7_7_ext N g).hom.app TSort.str (cgen k) =
    N.obj.op (.inr (.inl Att.col)) (Env.single (E7_7_tN N g k)) :=
  (Classical.choose_spec (E7_7_ext_spec N g)).2 k

theorem E7_7_g_mgr (i : Fin 7) : g.hom.app (.inl .emp) (AlgDB.Tests.Ex.jmgr i) =
    N.obj.op (.inl ⟨_, _, Edge.mgr⟩) (Env.single (g.hom.app (.inl .emp) i)) := by
  refine (g.hom.comm (.inl ⟨_, _, E58.Edge58.mgr⟩) (Env.single i)).trans ?_
  show N.obj.op _ _ = N.obj.op _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x

theorem E7_7_g_wrk (i : Fin 7) : g.hom.app (.inl .dept) (AlgDB.Tests.Ex.jwrk i) =
    N.obj.op (.inl ⟨_, _, Edge.wrk⟩) (Env.single (g.hom.app (.inl .emp) i)) := by
  refine (g.hom.comm (.inl ⟨_, _, E58.Edge58.wrk⟩) (Env.single i)).trans ?_
  show N.obj.op _ _ = N.obj.op _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x

theorem E7_7_tN_teamOf (i : Fin 7) : E7_7_tN N g (E7_7_teamOf i) =
    N.obj.op (.inl ⟨_, _, Edge.on⟩) (Env.single (g.hom.app (.inl .emp) i)) := by
  have hr : E7_7_rep (E7_7_teamOf i) = AlgDB.Tests.Ex.jmgr i :=
    (by decide : ∀ i : Fin 7, E7_7_rep (E7_7_teamOf i) = AlgDB.Tests.Ex.jmgr i) _
  unfold E7_7_tN
  rw [hr, E7_7_g_mgr N g]
  exact E7_7_N_on_mgr N _

theorem E7_7_bel_tN (k : Fin 4) :
    N.obj.op (.inl ⟨_, _, Edge.bel⟩) (Env.single (E7_7_tN N g k)) =
      g.hom.app (.inl .dept) (E7_7_belF k) := by
  have hr : E7_7_belF k = AlgDB.Tests.Ex.jwrk (E7_7_rep k) :=
    (by decide : ∀ i : Fin 4, E7_7_belF i = AlgDB.Tests.Ex.jwrk (E7_7_rep i)) _
  unfold E7_7_tN
  rw [hr, E7_7_g_wrk N g]
  exact E7_7_N_bel_on N _

/-- The extension `M_K ⟶ N` of `g` (Lemma U, existence). -/
noncomputable def E7_7_hext : E7_7_MK.obj ⟶ N.obj where
  app := fun s => match s with
    | .inl .emp => fun x => g.hom.app (.inl .emp) x
    | .inl .dept => fun x => g.hom.app (.inl .dept) x
    | .inl .team => fun k => E7_7_tN N g k
    | .inr τ => fun x => (E7_7_ext N g).hom.app τ x
  comm := by
    rintro (⟨a, b, e⟩ | att | f) ρ
    · cases e
      · exact (E7_7_g_mgr N g (ρ .zero)).trans (by
          show N.obj.op _ _ = N.obj.op _ _
          congr 1; funext s x
          cases x with
          | zero => rfl
          | succ x => cases x)
      · exact (E7_7_g_wrk N g (ρ .zero)).trans (by
          show N.obj.op _ _ = N.obj.op _ _
          congr 1; funext s x
          cases x with
          | zero => rfl
          | succ x => cases x)
      · refine (g.hom.comm (.inl ⟨_, _, E58.Edge58.sec⟩) (Env.single (ρ .zero))).trans ?_
        show N.obj.op _ _ = N.obj.op _ _
        congr 1; funext s x
        cases x with
        | zero => rfl
        | succ x => cases x
      · exact (E7_7_tN_teamOf N g (ρ .zero)).trans (by
          show N.obj.op _ _ = N.obj.op _ _
          congr 1; funext s x
          cases x with
          | zero => rfl
          | succ x => cases x)
      · refine (E7_7_bel_tN N g (ρ .zero)).symm.trans ?_
        show N.obj.op _ _ = N.obj.op _ _
        congr 1; funext s x
        cases x with
        | zero => rfl
        | succ x => cases x
    · cases att
      · refine (E7_7_ext_iota N g _ _).trans
          ((g.hom.comm (.inr (.inl E58.Att58.sal)) (Env.single (ρ .zero))).trans ?_)
        show N.obj.op _ _ = N.obj.op _ _
        congr 1; funext s x
        cases x with
        | zero => rfl
        | succ x => cases x
      · refine (E7_7_ext_iota N g _ _).trans
          ((g.hom.comm (.inr (.inl E58.Att58.last)) (Env.single (ρ .zero))).trans ?_)
        show N.obj.op _ _ = N.obj.op _ _
        congr 1; funext s x
        cases x with
        | zero => rfl
        | succ x => cases x
      · refine (E7_7_ext_iota N g _ _).trans
          ((g.hom.comm (.inr (.inl E58.Att58.name)) (Env.single (ρ .zero))).trans ?_)
        show N.obj.op _ _ = N.obj.op _ _
        congr 1; funext s x
        cases x with
        | zero => rfl
        | succ x => cases x
      · refine (E7_7_ext_cgen N g (ρ .zero)).trans ?_
        show N.obj.op _ _ = N.obj.op _ _
        congr 1; funext s x
        cases x with
        | zero => rfl
        | succ x => cases x
    · show (E7_7_ext N g).hom.app _ (Mt'.obj.op f _) = _
      refine ((E7_7_ext N g).hom.comm f _).trans ?_
      cases f <;>
      · show N.obj.op _ _ = N.obj.op _ _
        congr 1
        funext s x
        cases x <;> (try rfl) <;> rename_i x <;> cases x <;> (try rfl) <;> rename_i x <;>
          cases x

theorem E7_7_hext_spec :
    E7_7_uD ≫ (E7_7_reductE E7_7_m.KT).map (ObjectProperty.homMk (E7_7_hext N g)) = g := by
  apply ObjectProperty.hom_ext
  apply Interp.Hom.ext
  funext s x
  rcases s with (_ | _) | τ
  · rfl
  · rfl
  · exact E7_7_ext_iota N g τ x

end LemmaU

theorem E7_7_hU (N : InterpE (L77.Etot ES)) :
    Function.Bijective (fun h : E7_7_MK ⟶ N => E7_7_uD ≫ (E7_7_reductE E7_7_m.KT).map h) := by
  refine ⟨fun h1 h2 hh => ?_, fun g => ⟨_, E7_7_hext_spec N g⟩⟩
  have hp : ∀ s x, (E7_7_uD ≫ (E7_7_reductE E7_7_m.KT).map h1).hom.app s x =
      (E7_7_uD ≫ (E7_7_reductE E7_7_m.KT).map h2).hom.app s x := fun s x =>
    congrArg (fun φ => φ.hom.app s x) hh
  have hemp : ∀ x, h1.hom.app (.inl .emp) x = h2.hom.app (.inl .emp) x :=
    fun x => hp (.inl .emp) x
  have hdept : ∀ x, h1.hom.app (.inl .dept) x = h2.hom.app (.inl .dept) x :=
    fun x => hp (.inl .dept) x
  have hteam : ∀ k, h1.hom.app (.inl .team) k = h2.hom.app (.inl .team) k := by
    intro k
    have hk : k = E7_7_teamOf (E7_7_rep k) :=
      (by decide : ∀ k : Fin 4, k = E7_7_teamOf (E7_7_rep k)) k
    rw [hk]
    refine (h1.hom.comm (.inl ⟨_, _, Edge.on⟩) (Env.single (E7_7_rep k))).trans
      (Eq.trans ?_ (h2.hom.comm (.inl ⟨_, _, Edge.on⟩) (Env.single (E7_7_rep k))).symm)
    congr 1; funext s x
    cases x with
    | zero => exact hemp _
    | succ x => cases x
  have hty : E7_7_phiK ≫ E7_7_tyQ.map h1 = E7_7_phiK ≫ E7_7_tyQ.map h2 := by
    refine ext_unique _ _ ?_ ?_
    · apply ObjectProperty.hom_ext
      apply Interp.Hom.ext
      funext τ y
      exact hp (.inr τ) y
    · intro k
      refine (h1.hom.comm (.inr (.inl Att.col)) (Env.single k)).trans
        (Eq.trans ?_ (h2.hom.comm (.inr (.inl Att.col)) (Env.single k)).symm)
      congr 1; funext s x
      cases x with
      | zero => exact hteam _
      | succ x => cases x
  apply ObjectProperty.hom_ext
  apply Interp.Hom.ext
  funext s x
  rcases s with ((_ | _ | _) | τ)
  · exact hemp x
  · exact hdept x
  · exact hteam x
  · exact congrArg (fun φ => φ.hom.app τ x) hty

end E7_7_Model

section Example

open AlgDB.Paper.E6_17_paper

/-- **Example 7.7**: `Σ_H J`, with `H` as above and `J = J58` of Example 6.3. Fig. 2 erratum: over
`ES = TypeEqs_strict_paper`. The presentation of `Σ_H J` is that of `J` read as an `L`-instance
(Remark 7.5). -/
noncomputable def SJ : Instance (L77.schema ES) := (AlgDB.Sigma (H ES)).obj J58

/-- The unit `J ⟶ Δ_H Σ_H J` of `Σ_H ⊣ Δ_H`, at the sort `s` of `S`, read in `Σ_H J`. -/
noncomputable def η (s : E58.sig.Srt) (x : J58.obj.obj (E58.sortObj ES s)) :
    SJ.obj.obj ((H ES).collage.obj (E58.sortObj ES s)) :=
  ((AlgDB.adjSigma (H ES)).unit.app J58).hom.app (E58.sortObj ES s) x

/-- `η` at `Emp`, read through the 7 employees of Fig. 4 (`e1, ..., e7` as `0, ..., 6`), landing
in the `Emp` sort of `L`. Fig. 2 erratum: over `ES`. -/
noncomputable def ηEmp (i : Fin 7) : SJ.obj.obj (L77.sortObj ES (.inl Ent.emp)) :=
  SJ.obj.map (eqToHom (H_obj ES .emp))
    (η (.inl .emp) (J58_emp.symm i))

/-- `η` at `Dept`, read through the 3 departments `d1, d2, d3` (HR, Admin, IT) as `0, 1, 2`. -/
noncomputable def ηDept (i : Fin 3) : SJ.obj.obj (L77.sortObj ES (.inl Ent.dept)) :=
  SJ.obj.map (eqToHom (H_obj ES .dept))
    (η (.inl .dept) (J58_dept.symm i))

section E7_7_StepBC

open AlgDB.Paper.E7_7T

/-! ### Step B: `Σ_H J ≅ K` -/

/-- The target instance `K`, as the restriction of the descended algebra of `M_K`. -/
noncomputable abbrev E7_7_Kinst : Instance (L77.schema ES) :=
  (L77.R6_7_restr ES).obj ((FE _).obj E7_7_MK)

/-- The universal arrow `u : J ⟶ Δ_H K`. -/
noncomputable def E7_7_u : J58 ⟶ (AlgDB.delta (H ES)).obj E7_7_Kinst :=
  (SchemaPres.iJ J58data J58_sat).hom ≫ (E58.R6_7_restr ES).map ((FE _).map E7_7_uD) ≫
    (E7_7_iota E7_7_m E7_7_MK).inv

theorem E7_7_theta_ex : ∃ θ : SJ ≅ E7_7_Kinst,
    (AlgDB.adjSigma (H ES)).unit.app J58 ≫ (AlgDB.delta (H ES)).map θ.hom = E7_7_u :=
  E7_7_univ (AlgDB.adjSigma (H ES)) E7_7_u
    (E7_7_lemmaU_inst E7_7_m E7_7_MJ E7_7_MK E7_7_uD E7_7_hU (SchemaPres.iJ J58data J58_sat))

noncomputable def E7_7_theta : SJ ≅ E7_7_Kinst := Classical.choose E7_7_theta_ex

theorem E7_7_theta_spec :
    (AlgDB.adjSigma (H ES)).unit.app J58 ≫ (AlgDB.delta (H ES)).map E7_7_theta.hom = E7_7_u :=
  Classical.choose_spec E7_7_theta_ex

/-- `Σ_H J ≅ K` as table data. -/
noncomputable def E7_7_psi : SJ ≅ E7_7_Kdata.toInstance E7_7_K_sat :=
  E7_7_theta ≪≫ (SchemaPres.iJ E7_7_Kdata E7_7_K_sat).symm

theorem E7_7_theta_eta (s : E58.sig.Srt) (x : J58.obj.obj (E58.sortObj ES s)) :
    E7_7_theta.hom.hom.app _ (η s x) = E7_7_u.hom.app _ x :=
  congrArg (fun φ => φ.hom.app (E58.sortObj ES s) x) E7_7_theta_spec

theorem E7_7_sortEquiv_inv (s : L77.sig.Srt)
    (y : ((L77.R6_7_restr ES).obj ((FE _).obj E7_7_MK)).obj.obj (L77.sortObj ES s)) :
    E7_7_Kdata.sortEquiv E7_7_K_sat s ((SchemaPres.iJ E7_7_Kdata E7_7_K_sat).inv.hom.app _ y) =
      SchemaPres.envEquiv (car := E7_7_Kdata.interp.car) s
        (cast (congrArg ((FE _).obj E7_7_MK).obj.obj (L77.collageObj_sortObj_aux ES s)) y) := by
  have e : (E7_7_Kdata.iso E7_7_K_sat).hom.app _ ((E7_7_Kdata.iso E7_7_K_sat).inv.app _ y) = y := by
    exact ConcreteCategory.congr_hom
      ((E7_7_Kdata.iso E7_7_K_sat).inv_hom_id_app (L77.sortObj ES s)) y
  show SchemaPres.envEquiv s (cast _ ((E7_7_Kdata.iso E7_7_K_sat).hom.app _
    ((E7_7_Kdata.iso E7_7_K_sat).inv.app _ y))) = _
  rw [e]
  rfl

theorem E7_7_dR (B : Alg (CxtE (L77.Etot ES))) (c) (z) :
    ((SchemaPres.deltaRestrIso E7_7_m).app B).hom.hom.app c z =
      B.obj.map (eqToHom (Functor.congr_obj (SchemaPres.collage_comm E7_7_m).symm c)) z := by
  show B.obj.map (NatTrans.app (eqToHom (SchemaPres.collage_comm E7_7_m).symm) c) z = _
  rw [eqToHom_app]

theorem E7_7_elem_emp (x : J58.obj.obj (E58.sortObj ES (.inl .emp))) :
    E7_7_Kdata.sortEquiv E7_7_K_sat (.inl Ent.emp)
      (E7_7_psi.hom.hom.app ((H ES).collage.obj (E58.sortObj ES (.inl .emp))) (η (.inl .emp) x)) =
      J58data.sortEquiv J58_sat (.inl .emp) x := by
  show E7_7_Kdata.sortEquiv E7_7_K_sat _ ((SchemaPres.iJ E7_7_Kdata E7_7_K_sat).inv.hom.app
    (L77.sortObj ES (.inl Ent.emp)) (E7_7_theta.hom.hom.app ((H ES).collage.obj (E58.sortObj ES (.inl .emp))) (η _ x))) = _
  refine (congrArg (fun z => E7_7_Kdata.sortEquiv E7_7_K_sat (.inl Ent.emp)
    ((SchemaPres.iJ E7_7_Kdata E7_7_K_sat).inv.hom.app (L77.sortObj ES (.inl Ent.emp)) z))
    (E7_7_theta_eta (.inl .emp) x)).trans ?_
  refine (E7_7_sortEquiv_inv _ _).trans ?_
  have hF := E7_7_FE_map_app _ E7_7_uD ⟨[Sum.inl E58.Ent58.emp]⟩
    ((SchemaPres.iJ J58data J58_sat).hom.hom.app (E58.sortObj ES (.inl .emp)) x)
  show SchemaPres.envEquiv (car := E7_7_Kdata.interp.car) (.inl Ent.emp) (cast _
    (((SchemaPres.deltaRestrIso E7_7_m).app ((FE _).obj E7_7_MK)).hom.hom.app
      (E58.sortObj ES (.inl .emp))
      ((E7_7_step3a E7_7_m E7_7_MK).inv.hom.app ((E58.collageIncl ES).obj (E58.sortObj ES (.inl .emp)))
        (((FE _).map E7_7_uD).hom.app ((E58.collageIncl ES).obj (E58.sortObj ES (.inl .emp)))
          ((SchemaPres.iJ J58data J58_sat).hom.hom.app (E58.sortObj ES (.inl .emp)) x))))) = _
  erw [E7_7_dR]
  erw [hF]
  rfl

theorem E7_7_elem_dept (x : J58.obj.obj (E58.sortObj ES (.inl .dept))) :
    E7_7_Kdata.sortEquiv E7_7_K_sat (.inl Ent.dept)
      (E7_7_psi.hom.hom.app ((H ES).collage.obj (E58.sortObj ES (.inl .dept))) (η (.inl .dept) x)) =
      J58data.sortEquiv J58_sat (.inl .dept) x := by
  show E7_7_Kdata.sortEquiv E7_7_K_sat _ ((SchemaPres.iJ E7_7_Kdata E7_7_K_sat).inv.hom.app
    (L77.sortObj ES (.inl Ent.dept)) (E7_7_theta.hom.hom.app ((H ES).collage.obj (E58.sortObj ES (.inl .dept))) (η _ x))) = _
  refine (congrArg (fun z => E7_7_Kdata.sortEquiv E7_7_K_sat (.inl Ent.dept)
    ((SchemaPres.iJ E7_7_Kdata E7_7_K_sat).inv.hom.app (L77.sortObj ES (.inl Ent.dept)) z))
    (E7_7_theta_eta (.inl .dept) x)).trans ?_
  refine (E7_7_sortEquiv_inv _ _).trans ?_
  have hF := E7_7_FE_map_app _ E7_7_uD ⟨[Sum.inl E58.Ent58.dept]⟩
    ((SchemaPres.iJ J58data J58_sat).hom.hom.app (E58.sortObj ES (.inl .dept)) x)
  show SchemaPres.envEquiv (car := E7_7_Kdata.interp.car) (.inl Ent.dept) (cast _
    (((SchemaPres.deltaRestrIso E7_7_m).app ((FE _).obj E7_7_MK)).hom.hom.app
      (E58.sortObj ES (.inl .dept))
      ((E7_7_step3a E7_7_m E7_7_MK).inv.hom.app ((E58.collageIncl ES).obj (E58.sortObj ES (.inl .dept)))
        (((FE _).map E7_7_uD).hom.app ((E58.collageIncl ES).obj (E58.sortObj ES (.inl .dept)))
          ((SchemaPres.iJ J58data J58_sat).hom.hom.app (E58.sortObj ES (.inl .dept)) x))))) = _
  erw [E7_7_dR]
  erw [hF]
  rfl

theorem E7_7_elem_ty (τ : TSort) (x : J58.obj.obj (E58.sortObj ES (.inr τ))) :
    E7_7_Kdata.sortEquiv E7_7_K_sat (.inr τ)
      (E7_7_psi.hom.hom.app ((H ES).collage.obj (E58.sortObj ES (.inr τ))) (η (.inr τ) x)) =
      iota.hom.app τ (J58data.sortEquiv J58_sat (.inr τ) x) := by
  show E7_7_Kdata.sortEquiv E7_7_K_sat _ ((SchemaPres.iJ E7_7_Kdata E7_7_K_sat).inv.hom.app
    (L77.sortObj ES (.inr τ)) (E7_7_theta.hom.hom.app ((H ES).collage.obj (E58.sortObj ES (.inr τ))) (η _ x))) = _
  refine (congrArg (fun z => E7_7_Kdata.sortEquiv E7_7_K_sat (.inr τ)
    ((SchemaPres.iJ E7_7_Kdata E7_7_K_sat).inv.hom.app (L77.sortObj ES (.inr τ)) z))
    (E7_7_theta_eta (.inr τ) x)).trans ?_
  refine (E7_7_sortEquiv_inv _ _).trans ?_
  have hF := E7_7_FE_map_app _ E7_7_uD ⟨[Sum.inr τ]⟩
    ((SchemaPres.iJ J58data J58_sat).hom.hom.app (E58.sortObj ES (.inr τ)) x)
  show SchemaPres.envEquiv (car := E7_7_Kdata.interp.car) (.inr τ) (cast _
    (((SchemaPres.deltaRestrIso E7_7_m).app ((FE _).obj E7_7_MK)).hom.hom.app
      (E58.sortObj ES (.inr τ))
      ((E7_7_step3a E7_7_m E7_7_MK).inv.hom.app ((E58.collageIncl ES).obj (E58.sortObj ES (.inr τ)))
        (((FE _).map E7_7_uD).hom.app ((E58.collageIncl ES).obj (E58.sortObj ES (.inr τ)))
          ((SchemaPres.iJ J58data J58_sat).hom.hom.app (E58.sortObj ES (.inr τ)) x))))) = _
  erw [E7_7_dR]
  erw [hF]
  rfl

/-! ### Step C: reading `Σ_H J` through `ψ` -/

noncomputable def E7_7_psiE (c : (L77.schema ES).Collage) :
    SJ.obj.obj c ≃ (E7_7_Kdata.toInstance E7_7_K_sat).obj.obj c :=
  (((ObjectProperty.ι _).mapIso E7_7_psi).app c).toEquiv

theorem E7_7_psi_nat {X Y : (L77.schema ES).Collage} (f : X ⟶ Y) (y : SJ.obj.obj X) :
    E7_7_psi.hom.hom.app Y (SJ.obj.map f y) =
      (E7_7_Kdata.toInstance E7_7_K_sat).obj.map f (E7_7_psi.hom.hom.app X y) :=
  ConcreteCategory.congr_hom (E7_7_psi.hom.hom.naturality f) y

/-- Rows of `Σ_H J` at sort `s`, read as the rows of `K`. -/
noncomputable def E7_7_E (s : L77.sig.Srt) :
    SJ.obj.obj (L77.sortObj ES s) ≃ E7_7_Kdata.interp.car s :=
  (E7_7_psiE (L77.sortObj ES s)).trans (E7_7_Kdata.sortEquiv E7_7_K_sat s)

theorem E7_7_E_edge {a b : Ent} (e : a ⟶ b) (y : SJ.obj.obj (L77.sortObj ES (.inl a))) :
    E7_7_E (.inl b) (SJ.obj.map (edgeMor ES e) y) = E7_7_Kdata.edge e (E7_7_E (.inl a) y) := by
  show E7_7_Kdata.sortEquiv E7_7_K_sat _ (E7_7_psi.hom.hom.app _ (SJ.obj.map (edgeMor ES e) y)) = _
  rw [E7_7_psi_nat]
  exact E7_7_Kdata.edge_spec E7_7_K_sat e _

theorem E7_7_E_col (y : SJ.obj.obj (L77.sortObj ES (.inl Ent.team))) :
    E7_7_E (.inr TSort.str) (SJ.obj.map (colMor ES) y) = cgen (E7_7_E (.inl Ent.team) y) := by
  show E7_7_Kdata.sortEquiv E7_7_K_sat _ (E7_7_psi.hom.hom.app _ (SJ.obj.map (colMor ES) y)) = _
  rw [E7_7_psi_nat]
  exact E7_7_Kdata.att_spec E7_7_K_sat Att.col _

theorem E7_7_E_ηEmp (i : Fin 7) : E7_7_E (.inl Ent.emp) (ηEmp i) = i := by
  have h1 : ∀ y, SJ.obj.map (eqToHom (H_obj ES .emp)) y = y := fun y => by
    rw [show eqToHom (H_obj ES .emp) = 𝟙 _ from rfl]
    exact ConcreteCategory.congr_hom (SJ.obj.map_id _) y
  refine (congrArg (fun z => E7_7_Kdata.sortEquiv E7_7_K_sat (.inl Ent.emp)
    (E7_7_psi.hom.hom.app ((H ES).collage.obj (E58.sortObj ES (.inl .emp))) z)) (h1 _)).trans ?_
  exact (E7_7_elem_emp _).trans (J58_emp.apply_symm_apply i)

theorem E7_7_E_ηDept (i : Fin 3) : E7_7_E (.inl Ent.dept) (ηDept i) = i := by
  have h1 : ∀ y, SJ.obj.map (eqToHom (H_obj ES .dept)) y = y := fun y => by
    rw [show eqToHom (H_obj ES .dept) = 𝟙 _ from rfl]
    exact ConcreteCategory.congr_hom (SJ.obj.map_id _) y
  refine (congrArg (fun z => E7_7_Kdata.sortEquiv E7_7_K_sat (.inl Ent.dept)
    (E7_7_psi.hom.hom.app ((H ES).collage.obj (E58.sortObj ES (.inl .dept))) z)) (h1 _)).trans ?_
  exact (E7_7_elem_dept _).trans (J58_dept.apply_symm_apply i)

theorem E7_7_team_card_aux : Nat.card (SJ.obj.obj (L77.sortObj ES (.inl Ent.team))) = 4 := by
  rw [Nat.card_congr (E7_7_E (.inl Ent.team))]
  show Nat.card (Fin 4) = 4
  simp

theorem E7_7_on_classes_aux (i j : Fin 7) :
    SJ.obj.map (edgeMor ES (a := .emp) (b := .team) Edge.on) (ηEmp i) =
      SJ.obj.map (edgeMor ES (a := .emp) (b := .team) Edge.on) (ηEmp j) ↔
    (i = j ∨ ({i.val, j.val} : Finset ℕ) = {0, 4} ∨ ({i.val, j.val} : Finset ℕ) = {1, 3} ∨
      ({i.val, j.val} : Finset ℕ) = {5, 6}) := by
  rw [← (E7_7_E (.inl Ent.team)).injective.eq_iff, E7_7_E_edge, E7_7_E_edge, E7_7_E_ηEmp,
    E7_7_E_ηEmp]
  show E7_7_teamOf i = E7_7_teamOf j ↔ _
  revert i j
  decide

theorem E7_7_bel_fibres_aux (d : Fin 3) :
    Nat.card {t : SJ.obj.obj (L77.sortObj ES (.inl Ent.team)) //
        SJ.obj.map (edgeMor ES (a := .team) (b := .dept) Edge.bel) t = ηDept d} =
      ![1, 2, 1] d := by
  have e : {t : SJ.obj.obj (L77.sortObj ES (.inl Ent.team)) //
        SJ.obj.map (edgeMor ES (a := .team) (b := .dept) Edge.bel) t = ηDept d} ≃
      {k : Fin 4 // E7_7_belF k = d} :=
    (E7_7_E (.inl Ent.team)).subtypeEquiv (fun t => by
      rw [← (E7_7_E (.inl Ent.dept)).injective.eq_iff, E7_7_E_edge, E7_7_E_ηDept]
      exact Iff.rfl)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  clear e
  revert d
  decide

theorem E7_7_unit_aux :
    (∀ a : E58.Ent58, Function.Bijective (η (.inl a))) ∧
    (∀ τ : TSort, Function.Injective (η (.inr τ))) ∧
    (∀ t : SJ.obj.obj (L77.sortObj ES (.inl Ent.team)),
      SJ.obj.map (colMor ES) t ∉ Set.range (η (.inr TSort.str))) := by
  refine ⟨fun a => ?_, fun τ x y hxy => ?_, fun t => ?_⟩
  · cases a
    · have h : ⇑(E7_7_E (.inl Ent.emp)) ∘ η (.inl .emp) = ⇑J58_emp := funext fun x => E7_7_elem_emp x
      exact ((E7_7_E _).bijective.of_comp_iff' _).1 (h ▸ J58_emp.bijective)
    · have h : ⇑(E7_7_E (.inl Ent.dept)) ∘ η (.inl .dept) = ⇑J58_dept :=
        funext fun x => E7_7_elem_dept x
      exact ((E7_7_E _).bijective.of_comp_iff' _).1 (h ▸ J58_dept.bijective)
  · exact (J58data.sortEquiv J58_sat _).injective (iota_injective τ
      ((E7_7_elem_ty τ x).symm.trans ((congrArg (E7_7_E (.inr τ)) hxy).trans (E7_7_elem_ty τ y))))
  · rintro ⟨x, hx⟩
    exact cgen_not_mem_range_iota (E7_7_E (.inl Ent.team) t) _
      ((E7_7_E_col t).symm.trans ((congrArg (E7_7_E (.inr TSort.str)) hx).symm.trans
        (E7_7_elem_ty TSort.str x)))

theorem E7_7_col_fresh_aux (t : SJ.obj.obj (L77.sortObj ES (.inl Ent.team))) (w : String) :
    SJ.obj.map (colMor ES) t ≠
      η (.inr TSort.str) ((J58data.sortEquiv J58_sat (.inr TSort.str)).symm (strC w)) :=
  fun h => E7_7_unit_aux.2.2 t ⟨_, h.symm⟩

end E7_7_StepBC

/-- **Example 7.7 (Fig. 6)**: the Team table of `Σ_H J` has exactly four rows `t1, ..., t4`.
Fig. 2 erratum: the Team rows do not depend on the typeside, but `J` is taken over
`TypeEqs_strict_paper`. -/
theorem E7_7_team_card : Nat.card (SJ.obj.obj (L77.sortObj ES (.inl Ent.team))) = 4 :=
  E7_7_team_card_aux

/-- **Example 7.7 (Fig. 6)**: two employees are on the same team iff they are in the same class of
`{e1, e5}, {e2, e4}, {e3}, {e6, e7}` (0-based `{0,4}, {1,3}, {2}, {5,6}`): each employee is on
the team of their manager (`mgr.on = on`). Fig. 2 erratum: over `ES`. -/
theorem E7_7_on_classes (i j : Fin 7) :
    SJ.obj.map (edgeMor ES (a := .emp) (b := .team) Edge.on) (ηEmp i) =
      SJ.obj.map (edgeMor ES (a := .emp) (b := .team) Edge.on) (ηEmp j) ↔
    (i = j ∨ ({i.val, j.val} : Finset ℕ) = {0, 4} ∨ ({i.val, j.val} : Finset ℕ) = {1, 3} ∨
      ({i.val, j.val} : Finset ℕ) = {5, 6}) :=
  E7_7_on_classes_aux i j

/-- **Example 7.7 (Fig. 6)**: the teams belong to departments via `bel`: one team in HR (`d1`),
two in Admin (`d2`), one in IT (`d3`); the fibre cardinalities of `bel` over `d1, d2, d3` are
`1, 2, 1`. Fig. 2 erratum: over `ES`. -/
theorem E7_7_bel_fibres (d : Fin 3) :
    Nat.card {t : SJ.obj.obj (L77.sortObj ES (.inl Ent.team)) //
        SJ.obj.map (edgeMor ES (a := .team) (b := .dept) Edge.bel) t = ηDept d} =
      ![1, 2, 1] d :=
  E7_7_bel_fibres_aux d

/-- **Example 7.7(b)** (paper l. 3796–3808 and Fig. 6): the Emp and Dept tables of `Σ_H J` are those
of `J` (the unit `J ⟶ Δ_H Σ_H J` is bijective at the entities), while "the Type-algebra of this
instance is larger than that of J [printed: I, a typo]; it includes, for example, new terms
t1.col, ..., t4.col : Str": the unit is injective at every base type and no team colour `t.col` is
in its image at `Str`. Fig. 2 erratum: over `ES`. -/
theorem E7_7_unit :
    (∀ a : E58.Ent58, Function.Bijective (η (.inl a))) ∧
    (∀ τ : TSort, Function.Injective (η (.inr τ))) ∧
    (∀ t : SJ.obj.obj (L77.sortObj ES (.inl Ent.team)),
      SJ.obj.map (colMor ES) t ∉ Set.range (η (.inr TSort.str))) :=
  E7_7_unit_aux

/-- **Example 7.7 (optional)**: the colours of the teams are freely generated: no `t.col` equals a
string constant of `J`'s type algebra. Fig. 2 erratum: string constants are as in `strC`. -/
theorem E7_7_col_fresh (t : SJ.obj.obj (L77.sortObj ES (.inl Ent.team))) (w : String) :
    SJ.obj.map (colMor ES) t ≠
      η (.inr TSort.str) ((J58data.sortEquiv J58_sat (.inr TSort.str)).symm (strC w)) :=
  E7_7_col_fresh_aux t w

/-- **Remark 7.6(b)** (paper l. 3627–3629): "This does not generally hold for Σ": there is a schema
mapping `F` and an instance `I` for which `Σ_F` does not preserve the Type-algebra, i.e. the unit of
`Σ_F ⊣ Δ_F` restricted to the type side is not an isomorphism (witness: `H`, `J` of Example 7.7). -/
theorem R7_6b : ∃ (S T : Schema (CxtE ES)) (F : SchemaMapping S T) (I : Instance S),
    ¬ IsIso (AlgDB.unitT F I) := by
  refine ⟨_, _, H ES, J58, fun h => ?_⟩
  rw [AlgDB.unitT_iff] at h
  have hb := (isIso_iff_bijective _).1
    (h ((Quotient.functor (homRel ES)).obj ⟨[TSort.str]⟩))
  obtain ⟨x, hx⟩ := hb.2
    (SJ.obj.map (colMor ES) (SJ.obj.map (edgeMor ES (a := .emp) (b := .team) Edge.on) (ηEmp 0)))
  exact (E7_7_unit.2.2 _) ⟨x, hx⟩

end Example

end E77

end AlgDB.Syntax
