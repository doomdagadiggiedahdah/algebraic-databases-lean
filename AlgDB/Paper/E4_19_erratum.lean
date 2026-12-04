import AlgDB.Paper.E4_19
import AlgDB.Paper.P4_22
import Mathlib.Algebra.Group.Action.Defs

/-!
# Example 4.19 (erratum: the action unit law is missing)

Paper, Example 4.19 as printed, paraphrased: the monoid-action signature of Example 4.4 is extended by four equations: x : m ⊢ μ(x, η) = x; x : m ⊢ μ(η, x) = x; x, y, z : m ⊢ μ(x, μ(y, z)) = μ(μ(x, y), z); and x : m, y : m, p : s ⊢ α(x, α(y, p)) = α(μ(x, y), p).
(`ref/paper.txt`, lines 2079-2089)

The printed four equations omit `p : s ⊢ α(η, p) = p`. Their models are monoid actions that
need not be unital, so the claim "to present the algebraic theory of monoid actions" (l.2080)
is false as printed; adding the single equation `eqActUnit` repairs it.
-/

namespace AlgDB.Syntax

open MonActSort MonActSym

/-- Environment on `[m, m]`. -/
def MA.env2mm (A : Interp monActSig) (a b : A.car MonActSort.m) :
    Env A.car [MonActSort.m, MonActSort.m] := fun s' x =>
  match s', x with
  | _, .zero => a
  | _, .succ .zero => b
  | _, .succ (.succ y) => nomatch y

/-- Environment on `[m, s]`. -/
def MA.env2ms (A : Interp monActSig) (a : A.car MonActSort.m) (p : A.car MonActSort.s) :
    Env A.car [MonActSort.m, MonActSort.s] := fun s' x =>
  match s', x with
  | _, .zero => a
  | _, .succ .zero => p
  | _, .succ (.succ y) => nomatch y

/-- `F η`. -/
def MA.unitOf (A : Interp monActSig) : A.car MonActSort.m :=
  A.op MonActSym.η (fun _ x => nomatch x)

/-- `F μ (a, b)`. -/
def MA.mulOf (A : Interp monActSig) (a b : A.car MonActSort.m) : A.car MonActSort.m :=
  A.op MonActSym.μ (MA.env2mm A a b)

/-- `F α (a, p)`. -/
def MA.actOf (A : Interp monActSig) (a : A.car MonActSort.m) (p : A.car MonActSort.s) :
    A.car MonActSort.s :=
  A.op MonActSym.α (MA.env2ms A a p)

/-- `A` is a monoid action: `F η, F μ` form a monoid on `F m`, and `F α` a (unital,
associative) action of it on `F s`. -/
def MA.IsMonAct (A : Interp monActSig) : Prop :=
  ∃ (_ : Monoid (A.car MonActSort.m)) (_ : MulAction (A.car MonActSort.m) (A.car MonActSort.s)),
    MA.unitOf A = 1 ∧ (∀ a b, MA.mulOf A a b = a * b) ∧ ∀ a p, MA.actOf A a p = a • p

/-- The missing equation `p : s ⊢ α(η, p) = p`. -/
def MA.eqActUnit : Equation monActSig :=
  ⟨[MonActSort.s], MonActSort.s, MA.alpha MA.eta (.var .zero), .var .zero⟩

/-- **Paper claim (l.2080-2100), as printed**: the four equations present the theory of monoid
actions, i.e. a `Σ`-interpretation satisfies them iff it is a monoid action. (False.) -/
def E4_19_paper_claim : Prop :=
  ∀ A : Interp monActSig, A.Sat monActEqs ↔ MA.IsMonAct A

/-- The four printed equations plus the action unit law. -/
def monActEqsFixed : Set (Equation monActSig) := insert MA.eqActUnit monActEqs

/-! ### Helpers -/

/-- Environment on `[m]`. -/
def MA.env1 (A : Interp monActSig) (a : A.car MonActSort.m) :
    Env A.car [MonActSort.m] := fun s' x =>
  match s', x with
  | _, .zero => a
  | _, .succ y => nomatch y

/-- Environment on `[s]`. -/
def MA.envs (A : Interp monActSig) (p : A.car MonActSort.s) :
    Env A.car [MonActSort.s] := fun s' x =>
  match s', x with
  | _, .zero => p
  | _, .succ y => nomatch y

/-- Environment on `[m, m, m]`. -/
def MA.env3 (A : Interp monActSig) (a b c : A.car MonActSort.m) :
    Env A.car [MonActSort.m, MonActSort.m, MonActSort.m] := fun s' x =>
  match s', x with
  | _, .zero => a
  | _, .succ .zero => b
  | _, .succ (.succ .zero) => c
  | _, .succ (.succ (.succ y)) => nomatch y

/-- Environment on `[m, m, s]`. -/
def MA.env3mms (A : Interp monActSig) (a b : A.car MonActSort.m) (p : A.car MonActSort.s) :
    Env A.car [MonActSort.m, MonActSort.m, MonActSort.s] := fun s' x =>
  match s', x with
  | _, .zero => a
  | _, .succ .zero => b
  | _, .succ (.succ .zero) => p
  | _, .succ (.succ (.succ y)) => nomatch y

theorem MA.eval_mu {A : Interp monActSig} {Γ : Ctx monActSig} (ρ : Env A.car Γ)
    (a b : Term monActSig Γ MonActSort.m) :
    Term.eval A ρ (MA.mu a b) = MA.mulOf A (Term.eval A ρ a) (Term.eval A ρ b) := by
  unfold MA.mu MA.mulOf
  simp only [Term.eval]
  congr 1
  funext s' x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem MA.eval_alpha {A : Interp monActSig} {Γ : Ctx monActSig} (ρ : Env A.car Γ)
    (a : Term monActSig Γ MonActSort.m) (p : Term monActSig Γ MonActSort.s) :
    Term.eval A ρ (MA.alpha a p) = MA.actOf A (Term.eval A ρ a) (Term.eval A ρ p) := by
  unfold MA.alpha MA.actOf
  simp only [Term.eval]
  congr 1
  funext s' x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem MA.eval_eta {A : Interp monActSig} {Γ : Ctx monActSig} (ρ : Env A.car Γ) :
    Term.eval A ρ (MA.eta : Term monActSig Γ MonActSort.m) = MA.unitOf A := by
  unfold MA.eta MA.unitOf
  simp only [Term.eval]
  congr 1
  funext s' x
  exact nomatch x

/-- The five laws of a model of the fixed equation list, in operational form. -/
theorem MA.sat_laws {A : Interp monActSig} (hS : A.Sat monActEqsFixed) :
    (∀ a b c : A.car MonActSort.m,
        MA.mulOf A a (MA.mulOf A b c) = MA.mulOf A (MA.mulOf A a b) c) ∧
    (∀ a : A.car MonActSort.m, MA.mulOf A a (MA.unitOf A) = a) ∧
    (∀ a : A.car MonActSort.m, MA.mulOf A (MA.unitOf A) a = a) ∧
    (∀ (a b : A.car MonActSort.m) (p : A.car MonActSort.s),
        MA.actOf A a (MA.actOf A b p) = MA.actOf A (MA.mulOf A a b) p) ∧
    (∀ p : A.car MonActSort.s, MA.actOf A (MA.unitOf A) p = p) := by
  have F2 : ∀ ρ : Env A.car [MonActSort.m, MonActSort.m, MonActSort.m],
      Term.eval A ρ (MA.mu (.var .zero) (MA.mu (.var (.succ .zero)) (.var (.succ (.succ .zero)))))
        = Term.eval A ρ (MA.mu (MA.mu (.var .zero) (.var (.succ .zero))) (.var (.succ (.succ .zero)))) :=
    fun ρ => hS MA.eqAssoc (by simp [monActEqsFixed, monActEqs]) ρ
  have F1 : ∀ ρ : Env A.car [MonActSort.m],
      Term.eval A ρ (MA.mu (.var .zero) MA.eta) = Term.eval A ρ (.var .zero) :=
    fun ρ => hS MA.eqRightUnit (by simp [monActEqsFixed, monActEqs]) ρ
  have F3 : ∀ ρ : Env A.car [MonActSort.m],
      Term.eval A ρ (MA.mu MA.eta (.var .zero)) = Term.eval A ρ (.var .zero) :=
    fun ρ => hS MA.eqLeftUnit (by simp [monActEqsFixed, monActEqs]) ρ
  have F4 : ∀ ρ : Env A.car [MonActSort.m, MonActSort.m, MonActSort.s],
      Term.eval A ρ (MA.alpha (.var .zero) (MA.alpha (.var (.succ .zero)) (.var (.succ (.succ .zero)))))
        = Term.eval A ρ (MA.alpha (MA.mu (.var .zero) (.var (.succ .zero))) (.var (.succ (.succ .zero)))) :=
    fun ρ => hS MA.eqAct (by simp [monActEqsFixed, monActEqs]) ρ
  have F5 : ∀ ρ : Env A.car [MonActSort.s],
      Term.eval A ρ (MA.alpha MA.eta (.var .zero)) = Term.eval A ρ (.var .zero) :=
    fun ρ => hS MA.eqActUnit (by simp [monActEqsFixed]) ρ
  refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_, fun a b p => ?_, fun p => ?_⟩
  · have h := F2 (MA.env3 A a b c)
    simp only [MA.eval_mu, Term.eval] at h
    exact h
  · have h := F1 (MA.env1 A a)
    simp only [MA.eval_mu, MA.eval_eta, Term.eval] at h
    exact h
  · have h := F3 (MA.env1 A a)
    simp only [MA.eval_mu, MA.eval_eta, Term.eval] at h
    exact h
  · have h := F4 (MA.env3mms A a b p)
    simp only [MA.eval_alpha, MA.eval_mu, Term.eval] at h
    exact h
  · have h := F5 (MA.envs A p)
    simp only [MA.eval_alpha, MA.eval_eta, Term.eval] at h
    exact h

/-- Monoid structure on `F m` from a model of the fixed equations. -/
noncomputable def MA.monoidOf (A : Interp monActSig) (hS : A.Sat monActEqsFixed) :
    Monoid (A.car MonActSort.m) :=
  { mul := fun a b => MA.mulOf A a b
    mul_assoc := fun a b c => ((MA.sat_laws hS).1 a b c).symm
    one := MA.unitOf A
    one_mul := fun a => (MA.sat_laws hS).2.2.1 a
    mul_one := fun a => (MA.sat_laws hS).2.1 a }

/-- Action structure on `F s` from a model of the fixed equations. -/
noncomputable def MA.mulActionOf (A : Interp monActSig) (hS : A.Sat monActEqsFixed) :
    @MulAction (A.car MonActSort.m) (A.car MonActSort.s) (MA.monoidOf A hS) := by
  letI := MA.monoidOf A hS
  exact
    { smul := fun a p => MA.actOf A a p
      one_smul := fun p => (MA.sat_laws hS).2.2.2.2 p
      mul_smul := fun a b p => ((MA.sat_laws hS).2.2.2.1 a b p).symm }

/-- The counterexample model: `F m = PUnit`, `F s = Bool`, `F α ≡ false`. -/
def E4_19_ce : Interp monActSig where
  car := fun s => match s with
    | .m => PUnit.{1}
    | .s => Bool
  op := fun f _ => match f with
    | .η => PUnit.unit
    | .μ => PUnit.unit
    | .α => false

theorem E4_19_ce_sat : E4_19_ce.Sat monActEqs := by
  intro e he ρ
  simp only [monActEqs, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

theorem E4_19_ce_act : MA.actOf E4_19_ce (MA.unitOf E4_19_ce) true = false := rfl

/-- **Erratum (refutation)**: a model of the four printed equations with `α(η, p) ≠ p`. -/
theorem E4_19_counterexample :
    ∃ A : Interp monActSig, A.Sat monActEqs ∧ ∃ p, MA.actOf A (MA.unitOf A) p ≠ p := by
  refine ⟨E4_19_ce, E4_19_ce_sat, true, ?_⟩
  rw [E4_19_ce_act]
  intro h
  cases h

/-- The paper's claim is false as printed. -/
theorem E4_19_paper_claim_false : ¬ E4_19_paper_claim := by
  intro h
  unfold E4_19_paper_claim at h
  obtain ⟨M, N, h1, _, h3⟩ := (h E4_19_ce).1 E4_19_ce_sat
  have h4 := h3 (MA.unitOf E4_19_ce) true
  have h6 : MA.actOf E4_19_ce (MA.unitOf E4_19_ce) true = true :=
    h4.trans (by rw [h1]; exact one_smul _ _)
  rw [E4_19_ce_act] at h6
  cases h6

/-- **Minimal repair**: with the unit law added, models are exactly the monoid actions. -/
theorem E4_19_repaired :
    ∀ A : Interp monActSig, A.Sat monActEqsFixed ↔ MA.IsMonAct A := by
  intro A
  constructor
  · intro hS
    exact ⟨MA.monoidOf A hS, MA.mulActionOf A hS, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨M, N, h1, h2, h3⟩
    have hm : ∀ a b, MA.mulOf A a b = a * b := h2
    have hu : MA.unitOf A = 1 := h1
    have hs : ∀ a p, MA.actOf A a p = a • p := h3
    have K1 : ∀ ρ : Env A.car [MonActSort.m],
        Term.eval A ρ (MA.mu (.var .zero) MA.eta) = Term.eval A ρ (.var .zero) := by
      intro ρ
      simp only [MA.eval_mu, MA.eval_eta, Term.eval, hm, hu, mul_one]
    have K2 : ∀ ρ : Env A.car [MonActSort.m, MonActSort.m, MonActSort.m],
        Term.eval A ρ (MA.mu (.var .zero) (MA.mu (.var (.succ .zero)) (.var (.succ (.succ .zero)))))
          = Term.eval A ρ (MA.mu (MA.mu (.var .zero) (.var (.succ .zero))) (.var (.succ (.succ .zero)))) := by
      intro ρ
      simp only [MA.eval_mu, Term.eval, hm, mul_assoc]
    have K3 : ∀ ρ : Env A.car [MonActSort.m],
        Term.eval A ρ (MA.mu MA.eta (.var .zero)) = Term.eval A ρ (.var .zero) := by
      intro ρ
      simp only [MA.eval_mu, MA.eval_eta, Term.eval, hm, hu, one_mul]
    have K4 : ∀ ρ : Env A.car [MonActSort.m, MonActSort.m, MonActSort.s],
        Term.eval A ρ (MA.alpha (.var .zero) (MA.alpha (.var (.succ .zero)) (.var (.succ (.succ .zero)))))
          = Term.eval A ρ (MA.alpha (MA.mu (.var .zero) (.var (.succ .zero))) (.var (.succ (.succ .zero)))) := by
      intro ρ
      simp only [MA.eval_alpha, MA.eval_mu, Term.eval, hm, hs, smul_smul]
    have K5 : ∀ ρ : Env A.car [MonActSort.s],
        Term.eval A ρ (MA.alpha MA.eta (.var .zero)) = Term.eval A ρ (.var .zero) := by
      intro ρ
      simp only [MA.eval_alpha, MA.eval_eta, Term.eval, hs, hu, one_smul]
    intro e he ρ
    simp only [monActEqsFixed, monActEqs, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact K1 ρ | exact K2 ρ | exact K3 ρ | exact K4 ρ | exact K5 ρ

end AlgDB.Syntax
