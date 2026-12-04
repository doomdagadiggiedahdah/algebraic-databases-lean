import AlgDB.Pres.TypeSide
import AlgDB.Paper.D4_20
import AlgDB.Paper.D4_32

/-!
# [PRES] derivation toolkit for the typeside `Type` (Example 4.24, Fig. 2)

Everything is over an arbitrary equation set `ES ⊇ TypeEqs_strict_paper` (hypothesis `hE`; the
erratum-corrected Fig. 2, see `TypeSide.TypeEqs_inconsistent`) and arbitrary contexts `Γ`.
Each lemma states provability `Provable ES l r` (`≈_ES`) of terms over `TypeSig`.

* numerals `num : ℤ → Term TypeSig Γ .int`, strings `strT : List (Fin 52) → Term TypeSig Γ .str`,
  booleans `boolT : Bool → Term TypeSig Γ .bool`;
* congruence lemmas `cong_*` (any `ES`), boolean algebra, modus ponens `mp2`, ring facts;
* numeral arithmetic `num_add`, `num_mul`, `num_neg`; order deciding `le_num_top`, `le_num_bot`,
  plus `le_refl'`, `le_trans'`, `le_add'`, `le_mul'`, `le_cancel'`;
* string deciding `eqS_strT`, `dot_strT`;
* soundness into `stdInterp` (`eval_num`, `eval_strT`, `num_inj`, `strT_inj`, `not_top_bot`);
* transfer to `TypeSig.withConsts Δ` (`transfer_withConsts`) or along a signature map
  (`transfer_hom`); in `withConsts` the numerals are `Term.inclC Δ (num n)`.
-/

namespace AlgDB.Syntax.TypeSide.Arith

open TSort

variable {ES : Set (Equation TypeSig)} {Γ : Ctx TypeSig}

/-! ### Numerals, strings, booleans -/

/-- The numeral for a natural number: `0 ↦ c0`, `k+1 ↦ natT k + 1`. -/
def natT : ℕ → Term TypeSig Γ .int
  | 0 => c0
  | k + 1 => add (natT k) c1

/-- The numeral for an integer: `n ≥ 0 ↦ natT n`, `-(n+1) ↦ −natT (n+1)`. -/
def num : ℤ → Term TypeSig Γ .int
  | .ofNat n => natT n
  | .negSucc n => neg (natT (n + 1))

/-- The string term for a word: `[] ↦ ε`, `i :: w ↦ (letter i).w`. -/
def strT : List (Fin 52) → Term TypeSig Γ .str
  | [] => eps
  | i :: w => dot (lit i) (strT w)

/-- `true ↦ ⊤`, `false ↦ ⊥`. -/
def boolT : Bool → Term TypeSig Γ .bool
  | true => top
  | false => bot

/-! ### Congruence (no hypothesis on `ES`) -/

theorem cong_or {a a' b b' : Term TypeSig Γ .bool} (h : Provable ES a a') (h' : Provable ES b b') :
    Provable ES (or a b) (or a' b') := Provable.congr (S := TypeSig) TSym.or (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')
theorem cong_and {a a' b b' : Term TypeSig Γ .bool} (h : Provable ES a a') (h' : Provable ES b b') :
    Provable ES (and a b) (and a' b') := Provable.congr (S := TypeSig) TSym.and (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')
theorem cong_not {a a' : Term TypeSig Γ .bool} (h : Provable ES a a') :
    Provable ES (not a) (not a') := Provable.congr (S := TypeSig) TSym.not (fun _ x => by
    match x with
    | .zero => exact h)
theorem cong_add {a a' b b' : Term TypeSig Γ .int} (h : Provable ES a a') (h' : Provable ES b b') :
    Provable ES (add a b) (add a' b') := Provable.congr (S := TypeSig) TSym.add (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')
theorem cong_mul {a a' b b' : Term TypeSig Γ .int} (h : Provable ES a a') (h' : Provable ES b b') :
    Provable ES (mul a b) (mul a' b') := Provable.congr (S := TypeSig) TSym.mul (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')
theorem cong_neg {a a' : Term TypeSig Γ .int} (h : Provable ES a a') :
    Provable ES (neg a) (neg a') := Provable.congr (S := TypeSig) TSym.neg (fun _ x => by
    match x with
    | .zero => exact h)
theorem cong_le {a a' b b' : Term TypeSig Γ .int} (h : Provable ES a a') (h' : Provable ES b b') :
    Provable ES (le a b) (le a' b') := Provable.congr (S := TypeSig) TSym.le (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')
theorem cong_dot {a a' b b' : Term TypeSig Γ .str} (h : Provable ES a a') (h' : Provable ES b b') :
    Provable ES (dot a b) (dot a' b') := Provable.congr (S := TypeSig) TSym.dot (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')
theorem cong_eqS {a a' b b' : Term TypeSig Γ .str} (h : Provable ES a a') (h' : Provable ES b b') :
    Provable ES (eqS a b) (eqS a' b') := Provable.congr (S := TypeSig) TSym.eq (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')

/-! ### Helpers: transitivity for `calc`, closed-form substitutions, axiom instances -/

local notation:50 a " ≋ " b => Provable ES a b

instance (E : Set (Equation TypeSig)) {Δ : Ctx TypeSig} {s : TSort} :
    Trans (Provable E (Γ := Δ) (s := s)) (Provable E (Γ := Δ) (s := s))
      (Provable E (Γ := Δ) (s := s)) := ⟨Provable.trans⟩

theorem subst_dot {Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (a b : Term TypeSig Θ .str) :
    (dot a b).subst σ = dot (a.subst σ) (b.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x with
    | zero => rfl
    | succ x => cases x

theorem subst_eqS {Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (a b : Term TypeSig Θ .str) :
    (eqS a b).subst σ = eqS (a.subst σ) (b.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x with
    | zero => rfl
    | succ x => cases x

theorem subst_eps {Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) :
    (eps : Term TypeSig Θ .str).subst σ = eps := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x; cases x

theorem subst_lit {Θ : Ctx TypeSig} (σ : CtxHom Γ Θ) (i : Fin 52) :
    (lit i : Term TypeSig Θ .str).subst σ = lit i := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x; cases x

/-- One-variable substitution into an arbitrary context. -/
def t1 {s : TSort} (a : Term TypeSig Γ s) : CtxHom Γ [s] :=
  fun _ x => match x with | .zero => a
/-- Two-variable substitution (`v0 ↦ a`, `v1 ↦ b`). -/
def t2 {s t : TSort} (a : Term TypeSig Γ s) (b : Term TypeSig Γ t) : CtxHom Γ [s, t] :=
  fun _ x => match x with | .zero => a | .succ .zero => b
/-- Three-variable substitution. -/
def t3 {s t r : TSort} (a : Term TypeSig Γ s) (b : Term TypeSig Γ t) (c : Term TypeSig Γ r) :
    CtxHom Γ [s, t, r] :=
  fun _ x => match x with | .zero => a | .succ .zero => b | .succ (.succ .zero) => c
/-- Four-variable substitution. -/
def t4 {s t r q : TSort} (a : Term TypeSig Γ s) (b : Term TypeSig Γ t) (c : Term TypeSig Γ r)
    (d : Term TypeSig Γ q) : CtxHom Γ [s, t, r, q] :=
  fun _ x => match x with
    | .zero => a | .succ .zero => b | .succ (.succ .zero) => c
    | .succ (.succ (.succ .zero)) => d

macro "sbA" : tactic => `(tactic| (simp only [eqn, imp2, cancelAxStrict, subst_or, subst_and,
  subst_add, subst_mul, subst_le, subst_not, subst_neg, subst_c0, subst_c1, subst_top, subst_bot,
  subst_dot, subst_eqS, subst_eps, subst_lit, t1, t2, t3, t4]; try rfl))

theorem mem_of_TE (hE : TypeEqs_strict_paper ⊆ ES) {e : Equation TypeSig} (h : e ∈ TypeEqs)
    (hne : e ≠ cancelAx) : e ∈ ES := hE (Or.inl ⟨h, hne⟩)

theorem ax_inst {e : Equation TypeSig} (he : e ∈ ES) (σ : CtxHom Γ e.ctx)
    {l r : Term TypeSig Γ e.srt} (hl : e.lhs.subst σ = l) (hr : e.rhs.subst σ = r) :
    Provable ES l r := by
  subst hl; subst hr
  exact Provable.subst (Provable.ax e he) σ

theorem ne_cancel_ctx (e : Equation TypeSig) (h : e.ctx ≠ [int, int, int]) : e ≠ cancelAx := by
  intro he; subst he; exact h rfl
theorem ne_cancel_srt (e : Equation TypeSig) (h : e.srt ≠ bool) : e ≠ cancelAx := by
  intro he; subst he; exact h rfl
theorem ne_cancel_trans : eqn [int, int, int] bool (imp2 (le v0 v1) (le v1 v2) (le v0 v2)) top
    ≠ cancelAx := by
  intro h
  have h3 := eq_of_heq (Equation.mk.inj h).2.2.1
  let ρ : Env stdInterp.car [int, int, int] := fun _ x => by
    match x with
    | .zero => exact (1 : ℤ)
    | .succ .zero => exact (0 : ℤ)
    | .succ (.succ .zero) => exact (0 : ℤ)
  have h4 := congrArg (Term.eval stdInterp ρ) h3
  change evB ρ _ = evB ρ _ at h4
  exact absurd h4 (by decide +kernel)
theorem ne_cancel_mul : eqn [int, int, int] bool
    (imp2 (le v0 v1) (le c0 v2) (le (mul v0 v2) (mul v1 v2))) top ≠ cancelAx := by
  intro h
  have h3 := eq_of_heq (Equation.mk.inj h).2.2.1
  let ρ : Env stdInterp.car [int, int, int] := fun _ x => by
    match x with
    | .zero => exact (1 : ℤ)
    | .succ .zero => exact (0 : ℤ)
    | .succ (.succ .zero) => exact (0 : ℤ)
  have h4 := congrArg (Term.eval stdInterp ρ) h3
  change evB ρ _ = evB ρ _ at h4
  exact absurd h4 (by decide +kernel)

set_option hygiene false in
macro "memB" : term => `(mem_of_TE hE (by simp [TypeEqs, boolEqs, ringEqs, orderEqs, monoidEqs,
  congEqs, decEqs]) (by first
    | (refine ne_cancel_ctx _ ?_; intro h; cases h; done)
    | (refine ne_cancel_srt _ ?_; intro h; cases h; done)
    | exact ne_cancel_trans | exact ne_cancel_mul))

section Derived

variable (hE : TypeEqs_strict_paper ⊆ ES)
include hE


/-! ### Raw axiom instances -/

theorem h_or_bot (a : Term TypeSig Γ .bool) : Provable ES (or a bot) a :=
  ax_inst (e := eqn [bool] bool (or v0 bot) v0) memB (t1 a) (by sbA) (by sbA)
theorem h_and_top (a : Term TypeSig Γ .bool) : Provable ES (and a top) a :=
  ax_inst (e := eqn [bool] bool (and v0 top) v0) memB (t1 a) (by sbA) (by sbA)
theorem h_or_comm (a b : Term TypeSig Γ .bool) : Provable ES (or a b) (or b a) :=
  ax_inst (e := eqn [bool, bool] bool (or v0 v1) (or v1 v0)) memB (t2 a b) (by sbA) (by sbA)
theorem h_and_comm (a b : Term TypeSig Γ .bool) : Provable ES (and a b) (and b a) :=
  ax_inst (e := eqn [bool, bool] bool (and v0 v1) (and v1 v0)) memB (t2 a b) (by sbA) (by sbA)
theorem h_or_not (a : Term TypeSig Γ .bool) : Provable ES (or a (not a)) top :=
  ax_inst (e := eqn [bool] bool (or v0 (not v0)) top) memB (t1 a) (by sbA) (by sbA)
theorem h_and_not (a : Term TypeSig Γ .bool) : Provable ES (and a (not a)) bot :=
  ax_inst (e := eqn [bool] bool (and v0 (not v0)) bot) memB (t1 a) (by sbA) (by sbA)
theorem h_dist_or (a b c : Term TypeSig Γ .bool) :
    Provable ES (or a (and b c)) (and (or a b) (or a c)) :=
  ax_inst (e := eqn [bool, bool, bool] bool (or v0 (and v1 v2)) (and (or v0 v1) (or v0 v2)))
    memB (t3 a b c) (by sbA) (by sbA)
theorem h_dist_and (a b c : Term TypeSig Γ .bool) :
    Provable ES (and a (or b c)) (or (and a b) (and a c)) :=
  ax_inst (e := eqn [bool, bool, bool] bool (and v0 (or v1 v2)) (or (and v0 v1) (and v0 v2)))
    memB (t3 a b c) (by sbA) (by sbA)

/-! ### Boolean algebra -/

theorem or_bot' (a : Term TypeSig Γ .bool) : Provable ES (or a bot) a := h_or_bot hE a
theorem bot_or (a : Term TypeSig Γ .bool) : Provable ES (or bot a) a := (h_or_comm hE bot a).trans (h_or_bot hE a)
theorem and_top' (a : Term TypeSig Γ .bool) : Provable ES (and a top) a := h_and_top hE a
theorem top_and (a : Term TypeSig Γ .bool) : Provable ES (and top a) a := (h_and_comm hE top a).trans (h_and_top hE a)
theorem or_comm' (a b : Term TypeSig Γ .bool) : Provable ES (or a b) (or b a) := h_or_comm hE a b
theorem and_comm' (a b : Term TypeSig Γ .bool) : Provable ES (and a b) (and b a) := h_and_comm hE a b
theorem or_not' (a : Term TypeSig Γ .bool) : Provable ES (or a (not a)) top := h_or_not hE a
theorem and_not' (a : Term TypeSig Γ .bool) : Provable ES (and a (not a)) bot := h_and_not hE a
theorem or_idem (a : Term TypeSig Γ .bool) : Provable ES (or a a) a := calc or a a ≋ and (or a a) top := (h_and_top hE _).symm
  _ ≋ and (or a a) (or a (not a)) := cong_and (Provable.refl _) (h_or_not hE a).symm
  _ ≋ or a (and a (not a)) := (h_dist_or hE a a (not a)).symm
  _ ≋ or a bot := cong_or (Provable.refl _) (h_and_not hE a)
  _ ≋ a := h_or_bot hE a
theorem and_idem (a : Term TypeSig Γ .bool) : Provable ES (and a a) a := calc and a a ≋ or (and a a) bot := (h_or_bot hE _).symm
  _ ≋ or (and a a) (and a (not a)) := cong_or (Provable.refl _) (h_and_not hE a).symm
  _ ≋ and a (or a (not a)) := (h_dist_and hE a a (not a)).symm
  _ ≋ and a top := cong_and (Provable.refl _) (h_or_not hE a)
  _ ≋ a := h_and_top hE a
theorem or_top' (a : Term TypeSig Γ .bool) : Provable ES (or a top) top := calc or a top ≋ and top (or a top) := (top_and hE _).symm
  _ ≋ and (or a (not a)) (or a top) := cong_and (h_or_not hE a).symm (Provable.refl _)
  _ ≋ or a (and (not a) top) := (h_dist_or hE a (not a) top).symm
  _ ≋ or a (not a) := cong_or (Provable.refl _) (h_and_top hE _)
  _ ≋ top := h_or_not hE a
theorem top_or (a : Term TypeSig Γ .bool) : Provable ES (or top a) top := (h_or_comm hE top a).trans (or_top' hE a)
theorem and_bot' (a : Term TypeSig Γ .bool) : Provable ES (and a bot) bot := calc and a bot ≋ or bot (and a bot) := (bot_or hE _).symm
  _ ≋ or (and a (not a)) (and a bot) := cong_or (h_and_not hE a).symm (Provable.refl _)
  _ ≋ and a (or (not a) bot) := (h_dist_and hE a (not a) bot).symm
  _ ≋ and a (not a) := cong_and (Provable.refl _) (h_or_bot hE _)
  _ ≋ bot := h_and_not hE a
theorem bot_and (a : Term TypeSig Γ .bool) : Provable ES (and bot a) bot := (h_and_comm hE bot a).trans (and_bot' hE a)
theorem not_top' : Provable ES (not top : Term TypeSig Γ .bool) bot := calc (not top : Term TypeSig Γ .bool) ≋ and (not top) top := (h_and_top hE _).symm
  _ ≋ and top (not top) := h_and_comm hE _ _
  _ ≋ bot := h_and_not hE top
theorem not_bot' : Provable ES (not bot : Term TypeSig Γ .bool) top := calc (not bot : Term TypeSig Γ .bool) ≋ or bot (not bot) := (bot_or hE _).symm
  _ ≋ top := h_or_not hE bot
theorem not_not' (a : Term TypeSig Γ .bool) : Provable ES (not (not a)) a := by
  have s1 : Provable ES (not (not a)) (and (not (not a)) a) :=
    calc not (not a) ≋ and (not (not a)) top := (h_and_top hE _).symm
      _ ≋ and (not (not a)) (or a (not a)) := cong_and (Provable.refl _) (h_or_not hE a).symm
      _ ≋ or (and (not (not a)) a) (and (not (not a)) (not a)) := h_dist_and hE _ _ _
      _ ≋ or (and (not (not a)) a) bot :=
          cong_or (Provable.refl _) ((h_and_comm hE _ _).trans (h_and_not hE (not a)))
      _ ≋ and (not (not a)) a := h_or_bot hE _
  have s2 : Provable ES a (and a (not (not a))) :=
    calc a ≋ and a top := (h_and_top hE _).symm
      _ ≋ and a (or (not a) (not (not a))) := cong_and (Provable.refl _) (h_or_not hE (not a)).symm
      _ ≋ or (and a (not a)) (and a (not (not a))) := h_dist_and hE _ _ _
      _ ≋ or bot (and a (not (not a))) := cong_or (h_and_not hE a) (Provable.refl _)
      _ ≋ and a (not (not a)) := bot_or hE _
  exact s1.trans ((h_and_comm hE _ _).trans s2.symm)
/-- `a ∧ b ≈ ⊤` from `a ≈ ⊤` and `b ≈ ⊤`. -/
theorem and_top_intro {a b : Term TypeSig Γ .bool} (ha : Provable ES a top)
    (hb : Provable ES b top) : Provable ES (and a b) top := (cong_and ha hb).trans (h_and_top hE top)
/-- `a ∨ b ≈ ⊤` from `a ≈ ⊤` (left). -/
theorem or_top_left {a b : Term TypeSig Γ .bool} (ha : Provable ES a top) :
    Provable ES (or a b) top := (cong_or ha (Provable.refl b)).trans (top_or hE b)
/-- `a ∨ b ≈ ⊤` from `b ≈ ⊤` (right). -/
theorem or_top_right {a b : Term TypeSig Γ .bool} (hb : Provable ES b top) :
    Provable ES (or a b) top := (cong_or (Provable.refl a) hb).trans (or_top' hE a)
/-- `a ∨ b ≈ ⊤` and `a ≈ ⊥` give `b ≈ ⊤`. -/
theorem or_top_elim_left {a b : Term TypeSig Γ .bool} (h : Provable ES (or a b) top)
    (ha : Provable ES a bot) : Provable ES b top := calc b ≋ or bot b := (bot_or hE b).symm
  _ ≋ or a b := cong_or ha.symm (Provable.refl b)
  _ ≋ top := h
/-- Modus ponens for Fig. 2 implications `¬(a ∧ b) ∨ c ≈ ⊤`: from `a ≈ ⊤`, `b ≈ ⊤` get `c ≈ ⊤`. -/
theorem mp2 {a b c : Term TypeSig Γ .bool} (ha : Provable ES a top) (hb : Provable ES b top)
    (h : Provable ES (imp2 a b c) top) : Provable ES c top := calc c ≋ or bot c := (bot_or hE c).symm
  _ ≋ or (not (and a b)) c :=
      cong_or ((not_top' hE).symm.trans (cong_not (and_top_intro hE ha hb).symm)) (Provable.refl c)
  _ ≋ top := h
/-- Modus ponens for `¬a ∨ c ≈ ⊤`. -/
theorem mp1 {a c : Term TypeSig Γ .bool} (ha : Provable ES a top)
    (h : Provable ES (or (not a) c) top) : Provable ES c top := calc c ≋ or bot c := (bot_or hE c).symm
  _ ≋ or (not a) c := cong_or ((not_top' hE).symm.trans (cong_not ha.symm)) (Provable.refl c)
  _ ≋ top := h
/-- `a ≈ ⊤` and `a ≈ ⊥` give `⊤ ≈ ⊥`. -/
theorem top_bot_of {a : Term TypeSig Γ .bool} (h : Provable ES a top) (h' : Provable ES a bot) :
    Provable ES (top : Term TypeSig Γ .bool) bot := h.symm.trans h'

/-! ### Raw ring axioms -/

theorem h_add_assoc (a b c : Term TypeSig Γ .int) :
    Provable ES (add (add a b) c) (add a (add b c)) :=
  ax_inst (e := eqn [int, int, int] int (add (add v0 v1) v2) (add v0 (add v1 v2))) memB
    (t3 a b c) (by sbA) (by sbA)
theorem h_add_zero (a : Term TypeSig Γ .int) : Provable ES (add a c0) a :=
  ax_inst (e := eqn [int] int (add v0 c0) v0) memB (t1 a) (by sbA) (by sbA)
theorem h_add_comm (a b : Term TypeSig Γ .int) : Provable ES (add a b) (add b a) :=
  ax_inst (e := eqn [int, int] int (add v0 v1) (add v1 v0)) memB (t2 a b) (by sbA) (by sbA)
theorem h_add_neg (a : Term TypeSig Γ .int) : Provable ES (add a (neg a)) c0 :=
  ax_inst (e := eqn [int] int (add v0 (neg v0)) c0) memB (t1 a) (by sbA) (by sbA)
theorem h_mul_assoc (a b c : Term TypeSig Γ .int) :
    Provable ES (mul (mul a b) c) (mul a (mul b c)) :=
  ax_inst (e := eqn [int, int, int] int (mul (mul v0 v1) v2) (mul v0 (mul v1 v2))) memB
    (t3 a b c) (by sbA) (by sbA)
theorem h_mul_one (a : Term TypeSig Γ .int) : Provable ES (mul a c1) a :=
  ax_inst (e := eqn [int] int (mul v0 c1) v0) memB (t1 a) (by sbA) (by sbA)
theorem h_mul_comm (a b : Term TypeSig Γ .int) : Provable ES (mul a b) (mul b a) :=
  ax_inst (e := eqn [int, int] int (mul v0 v1) (mul v1 v0)) memB (t2 a b) (by sbA) (by sbA)
theorem h_mul_add (a b c : Term TypeSig Γ .int) :
    Provable ES (mul a (add b c)) (add (mul a b) (mul a c)) :=
  ax_inst (e := eqn [int, int, int] int (mul v0 (add v1 v2)) (add (mul v0 v1) (mul v0 v2)))
    memB (t3 a b c) (by sbA) (by sbA)

/-! ### Ring facts (any terms) -/

theorem add_assoc' (a b c : Term TypeSig Γ .int) :
    Provable ES (add (add a b) c) (add a (add b c)) := h_add_assoc hE a b c
theorem add_comm' (a b : Term TypeSig Γ .int) : Provable ES (add a b) (add b a) := h_add_comm hE a b
theorem add_zero' (a : Term TypeSig Γ .int) : Provable ES (add a c0) a := h_add_zero hE a
theorem zero_add' (a : Term TypeSig Γ .int) : Provable ES (add c0 a) a := (h_add_comm hE c0 a).trans (h_add_zero hE a)
theorem add_neg' (a : Term TypeSig Γ .int) : Provable ES (add a (neg a)) c0 := h_add_neg hE a
theorem neg_add_cancel' (a : Term TypeSig Γ .int) : Provable ES (add (neg a) a) c0 := (h_add_comm hE (neg a) a).trans (h_add_neg hE a)
theorem mul_assoc' (a b c : Term TypeSig Γ .int) :
    Provable ES (mul (mul a b) c) (mul a (mul b c)) := h_mul_assoc hE a b c
theorem mul_comm' (a b : Term TypeSig Γ .int) : Provable ES (mul a b) (mul b a) := h_mul_comm hE a b
theorem mul_one' (a : Term TypeSig Γ .int) : Provable ES (mul a c1) a := h_mul_one hE a
theorem one_mul' (a : Term TypeSig Γ .int) : Provable ES (mul c1 a) a := (h_mul_comm hE c1 a).trans (h_mul_one hE a)
theorem mul_add' (a b c : Term TypeSig Γ .int) :
    Provable ES (mul a (add b c)) (add (mul a b) (mul a c)) := h_mul_add hE a b c
theorem mul_zero' (a : Term TypeSig Γ .int) : Provable ES (mul a c0) c0 := by
  have hm : Provable ES (mul a c0) (add (mul a c0) (mul a c0)) :=
    (cong_mul (Provable.refl a) (zero_add' hE c0).symm).trans (h_mul_add hE a c0 c0)
  calc mul a c0 ≋ add (mul a c0) c0 := (h_add_zero hE _).symm
    _ ≋ add (mul a c0) (add (mul a c0) (neg (mul a c0))) :=
        cong_add (Provable.refl _) (h_add_neg hE _).symm
    _ ≋ add (add (mul a c0) (mul a c0)) (neg (mul a c0)) := (h_add_assoc hE _ _ _).symm
    _ ≋ add (mul a c0) (neg (mul a c0)) := cong_add hm.symm (Provable.refl _)
    _ ≋ c0 := h_add_neg hE _
theorem zero_mul' (a : Term TypeSig Γ .int) : Provable ES (mul c0 a) c0 := (h_mul_comm hE c0 a).trans (mul_zero' hE a)

/-! ### Additive-group and ring consequences -/

theorem inv_unique {a b : Term TypeSig Γ .int} (h : Provable ES (add a b) c0) :
    Provable ES b (neg a) :=
  calc b ≋ add c0 b := (zero_add' hE b).symm
    _ ≋ add (add (neg a) a) b := cong_add (neg_add_cancel' hE a).symm (Provable.refl _)
    _ ≋ add (neg a) (add a b) := add_assoc' hE _ _ _
    _ ≋ add (neg a) c0 := cong_add (Provable.refl _) h
    _ ≋ neg a := add_zero' hE _

theorem neg_neg' (a : Term TypeSig Γ .int) : Provable ES (neg (neg a)) a :=
  (inv_unique hE (neg_add_cancel' hE a)).symm

theorem neg_zero' : Provable ES (neg c0 : Term TypeSig Γ .int) c0 :=
  (inv_unique hE (add_zero' hE (c0 : Term TypeSig Γ .int))).symm

theorem neg_add_rev (a b : Term TypeSig Γ .int) :
    Provable ES (neg (add a b)) (add (neg a) (neg b)) := by
  refine (inv_unique hE ?_).symm
  calc add (add a b) (add (neg a) (neg b)) ≋ add (add b a) (add (neg a) (neg b)) :=
        cong_add (add_comm' hE a b) (Provable.refl _)
    _ ≋ add b (add a (add (neg a) (neg b))) := add_assoc' hE _ _ _
    _ ≋ add b (add (add a (neg a)) (neg b)) :=
        cong_add (Provable.refl _) (add_assoc' hE _ _ _).symm
    _ ≋ add b (add c0 (neg b)) := cong_add (Provable.refl _) (cong_add (add_neg' hE a) (Provable.refl _))
    _ ≋ add b (neg b) := cong_add (Provable.refl _) (zero_add' hE _)
    _ ≋ c0 := add_neg' hE b

theorem mul_neg' (a b : Term TypeSig Γ .int) : Provable ES (mul a (neg b)) (neg (mul a b)) := by
  refine inv_unique hE ?_
  calc add (mul a b) (mul a (neg b)) ≋ mul a (add b (neg b)) := (mul_add' hE _ _ _).symm
    _ ≋ mul a c0 := cong_mul (Provable.refl _) (add_neg' hE b)
    _ ≋ c0 := mul_zero' hE a

theorem neg_mul' (a b : Term TypeSig Γ .int) : Provable ES (mul (neg a) b) (neg (mul a b)) :=
  calc mul (neg a) b ≋ mul b (neg a) := mul_comm' hE _ _
    _ ≋ neg (mul b a) := mul_neg' hE _ _
    _ ≋ neg (mul a b) := cong_neg (mul_comm' hE _ _)

theorem neg_mul_neg' (a b : Term TypeSig Γ .int) : Provable ES (mul (neg a) (neg b)) (mul a b) :=
  calc mul (neg a) (neg b) ≋ neg (mul a (neg b)) := neg_mul' hE _ _
    _ ≋ neg (neg (mul a b)) := cong_neg (mul_neg' hE _ _)
    _ ≋ mul a b := neg_neg' hE _

theorem natT_add (a b : ℕ) :
    Provable ES (add (natT a : Term TypeSig Γ .int) (natT b)) (natT (a + b)) := by
  induction b with
  | zero => exact add_zero' hE _
  | succ b ih =>
    calc add (natT a : Term TypeSig Γ .int) (natT (b + 1))
        ≋ add (add (natT a) (natT b)) c1 := (add_assoc' hE _ _ _).symm
      _ ≋ add (natT (a + b)) c1 := cong_add ih (Provable.refl _)

theorem natT_mul (a b : ℕ) :
    Provable ES (mul (natT a : Term TypeSig Γ .int) (natT b)) (natT (a * b)) := by
  induction b with
  | zero => exact mul_zero' hE _
  | succ b ih =>
    calc mul (natT a : Term TypeSig Γ .int) (natT (b + 1))
        ≋ add (mul (natT a) (natT b)) (mul (natT a) c1) := mul_add' hE _ _ _
      _ ≋ add (natT (a * b)) (natT a) := cong_add ih (mul_one' hE _)
      _ ≋ natT (a * b + a) := natT_add hE _ _

theorem natT_sub (m n : ℕ) :
    Provable ES (add (natT m : Term TypeSig Γ .int) (neg (natT n))) (num ((m : ℤ) - n)) := by
  rcases le_or_gt n m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (((n + k : ℕ) : ℤ) - (n : ℤ)) = (k : ℤ) := by omega
    rw [e]
    calc add (natT (n + k) : Term TypeSig Γ .int) (neg (natT n))
        ≋ add (add (natT n) (natT k)) (neg (natT n)) :=
          cong_add (natT_add hE n k).symm (Provable.refl _)
      _ ≋ add (add (natT k) (natT n)) (neg (natT n)) :=
          cong_add (add_comm' hE _ _) (Provable.refl _)
      _ ≋ add (natT k) (add (natT n) (neg (natT n))) := add_assoc' hE _ _ _
      _ ≋ add (natT k) c0 := cong_add (Provable.refl _) (add_neg' hE _)
      _ ≋ natT k := add_zero' hE _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : ((m : ℤ) - ((m + k + 1 : ℕ) : ℤ)) = Int.negSucc k := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [e]
    calc add (natT m : Term TypeSig Γ .int) (neg (natT (m + k + 1)))
        ≋ add (natT m) (neg (add (natT m) (natT (k + 1)))) :=
          cong_add (Provable.refl _) (cong_neg (natT_add hE m (k + 1)).symm)
      _ ≋ add (natT m) (add (neg (natT m)) (neg (natT (k + 1)))) :=
          cong_add (Provable.refl _) (neg_add_rev hE _ _)
      _ ≋ add (add (natT m) (neg (natT m))) (neg (natT (k + 1))) := (add_assoc' hE _ _ _).symm
      _ ≋ add c0 (neg (natT (k + 1))) := cong_add (add_neg' hE _) (Provable.refl _)
      _ ≋ neg (natT (k + 1)) := zero_add' hE _

theorem num_neg_h (a : ℤ) : Provable ES (neg (num a : Term TypeSig Γ .int)) (num (-a)) := by
  rcases a with a | a
  · rcases a with _ | a
    · exact neg_zero' hE
    · exact Provable.refl _
  · exact neg_neg' hE _

/-! ### Numeral arithmetic -/

theorem num_add (a b : ℤ) :
    Provable ES (add (num a : Term TypeSig Γ .int) (num b)) (num (a + b)) := by
  rcases a with a | a <;> rcases b with b | b
  · exact natT_add hE a b
  · have h := natT_sub hE (Γ := Γ) a (b + 1)
    have e : (Int.ofNat a + Int.negSucc b) = (a : ℤ) - ((b + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; simp; ring
    rw [e]; exact h
  · have h := natT_sub hE (Γ := Γ) b (a + 1)
    have e : (Int.negSucc a + Int.ofNat b) = (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; simp; ring
    rw [e]; exact (add_comm' hE _ _).trans h
  · have h := natT_add hE (Γ := Γ) (a + 1) (b + 1)
    have e : a + 1 + (b + 1) = a + b + 1 + 1 := by omega
    rw [e] at h
    exact (neg_add_rev hE _ _).symm.trans (cong_neg h)
theorem num_mul (a b : ℤ) :
    Provable ES (mul (num a : Term TypeSig Γ .int) (num b)) (num (a * b)) := by
  rcases a with a | a <;> rcases b with b | b
  · exact natT_mul hE a b
  · have e : (Int.ofNat a * Int.negSucc b) = -((a * (b + 1) : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; simp; ring
    rw [e]
    exact (mul_neg' hE _ _).trans ((cong_neg (natT_mul hE a (b + 1))).trans (num_neg_h hE (a * (b + 1) : ℕ)))
  · have e : (Int.negSucc a * Int.ofNat b) = -(((a + 1) * b : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; simp; ring
    rw [e]
    exact (neg_mul' hE _ _).trans ((cong_neg (natT_mul hE (a + 1) b)).trans (num_neg_h hE ((a + 1) * b : ℕ)))
  · exact (neg_mul_neg' hE _ _).trans (natT_mul hE (a + 1) (b + 1))
theorem num_neg (a : ℤ) : Provable ES (neg (num a : Term TypeSig Γ .int)) (num (-a)) := num_neg_h hE a
theorem num_zero : Provable ES (num 0 : Term TypeSig Γ .int) c0 := Provable.refl _
theorem num_one : Provable ES (num 1 : Term TypeSig Γ .int) c1 := zero_add' hE c1

/-! ### Raw order axioms -/

theorem h_trans (a b c : Term TypeSig Γ .int) :
    Provable ES (imp2 (le a b) (le b c) (le a c)) top :=
  ax_inst (e := eqn [int, int, int] bool (imp2 (le v0 v1) (le v1 v2) (le v0 v2)) top)
    memB (t3 a b c) (by sbA) (by sbA)
theorem h_total (a b : Term TypeSig Γ .int) : Provable ES (or (le a b) (le b a)) top :=
  ax_inst (e := eqn [int, int] bool (or (le v0 v1) (le v1 v0)) top) memB (t2 a b)
    (by sbA) (by sbA)
theorem h_addle (a b c d : Term TypeSig Γ .int) :
    Provable ES (imp2 (le a b) (le c d) (le (add a c) (add b d))) top :=
  ax_inst (e := eqn [int, int, int, int] bool
    (imp2 (le v0 v1) (le v2 v3) (le (add v0 v2) (add v1 v3))) top) memB (t4 a b c d)
    (by sbA) (by sbA)
theorem h_mulle (a b c : Term TypeSig Γ .int) :
    Provable ES (imp2 (le a b) (le c0 c) (le (mul a c) (mul b c))) top :=
  ax_inst (e := eqn [int, int, int] bool
    (imp2 (le v0 v1) (le c0 v2) (le (mul v0 v2) (mul v1 v2))) top) memB (t3 a b c)
    (by sbA) (by sbA)
theorem h_cancelS (a b c : Term TypeSig Γ .int) :
    Provable ES (or (not (and (and (le (mul a c) (mul b c)) (le c0 c)) (not (le c c0))))
      (le a b)) top :=
  ax_inst (e := cancelAxStrict) (hE (Or.inr rfl)) (t3 a b c) (by sbA) (by sbA)
def t0 : CtxHom Γ ([] : Ctx TypeSig) := fun _ x => nomatch x

theorem h_le10 : Provable ES (le c1 c0 : Term TypeSig Γ .bool) (not top) :=
  ax_inst (e := eqn [] bool (le c1 c0) (not top)) memB (t0 (Γ := Γ))
    (by simp only [eqn, subst_le, subst_c1, subst_c0, subst_not, subst_top])
    (by simp only [eqn, subst_le, subst_c1, subst_c0, subst_not, subst_top])

theorem mt_r {a b c : Term TypeSig Γ .bool} (hb : Provable ES b top)
    (h : Provable ES (imp2 a b c) top) (hc : Provable ES c bot) : Provable ES a bot := by
  have X : Provable ES (not a) top :=
    calc not a ≋ not (and a top) := cong_not (h_and_top hE a).symm
      _ ≋ or (not (and a top)) bot := (h_or_bot hE _).symm
      _ ≋ or (not (and a b)) c := cong_or (cong_not (cong_and (Provable.refl _) hb.symm)) hc.symm
      _ ≋ top := h
  exact (not_not' hE a).symm.trans ((cong_not X).trans (not_top' hE))

theorem mt_l {a b c : Term TypeSig Γ .bool} (ha : Provable ES a top)
    (h : Provable ES (imp2 a b c) top) (hc : Provable ES c bot) : Provable ES b bot := by
  have X : Provable ES (not b) top :=
    calc not b ≋ not (and top b) := cong_not (top_and hE b).symm
      _ ≋ or (not (and top b)) bot := (h_or_bot hE _).symm
      _ ≋ or (not (and a b)) c := cong_or (cong_not (cong_and ha.symm (Provable.refl _))) hc.symm
      _ ≋ top := h
  exact (not_not' hE b).symm.trans ((cong_not X).trans (not_top' hE))

theorem le_rw {a a' b b' : Term TypeSig Γ .int} {c : Term TypeSig Γ .bool}
    (ha : Provable ES a a') (hb : Provable ES b b') (h : Provable ES (le a b) c) :
    Provable ES (le a' b') c := (cong_le ha hb).symm.trans h

theorem le_refl_h (t : Term TypeSig Γ .int) : Provable ES (le t t) top :=
  (or_idem hE _).symm.trans (h_total hE t t)
theorem le_trans_h {a b c : Term TypeSig Γ .int} (h1 : Provable ES (le a b) top)
    (h2 : Provable ES (le b c) top) : Provable ES (le a c) top :=
  mp2 hE h1 h2 (h_trans hE _ _ _)
theorem le_add_h {a b c d : Term TypeSig Γ .int} (h1 : Provable ES (le a b) top)
    (h2 : Provable ES (le c d) top) : Provable ES (le (add a c) (add b d)) top :=
  mp2 hE h1 h2 (h_addle hE _ _ _ _)
theorem le_mul_h {a b c : Term TypeSig Γ .int} (h1 : Provable ES (le a b) top)
    (h2 : Provable ES (le c0 c) top) : Provable ES (le (mul a c) (mul b c)) top :=
  mp2 hE h1 h2 (h_mulle hE _ _ _)
theorem le_cancel_h {a b c : Term TypeSig Γ .int} (h1 : Provable ES (le (mul a c) (mul b c)) top)
    (h2 : Provable ES (le c0 c) top) (h3 : Provable ES (le c c0) bot) :
    Provable ES (le a b) top := by
  have hn : Provable ES (not (le c c0)) top := (cong_not h3).trans (not_bot' hE)
  have hA := and_top_intro hE (and_top_intro hE h1 h2) hn
  exact mp1 hE hA (h_cancelS hE a b c)

theorem h_le10' : Provable ES (le c1 c0 : Term TypeSig Γ .bool) bot :=
  (h_le10 hE).trans (not_top' hE)

theorem le_zero_one : Provable ES (le c0 c1 : Term TypeSig Γ .bool) top := by
  have h := (h_or_comm hE (le (c1 : Term TypeSig Γ .int) c0) (le c0 c1)).trans (h_total hE c0 c1)
  exact or_top_elim_left hE h (h_le10' hE)

theorem le_zero_nat (d : ℕ) : Provable ES (le c0 (natT d : Term TypeSig Γ .int)) top := by
  induction d with
  | zero => exact le_refl_h hE c0
  | succ d ih =>
    have h := le_add_h hE ih (le_zero_one hE)
    exact le_rw hE (add_zero' hE (c0 : Term TypeSig Γ .int)) (Provable.refl _) h

theorem le_one_nat (d : ℕ) : Provable ES (le c1 (natT (d + 1) : Term TypeSig Γ .int)) top := by
  have h := le_add_h hE (le_zero_nat hE d) (le_refl_h hE (c1 : Term TypeSig Γ .int))
  exact le_rw hE (zero_add' hE (c1 : Term TypeSig Γ .int)) (Provable.refl _) h

/-! ### Order -/

/-- `a ≤ b` decides `num a ≤ num b` to `⊤`. -/
theorem le_num_top {a b : ℤ} (h : a ≤ b) :
    Provable ES (le (num a : Term TypeSig Γ .int) (num b)) top := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
  subst hd
  have h1 := le_add_h hE (le_refl_h hE (num a : Term TypeSig Γ .int)) (le_zero_nat hE d)
  have e : Provable ES (add (num a : Term TypeSig Γ .int) (natT d)) (num (a + d)) :=
    num_add hE a d
  exact le_rw hE (h_add_zero hE _) e h1
/-- `b < a` decides `num a ≤ num b` to `⊥`. -/
theorem le_num_bot {a b : ℤ} (h : b < a) :
    Provable ES (le (num a : Term TypeSig Γ .int) (num b)) bot := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, a = b + ((d + 1 : ℕ) : ℤ) := ⟨(a - b - 1).toNat, by omega⟩
  subst hd
  have hz : Provable ES (le (natT (d + 1) : Term TypeSig Γ .int) c0) bot :=
    mt_l hE (le_one_nat hE d) (h_trans hE _ _ _) (h_le10' hE)
  have hA : Provable ES (add (num (b + ((d + 1 : ℕ) : ℤ)) : Term TypeSig Γ .int) (neg (num b)))
      (natT (d + 1)) := by
    have h1 := (cong_add (Provable.refl (num (b + ((d + 1 : ℕ) : ℤ)) : Term TypeSig Γ .int))
      (num_neg_h hE b)).trans (num_add hE (b + ((d + 1 : ℕ) : ℤ)) (-b))
    have e : b + ((d + 1 : ℕ) : ℤ) + -b = ((d + 1 : ℕ) : ℤ) := by omega
    rw [e] at h1
    exact h1
  have hc := le_rw hE hA.symm (h_add_neg hE (num b : Term TypeSig Γ .int)).symm hz
  exact mt_r hE (le_refl_h hE (neg (num b))) (h_addle hE _ _ _ _) hc
/-- Both cases at once: `num a ≤ num b ≈ boolT (decide (a ≤ b))`. -/
theorem le_num (a b : ℤ) :
    Provable ES (le (num a : Term TypeSig Γ .int) (num b)) (boolT (decide (a ≤ b))) := by
  by_cases h : a ≤ b
  · rw [decide_eq_true h]; exact le_num_top hE h
  · rw [decide_eq_false h]; exact le_num_bot hE (not_le.mp h)
theorem le_refl' (t : Term TypeSig Γ .int) : Provable ES (le t t) top := le_refl_h hE t
theorem le_total' (a b : Term TypeSig Γ .int) : Provable ES (or (le a b) (le b a)) top := h_total hE a b
theorem le_trans' {a b c : Term TypeSig Γ .int} (h1 : Provable ES (le a b) top)
    (h2 : Provable ES (le b c) top) : Provable ES (le a c) top := le_trans_h hE h1 h2
/-- Additivity: `a ≤ b`, `c ≤ d` give `a + c ≤ b + d`. -/
theorem le_add' {a b c d : Term TypeSig Γ .int} (h1 : Provable ES (le a b) top)
    (h2 : Provable ES (le c d) top) : Provable ES (le (add a c) (add b d)) top := le_add_h hE h1 h2
/-- `a ≤ b` and `0 ≤ c` give `a×c ≤ b×c`. -/
theorem le_mul' {a b c : Term TypeSig Γ .int} (h1 : Provable ES (le a b) top)
    (h2 : Provable ES (le c0 c) top) : Provable ES (le (mul a c) (mul b c)) top := le_mul_h hE h1 h2
/-- Strict cancellation: `a×c ≤ b×c`, `0 ≤ c`, `¬(c ≤ 0)` give `a ≤ b`. -/
theorem le_cancel' {a b c : Term TypeSig Γ .int} (h1 : Provable ES (le (mul a c) (mul b c)) top)
    (h2 : Provable ES (le c0 c) top) (h3 : Provable ES (le c c0) bot) :
    Provable ES (le a b) top := le_cancel_h hE h1 h2 h3

/-! ### Raw string axioms -/

theorem h_eps_dot (a : Term TypeSig Γ .str) : Provable ES (dot eps a) a :=
  ax_inst (e := eqn [str] str (dot eps v0) v0) memB (t1 a) (by sbA) (by sbA)
theorem h_dot_assoc (a b c : Term TypeSig Γ .str) :
    Provable ES (dot (dot a b) c) (dot a (dot b c)) :=
  ax_inst (e := eqn [str, str, str] str (dot (dot v0 v1) v2) (dot v0 (dot v1 v2))) memB
    (t3 a b c) (by sbA) (by sbA)
theorem h_eqS_refl (a : Term TypeSig Γ .str) : Provable ES (eqS a a) top :=
  ax_inst (e := eqn [str] bool (eqS v0 v0) top) memB (t1 a) (by sbA) (by sbA)
theorem h_eqS_symm (a b : Term TypeSig Γ .str) : Provable ES (eqS a b) (eqS b a) :=
  ax_inst (e := eqn [str, str] bool (eqS v0 v1) (eqS v1 v0)) memB (t2 a b) (by sbA) (by sbA)
theorem h_eqS_trans (a b c : Term TypeSig Γ .str) :
    Provable ES (imp2 (eqS a b) (eqS b c) (eqS a c)) top :=
  ax_inst (e := eqn [str, str, str] bool (imp2 (eqS v0 v1) (eqS v1 v2) (eqS v0 v2)) top) memB
    (t3 a b c) (by sbA) (by sbA)
theorem h_dec_l (a b c : Term TypeSig Γ .str) :
    Provable ES (eqS (dot a b) (dot a c)) (eqS b c) :=
  ax_inst (e := eqn [str, str, str] bool (eqS (dot v0 v1) (dot v0 v2)) (eqS v1 v2)) memB
    (t3 a b c) (by sbA) (by sbA)
theorem h_letL {i j : Fin 52} (hij : i ≠ j) (a b : Term TypeSig Γ .str) :
    Provable ES (eqS (dot (lit i) a) (dot (lit j) b)) (not top) :=
  ax_inst (e := eqn [str, str] bool (eqS (dot (lit i) v0) (dot (lit j) v1)) (not top))
    (mem_of_TE hE (Or.inl (Or.inr ⟨i, j, hij, Or.inr rfl⟩))
      (ne_cancel_ctx _ (by intro h; cases h)))
    (t2 a b) (by sbA) (by sbA)
theorem h_epsL (i : Fin 52) (a : Term TypeSig Γ .str) :
    Provable ES (eqS (dot (lit i) a) eps) (not top) :=
  ax_inst (e := eqn [str] bool (eqS (dot (lit i) v0) eps) (not top))
    (mem_of_TE hE (Or.inr ⟨i, Or.inr rfl⟩) (ne_cancel_ctx _ (by intro h; cases h)))
    (t1 a) (by sbA) (by sbA)

/-! ### Strings -/

theorem dot_strT (u v : List (Fin 52)) :
    Provable ES (dot (strT u : Term TypeSig Γ .str) (strT v)) (strT (u ++ v)) := by
  induction u with
  | nil => exact h_eps_dot hE _
  | cons i u ih =>
    exact (h_dot_assoc hE _ _ _).trans (cong_dot (Provable.refl _) ih)
/-- Decides `eqS` on words: `⊤` if equal, `⊥` otherwise. -/
theorem eqS_strT (u v : List (Fin 52)) :
    Provable ES (eqS (strT u : Term TypeSig Γ .str) (strT v)) (boolT (decide (u = v))) := by
  have hb : Provable ES (not top : Term TypeSig Γ .bool) bot := not_top' hE
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact h_eqS_refl hE _
    | cons j v =>
      have := ((h_eqS_symm hE (eps : Term TypeSig Γ .str) (strT (j :: v))).trans
        ((h_epsL hE j (strT v)).trans hb))
      simpa [strT, boolT] using this
  | cons i u ih =>
    cases v with
    | nil =>
      have := (h_epsL hE i (strT u)).trans hb
      simpa [strT, boolT] using this
    | cons j v =>
      by_cases hij : i = j
      · subst hij
        have h1 := (h_dec_l hE (lit i) (strT u) (strT v)).trans (ih v)
        by_cases huv : u = v
        · subst huv; simpa [strT, boolT] using h1
        · have : (i :: u) ≠ (i :: v) := by simpa using huv
          simpa [strT, boolT, huv] using h1
      · have := (h_letL hE hij (strT u) (strT v)).trans hb
        have hne : (i :: u) ≠ (j :: v) := by simpa using fun h => absurd h hij
        simpa [strT, boolT, hij] using this
theorem eqS_refl' (s : Term TypeSig Γ .str) : Provable ES (eqS s s) top := h_eqS_refl hE s
theorem eqS_symm' (s t : Term TypeSig Γ .str) : Provable ES (eqS s t) (eqS t s) := h_eqS_symm hE s t
theorem eqS_trans' {a b c : Term TypeSig Γ .str} (h1 : Provable ES (eqS a b) top)
    (h2 : Provable ES (eqS b c) top) : Provable ES (eqS a c) top := mp2 hE h1 h2 (h_eqS_trans hE _ _ _)

end Derived

/-- A default environment in the standard model. -/
def ρ0 : Env stdInterp.car Γ := fun s _ =>
  match s with
  | .int => (0 : ℤ)
  | .bool => false
  | .str => ""

/-! ### Soundness into `stdInterp` -/

/-- Soundness of `≈_ES` in the standard model (needs `stdInterp.Sat ES`). -/
theorem sound_std (hM : stdInterp.Sat ES) {s : TSort} {t t' : Term TypeSig Γ s}
    (h : Provable ES t t') (ρ : Env stdInterp.car Γ) :
    Term.eval stdInterp ρ t = Term.eval stdInterp ρ t' := Interp.eval_eq_of_provable hM h ρ

theorem eval_natT (ρ : Env stdInterp.car Γ) (n : ℕ) :
    evI ρ (natT n : Term TypeSig Γ .int) = n := by
  induction n with
  | zero => exact ev_c0 ρ
  | succ n ih =>
    show evI ρ (add (natT n) c1) = ((n + 1 : ℕ) : ℤ)
    rw [ev_add, ih, ev_c1]; push_cast; rfl
theorem eval_num (ρ : Env stdInterp.car Γ) (n : ℤ) : evI ρ (num n : Term TypeSig Γ .int) = n := by
  rcases n with n | n
  · exact eval_natT ρ n
  · show evI ρ (neg (natT (n + 1))) = Int.negSucc n
    rw [ev_neg, eval_natT, Int.negSucc_eq]; push_cast; ring
theorem eval_strT (ρ : Env stdInterp.car Γ) (w : List (Fin 52)) :
    evS ρ (strT w : Term TypeSig Γ .str) = String.ofList (w.map letterChar) := by
  induction w with
  | nil =>
    show evS ρ (eps : Term TypeSig Γ .str) = String.ofList []
    rw [ev_eps]
  | cons i w ih =>
    show evS ρ (dot (lit i) (strT w)) = _
    rw [ev_dot, ev_lit, ih]
    apply String.ext
    first
      | simp [String.toList_append, String.toList_singleton]
      | simp [String.toList_append]
      | (simp only [String.toList_append, String.toList_ofList, String.toList_singleton]; rfl)
theorem eval_boolT (ρ : Env stdInterp.car Γ) (b : Bool) :
    evB ρ (boolT b : Term TypeSig Γ .bool) = b := by cases b <;> rfl

/-- Numerals identified in some model of `ES` are equal. -/
theorem num_inj (hM : stdInterp.Sat ES) {a b : ℤ}
    (h : Provable ES (num a : Term TypeSig Γ .int) (num b)) : a = b := by
  have h1 : evI (ρ0 (Γ := Γ)) (num a) = evI (ρ0 (Γ := Γ)) (num b) := sound_std hM h _
  rw [eval_num, eval_num] at h1
  exact h1
/-- Words identified in some model of `ES` are equal. -/
theorem strT_inj (hM : stdInterp.Sat ES) {u v : List (Fin 52)}
    (h : Provable ES (strT u : Term TypeSig Γ .str) (strT v)) : u = v := by
  have h1 : evS (ρ0 (Γ := Γ)) (strT u) = evS (ρ0 (Γ := Γ)) (strT v) := sound_std hM h _
  rw [eval_strT, eval_strT] at h1
  have h2 := congrArg String.toList h1
  simp only [String.toList_ofList] at h2
  exact List.map_injective_iff.mpr (fun i j h => by_contra fun hne => letterChar_inj i j hne h) h2
theorem boolT_inj (hM : stdInterp.Sat ES) {a b : Bool}
    (h : Provable ES (boolT a : Term TypeSig Γ .bool) (boolT b)) : a = b := by
  have h1 : evB (ρ0 (Γ := Γ)) (boolT a) = evB (ρ0 (Γ := Γ)) (boolT b) := sound_std hM h _
  rw [eval_boolT, eval_boolT] at h1
  exact h1
/-- `⊤ ≉ ⊥` when `ES` has the standard model. -/
theorem not_top_bot (hM : stdInterp.Sat ES) :
    ¬ Provable ES (top : Term TypeSig Γ .bool) bot := by
  intro h
  have h1 := sound_std hM h (ρ0 (Γ := Γ))
  rw [show Term.eval stdInterp (ρ0 (Γ := Γ)) (top : Term TypeSig Γ .bool) = true from rfl,
    show Term.eval stdInterp (ρ0 (Γ := Γ)) (bot : Term TypeSig Γ .bool) = false from rfl] at h1
  exact Bool.noConfusion h1

/-! ### Transfer to extended signatures -/

/-- Transfer to `TypeSig + Δ` (constants for the variables of `Δ`, as in `AlgPresentation`):
any `ES`-derivation holds after `Term.inclC`, in any `F` containing the included equations. -/
theorem transfer_withConsts (Δ : Ctx TypeSig) {F : Set (Equation (TypeSig.withConsts Δ))}
    (hF : ∀ e ∈ ES, e.inclC Δ ∈ F) {Θ : Ctx TypeSig} {s : TSort} {t t' : Term TypeSig Θ s}
    (h : Provable ES t t') : Provable F (t.inclC Δ) (t'.inclC Δ) := Provable.inclC Δ hF h

/-- Transfer along a signature map (e.g. the inclusion `TypeSig → sig.tilde`): a derivation over
`ES` gives one for the translated terms, in any `F` that proves the translated equations. -/
theorem transfer_hom {T : Signature.{0}} (H : KHom TypeSig T) {F : Set (Equation T)}
    (hF : H.Resp ES F) {Θ : Ctx TypeSig} {s : TSort} {t t' : Term TypeSig Θ s}
    (h : Provable ES t t') : Provable F (t.translateV H) (t'.translateV H) :=
  Provable.translateV hF h

end AlgDB.Syntax.TypeSide.Arith
