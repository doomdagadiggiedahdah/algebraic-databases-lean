import AlgDB.Paper.E4_23_paper
import AlgDB.Paper.E4_28_paper
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Example 4.29 (`κ[x, y : Int] = ℤ[x, y]`)

Paper, Example 4.29, paraphrased: let 𝒯 be the algebraic theory of Example 4.23. The elements of κ[x, y : Int] of the unique base sort Int are the ≈_E-classes of terms x, y : Int ⊢ t : Int, and the commutative ring κ[x, y : Int] in 𝒯-Alg is the polynomial ring ℤ[x, y], the free commutative ring on {x, y}.
(`ref/paper.txt`, lines 2258-2262.)

The generating context `x, y : Int` is `E429Γ := fun _ => Fin 2` (a family over the single sort),
which is `fun s => Var [Int, Int] s` of the finite reading up to equivalence
(`ICtxHomE_finite_paper`).
-/

universe u
namespace AlgDB.Paper.E429

open CategoryTheory AlgDB.Syntax AlgDB.Paper.E423

/-- The generating context `x, y : Int`. -/
abbrev E429Γ : ringSig.Srt → Type := fun _ => Fin 2

/-- `κ[x, y : Int]` in `𝒯-Alg`. -/
noncomputable abbrev E429kappa : Alg ringTheory := kappaAlg ringEqs E429Γ

/-- The Int-sort carrier of `κ[x,y:Int]`: classes of terms `x, y : Int ⊢ t : Int`. -/
abbrev E429carrier : Type := (E429kappa).obj.obj (gObj [PUnit.unit])

/-! ### Helpers (phase B) -/

section Helpers

open MvPolynomial in
/-- Terms of sort `Int` over `x, y`. -/
abbrev E429T : Type := ITerm (S := ringSig) E429Γ PUnit.unit

def E429a0 : ∀ ⦃s : PUnit⦄, Var ([] : List PUnit) s → ITerm (S := ringSig) E429Γ s :=
  fun _ x => nomatch x
def E429a1 (a : E429T) : ∀ ⦃s : PUnit⦄, Var [PUnit.unit] s → ITerm (S := ringSig) E429Γ s
  | _, .zero => a
def E429a2 (a b : E429T) :
    ∀ ⦃s : PUnit⦄, Var [PUnit.unit, PUnit.unit] s → ITerm (S := ringSig) E429Γ s
  | _, .zero => a
  | _, .succ .zero => b

def mk0 : E429T := ITerm.app (S := ringSig) RSym.zero E429a0
def mk1 : E429T := ITerm.app (S := ringSig) RSym.one E429a0
def mkNeg (a : E429T) : E429T := ITerm.app (S := ringSig) RSym.neg (E429a1 a)
def mkAdd (a b : E429T) : E429T := ITerm.app (S := ringSig) RSym.add (E429a2 a b)
def mkMul (a b : E429T) : E429T := ITerm.app (S := ringSig) RSym.mul (E429a2 a b)

section subst
variable {Δ : Ctx ringSig} (σ : ∀ ⦃s : PUnit⦄, Var Δ s → ITerm (S := ringSig) E429Γ s)

theorem E429_subst_c0 : (c0 : Term ringSig Δ PUnit.unit).toI.subst σ = mk0 := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x; exact nomatch x
theorem E429_subst_c1 : (c1 : Term ringSig Δ PUnit.unit).toI.subst σ = mk1 := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x; exact nomatch x
theorem E429_subst_neg (t : Term ringSig Δ PUnit.unit) :
    (neg t).toI.subst σ = mkNeg (t.toI.subst σ) := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x; cases x with | zero => rfl | succ x => exact nomatch x
theorem E429_subst_add (t u : Term ringSig Δ PUnit.unit) :
    (add t u).toI.subst σ = mkAdd (t.toI.subst σ) (u.toI.subst σ) := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x
  cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ x => exact nomatch x
theorem E429_subst_mul (t u : Term ringSig Δ PUnit.unit) :
    (mul t u).toI.subst σ = mkMul (t.toI.subst σ) (u.toI.subst σ) := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x
  cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ x => exact nomatch x
end subst

/-- Evaluation of terms in `ℤ[x,y]`. -/
noncomputable def E429ev : ∀ {s : ringSig.Srt}, ITerm (S := ringSig) E429Γ s → MvPolynomial (Fin 2) ℤ
  | _, .var x => MvPolynomial.X x
  | _, .app f a =>
    match f, a with
    | .zero, _ => 0
    | .one, _ => 1
    | .neg, a => - E429ev (a (s := PUnit.unit) .zero)
    | .add, a => E429ev (a (s := PUnit.unit) .zero) + E429ev (a (s := PUnit.unit) (.succ .zero))
    | .mul, a => E429ev (a (s := PUnit.unit) .zero) * E429ev (a (s := PUnit.unit) (.succ .zero))

theorem E429ev_mk0 : E429ev mk0 = 0 := rfl
theorem E429ev_mk1 : E429ev mk1 = 1 := rfl
theorem E429ev_neg (a : E429T) : E429ev (mkNeg a) = - E429ev a := rfl
theorem E429ev_add (a b : E429T) : E429ev (mkAdd a b) = E429ev a + E429ev b := rfl
theorem E429ev_mul (a b : E429T) : E429ev (mkMul a b) = E429ev a * E429ev b := rfl

theorem E429_subst_var {Δ : Ctx ringSig} (σ : ∀ ⦃s : PUnit⦄, Var Δ s → ITerm (S := ringSig) E429Γ s)
    {s : PUnit} (x : Var Δ s) : (Term.var x : Term ringSig Δ s).toI.subst σ = σ x := rfl

/-- Evaluation of finite-context terms under an environment. -/
noncomputable def E429evT {Δ : Ctx ringSig}
    (ρ : ∀ ⦃s : ringSig.Srt⦄, Var Δ s → MvPolynomial (Fin 2) ℤ) :
    ∀ {s : ringSig.Srt}, Term ringSig Δ s → MvPolynomial (Fin 2) ℤ
  | _, .var x => ρ x
  | _, .app f a =>
    match f, a with
    | .zero, _ => 0
    | .one, _ => 1
    | .neg, a => - E429evT ρ (a (s := PUnit.unit) .zero)
    | .add, a => E429evT ρ (a (s := PUnit.unit) .zero) + E429evT ρ (a (s := PUnit.unit) (.succ .zero))
    | .mul, a => E429evT ρ (a (s := PUnit.unit) .zero) * E429evT ρ (a (s := PUnit.unit) (.succ .zero))

section evT
variable {Δ : Ctx ringSig} (ρ : ∀ ⦃s : ringSig.Srt⦄, Var Δ s → MvPolynomial (Fin 2) ℤ)
theorem E429evT_var {s : ringSig.Srt} (x : Var Δ s) : E429evT ρ (Term.var x) = ρ x := rfl
theorem E429evT_c0 : E429evT ρ (c0 : Term ringSig Δ PUnit.unit) = 0 := rfl
theorem E429evT_c1 : E429evT ρ (c1 : Term ringSig Δ PUnit.unit) = 1 := rfl
theorem E429evT_neg (t : Term ringSig Δ PUnit.unit) : E429evT ρ (neg t) = - E429evT ρ t := rfl
theorem E429evT_add (t u : Term ringSig Δ PUnit.unit) :
    E429evT ρ (add t u) = E429evT ρ t + E429evT ρ u := rfl
theorem E429evT_mul (t u : Term ringSig Δ PUnit.unit) :
    E429evT ρ (mul t u) = E429evT ρ t * E429evT ρ u := rfl
end evT

theorem E429ev_subst {Δ : Ctx ringSig}
    (σ : ∀ ⦃s : ringSig.Srt⦄, Var Δ s → ITerm (S := ringSig) E429Γ s)
    {s : ringSig.Srt} (t : Term ringSig Δ s) :
    E429ev (t.toI.subst σ) = E429evT (fun _ x => E429ev (σ x)) t := by
  induction t with
  | var x => rfl
  | app f a ih =>
    cases f
    · rfl
    · rfl
    · exact congrArg Neg.neg (ih (s := PUnit.unit) .zero)
    · exact congrArg₂ (· + ·) (ih (s := PUnit.unit) .zero) (ih (s := PUnit.unit) (.succ .zero))
    · exact congrArg₂ (· * ·) (ih (s := PUnit.unit) .zero) (ih (s := PUnit.unit) (.succ .zero))

theorem E429ev_sound {s : ringSig.Srt} {t t' : ITerm (S := ringSig) E429Γ s}
    (h : IProvable ringEqs t t') : E429ev t = E429ev t' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr f _ ih =>
    cases f
    · rfl
    · rfl
    · show - E429ev _ = - E429ev _
      rw [ih (s := PUnit.unit) .zero]
    · show E429ev _ + E429ev _ = E429ev _ + E429ev _
      rw [ih (s := PUnit.unit) .zero, ih (s := PUnit.unit) (.succ .zero)]
    · show E429ev _ * E429ev _ = E429ev _ * E429ev _
      rw [ih (s := PUnit.unit) .zero, ih (s := PUnit.unit) (.succ .zero)]
  | ax e he σ =>
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    · rw [E429ev_subst, E429ev_subst]
      simp only [eqn, v0, v1, v2, E429evT_var, E429evT_add, E429evT_mul, E429evT_neg,
        E429evT_c0, E429evT_c1]
      ring


/-! #### Steps 1-2: every element is a term class; the induced operations on term classes -/

/-- The class of a term. -/
def E429gI (t : E429T) : E429carrier := R427P.gI ringEqs t

theorem E429_exists_gI (q : E429carrier) : ∃ t : E429T, q = E429gI t := by
  induction q using Quotient.inductionOn with
  | _ σ =>
    refine ⟨σ (s := PUnit.unit) .zero, ?_⟩
    show _ = Quotient.mk _ _
    congr 1
    funext s y
    cases y with
    | zero => rfl
    | succ z => exact nomatch z

theorem E429_gI_eq {t t' : E429T} (h : IProvable ringEqs t t') : E429gI t = E429gI t' :=
  Quotient.sound (fun s y => by cases y with | zero => exact h | succ z => exact nomatch z)

theorem E429_gI_eq' {t t' : E429T} (h : E429gI t = E429gI t') : IProvable ringEqs t t' :=
  (Quotient.exact h : ∀ ⦃s⦄ (x : Var [PUnit.unit] s), _) Var.zero

theorem E429_map2_gI (τ : Term ringSig [PUnit.unit, PUnit.unit] PUnit.unit) (a b : E429T) :
    ICtxHomE.map (CtxHom.single τ) (ICtxHomE.pair (E429gI a) (E429gI b)) =
      E429gI (τ.toI.subst (E429a2 a b)) := by
  refine Quotient.sound (fun s y => ?_)
  cases y with
  | zero =>
    refine ITerm.subst_congr (E := ringEqs) τ.toI (fun s x => ?_)
    cases x with
    | zero => exact .refl _
    | succ x => cases x with
      | zero => exact .refl _
      | succ z => exact nomatch z
  | succ z => exact nomatch z

theorem E429_map1_gI (τ : Term ringSig [PUnit.unit] PUnit.unit) (a : E429T) :
    ICtxHomE.map (CtxHom.single τ) (E429gI a) = E429gI (τ.toI.subst (E429a1 a)) := by
  refine Quotient.sound (fun s y => ?_)
  cases y with
  | zero =>
    refine ITerm.subst_congr (E := ringEqs) τ.toI (fun s x => ?_)
    cases x with
    | zero => exact .refl _
    | succ z => exact nomatch z
  | succ z => exact nomatch z

theorem E429_map0_gI (τ : Term ringSig [PUnit.unit] PUnit.unit) (a : E429T) :
    ICtxHomE.map (CtxHom.single τ) (E429gI a) = E429gI (τ.toI.subst (E429a1 a)) :=
  E429_map1_gI τ a


end Helpers

/-- The ring operations on the Int-sort of `κ[x,y:Int]` induced by the algebra structure: the
operation symbol `f` acts by substituting the term `f(v₀,…)` (this is the `Cxt_Σ/E`-algebra
action of the morphism `[f]`, written on `ICtxHomE` representatives). A `CommRing` structure on
the carrier is *the induced one* iff it satisfies these equations; no choice is involved. -/
def E429Induced (inst : CommRing E429carrier) : Prop :=
  (∀ q q' : E429carrier, inst.add q q' =
      ICtxHomE.map (CtxHom.single (add v0 v1)) (ICtxHomE.pair q q')) ∧
  (∀ q q' : E429carrier, inst.mul q q' =
      ICtxHomE.map (CtxHom.single (mul v0 v1)) (ICtxHomE.pair q q')) ∧
  (∀ q : E429carrier, inst.neg q = ICtxHomE.map (CtxHom.single (neg v0)) q) ∧
  (∀ q : E429carrier, inst.zero = ICtxHomE.map (CtxHom.single c0) q) ∧
  (∀ q : E429carrier, inst.one = ICtxHomE.map (CtxHom.single c1) q)

/-- The generator `x` / `y` as an element of the Int-sort of `κ[x,y:Int]`. -/
def E429gen (i : Fin 2) : E429carrier := kappaGen ringEqs (Γ := E429Γ) (s := PUnit.unit) i


/-! #### Step 4: the induced commutative ring on the carrier -/

/-- `x + y` on carrier elements: the algebra action of `[a := v₀ + v₁]`. -/
noncomputable def E429addC (q q' : E429carrier) : E429carrier :=
  ICtxHomE.map (CtxHom.single (add v0 v1)) (ICtxHomE.pair q q')
noncomputable def E429mulC (q q' : E429carrier) : E429carrier :=
  ICtxHomE.map (CtxHom.single (mul v0 v1)) (ICtxHomE.pair q q')
noncomputable def E429negC (q : E429carrier) : E429carrier :=
  ICtxHomE.map (CtxHom.single (neg v0)) q
noncomputable def E429zeroC : E429carrier := E429gI mk0
noncomputable def E429oneC : E429carrier := E429gI mk1

theorem E429_addC_gI (a b : E429T) : E429addC (E429gI a) (E429gI b) = E429gI (mkAdd a b) := by
  unfold E429addC; rw [E429_map2_gI]; exact congrArg E429gI (E429_subst_add _ _ _)
theorem E429_mulC_gI (a b : E429T) : E429mulC (E429gI a) (E429gI b) = E429gI (mkMul a b) := by
  unfold E429mulC; rw [E429_map2_gI]; exact congrArg E429gI (E429_subst_mul _ _ _)
theorem E429_negC_gI (a : E429T) : E429negC (E429gI a) = E429gI (mkNeg a) := by
  unfold E429negC; rw [E429_map1_gI]; exact congrArg E429gI (E429_subst_neg _ _)
theorem E429_c0_gI (a : E429T) :
    ICtxHomE.map (CtxHom.single (c0 : Term ringSig [PUnit.unit] PUnit.unit)) (E429gI a) =
      E429zeroC := by
  rw [E429_map1_gI]; exact congrArg E429gI (E429_subst_c0 _)
theorem E429_c1_gI (a : E429T) :
    ICtxHomE.map (CtxHom.single (c1 : Term ringSig [PUnit.unit] PUnit.unit)) (E429gI a) =
      E429oneC := by
  rw [E429_map1_gI]; exact congrArg E429gI (E429_subst_c1 _)

def E429a3 (a b c : E429T) :
    ∀ ⦃s : PUnit⦄, Var [PUnit.unit, PUnit.unit, PUnit.unit] s → ITerm (S := ringSig) E429Γ s
  | _, .zero => a
  | _, .succ .zero => b
  | _, .succ (.succ .zero) => c

theorem E429_ax {Δ : Ctx ringSig} (l r : Term ringSig Δ PUnit.unit) (h : eqn Δ l r ∈ ringEqs)
    (σ : ∀ ⦃s : PUnit⦄, Var Δ s → ITerm (S := ringSig) E429Γ s) :
    IProvable ringEqs (l.toI.subst σ) (r.toI.subst σ) := IProvable.ax _ h σ

theorem E429_ax2 {Δ : Ctx ringSig} (l r : Term ringSig Δ PUnit.unit) (h : eqn Δ l r ∈ ringEqs)
    (σ : ∀ ⦃s : PUnit⦄, Var Δ s → ITerm (S := ringSig) E429Γ s) {L R : E429T}
    (hl : l.toI.subst σ = L) (hr : r.toI.subst σ = R) : IProvable ringEqs L R := by
  subst hl hr; exact IProvable.ax _ h σ

theorem E429_sadd' {Δ : Ctx ringSig} (σ : ∀ ⦃s : PUnit⦄, Var Δ s → ITerm (S := ringSig) E429Γ s)
    (t u : Term ringSig Δ PUnit.unit) {t' u' : E429T} (ht : t.toI.subst σ = t')
    (hu : u.toI.subst σ = u') : (add t u).toI.subst σ = mkAdd t' u' := by
  subst ht hu; exact E429_subst_add σ t u
theorem E429_smul' {Δ : Ctx ringSig} (σ : ∀ ⦃s : PUnit⦄, Var Δ s → ITerm (S := ringSig) E429Γ s)
    (t u : Term ringSig Δ PUnit.unit) {t' u' : E429T} (ht : t.toI.subst σ = t')
    (hu : u.toI.subst σ = u') : (mul t u).toI.subst σ = mkMul t' u' := by
  subst ht hu; exact E429_subst_mul σ t u
theorem E429_sneg' {Δ : Ctx ringSig} (σ : ∀ ⦃s : PUnit⦄, Var Δ s → ITerm (S := ringSig) E429Γ s)
    (t : Term ringSig Δ PUnit.unit) {t' : E429T} (ht : t.toI.subst σ = t') :
    (neg t).toI.subst σ = mkNeg t' := by
  subst ht; exact E429_subst_neg σ t

theorem E429_L1 (a b c : E429T) :
    IProvable ringEqs (mkAdd (mkAdd a b) c) (mkAdd a (mkAdd b c)) :=
  E429_ax2 (Δ := [PUnit.unit, PUnit.unit, PUnit.unit]) (add (add v0 v1) v2)
    (add v0 (add v1 v2)) (Or.inl rfl) (E429a3 a b c)
    (E429_sadd' _ _ _ (E429_sadd' _ _ _ rfl rfl) rfl)
    (E429_sadd' _ _ _ rfl (E429_sadd' _ _ _ rfl rfl))
theorem E429_L2 (a : E429T) : IProvable ringEqs (mkAdd a mk0) a :=
  E429_ax2 (Δ := [PUnit.unit]) (add v0 c0) v0 (Or.inr (Or.inl rfl)) (E429a1 a)
    (E429_sadd' _ _ _ rfl (E429_subst_c0 _)) rfl
theorem E429_L3 (a b : E429T) : IProvable ringEqs (mkAdd a b) (mkAdd b a) :=
  E429_ax2 (Δ := [PUnit.unit, PUnit.unit]) (add v0 v1) (add v1 v0)
    (Or.inr (Or.inr (Or.inl rfl))) (E429a2 a b)
    (E429_sadd' _ _ _ rfl rfl) (E429_sadd' _ _ _ rfl rfl)
theorem E429_L4 (a : E429T) : IProvable ringEqs (mkAdd a (mkNeg a)) mk0 :=
  E429_ax2 (Δ := [PUnit.unit]) (add v0 (neg v0)) c0
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (E429a1 a)
    (E429_sadd' _ _ _ rfl (E429_sneg' _ _ rfl)) (E429_subst_c0 _)
theorem E429_L5 (a b c : E429T) :
    IProvable ringEqs (mkMul (mkMul a b) c) (mkMul a (mkMul b c)) :=
  E429_ax2 (Δ := [PUnit.unit, PUnit.unit, PUnit.unit]) (mul (mul v0 v1) v2)
    (mul v0 (mul v1 v2)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (E429a3 a b c)
    (E429_smul' _ _ _ (E429_smul' _ _ _ rfl rfl) rfl)
    (E429_smul' _ _ _ rfl (E429_smul' _ _ _ rfl rfl))
theorem E429_L6 (a : E429T) : IProvable ringEqs (mkMul a mk1) a :=
  E429_ax2 (Δ := [PUnit.unit]) (mul v0 c1) v0
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (E429a1 a)
    (E429_smul' _ _ _ rfl (E429_subst_c1 _)) rfl
theorem E429_L7 (a b : E429T) : IProvable ringEqs (mkMul a b) (mkMul b a) :=
  E429_ax2 (Δ := [PUnit.unit, PUnit.unit]) (mul v0 v1) (mul v1 v0)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (E429a2 a b)
    (E429_smul' _ _ _ rfl rfl) (E429_smul' _ _ _ rfl rfl)
theorem E429_L8 (a b c : E429T) :
    IProvable ringEqs (mkMul a (mkAdd b c)) (mkAdd (mkMul a b) (mkMul a c)) :=
  E429_ax2 (Δ := [PUnit.unit, PUnit.unit, PUnit.unit]) (mul v0 (add v1 v2))
    (add (mul v0 v1) (mul v0 v2))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) (E429a3 a b c)
    (E429_smul' _ _ _ rfl (E429_sadd' _ _ _ rfl rfl))
    (E429_sadd' _ _ _ (E429_smul' _ _ _ rfl rfl) (E429_smul' _ _ _ rfl rfl))

/-- The induced commutative ring structure on the carrier. -/
noncomputable def E429ring : CommRing E429carrier := by
  letI : Add E429carrier := ⟨E429addC⟩
  letI : Mul E429carrier := ⟨E429mulC⟩
  letI : Neg E429carrier := ⟨E429negC⟩
  letI : Zero E429carrier := ⟨E429zeroC⟩
  letI : One E429carrier := ⟨E429oneC⟩
  have h1 : ∀ a b c : E429carrier, a + b + c = a + (b + c) := fun a b c => by
    obtain ⟨a, rfl⟩ := E429_exists_gI a
    obtain ⟨b, rfl⟩ := E429_exists_gI b
    obtain ⟨c, rfl⟩ := E429_exists_gI c
    show E429addC (E429addC _ _) _ = E429addC _ (E429addC _ _)
    rw [E429_addC_gI, E429_addC_gI, E429_addC_gI, E429_addC_gI]
    exact E429_gI_eq (E429_L1 a b c)
  have h2 : ∀ a : E429carrier, a + 0 = a := fun a => by
    obtain ⟨a, rfl⟩ := E429_exists_gI a
    show E429addC _ E429zeroC = _
    unfold E429zeroC
    rw [E429_addC_gI]
    exact E429_gI_eq (E429_L2 a)
  have h3 : ∀ a b : E429carrier, a + b = b + a := fun a b => by
    obtain ⟨a, rfl⟩ := E429_exists_gI a
    obtain ⟨b, rfl⟩ := E429_exists_gI b
    show E429addC _ _ = E429addC _ _
    rw [E429_addC_gI, E429_addC_gI]
    exact E429_gI_eq (E429_L3 a b)
  have h4 : ∀ a : E429carrier, a + -a = 0 := fun a => by
    obtain ⟨a, rfl⟩ := E429_exists_gI a
    show E429addC _ (E429negC _) = E429zeroC
    unfold E429zeroC
    rw [E429_negC_gI, E429_addC_gI]
    exact E429_gI_eq (E429_L4 a)
  have h5 : ∀ a b c : E429carrier, a * b * c = a * (b * c) := fun a b c => by
    obtain ⟨a, rfl⟩ := E429_exists_gI a
    obtain ⟨b, rfl⟩ := E429_exists_gI b
    obtain ⟨c, rfl⟩ := E429_exists_gI c
    show E429mulC (E429mulC _ _) _ = E429mulC _ (E429mulC _ _)
    rw [E429_mulC_gI, E429_mulC_gI, E429_mulC_gI, E429_mulC_gI]
    exact E429_gI_eq (E429_L5 a b c)
  have h6 : ∀ a : E429carrier, a * 1 = a := fun a => by
    obtain ⟨a, rfl⟩ := E429_exists_gI a
    show E429mulC _ E429oneC = _
    unfold E429oneC
    rw [E429_mulC_gI]
    exact E429_gI_eq (E429_L6 a)
  have h7 : ∀ a b : E429carrier, a * b = b * a := fun a b => by
    obtain ⟨a, rfl⟩ := E429_exists_gI a
    obtain ⟨b, rfl⟩ := E429_exists_gI b
    show E429mulC _ _ = E429mulC _ _
    rw [E429_mulC_gI, E429_mulC_gI]
    exact E429_gI_eq (E429_L7 a b)
  have h8 : ∀ a b c : E429carrier, a * (b + c) = a * b + a * c := fun a b c => by
    obtain ⟨a, rfl⟩ := E429_exists_gI a
    obtain ⟨b, rfl⟩ := E429_exists_gI b
    obtain ⟨c, rfl⟩ := E429_exists_gI c
    show E429mulC _ (E429addC _ _) = E429addC (E429mulC _ _) (E429mulC _ _)
    rw [E429_addC_gI, E429_mulC_gI, E429_mulC_gI, E429_mulC_gI, E429_addC_gI]
    exact E429_gI_eq (E429_L8 a b c)
  exact CommRing.ofMinimalAxioms h1 (fun a => (h3 _ _).trans (h2 a))
    (fun a => (h3 _ _).trans (h4 a)) h5 h7 (fun a => (h7 _ _).trans (h6 a)) h8

theorem E429ring_induced : E429Induced E429ring := by
  refine ⟨fun q q' => rfl, fun q q' => rfl, fun q => rfl, fun q => ?_, fun q => ?_⟩
  · obtain ⟨a, rfl⟩ := E429_exists_gI q
    exact (E429_c0_gI a).symm
  · obtain ⟨a, rfl⟩ := E429_exists_gI q
    exact (E429_c1_gI a).symm



/-! #### Step 5: the isomorphism with `ℤ[x,y]` -/

/-- Evaluation of a class of terms in `ℤ[x,y]`. -/
noncomputable def E429Phi (q : E429carrier) : MvPolynomial (Fin 2) ℤ :=
  Quotient.lift (s := ICtxHom.setoid ringEqs E429Γ [PUnit.unit])
    (fun σ : ICtxHom E429Γ [PUnit.unit] => E429ev (σ (s := PUnit.unit) Var.zero))
    (fun _ _ hab => E429ev_sound (hab Var.zero)) (q : ICtxHomE ringEqs E429Γ [PUnit.unit])

theorem E429Phi_gI (t : E429T) : E429Phi (E429gI t) = E429ev t := rfl

theorem E429Phi_gen (i : Fin 2) : E429Phi (E429gen i) = MvPolynomial.X i := rfl

theorem E429_app_zero (a : ∀ ⦃s : PUnit⦄, Var (ringSig.dom RSym.zero) s → ITerm (S := ringSig) E429Γ s) :
    (ITerm.app (S := ringSig) RSym.zero a) = mk0 := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x; exact nomatch x
theorem E429_app_one (a : ∀ ⦃s : PUnit⦄, Var (ringSig.dom RSym.one) s → ITerm (S := ringSig) E429Γ s) :
    (ITerm.app (S := ringSig) RSym.one a) = mk1 := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x; exact nomatch x
theorem E429_app_neg (a : ∀ ⦃s : PUnit⦄, Var (ringSig.dom RSym.neg) s → ITerm (S := ringSig) E429Γ s) :
    (ITerm.app (S := ringSig) RSym.neg a) = mkNeg (a (s := PUnit.unit) .zero) := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x; cases x with | zero => rfl | succ x => exact nomatch x
theorem E429_app_add (a : ∀ ⦃s : PUnit⦄, Var (ringSig.dom RSym.add) s → ITerm (S := ringSig) E429Γ s) :
    (ITerm.app (S := ringSig) RSym.add a) =
      mkAdd (a (s := PUnit.unit) .zero) (a (s := PUnit.unit) (.succ .zero)) := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x
  cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ x => exact nomatch x
theorem E429_app_mul (a : ∀ ⦃s : PUnit⦄, Var (ringSig.dom RSym.mul) s → ITerm (S := ringSig) E429Γ s) :
    (ITerm.app (S := ringSig) RSym.mul a) =
      mkMul (a (s := PUnit.unit) .zero) (a (s := PUnit.unit) (.succ .zero)) := by
  show ITerm.app _ _ = ITerm.app _ _
  congr 1; funext s x
  cases x with | zero => rfl | succ x => cases x with | zero => rfl | succ x => exact nomatch x

/-- Transport of a term along `s = Int`. -/
def E429cast {s : ringSig.Srt} (e : s = PUnit.unit) (t : ITerm (S := ringSig) E429Γ s) : E429T :=
  Eq.mp (congrArg (fun s : ringSig.Srt => ITerm (S := ringSig) E429Γ s) e) t

section generic
variable [inst : CommRing E429carrier] (h : E429Induced inst)
include h

theorem E429_hadd (a b : E429T) : E429gI a + E429gI b = E429gI (mkAdd a b) :=
  (h.1 _ _).trans (E429_addC_gI a b)
theorem E429_hmul (a b : E429T) : E429gI a * E429gI b = E429gI (mkMul a b) :=
  (h.2.1 _ _).trans (E429_mulC_gI a b)
theorem E429_hneg (a : E429T) : - E429gI a = E429gI (mkNeg a) :=
  (h.2.2.1 _).trans (E429_negC_gI a)
theorem E429_hzero : (0 : E429carrier) = E429gI mk0 :=
  (h.2.2.2.1 (E429gI mk0)).trans (E429_c0_gI _)
theorem E429_hone : (1 : E429carrier) = E429gI mk1 :=
  (h.2.2.2.2 (E429gI mk0)).trans (E429_c1_gI _)

/-- `Phi` is a ring homomorphism. -/
noncomputable def E429PhiHom : E429carrier →+* MvPolynomial (Fin 2) ℤ where
  toFun := E429Phi
  map_one' := by
    rw [E429_hone h]; rfl
  map_zero' := by
    rw [E429_hzero h]; rfl
  map_add' := fun q q' => by
    obtain ⟨a, rfl⟩ := E429_exists_gI q
    obtain ⟨b, rfl⟩ := E429_exists_gI q'
    rw [E429_hadd h]; rfl
  map_mul' := fun q q' => by
    obtain ⟨a, rfl⟩ := E429_exists_gI q
    obtain ⟨b, rfl⟩ := E429_exists_gI q'
    rw [E429_hmul h]; rfl

/-- The inverse ring map, from the free ring on `x, y`. -/
noncomputable def E429Psi : MvPolynomial (Fin 2) ℤ →+* E429carrier :=
  MvPolynomial.eval₂Hom (Int.castRingHom E429carrier) E429gen

theorem E429Psi_ev' : ∀ {s : ringSig.Srt} (t : ITerm (S := ringSig) E429Γ s) (e : s = PUnit.unit),
    E429Psi (E429ev t) = E429gI (E429cast e t) := by
  intro s t
  induction t with
  | var x =>
    intro e
    subst e
    show MvPolynomial.eval₂Hom _ _ (MvPolynomial.X x) = _
    rw [MvPolynomial.eval₂Hom_X']; rfl
  | app f a ih =>
    intro e
    cases f
    · refine (congrArg (fun t => E429Psi (E429ev t)) (E429_app_zero a)).trans ?_
      refine Eq.trans ?_ (congrArg E429gI (E429_app_zero a).symm)
      show E429Psi 0 = _
      rw [map_zero, E429_hzero h]
    · refine (congrArg (fun t => E429Psi (E429ev t)) (E429_app_one a)).trans ?_
      refine Eq.trans ?_ (congrArg E429gI (E429_app_one a).symm)
      show E429Psi 1 = _
      rw [map_one, E429_hone h]
    · refine (congrArg (fun t => E429Psi (E429ev t)) (E429_app_neg a)).trans ?_
      refine Eq.trans ?_ (congrArg E429gI (E429_app_neg a).symm)
      show E429Psi (- E429ev (a (s := PUnit.unit) .zero)) = _
      rw [map_neg, ih (s := PUnit.unit) .zero rfl, E429_hneg h]
      rfl
    · refine (congrArg (fun t => E429Psi (E429ev t)) (E429_app_add a)).trans ?_
      refine Eq.trans ?_ (congrArg E429gI (E429_app_add a).symm)
      show E429Psi (E429ev (a (s := PUnit.unit) .zero) + E429ev (a (s := PUnit.unit) (.succ .zero))) = _
      rw [map_add, ih (s := PUnit.unit) .zero rfl, ih (s := PUnit.unit) (.succ .zero) rfl,
        E429_hadd h]
      rfl
    · refine (congrArg (fun t => E429Psi (E429ev t)) (E429_app_mul a)).trans ?_
      refine Eq.trans ?_ (congrArg E429gI (E429_app_mul a).symm)
      show E429Psi (E429ev (a (s := PUnit.unit) .zero) * E429ev (a (s := PUnit.unit) (.succ .zero))) = _
      rw [map_mul, ih (s := PUnit.unit) .zero rfl, ih (s := PUnit.unit) (.succ .zero) rfl,
        E429_hmul h]
      rfl

theorem E429Psi_ev (t : E429T) : E429Psi (E429ev t) = E429gI t :=
  E429Psi_ev' h t rfl

/-- The ring isomorphism `κ[x,y:Int] ≃+* ℤ[x,y]`. -/
noncomputable def E429Equiv : E429carrier ≃+* MvPolynomial (Fin 2) ℤ :=
  RingEquiv.ofRingHom (E429PhiHom h) (E429Psi)
    (MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by
      show E429Phi (E429Psi (MvPolynomial.X i)) = _
      simp [E429Psi, E429Phi_gen]))
    (RingHom.ext fun q => by
      obtain ⟨t, rfl⟩ := E429_exists_gI q
      exact E429Psi_ev h t)

theorem E429Equiv_gen (i : Fin 2) : E429Equiv h (E429gen i) = MvPolynomial.X i := rfl

end generic


/-- The induced ring structure exists (the algebra `κ[x,y:Int]` is a commutative ring). -/
theorem E4_29_induced_exists : ∃ inst : CommRing E429carrier, E429Induced inst :=
  ⟨E429ring, E429ring_induced⟩

/-- Elements of the Int-sort of `κ[x,y:Int]` are polynomials in `x, y` over `ℤ`. -/
theorem E4_29_carrier : Nonempty (E429carrier ≃ MvPolynomial (Fin 2) ℤ) := by
  letI := E429ring
  exact ⟨(E429Equiv E429ring_induced).toEquiv⟩

/-- The commutative ring `κ[x,y:Int]` (its induced structure) is `ℤ[x,y]`, by the iso sending the
generators `x, y` to the variables: the free commutative ring on `{x, y}`. -/
theorem E4_29_ringEquiv [inst : CommRing E429carrier] (h : E429Induced inst) :
    ∃ e : E429carrier ≃+* MvPolynomial (Fin 2) ℤ, ∀ i, e (E429gen i) = MvPolynomial.X i :=
  ⟨E429Equiv h, E429Equiv_gen h⟩

/-- Universal property of the free commutative ring on `{x,y}`: every map `{x,y} → T` into a
commutative ring extends uniquely to a ring map out of `κ[x,y:Int]`. -/
theorem E4_29_universal [inst : CommRing E429carrier] (h : E429Induced inst)
    (T : Type) [CommRing T] (f : Fin 2 → T) :
    ∃! φ : E429carrier →+* T, ∀ i, φ (E429gen i) = f i := by
  refine ⟨(MvPolynomial.eval₂Hom (Int.castRingHom T) f).comp (E429Equiv h).toRingHom, ?_, ?_⟩
  · intro i
    show MvPolynomial.eval₂Hom (Int.castRingHom T) f (E429Equiv h (E429gen i)) = f i
    rw [E429Equiv_gen, MvPolynomial.eval₂Hom_X']
  · intro ψ hψ
    have key : ψ.comp (E429Equiv h).symm.toRingHom = MvPolynomial.eval₂Hom (Int.castRingHom T) f :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by
        rw [MvPolynomial.eval₂Hom_X']
        show ψ ((E429Equiv h).symm (MvPolynomial.X i)) = f i
        rw [← E429Equiv_gen h i, RingEquiv.symm_apply_apply]
        exact hψ i)
    ext x
    have := congrArg (fun g => g (E429Equiv h x)) key
    simpa using this

end AlgDB.Paper.E429
