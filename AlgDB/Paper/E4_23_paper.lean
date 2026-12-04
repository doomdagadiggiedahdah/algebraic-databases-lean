import AlgDB.Syntax.Equation
import AlgDB.Defs.Instance
import AlgDB.Pres.TypeSide
import AlgDB.Paper.P4_22
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# Example 4.23 (the theory of commutative rings)

Paper, Example 4.23, summary: the presentation (Σ, E) has one sort Int, constants 0, 1 : () → Int, negation (−) : Int → Int, binary +, × : (Int, Int) → Int, and E the equations of Fig. 1. The terms [a := (x+y)×(x+z)] and [a := ((x×x)+(x×z))+((y×x)+(y×z))] give one and the same morphism of 𝒯. 𝒯-Alg ≃ CRing, so ground terms of sort Int are the integers, ℤ being the initial commutative ring.
(`ref/paper.txt`, lines ~2095-2154; Fig. 1 ends at 2110.)
-/

namespace AlgDB.Paper.E423

open CategoryTheory AlgDB.Syntax

/-- The five function symbols. -/
inductive RSym | zero | one | neg | add | mul

-- paper 4.23 (line ~2133): S_Σ = {Int}, Φ_Σ = {0, 1, (−), +, ×}
/-- The signature of commutative rings: one sort `Int`. -/
def ringSig : Signature.{0} where
  Srt := PUnit
  Sym := RSym
  dom
    | .zero | .one => []
    | .neg => [PUnit.unit]
    | .add | .mul => [PUnit.unit, PUnit.unit]
  cod _ := PUnit.unit

section Terms
variable {Γ : Ctx ringSig}
/-- `0` -/ def c0 : Term ringSig Γ PUnit.unit := Term.app (S := ringSig) RSym.zero Term.args0
/-- `1` -/ def c1 : Term ringSig Γ PUnit.unit := Term.app (S := ringSig) RSym.one Term.args0
/-- `−x` -/ def neg (x : Term ringSig Γ PUnit.unit) : Term ringSig Γ PUnit.unit :=
  Term.app (S := ringSig) RSym.neg (Term.args1 x)
/-- `x + y` -/ def add (x y : Term ringSig Γ PUnit.unit) : Term ringSig Γ PUnit.unit :=
  Term.app (S := ringSig) RSym.add (Term.args2 x y)
/-- `x × y` -/ def mul (x y : Term ringSig Γ PUnit.unit) : Term ringSig Γ PUnit.unit :=
  Term.app (S := ringSig) RSym.mul (Term.args2 x y)
end Terms

/-- The variable `v₀` (first of the context). -/
def v0 {Γ : List PUnit} : Term ringSig (PUnit.unit :: Γ) PUnit.unit := .var .zero
/-- `v₁` -/
def v1 {Γ : List PUnit} : Term ringSig (PUnit.unit :: PUnit.unit :: Γ) PUnit.unit :=
  .var (.succ .zero)
/-- `v₂` -/
def v2 {Γ : List PUnit} : Term ringSig (PUnit.unit :: PUnit.unit :: PUnit.unit :: Γ) PUnit.unit :=
  .var (.succ (.succ .zero))

/-- The equation `Γ ⊢ l = r : Int`. -/
def eqn (Γ : Ctx ringSig) (l r : Term ringSig Γ PUnit.unit) : Equation ringSig :=
  ⟨Γ, PUnit.unit, l, r⟩

/-- The context `(x, y, z : Int)`. -/
abbrev ctx3 : Ctx ringSig := [PUnit.unit, PUnit.unit, PUnit.unit]

-- paper Fig. 1 (lines 2100-2110): the eight equations, with x,y,z = v₀,v₁,v₂ in order
/-- The equations of Fig. 1, one per displayed line, in the paper's order. -/
def ringEqs : Set (Equation ringSig) :=
  {e | e = eqn [PUnit.unit, PUnit.unit, PUnit.unit] (add (add v0 v1) v2) (add v0 (add v1 v2))
     ∨ e = eqn [PUnit.unit] (add v0 c0) v0
     ∨ e = eqn [PUnit.unit, PUnit.unit] (add v0 v1) (add v1 v0)
     ∨ e = eqn [PUnit.unit] (add v0 (neg v0)) c0
     ∨ e = eqn [PUnit.unit, PUnit.unit, PUnit.unit] (mul (mul v0 v1) v2) (mul v0 (mul v1 v2))
     ∨ e = eqn [PUnit.unit] (mul v0 c1) v0
     ∨ e = eqn [PUnit.unit, PUnit.unit] (mul v0 v1) (mul v1 v0)
     ∨ e = eqn [PUnit.unit, PUnit.unit, PUnit.unit] (mul v0 (add v1 v2))
        (add (mul v0 v1) (mul v0 v2))}

-- paper 4.23 (line ~2135): T = Cxt_Σ/E
/-- The algebraic theory `T = Cxt_Σ/E` of commutative rings. -/
abbrev ringTheory : Type _ := CxtE ringEqs

/-- Contexts as objects of `T`. -/
abbrev gObj (Γ : Ctx ringSig) : ringTheory := (Quotient.functor (homRel ringEqs)).obj ⟨Γ⟩

/-- The context morphism `[a := t] : Γ → (a : Int)` in `T`. -/
def single {Γ : Ctx ringSig} (t : Term ringSig Γ PUnit.unit) : gObj Γ ⟶ gObj [PUnit.unit] :=
  (Quotient.functor (homRel ringEqs)).map
    (show CtxHom Γ [PUnit.unit] from fun _ x => match x with | .zero => t)

-- paper 4.23 (lines ~2137-2139): [a := (x+y)×(x+z)] and [a := ((x×x)+(x×z))+((y×x)+(y×z))]
/-- `[a := (x+y)×(x+z)]` with x,y,z = v₀,v₁,v₂. -/
def mor1 : gObj ctx3 ⟶ gObj [PUnit.unit] := single (mul (add v0 v1) (add v0 v2))
/-- `[a := ((x×x)+(x×z))+((y×x)+(y×z))]`. -/
def mor2 : gObj ctx3 ⟶ gObj [PUnit.unit] :=
  single (add (add (mul v0 v0) (mul v0 v2)) (add (mul v1 v0) (mul v1 v2)))

section Der

variable {Γ Θ : Ctx ringSig}

theorem subst_add (σ : CtxHom Γ Θ) (a b : Term ringSig Θ PUnit.unit) :
    (add a b).subst σ = add (a.subst σ) (b.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x with
    | zero => rfl
    | succ x => cases x

theorem subst_mul (σ : CtxHom Γ Θ) (a b : Term ringSig Θ PUnit.unit) :
    (mul a b).subst σ = mul (a.subst σ) (b.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x with
    | zero => rfl
    | succ x => cases x

theorem subst_neg (σ : CtxHom Γ Θ) (a : Term ringSig Θ PUnit.unit) :
    (neg a).subst σ = neg (a.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ x => cases x

theorem subst_c0 (σ : CtxHom Γ Θ) : (c0 : Term ringSig Θ PUnit.unit).subst σ = c0 := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x; cases x

theorem subst_c1 (σ : CtxHom Γ Θ) : (c1 : Term ringSig Θ PUnit.unit).subst σ = c1 := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s x; cases x

theorem ax_inst {e : Equation ringSig} (he : e ∈ ringEqs) (σ : CtxHom Γ e.ctx)
    {l r : Term ringSig Γ e.srt} (hl : e.lhs.subst σ = l) (hr : e.rhs.subst σ = r) :
    Provable ringEqs l r := by
  subst hl; subst hr
  exact Provable.subst (Provable.ax e he) σ

/-- Two-variable substitution. -/
private def t2 (a b : Term ringSig Γ PUnit.unit) : CtxHom Γ [PUnit.unit, PUnit.unit] :=
  fun _ x => match x with | .zero => a | .succ .zero => b
/-- Three-variable substitution. -/
private def t3 (a b c : Term ringSig Γ PUnit.unit) : CtxHom Γ [PUnit.unit, PUnit.unit, PUnit.unit] :=
  fun _ x => match x with | .zero => a | .succ .zero => b | .succ (.succ .zero) => c

macro "sbR" : tactic => `(tactic| (simp only [eqn, v0, v1, v2, Term.subst_var, subst_add, subst_mul,
  subst_neg, subst_c0, subst_c1, t2, t3] <;> try rfl))

theorem cadd {a a' b b' : Term ringSig Γ PUnit.unit} (h : Provable ringEqs a a')
    (h' : Provable ringEqs b b') : Provable ringEqs (add a b) (add a' b') :=
  Provable.congr (S := ringSig) RSym.add (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')

theorem cmul {a a' b b' : Term ringSig Γ PUnit.unit} (h : Provable ringEqs a a')
    (h' : Provable ringEqs b b') : Provable ringEqs (mul a b) (mul a' b') :=
  Provable.congr (S := ringSig) RSym.mul (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')

theorem pAssoc (a b c : Term ringSig Γ PUnit.unit) :
    Provable ringEqs (add (add a b) c) (add a (add b c)) :=
  ax_inst (e := eqn [PUnit.unit, PUnit.unit, PUnit.unit] (add (add v0 v1) v2)
    (add v0 (add v1 v2))) (Or.inl rfl)
    (t3 a b c)
    (by sbR) (by sbR)

theorem pComm (a b : Term ringSig Γ PUnit.unit) :
    Provable ringEqs (add a b) (add b a) :=
  ax_inst (e := eqn [PUnit.unit, PUnit.unit] (add v0 v1) (add v1 v0))
    (Or.inr (Or.inr (Or.inl rfl)))
    (t2 a b) (by sbR) (by sbR)

theorem pMComm (a b : Term ringSig Γ PUnit.unit) :
    Provable ringEqs (mul a b) (mul b a) :=
  ax_inst (e := eqn [PUnit.unit, PUnit.unit] (mul v0 v1) (mul v1 v0))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (t2 a b) (by sbR) (by sbR)

theorem pDist (a b c : Term ringSig Γ PUnit.unit) :
    Provable ringEqs (mul a (add b c)) (add (mul a b) (mul a c)) :=
  ax_inst (e := eqn [PUnit.unit, PUnit.unit, PUnit.unit] (mul v0 (add v1 v2))
    (add (mul v0 v1) (mul v0 v2)))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    (t3 a b c)
    (by sbR) (by sbR)

theorem pRDist (a b c : Term ringSig Γ PUnit.unit) :
    Provable ringEqs (mul (add a b) c) (add (mul a c) (mul b c)) :=
  (pMComm _ _).trans ((pDist c a b).trans (cadd (pMComm _ _) (pMComm _ _)))

theorem pSwap (a b c d : Term ringSig Γ PUnit.unit) :
    Provable ringEqs (add (add a b) (add c d)) (add (add a c) (add b d)) :=
  (pAssoc a b _).trans <|
  (cadd (Provable.refl a) ((pAssoc b c d).symm.trans
    ((cadd (pComm b c) (Provable.refl d)).trans (pAssoc c b d)))).trans
  (pAssoc a c _).symm

theorem single_eq_iff {Γ : Ctx ringSig} (t t' : Term ringSig Γ PUnit.unit) :
    single t = single t' ↔ Provable ringEqs t t' := by
  unfold single
  rw [Quotient.functor_map_eq_iff]
  constructor
  · intro h; exact h .zero
  · intro h s' x
    cases x with
    | zero => exact h
    | succ y => exact nomatch y

end Der

-- paper 4.23 (lines ~2139-2140): the two morphisms are equal in T
theorem example_morphisms_eq : mor1 = mor2 := by
  unfold mor1 mor2
  rw [single_eq_iff]
  exact (pDist _ _ _).trans ((cadd (pRDist _ _ _) (pRDist _ _ _)).trans (pSwap _ _ _ _))

section Models

private def E1 {car : ringSig.Srt → Type} (a : car PUnit.unit) : Env car [PUnit.unit] :=
  fun _ x => match x with | .zero => a
private def E2 {car : ringSig.Srt → Type} (a b : car PUnit.unit) :
    Env car [PUnit.unit, PUnit.unit] :=
  fun _ x => match x with | .zero => a | .succ .zero => b
private def E3 {car : ringSig.Srt → Type} (a b c : car PUnit.unit) :
    Env car [PUnit.unit, PUnit.unit, PUnit.unit] :=
  fun _ x => match x with | .zero => a | .succ .zero => b | .succ (.succ .zero) => c

variable (M : Interp ringSig)

private def oadd (a b : M.car PUnit.unit) : M.car PUnit.unit := M.op RSym.add (E2 a b)
private def omul (a b : M.car PUnit.unit) : M.car PUnit.unit := M.op RSym.mul (E2 a b)
private def oneg (a : M.car PUnit.unit) : M.car PUnit.unit := M.op RSym.neg (E1 a)
private def o0 : M.car PUnit.unit := M.op RSym.zero (fun _ x => nomatch x)
private def o1 : M.car PUnit.unit := M.op RSym.one (fun _ x => nomatch x)

private theorem ev_add {Γ : Ctx ringSig} (ρ : Env M.car Γ) (s t : Term ringSig Γ PUnit.unit) :
    (add s t).eval M ρ = oadd M (s.eval M ρ) (t.eval M ρ) := by
  show M.op _ _ = M.op _ _
  congr 1; funext x y
  cases y with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ y => cases y

private theorem ev_mul {Γ : Ctx ringSig} (ρ : Env M.car Γ) (s t : Term ringSig Γ PUnit.unit) :
    (mul s t).eval M ρ = omul M (s.eval M ρ) (t.eval M ρ) := by
  show M.op _ _ = M.op _ _
  congr 1; funext x y
  cases y with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ y => cases y

private theorem ev_neg {Γ : Ctx ringSig} (ρ : Env M.car Γ) (s : Term ringSig Γ PUnit.unit) :
    (neg s).eval M ρ = oneg M (s.eval M ρ) := by
  show M.op _ _ = M.op _ _
  congr 1; funext x y
  cases y with
  | zero => rfl
  | succ y => cases y

private theorem ev_c0 {Γ : Ctx ringSig} (ρ : Env M.car Γ) : (c0 : Term ringSig Γ PUnit.unit).eval M ρ = o0 M := by
  show M.op _ _ = M.op _ _
  congr 1; funext x y; cases y

private theorem ev_c1 {Γ : Ctx ringSig} (ρ : Env M.car Γ) : (c1 : Term ringSig Γ PUnit.unit).eval M ρ = o1 M := by
  show M.op _ _ = M.op _ _
  congr 1; funext x y; cases y

/-- A model of `ringEqs` is a commutative ring. -/
private noncomputable def ringOfSat (hM : M.Sat ringEqs) : CommRing (M.car PUnit.unit) := by
  letI : Add (M.car PUnit.unit) := ⟨oadd M⟩
  letI : Mul (M.car PUnit.unit) := ⟨omul M⟩
  letI : Neg (M.car PUnit.unit) := ⟨oneg M⟩
  letI : Zero (M.car PUnit.unit) := ⟨o0 M⟩
  letI : One (M.car PUnit.unit) := ⟨o1 M⟩
  have h1 : ∀ a b c : M.car PUnit.unit, a + b + c = a + (b + c) := fun a b c => by
    have := hM _ (Or.inl rfl) (E3 a b c)
    simp only [eqn, ev_add, ev_mul, ev_neg, ev_c0, ev_c1] at this
    exact this
  have h2 : ∀ a : M.car PUnit.unit, a + 0 = a := fun a => by
    have := hM _ (Or.inr (Or.inl rfl)) (E1 a)
    simp only [eqn, ev_add, ev_mul, ev_neg, ev_c0, ev_c1] at this
    exact this
  have h3 : ∀ a b : M.car PUnit.unit, a + b = b + a := fun a b => by
    have := hM _ (Or.inr (Or.inr (Or.inl rfl))) (E2 a b)
    simp only [eqn, ev_add, ev_mul, ev_neg, ev_c0, ev_c1] at this
    exact this
  have h4 : ∀ a : M.car PUnit.unit, a + -a = 0 := fun a => by
    have := hM _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (E1 a)
    simp only [eqn, ev_add, ev_mul, ev_neg, ev_c0, ev_c1] at this
    exact this
  have h5 : ∀ a b c : M.car PUnit.unit, a * b * c = a * (b * c) := fun a b c => by
    have := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (E3 a b c)
    simp only [eqn, ev_add, ev_mul, ev_neg, ev_c0, ev_c1] at this
    exact this
  have h6 : ∀ a : M.car PUnit.unit, a * 1 = a := fun a => by
    have := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (E1 a)
    simp only [eqn, ev_add, ev_mul, ev_neg, ev_c0, ev_c1] at this
    exact this
  have h7 : ∀ a b : M.car PUnit.unit, a * b = b * a := fun a b => by
    have := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (E2 a b)
    simp only [eqn, ev_add, ev_mul, ev_neg, ev_c0, ev_c1] at this
    exact this
  have h8 : ∀ a b c : M.car PUnit.unit, a * (b + c) = a * b + a * c := fun a b c => by
    have := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) (E3 a b c)
    simp only [eqn, ev_add, ev_mul, ev_neg, ev_c0, ev_c1] at this
    exact this
  exact CommRing.ofMinimalAxioms h1 (fun a => (h3 _ _).trans (h2 a))
    (fun a => (h3 _ _).trans (h4 a)) h5 h7 (fun a => (h7 _ _).trans (h6 a)) h8

end Models

section Rings

/-- A commutative ring as an interpretation of `ringSig`. -/
@[reducible] private def interpOfRing (R : Type) [CommRing R] : Interp ringSig where
  car _ := R
  op f ρ := match f with
    | .zero => (0 : R)
    | .one => (1 : R)
    | .neg => -(ρ (s := PUnit.unit) .zero)
    | .add => ρ (s := PUnit.unit) .zero + ρ (s := PUnit.unit) (.succ .zero)
    | .mul => ρ (s := PUnit.unit) .zero * ρ (s := PUnit.unit) (.succ .zero)

private theorem oadd_ring (R : Type) [CommRing R] (a b : R) : oadd (interpOfRing R) a b = a + b := rfl
private theorem omul_ring (R : Type) [CommRing R] (a b : R) : omul (interpOfRing R) a b = a * b := rfl
private theorem oneg_ring (R : Type) [CommRing R] (a : R) : oneg (interpOfRing R) a = -a := rfl
private theorem o0_ring (R : Type) [CommRing R] : (o0 (interpOfRing R) : R) = (0 : R) := rfl
private theorem o1_ring (R : Type) [CommRing R] : (o1 (interpOfRing R) : R) = (1 : R) := rfl

private theorem sat_ring (R : Type) [CommRing R] : (interpOfRing R).Sat ringEqs := by
  intro e he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [eqn]
    intro ρ
    simp only [ev_add, ev_mul, ev_neg, ev_c0, ev_c1, oadd_ring, omul_ring, oneg_ring,
      o0_ring, o1_ring]
    ring

end Rings

section Equiv

/-- Rings to models of `ringEqs`. -/
private noncomputable def Gfun : CommRingCat.{0} ⥤ InterpE ringEqs where
  obj R := ⟨interpOfRing R, sat_ring R⟩
  map {R S} φ := ObjectProperty.homMk
    { app := fun _ a => φ.hom a
      comm := fun f ρ => by cases f <;> simp [interpOfRing] }
  map_id R := by
    apply ObjectProperty.hom_ext
    apply Interp.Hom.ext
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Interp.Hom.ext
    rfl

end Equiv

section Equiv2

private theorem op_ring_eq (M : Interp ringSig) (hM : M.Sat ringEqs) (f : ringSig.Sym) (ρ : Env M.car (ringSig.dom f)) :
    (@interpOfRing (M.car PUnit.unit) (ringOfSat M hM)).op f ρ = M.op f ρ := by
  cases f with
  | zero => show M.op _ _ = M.op _ _; congr 1; funext s x; cases x
  | one => show M.op _ _ = M.op _ _; congr 1; funext s x; cases x
  | neg =>
    show M.op _ _ = M.op _ _; congr 1; funext s x
    cases x with
    | zero => rfl
    | succ x => cases x
  | add =>
    show M.op _ _ = M.op _ _; congr 1; funext s x
    cases x with
    | zero => rfl
    | succ x => cases x with
      | zero => rfl
      | succ x => cases x
  | mul =>
    show M.op _ _ = M.op _ _; congr 1; funext s x
    cases x with
    | zero => rfl
    | succ x => cases x with
      | zero => rfl
      | succ x => cases x

private noncomputable instance : Gfun.Full where
  map_surjective {R S} g := by
    refine ⟨CommRingCat.ofHom
      { toFun := g.hom.app PUnit.unit
        map_one' := g.hom.comm RSym.one (fun _ x => nomatch x)
        map_mul' := fun a b => g.hom.comm RSym.mul (E2 a b)
        map_zero' := g.hom.comm RSym.zero (fun _ x => nomatch x)
        map_add' := fun a b => g.hom.comm RSym.add (E2 a b) }, ?_⟩
    apply ObjectProperty.hom_ext
    apply Interp.Hom.ext
    rfl

private instance : Gfun.Faithful where
  map_injective {R S} φ ψ h := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact congrFun (congrFun (congrArg (fun k => k.hom.app) h) PUnit.unit) x

private noncomputable instance : Gfun.EssSurj where
  mem_essImage M := by
    letI := ringOfSat M.obj M.property
    refine ⟨CommRingCat.of (M.obj.car PUnit.unit), ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact
      { hom := ⟨fun _ a => a, fun f ρ => op_ring_eq M.obj M.property f ρ⟩
        inv := ⟨fun _ a => a, fun f ρ => (op_ring_eq M.obj M.property f ρ).symm⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }

end Equiv2

-- paper 4.23 (line ~2141): T-Alg is equivalent to CRing
/-- `T-Alg ≌ CRing`. -/
noncomputable def alg_equiv_commRing : Alg ringTheory ≌ CommRingCat.{0} := by
  haveI := (P4_22E ringEqs).choose_spec.1
  haveI : Gfun.IsEquivalence := {}
  exact ((P4_22E ringEqs).choose.asEquivalence).symm.trans Gfun.asEquivalence.symm

/-- The numeral of a natural number. -/
def natT {Γ : Ctx ringSig} : ℕ → Term ringSig Γ PUnit.unit
  | 0 => c0
  | k + 1 => add (natT k) c1

/-- The numeral of an integer. -/
def num {Γ : Ctx ringSig} : ℤ → Term ringSig Γ PUnit.unit
  | .ofNat n => natT n
  | .negSucc n => neg (natT (n + 1))

section Ground

private theorem cneg {Γ : Ctx ringSig} {a a' : Term ringSig Γ PUnit.unit}
    (h : Provable ringEqs a a') : Provable ringEqs (neg a) (neg a') :=
  Provable.congr (S := ringSig) RSym.neg (fun _ x => by
    match x with
    | .zero => exact h)

private def gSetoid : Setoid (Term ringSig [] PUnit.unit) where
  r := Provable ringEqs
  iseqv := ⟨fun t => .refl t, .symm, .trans⟩

/-- The model of ground terms modulo `≈_E`. -/
private def Qint : Interp ringSig where
  car _ := Quotient gSetoid
  op f ρ := match f with
    | .zero => Quotient.mk gSetoid c0
    | .one => Quotient.mk gSetoid c1
    | .neg => Quotient.map (sa := gSetoid) (sb := gSetoid) neg (fun _ _ h => cneg h)
        (ρ (s := PUnit.unit) .zero)
    | .add => Quotient.map₂ (sa := gSetoid) (sb := gSetoid) (sc := gSetoid) add
        (fun _ _ h _ _ h' => cadd h h') (ρ (s := PUnit.unit) .zero)
        (ρ (s := PUnit.unit) (.succ .zero))
    | .mul => Quotient.map₂ (sa := gSetoid) (sb := gSetoid) (sc := gSetoid) mul
        (fun _ _ h _ _ h' => cmul h h') (ρ (s := PUnit.unit) .zero)
        (ρ (s := PUnit.unit) (.succ .zero))

private theorem op_mk (f : ringSig.Sym) (τ : CtxHom [] (ringSig.dom f)) :
    Qint.op f (fun _ y => Quotient.mk gSetoid (τ y)) =
      Quotient.mk gSetoid (Term.app (S := ringSig) f τ) := by
  cases f with
  | zero =>
    have : (Term.app (S := ringSig) RSym.zero τ) = c0 := by
      show _ = Term.app _ _
      congr 1; funext s x; cases x
    rw [this]; rfl
  | one =>
    have : (Term.app (S := ringSig) RSym.one τ) = c1 := by
      show _ = Term.app _ _
      congr 1; funext s x; cases x
    rw [this]; rfl
  | neg =>
    have : (Term.app (S := ringSig) RSym.neg τ) = neg (τ (s := PUnit.unit) .zero) := by
      show _ = Term.app _ _
      congr 1; funext s x
      cases x with
      | zero => rfl
      | succ x => cases x
    rw [this]; rfl
  | add =>
    have : (Term.app (S := ringSig) RSym.add τ) =
        add (τ (s := PUnit.unit) .zero) (τ (s := PUnit.unit) (.succ .zero)) := by
      show _ = Term.app _ _
      congr 1; funext s x
      cases x with
      | zero => rfl
      | succ x => cases x with
        | zero => rfl
        | succ x => cases x
    rw [this]; rfl
  | mul =>
    have : (Term.app (S := ringSig) RSym.mul τ) =
        mul (τ (s := PUnit.unit) .zero) (τ (s := PUnit.unit) (.succ .zero)) := by
      show _ = Term.app _ _
      congr 1; funext s x
      cases x with
      | zero => rfl
      | succ x => cases x with
        | zero => rfl
        | succ x => cases x
    rw [this]; rfl

private theorem eval_Q {Γ : Ctx ringSig} (ρ : Env Qint.car Γ) (r : CtxHom [] Γ)
    (hr : ∀ {s : ringSig.Srt} (x : Var Γ s), Quotient.mk gSetoid (r x) = ρ x)
    {s : ringSig.Srt} (t : Term ringSig Γ s) :
    t.eval Qint ρ = Quotient.mk gSetoid (t.subst r) := by
  induction t with
  | var x => exact (hr x).symm
  | app f a ih =>
    have h2 : Qint.op f (fun _ y => (a y).eval Qint ρ) =
        Qint.op f (fun _ y => Quotient.mk gSetoid ((a y).subst r)) :=
      congrArg (Qint.op f) (by funext s y; exact ih y)
    exact h2.trans (op_mk f (fun s y => (a y).subst r))

private theorem sat_Q : Qint.Sat ringEqs := by
  intro e he ρ
  have key := fun {s : ringSig.Srt} (t : Term ringSig e.ctx s) =>
    eval_Q ρ (fun s x => (ρ x : Quotient gSetoid).out) (fun x => Quotient.out_eq _) t
  rw [key e.lhs, key e.rhs]
  exact Quotient.sound (Provable.subst (Provable.ax e he) _)

private theorem surj_aux :
    ∀ t : Term ringSig [] PUnit.unit, ∃ n : ℤ, Provable ringEqs t (num n) := by
  letI : CommRing (Qint.car PUnit.unit) := ringOfSat Qint sat_Q
  have natc : ∀ k : ℕ, ((k : ℕ) : Qint.car PUnit.unit) = Quotient.mk gSetoid (natT k) := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]; rfl
    | succ k ih => rw [Nat.cast_succ, ih]; rfl
  have intc : ∀ n : ℤ, ((n : ℤ) : Qint.car PUnit.unit) = Quotient.mk gSetoid (num n) := by
    intro n
    cases n with
    | ofNat k => rw [Int.ofNat_eq_natCast, Int.cast_natCast, natc]; rfl
    | negSucc k => rw [Int.cast_negSucc, natc]; rfl
  have main : ∀ {s : ringSig.Srt} (t : Term ringSig [] s),
      ∃ n : ℤ, ((n : ℤ) : Qint.car PUnit.unit) = Quotient.mk gSetoid t := by
    intro s t
    induction t with
    | var x => exact nomatch x
    | app f a ih =>
      cases f with
      | zero => exact ⟨0, by rw [Int.cast_zero]; exact op_mk RSym.zero a⟩
      | one => exact ⟨1, by rw [Int.cast_one]; exact op_mk RSym.one a⟩
      | neg =>
        obtain ⟨m, hm⟩ := ih (s := PUnit.unit) .zero
        refine ⟨-m, ?_⟩
        rw [Int.cast_neg, hm]; exact op_mk RSym.neg a
      | add =>
        obtain ⟨m, hm⟩ := ih (s := PUnit.unit) .zero
        obtain ⟨k, hk⟩ := ih (s := PUnit.unit) (.succ .zero)
        refine ⟨m + k, ?_⟩
        rw [Int.cast_add, hm, hk]; exact op_mk RSym.add a
      | mul =>
        obtain ⟨m, hm⟩ := ih (s := PUnit.unit) .zero
        obtain ⟨k, hk⟩ := ih (s := PUnit.unit) (.succ .zero)
        refine ⟨m * k, ?_⟩
        rw [Int.cast_mul, hm, hk]; exact op_mk RSym.mul a
  intro t
  obtain ⟨n, hn⟩ := main t
  exact ⟨n, Quotient.exact ((intc n).symm.trans hn).symm⟩

private theorem eval_natT (k : ℕ) (ρ : Env (interpOfRing ℤ).car []) :
    (natT k : Term ringSig [] PUnit.unit).eval (interpOfRing ℤ) ρ = (k : ℤ) := by
  induction k with
  | zero => exact ev_c0 _ ρ
  | succ k ih =>
    show (add (natT k) c1).eval (interpOfRing ℤ) ρ = _
    rw [ev_add, ev_c1, ih]
    show (k : ℤ) + 1 = _
    push_cast; rfl

private theorem eval_num (n : ℤ) (ρ : Env (interpOfRing ℤ).car []) :
    (num n : Term ringSig [] PUnit.unit).eval (interpOfRing ℤ) ρ = n := by
  cases n with
  | ofNat k => exact eval_natT k ρ
  | negSucc k =>
    show (neg (natT (k + 1))).eval (interpOfRing ℤ) ρ = _
    rw [ev_neg, eval_natT]
    show -((k + 1 : ℕ) : ℤ) = _
    rw [Int.negSucc_eq]; push_cast; rfl

end Ground

-- paper 4.23 (lines ~2146-2148): ground terms of sort Int are precisely the integers
/-- The ground term (`∅ ⊢ t : Int`) as a morphism `∅ → (Int)` of `T`. -/
def groundHom (t : Term ringSig [] PUnit.unit) : gObj [] ⟶ gObj [PUnit.unit] := single t

/-- Ground terms of sort Int (up to ≈_E) are exactly the numerals: `n ↦ [num n]` is a bijection
`ℤ → T(∅, (Int))`. -/
theorem ground_int_bijective : Function.Bijective (fun n : ℤ => groundHom (num n)) := by
  constructor
  · intro m n h
    have h1 : Provable ringEqs (num m) (num n) := (single_eq_iff _ _).1 h
    have h2 := Interp.eval_eq_of_provable (sat_ring ℤ) h1 (fun _ x => nomatch x)
    exact (eval_num m _).symm.trans (h2.trans (eval_num n _))
  · intro f
    obtain ⟨g, rfl⟩ := (Quotient.functor (homRel ringEqs)).map_surjective f
    obtain ⟨n, hn⟩ := surj_aux (g .zero)
    refine ⟨n, ?_⟩
    show single (num n) = _
    have : g = (fun _ x => match x with | .zero => g .zero) := by
      funext s x; cases x with
      | zero => rfl
      | succ y => exact nomatch y
    rw [this]
    exact (single_eq_iff _ _).2 hn.symm

end AlgDB.Paper.E423
