import AlgDB.Pres.TypeSide
import AlgDB.Paper.D4_20

/-!
# Figure 1 (paper-faithful): the presentation of commutative rings

    𝑥, 𝑦, 𝑧 : Int ⊢ (𝑥 + 𝑦) + 𝑧 = 𝑥 + (𝑦 + 𝑧)          (l.2101)
    𝑥 : Int ⊢ 𝑥 + 0 = 𝑥                                  (l.2102)
    𝑥, 𝑦 : Int ⊢ 𝑥 + 𝑦 = 𝑦 + 𝑥                          (l.2103)
    𝑥 : Int ⊢ 𝑥 + (−𝑥) = 0                               (l.2104)
    𝑥, 𝑦, 𝑧 : Int ⊢ (𝑥 × 𝑦) × 𝑧 = 𝑥 × (𝑦 × 𝑧)          (l.2105)
    𝑥 : Int ⊢ 𝑥 × 1 = 𝑥                                  (l.2106)
    𝑥, 𝑦 : Int ⊢ 𝑥 × 𝑦 = 𝑦 × 𝑥                          (l.2107)
    𝑥, 𝑦, 𝑧 : Int ⊢ 𝑥 × (𝑦 + 𝑧) = (𝑥 × 𝑦) + (𝑥 × 𝑧)    (l.2108)
Figure 1 lists the equations of the algebraic theory of commutative rings (paper line 2110).

The signature has one sort `Int` and exactly the function symbols occurring in Fig. 1:
`0, 1 : () → Int`, `− : Int → Int`, `+, × : Int × Int → Int`.
-/

namespace AlgDB.Syntax.Fig1

open TypeSide

/-- The unique sort `Int`. -/
inductive RSort | int

/-- Function symbols of Fig. 1: `0, 1, −, +, ×`. -/
inductive RSym | zero | one | neg | add | mul

/-- The one-sorted signature of commutative rings (symbols and arities of Fig. 1). -/
def RingSig : Signature.{0} where
  Srt := RSort
  Sym := RSym
  dom
    | .zero | .one => []
    | .neg => [.int]
    | .add | .mul => [.int, .int]
  cod _ := .int

section Terms

variable {Γ : Ctx RingSig}

/-- `0` -/ def r0 : Term RingSig Γ RSort.int := Term.app (S := RingSig) RSym.zero Term.args0
/-- `1` -/ def r1 : Term RingSig Γ RSort.int := Term.app (S := RingSig) RSym.one Term.args0
/-- `−x` -/ def rneg (x : Term RingSig Γ RSort.int) : Term RingSig Γ RSort.int :=
  Term.app (S := RingSig) RSym.neg (Term.args1 x)
/-- `x + y` -/ def radd (x y : Term RingSig Γ RSort.int) : Term RingSig Γ RSort.int :=
  Term.app (S := RingSig) RSym.add (Term.args2 x y)
/-- `x × y` -/ def rmul (x y : Term RingSig Γ RSort.int) : Term RingSig Γ RSort.int :=
  Term.app (S := RingSig) RSym.mul (Term.args2 x y)

end Terms

/-- `x`, `y`, `z` : the first, second, third variable of a context of `Int`s. -/
def vx {Γ : List RSort} : Term RingSig (RSort.int :: Γ) RSort.int := .var .zero
@[inherit_doc vx] def vy {Γ : List RSort} : Term RingSig (RSort.int :: RSort.int :: Γ) RSort.int :=
  .var (.succ .zero)
@[inherit_doc vx] def vz {Γ : List RSort} :
    Term RingSig (RSort.int :: RSort.int :: RSort.int :: Γ) RSort.int :=
  .var (.succ (.succ .zero))

/-- The equation `Γ ⊢ l = r : Int`. -/
def reqn (Γ : Ctx RingSig) (l r : Term RingSig Γ RSort.int) : Equation RingSig :=
  ⟨Γ, RSort.int, l, r⟩

/-- The eight equations of Fig. 1, in the paper's order (l.2101-2108). -/
def ringEqsFig1 : List (Equation RingSig) :=
  [ reqn [.int, .int, .int] (radd (radd vx vy) vz) (radd vx (radd vy vz)),        -- l.2101
    reqn [.int] (radd vx r0) vx,                                                   -- l.2102
    reqn [.int, .int] (radd vx vy) (radd vy vx),                                   -- l.2103
    reqn [.int] (radd vx (rneg vx)) r0,                                            -- l.2104
    reqn [.int, .int, .int] (rmul (rmul vx vy) vz) (rmul vx (rmul vy vz)),        -- l.2105
    reqn [.int] (rmul vx r1) vx,                                                   -- l.2106
    reqn [.int, .int] (rmul vx vy) (rmul vy vx),                                   -- l.2107
    reqn [.int, .int, .int] (rmul vx (radd vy vz)) (radd (rmul vx vy) (rmul vx vz)) ] -- l.2108

/-- Fig. 1 as an algebraic presentation `(Σ, E)` (paper Def 4.20's `APr` objects). -/
def ringPres : Pres.{0} := ⟨RingSig, {e | e ∈ ringEqsFig1}⟩

/-- The signature morphism `Σ_ring → TypeSig` (Fig. 2's signature): `Int ↦ Int`, symbols to
the same-named ones. -/
def ringToType : Signature.Hom RingSig TypeSig where
  onSrt _ := TSort.int
  onSym
    | .zero => TSym.zero
    | .one => TSym.one
    | .neg => TSym.neg
    | .add => TSym.add
    | .mul => TSym.mul
  map_dom f := by cases f <;> rfl
  map_cod f := by cases f <;> rfl

/-! ### Translation helpers for `ringToType` (proof support, no locked statement touched) -/

/-- `F := ringToType` as a `KHom`, abbreviated for the helper lemmas below. -/
abbrev Fig1_F : KHom RingSig TypeSig := Signature.Hom.toKHom ringToType

theorem Fig1_tr_var_zero {Γ : Ctx RingSig} :
    (vx : Term RingSig (RSort.int :: Γ) RSort.int).translateV Fig1_F =
      (TypeSide.v0 : Term TypeSig ((RSort.int :: Γ).map Fig1_F.onSrt) TSort.int) := rfl

theorem Fig1_tr_var_succ {Γ : Ctx RingSig} :
    (vy : Term RingSig (RSort.int :: RSort.int :: Γ) RSort.int).translateV Fig1_F =
      (TypeSide.v1 : Term TypeSig ((RSort.int :: RSort.int :: Γ).map Fig1_F.onSrt) TSort.int) := rfl

theorem Fig1_tr_var_succ2 {Γ : Ctx RingSig} :
    (vz : Term RingSig (RSort.int :: RSort.int :: RSort.int :: Γ) RSort.int).translateV Fig1_F =
      (TypeSide.v2 : Term TypeSig ((RSort.int :: RSort.int :: RSort.int :: Γ).map Fig1_F.onSrt)
        TSort.int) := rfl

theorem Fig1_tr_r0 {Γ : Ctx RingSig} :
    (r0 : Term RingSig Γ RSort.int).translateV Fig1_F = TypeSide.c0 := by
  unfold Term.translateV r0
  show Term.app (S := TypeSig) TSym.zero _ = TypeSide.c0
  unfold TypeSide.c0
  congr 1
  funext s x
  exact nomatch x

theorem Fig1_tr_r1 {Γ : Ctx RingSig} :
    (r1 : Term RingSig Γ RSort.int).translateV Fig1_F = TypeSide.c1 := by
  unfold Term.translateV r1
  show Term.app (S := TypeSig) TSym.one _ = TypeSide.c1
  unfold TypeSide.c1
  congr 1
  funext s x
  exact nomatch x

theorem Fig1_tr_neg {Γ : Ctx RingSig} (x : Term RingSig Γ RSort.int) :
    (rneg x).translateV Fig1_F = TypeSide.neg (x.translateV Fig1_F) := by
  unfold rneg Term.args1
  show Term.app (S := TypeSig) TSym.neg _ = TypeSide.neg _
  unfold TypeSide.neg Term.args1
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => exact nomatch w

theorem Fig1_tr_add {Γ : Ctx RingSig} (x y : Term RingSig Γ RSort.int) :
    (radd x y).translateV Fig1_F = TypeSide.add (x.translateV Fig1_F) (y.translateV Fig1_F) := by
  unfold radd Term.args2
  show Term.app (S := TypeSig) TSym.add _ = TypeSide.add _ _
  unfold TypeSide.add Term.args2
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w with
    | zero => rfl
    | succ u => exact nomatch u

theorem Fig1_tr_mul {Γ : Ctx RingSig} (x y : Term RingSig Γ RSort.int) :
    (rmul x y).translateV Fig1_F = TypeSide.mul (x.translateV Fig1_F) (y.translateV Fig1_F) := by
  unfold rmul Term.args2
  show Term.app (S := TypeSig) TSym.mul _ = TypeSide.mul _ _
  unfold TypeSide.mul Term.args2
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w with
    | zero => rfl
    | succ u => exact nomatch u

/-- The image of the eight equations of Fig. 1 under `ringToType` is exactly `TypeSide.ringEqs`
(the transcription of Fig. 1 inside Fig. 2), equation by equation in the same order. -/
theorem ringToType_image :
    ringEqsFig1.map (Equation.translateK (Signature.Hom.toKHom ringToType)) = ringEqs := by
  simp only [ringEqsFig1, ringEqs, List.map_cons, List.map_nil, reqn, eqn, Equation.translateK,
    Fig1_tr_add, Fig1_tr_mul, Fig1_tr_neg, Fig1_tr_r0, Fig1_tr_r1, Fig1_tr_var_zero,
    Fig1_tr_var_succ, Fig1_tr_var_succ2, Fig1_F]
  rfl

/-- The presentation morphism `(Σ_ring, Fig. 1) → (TypeSig, TypeEqs)`. -/
def ringToTypePres : ringPres ⟶ (⟨TypeSig, TypeEqs⟩ : Pres.{0}) :=
  ⟨Signature.Hom.toKHom ringToType, fun e he => by
    have he' : e ∈ ringEqsFig1 := he
    have hmem : e.translateK (Signature.Hom.toKHom ringToType) ∈ TypeEqs := by
      have hr : e.translateK (Signature.Hom.toKHom ringToType) ∈ ringEqs := by
        rw [← ringToType_image]
        exact List.mem_map_of_mem he'
      simp [TypeEqs, hr]
    exact Provable.ax _ hmem⟩

/-! ### Non-vacuity: `ℤ` is a model of Fig. 1 -/

/-- `ℤ` as a `RingSig`-interpretation: `0, 1, −, +, ×` the usual ones. -/
def intInterp : Interp RingSig where
  car _ := ℤ
  op
    | .zero, _ => (0 : ℤ)
    | .one, _ => (1 : ℤ)
    | .neg, ρ => -(ρ .zero : ℤ)
    | .add, ρ => (ρ .zero : ℤ) + (ρ (.succ .zero) : ℤ)
    | .mul, ρ => (ρ .zero : ℤ) * (ρ (.succ .zero) : ℤ)

/-- Evaluation of the Fig. 1 symbols in `ℤ` (proof support for `intInterp_sat`). -/
theorem Fig1_ev_add {Γ : Ctx RingSig} (ρ : Env intInterp.car Γ) (x y : Term RingSig Γ RSort.int) :
    Term.eval intInterp ρ (radd x y) = @HAdd.hAdd ℤ ℤ ℤ instHAdd (Term.eval intInterp ρ x) (Term.eval intInterp ρ y) :=
  rfl

theorem Fig1_ev_mul {Γ : Ctx RingSig} (ρ : Env intInterp.car Γ) (x y : Term RingSig Γ RSort.int) :
    Term.eval intInterp ρ (rmul x y) = @HMul.hMul ℤ ℤ ℤ instHMul (Term.eval intInterp ρ x) (Term.eval intInterp ρ y) :=
  rfl

theorem Fig1_ev_neg {Γ : Ctx RingSig} (ρ : Env intInterp.car Γ) (x : Term RingSig Γ RSort.int) :
    Term.eval intInterp ρ (rneg x) = @Neg.neg ℤ Int.instNegInt (Term.eval intInterp ρ x) :=
  rfl

theorem Fig1_ev_r0 {Γ : Ctx RingSig} (ρ : Env intInterp.car Γ) :
    Term.eval intInterp ρ (r0 : Term RingSig Γ RSort.int) = (0 : ℤ) := rfl

theorem Fig1_ev_r1 {Γ : Ctx RingSig} (ρ : Env intInterp.car Γ) :
    Term.eval intInterp ρ (r1 : Term RingSig Γ RSort.int) = (1 : ℤ) := rfl

theorem Fig1_ev_vx {Γ : Ctx RingSig} (ρ : Env intInterp.car (RSort.int :: Γ)) :
    Term.eval intInterp ρ (vx : Term RingSig (RSort.int :: Γ) RSort.int) = (ρ Var.zero : ℤ) := rfl

theorem Fig1_ev_vy {Γ : Ctx RingSig} (ρ : Env intInterp.car (RSort.int :: RSort.int :: Γ)) :
    Term.eval intInterp ρ (vy : Term RingSig (RSort.int :: RSort.int :: Γ) RSort.int) =
      (ρ (Var.zero.succ) : ℤ) := rfl

theorem Fig1_ev_vz {Γ : Ctx RingSig}
    (ρ : Env intInterp.car (RSort.int :: RSort.int :: RSort.int :: Γ)) :
    Term.eval intInterp ρ (vz : Term RingSig (RSort.int :: RSort.int :: RSort.int :: Γ) RSort.int) =
      (ρ (Var.zero.succ.succ) : ℤ) := rfl

/-- `ℤ` satisfies all eight equations of Fig. 1. -/
theorem intInterp_sat : intInterp.Sat ringPres.eqns := by
  rintro e he ρ
  have he' : e ∈ ringEqsFig1 := he
  simp only [ringEqsFig1, List.mem_cons, List.mem_nil_iff, or_false] at he'
  rcases he' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · first | exact Int.add_assoc _ _ _ | exact (Int.add_assoc _ _ _).symm
  · first | exact Int.add_zero _ | exact (Int.add_zero _).symm
  · first | exact Int.add_comm _ _ | exact (Int.add_comm _ _)
  · first | exact Int.add_right_neg _ | exact Int.add_neg_cancel_right _ | exact Int.add_left_neg _
  · first | exact Int.mul_assoc _ _ _ | exact (Int.mul_assoc _ _ _).symm
  · first | exact Int.mul_one _ | exact (Int.mul_one _).symm
  · first | exact Int.mul_comm _ _ | exact (Int.mul_comm _ _)
  · first | exact Int.left_distrib _ _ _ | exact Int.mul_add _ _ _

end AlgDB.Syntax.Fig1
