import AlgDB.Paper.D4_46
import AlgDB.Paper.E4_23_paper
import AlgDB.Syntax.ConsReduct
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
# Example 4.48 (`κ[Υ]/E_Υ` for the one-object, one-edge category `x.f = x.f.f`)

Paper, Example 4.48, paraphrased: let 𝒞 be the category presented by the terminal graph G₀ = {X}, G₁ = {f}, with equation x : X ⊢ x.f = x.f.f. Let 𝒯 be the algebraic theory of commutative rings (Example 4.23). Consider the algebraic profunctor M : 𝒞 ⇸ 𝒯 presented by the single attribute p : X → Int and the single equation x : X ⊢ x.f.p = x.p × x.p. It presents the profunctor κ[Υ]/E_Υ ≅ ℤ[x.fⁿ.p]/(x.fⁿ⁺¹.p = (x.fⁿ.p)², x.fⁿ⁺².p = x.fⁿ⁺¹.p) ≅ ℤ[y₀, y₁]/(y₁ = y₀², y₁ = y₀²) ≅ ℤ[y]/(y² = y⁴), with n ranging over all natural numbers. The edge f ∈ G₁ induces the ring endomorphism f(y) ↦ y².
(`ref/paper.txt`, lines 2425-2451.)

Encoding (as `E4_33_paper`): `M(X)` is the value `(κ[Υ]/E_Υ)(X, -) : Cxt_Σ/E_Σ ⥤ Set` of the
presented profunctor `ProfPresentation.prof` at the node `X`; its Int carrier is `M(X)(x : Int)`,
whose induced commutative-ring structure is characterised by `E448Induced` (operations act by the
functor `M(X)` on `[+] [×] [−] [0] [1]`, using the product `M(X)(a,b) ≅ M(X)(a) × M(X)(b)`).
The generator `y` is the class of the attribute term `x.p`, and `f` acts by `M(f)`, precomposition
with `x ↦ x.f`.
-/

universe u

namespace AlgDB.Paper.E448

open CategoryTheory AlgDB.Syntax AlgDB.Paper.E423 Opposite

/-- The single node `X`. -/
inductive E448V : Type
  | X

/-- The single edge `f : X → X`. -/
inductive E448E : E448V → E448V → Type
  | f : E448E .X .X

instance : Quiver.{0} E448V := ⟨E448E⟩

/-- The unary signature of the graph `G`. -/
abbrev E448Gsig : Signature.{0} := Signature.ofQuiver E448V

/-- `t.f`. -/
def E448fk (t : Term E448Gsig [E448V.X] E448V.X) : Term E448Gsig [E448V.X] E448V.X :=
  Term.app (S := E448Gsig) ⟨.X, .X, E448E.f⟩ (Term.args1 t)

/-- `E_G = {x : X ⊢ x.f = x.f.f}`. -/
def E448Eg : Set (Equation E448Gsig) :=
  {⟨[.X], .X, E448fk (.var .zero), E448fk (E448fk (.var .zero))⟩}

theorem E448Eg_unary : Equation.SetIsUnary E448Eg := by
  rintro e rfl; exact ⟨_, rfl⟩

/-- The category presentation `(G, E_G)` of 𝒞. -/
def E448cat : CatPresentationSyn.{0} := ⟨E448V, E448Eg, E448Eg_unary⟩

/-- The profunctor signature `Υ = {p : X → Int}`. -/
def E448sig : ProfSig E448V ringSig where
  Att := PUnit
  src _ := .X
  tgt _ := PUnit.unit

/-- `x.f.p` and `x.p × x.p` as terms over `Υ̃`. -/
def E448xp : Term E448sig.tilde [.inl E448V.X] (.inr PUnit.unit) :=
  Term.app (S := E448sig.tilde) (.inr (.inl PUnit.unit)) (Term.args1 (.var .zero))

def E448xfp : Term E448sig.tilde [.inl E448V.X] (.inr PUnit.unit) :=
  Term.app (S := E448sig.tilde) (.inr (.inl PUnit.unit))
    (Term.args1 (Term.app (S := E448sig.tilde) (.inl ⟨.X, .X, E448E.f⟩) (Term.args1 (.var .zero))))

/-- `E_Υ = {x : X ⊢ x.f.p = x.p × x.p}`. -/
def E448Eu : Set (Equation E448sig.tilde) :=
  {⟨[.inl E448V.X], .inr PUnit.unit, E448xfp,
    Term.app (S := E448sig.tilde) (.inr (.inr RSym.mul)) (Term.args2 E448xp E448xp)⟩}

theorem E448Eu_prof : E448sig.IsProfEquations E448Eu := by
  rintro e rfl; exact ⟨⟨.X, rfl⟩, PUnit.unit, rfl⟩

/-- The profunctor presentation `(Υ, E_Υ)`. -/
def E448pres : ProfPresentation E448cat ringSig := ⟨E448sig, E448Eu, E448Eu_prof⟩

/-- The node `X` of `Fr(G)/E_G`. -/
def E448X : E448cat.Presented :=
  ⟨(Quotient.functor (homRel E448cat.eqns)).obj ⟨[E448V.X]⟩, E448V.X, rfl⟩

/-- The edge `f : X ⟶ X` of 𝒞. -/
def E448f : E448X ⟶ E448X :=
  ObjectProperty.homMk ((Quotient.functor (homRel E448cat.eqns)).map
    (show (⟨[E448V.X]⟩ : Cxt E448Gsig) ⟶ ⟨[E448V.X]⟩ from
      CtxHom.single (E448fk (.var .zero))))

/-- `M(X) : Cxt_Σ/E_Σ ⥤ Set`, the algebra `(κ[Υ]/E_Υ)(X, -)`. -/
noncomputable abbrev E448M : ringTheory ⥤ Type :=
  ((ProfPresentation.prof ringEqs E448pres).obj (op E448X))

/-- The Int carrier of `M(X)`: `M(X)(x : Int)`. -/
abbrev E448carrier : Type := E448M.obj (gObj [PUnit.unit])

/-- The element `x.p` of `M(X)(x : Int)`, the class of the attribute term. -/
noncomputable def E448gen : E448carrier :=
  (Quotient.functor (homRel (ProfPresentation.fullEqns ringEqs E448pres))).map
    (show (⟨[Sum.inl E448V.X]⟩ : Cxt E448sig.tilde) ⟶ ⟨[Sum.inr PUnit.unit]⟩ from
      CtxHom.single (S := E448sig.tilde) E448xp)

/-- The ring operations on the carrier are the ones induced by the algebra structure of `M(X)`:
each operation symbol acts by `M(X)` applied to `[f]` (as `E433Induced`); the binary ones act on
any element of `M(X)(Int, Int)` whose two projections are the given pair. -/
def E448Induced (inst : CommRing E448carrier) : Prop :=
  (∀ (q q' : E448carrier) (w : E448M.obj (gObj [PUnit.unit, PUnit.unit])),
      E448M.map (single v0) w = q → E448M.map (single v1) w = q' →
        inst.add q q' = E448M.map (single (add v0 v1)) w) ∧
  (∀ (q q' : E448carrier) (w : E448M.obj (gObj [PUnit.unit, PUnit.unit])),
      E448M.map (single v0) w = q → E448M.map (single v1) w = q' →
        inst.mul q q' = E448M.map (single (mul v0 v1)) w) ∧
  (∀ q : E448carrier, inst.neg q = E448M.map (single (neg v0)) q) ∧
  (∀ q : E448carrier, inst.zero = E448M.map (single c0) q) ∧
  (∀ q : E448carrier, inst.one = E448M.map (single c1) q)

/-- `M(f) : M(X) → M(X)` on the Int carrier. -/
noncomputable def E448Mf : E448carrier → E448carrier :=
  ((ProfPresentation.prof ringEqs E448pres).map E448f.op).app (gObj [PUnit.unit])

/-! ### Helpers: terms over `Υ̃` -/

/-- Int-sorted terms over `Υ̃` in the context `(x : X)`. -/
abbrev E448T : Type := Term E448sig.tilde [.inl E448V.X] (.inr PUnit.unit)
/-- `X`-sorted terms over `Υ̃` in the context `(x : X)`. -/
abbrev E448TX : Type := Term E448sig.tilde [.inl E448V.X] (.inl E448V.X)

def E448addT (a b : E448T) : E448T :=
  Term.app (S := E448sig.tilde) (.inr (.inr RSym.add)) (Term.args2 a b)
def E448mulT (a b : E448T) : E448T :=
  Term.app (S := E448sig.tilde) (.inr (.inr RSym.mul)) (Term.args2 a b)
def E448negT (a : E448T) : E448T :=
  Term.app (S := E448sig.tilde) (.inr (.inr RSym.neg)) (Term.args1 a)
def E448zeroT : E448T :=
  Term.app (S := E448sig.tilde) (.inr (.inr RSym.zero)) Term.args0
def E448oneT : E448T :=
  Term.app (S := E448sig.tilde) (.inr (.inr RSym.one)) Term.args0
def E448pT (s : E448TX) : E448T :=
  Term.app (S := E448sig.tilde) (.inr (.inl PUnit.unit)) (Term.args1 s)
def E448fT (s : E448TX) : E448TX :=
  Term.app (S := E448sig.tilde) (.inl ⟨.X, .X, E448E.f⟩) (Term.args1 s)
def E448x : E448TX := Term.var .zero

/-- The ring `ℤ[y]/(y² = y⁴)`. -/
abbrev E448R : Type :=
  Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4}

/-- The generator `y`. -/
noncomputable def E448y : E448R := Ideal.Quotient.mk _ Polynomial.X

theorem E448_y4 : E448y ^ 4 = E448y ^ 2 := by
  have : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4})
      ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  rw [map_sub, map_pow, map_pow, sub_eq_zero] at this
  exact this.symm

/-- The model of `Υ̃`: `X ↦ Bool` (with `f` constantly `true`), `Int ↦ ℤ[y]/(y² = y⁴)`,
`p b = if b then y² else y`. -/
@[reducible] noncomputable def E448Model : Interp E448sig.tilde where
  car
    | .inl _ => Bool
    | .inr _ => E448R
  op f ρ := match f with
    | .inl _ => (true : Bool)
    | .inr (.inl _) => if (ρ (s := Sum.inl E448V.X) .zero : Bool) then E448y ^ 2 else E448y
    | .inr (.inr RSym.zero) => (0 : E448R)
    | .inr (.inr RSym.one) => (1 : E448R)
    | .inr (.inr RSym.neg) => - (ρ (s := Sum.inr PUnit.unit) .zero : E448R)
    | .inr (.inr RSym.add) =>
        (ρ (s := Sum.inr PUnit.unit) .zero : E448R) + ρ (s := Sum.inr PUnit.unit) (.succ .zero)
    | .inr (.inr RSym.mul) =>
        (ρ (s := Sum.inr PUnit.unit) .zero : E448R) * ρ (s := Sum.inr PUnit.unit) (.succ .zero)

/-- The ring interpretation of `Σ` on `ℤ[y]/(y² = y⁴)`. -/
@[reducible] noncomputable def E448RingInterp : Interp ringSig where
  car _ := E448R
  op f ρ := match f with
    | RSym.zero => (0 : E448R)
    | RSym.one => (1 : E448R)
    | RSym.neg => - (ρ (s := PUnit.unit) .zero : E448R)
    | RSym.add => (ρ (s := PUnit.unit) .zero : E448R) + ρ (s := PUnit.unit) (.succ .zero)
    | RSym.mul => (ρ (s := PUnit.unit) .zero : E448R) * ρ (s := PUnit.unit) (.succ .zero)

theorem E448_reduct_op (f : RSym) (ρ) :
    (E448Model.reduct E448sig.inclSig).op f ρ = E448RingInterp.op f ρ := by
  cases f <;> rfl

theorem E448_reduct_eval {Γ : Ctx ringSig} {s : ringSig.Srt} (ρ : Env E448RingInterp.car Γ) (t : Term ringSig Γ s) :
    Term.eval (E448Model.reduct E448sig.inclSig) ρ t = Term.eval E448RingInterp ρ t := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show (E448Model.reduct E448sig.inclSig).op f _ = E448RingInterp.op f _
    refine (E448_reduct_op f _).trans ?_
    congr 1
    funext s x
    exact ih x
theorem E448_ringInterp_sat : E448RingInterp.Sat ringEqs := by
  intro e he ρ
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (add_assoc (ρ (s := PUnit.unit) .zero : E448R) (ρ (s := PUnit.unit) (.succ .zero))
      (ρ (s := PUnit.unit) (.succ (.succ .zero))))
  · exact (add_zero (ρ (s := PUnit.unit) .zero : E448R))
  · exact (add_comm (ρ (s := PUnit.unit) .zero : E448R) (ρ (s := PUnit.unit) (.succ .zero)))
  · exact (add_neg_cancel (ρ (s := PUnit.unit) .zero : E448R))
  · exact (mul_assoc (ρ (s := PUnit.unit) .zero : E448R) (ρ (s := PUnit.unit) (.succ .zero))
      (ρ (s := PUnit.unit) (.succ (.succ .zero))))
  · exact (mul_one (ρ (s := PUnit.unit) .zero : E448R))
  · exact (mul_comm (ρ (s := PUnit.unit) .zero : E448R) (ρ (s := PUnit.unit) (.succ .zero)))
  · exact (mul_add (ρ (s := PUnit.unit) .zero : E448R) (ρ (s := PUnit.unit) (.succ .zero))
      (ρ (s := PUnit.unit) (.succ (.succ .zero))))

theorem E448_model_sat : E448Model.Sat (ProfPresentation.fullEqns ringEqs E448pres) := by
  intro e he ρ
  rcases he with (⟨e0, h0, rfl⟩ | ⟨e0, h0, rfl⟩) | rfl
  · obtain rfl := Set.mem_singleton_iff.1 h0
    rfl
  · exact (sat_reduct_iff E448sig.inclSig E448Model e0).2 (fun ρ' =>
      (E448_reduct_eval ρ' e0.lhs).trans ((E448_ringInterp_sat e0 h0 ρ').trans
        (E448_reduct_eval ρ' e0.rhs).symm)) ρ
  · change (if (true = true) then E448y ^ 2 else E448y) =
      (if (ρ (s := Sum.inl E448V.X) .zero = true) then E448y ^ 2 else E448y) *
      (if (ρ (s := Sum.inl E448V.X) .zero = true) then E448y ^ 2 else E448y)
    generalize (ρ (s := Sum.inl E448V.X) .zero : Bool) = b
    cases b
    · show E448y ^ 2 = E448y * E448y
      ring
    · show E448y ^ 2 = E448y ^ 2 * E448y ^ 2
      rw [← pow_add]; exact (E448_y4).symm
/-! ### Classes of terms -/

/-- The quotient functor `Cxt_Υ̃ ⥤ Cxt_Υ̃/E_Υ̃`. -/
noncomputable abbrev E448Q : Cxt E448sig.tilde ⥤ CxtE (ProfPresentation.fullEqns ringEqs E448pres) :=
  Quotient.functor (homRel (ProfPresentation.fullEqns ringEqs E448pres))

/-- Provable equality in `E_Υ̃`. -/
abbrev E448Pv {s : E448sig.tilde.Srt} {Γ : Ctx E448sig.tilde} (t t' : Term E448sig.tilde Γ s) :
    Prop := Provable (ProfPresentation.fullEqns ringEqs E448pres) t t'

/-- The class of an Int-sorted term. -/
noncomputable def E448gI (t : E448T) : E448carrier :=
  E448Q.map (show (⟨[Sum.inl E448V.X]⟩ : Cxt E448sig.tilde) ⟶ ⟨[Sum.inr PUnit.unit]⟩ from
    CtxHom.single (S := E448sig.tilde) t)

theorem E448gen_eq : E448gen = E448gI E448xp := rfl

theorem E448_gI_eq_iff (t t' : E448T) : E448gI t = E448gI t' ↔ E448Pv t t' := by
  unfold E448gI
  refine (Quotient.functor_map_eq_iff (homRel (ProfPresentation.fullEqns ringEqs E448pres)) _ _).trans ?_
  constructor
  · intro h; exact h .zero
  · intro h s' x
    cases x with
    | zero => exact h
    | succ y => exact nomatch y

theorem E448_exists_gI (q : E448carrier) : ∃ t : E448T, q = E448gI t := by
  obtain ⟨m, hm⟩ : ∃ m : (⟨[Sum.inl E448V.X]⟩ : Cxt E448sig.tilde) ⟶ ⟨[Sum.inr PUnit.unit]⟩,
      E448Q.map m = q := ⟨Quot.out q, Quot.out_eq q⟩
  refine ⟨m .zero, ?_⟩
  rw [← hm]
  unfold E448gI
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

/-- A pair of terms as a context morphism into `(Int, Int)`. -/
def E448pairH (a b : E448T) : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X]
    [Sum.inr PUnit.unit, Sum.inr PUnit.unit] :=
  fun _ x => match x with | .zero => a | .succ .zero => b

/-- The class of a pair of terms, an element of `M(X)(Int, Int)`. -/
noncomputable def E448pairC (a b : E448T) : E448M.obj (gObj [PUnit.unit, PUnit.unit]) :=
  E448Q.map (show (⟨[Sum.inl E448V.X]⟩ : Cxt E448sig.tilde) ⟶
    ⟨[Sum.inr PUnit.unit, Sum.inr PUnit.unit]⟩ from E448pairH a b)

theorem E448_mapG {Θ : Ctx ringSig} (τ : Term ringSig Θ PUnit.unit)
    (σ : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X] (Θ.map Sum.inr)) :
    E448M.map (single τ) (E448Q.map σ) =
      E448gI ((τ.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ) := by
  show E448Q.map _ ≫ (ProfPresentation.sigIncl ringEqs E448pres).map (single τ) = _
  unfold single ProfPresentation.sigIncl CxtE.mapK
  rw [Quotient.lift_map_functor_map, Functor.comp_map]
  refine (E448Q.map_comp _ _).symm.trans ?_
  unfold E448gI
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => exact nomatch y

theorem E448_map2 (τ : Term ringSig [PUnit.unit, PUnit.unit] PUnit.unit) (a b : E448T) :
    E448M.map (single τ) (E448pairC a b) =
      E448gI ((τ.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst (E448pairH a b)) :=
  E448_mapG τ (E448pairH a b)

theorem E448_map1 (τ : Term ringSig [PUnit.unit] PUnit.unit) (a : E448T) :
    E448M.map (single τ) (E448gI a) =
      E448gI ((τ.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst
        (CtxHom.single (S := E448sig.tilde) a)) :=
  E448_mapG τ (CtxHom.single (S := E448sig.tilde) a)

theorem E448_add2 (a b : E448T) : E448M.map (single (add v0 v1)) (E448pairC a b) =
    E448gI (E448addT a b) :=
  (E448_map2 (add v0 v1) a b).trans (congrArg E448gI (by
    show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero => rfl
    | succ y => cases y with
      | zero => rfl
      | succ z => exact nomatch z))
theorem E448_mul2 (a b : E448T) : E448M.map (single (mul v0 v1)) (E448pairC a b) =
    E448gI (E448mulT a b) :=
  (E448_map2 (mul v0 v1) a b).trans (congrArg E448gI (by
    show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero => rfl
    | succ y => cases y with
      | zero => rfl
      | succ z => exact nomatch z))
theorem E448_neg1 (a : E448T) : E448M.map (single (neg v0)) (E448gI a) =
    E448gI (E448negT a) :=
  (E448_map1 (neg v0) a).trans (congrArg E448gI (by
    show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero => rfl
    | succ z => exact nomatch z))
theorem E448_c0 (a : E448T) : E448M.map (single (c0 : Term ringSig [PUnit.unit] PUnit.unit)) (E448gI a) =
    E448gI E448zeroT :=
  (E448_map1 c0 a).trans (congrArg E448gI (by
    show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    exact nomatch x))
theorem E448_c1 (a : E448T) : E448M.map (single (c1 : Term ringSig [PUnit.unit] PUnit.unit)) (E448gI a) =
    E448gI E448oneT :=
  (E448_map1 c1 a).trans (congrArg E448gI (by
    show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    exact nomatch x))
theorem E448_proj0 (a b : E448T) : E448M.map (single v0) (E448pairC a b) = E448gI a :=
  (E448_map2 _ a b).trans rfl
theorem E448_proj1 (a b : E448T) : E448M.map (single v1) (E448pairC a b) = E448gI b :=
  (E448_map2 _ a b).trans rfl
/-! ### Ring laws at the level of provable equality -/

theorem E448_tv_add {Θ : Ctx ringSig} {Γ : Ctx E448sig.tilde} (x y : Term ringSig Θ PUnit.unit)
    (σ : CtxHom Γ (Θ.map Sum.inr)) :
    ((add x y).translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ =
      Term.app (S := E448sig.tilde) (.inr (.inr RSym.add))
        (Term.args2 ((x.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ)
          ((y.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ)) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  cases z with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => exact nomatch z

theorem E448_tv_mul {Θ : Ctx ringSig} {Γ : Ctx E448sig.tilde} (x y : Term ringSig Θ PUnit.unit)
    (σ : CtxHom Γ (Θ.map Sum.inr)) :
    ((mul x y).translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ =
      Term.app (S := E448sig.tilde) (.inr (.inr RSym.mul))
        (Term.args2 ((x.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ)
          ((y.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ)) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  cases z with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => exact nomatch z

theorem E448_tv_neg {Θ : Ctx ringSig} {Γ : Ctx E448sig.tilde} (x : Term ringSig Θ PUnit.unit)
    (σ : CtxHom Γ (Θ.map Sum.inr)) :
    ((neg x).translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ =
      Term.app (S := E448sig.tilde) (.inr (.inr RSym.neg))
        (Term.args1 ((x.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ)) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  cases z with
  | zero => rfl
  | succ z => exact nomatch z

theorem E448_tv_c0 {Θ : Ctx ringSig} {Γ : Ctx E448sig.tilde} (σ : CtxHom Γ (Θ.map Sum.inr)) :
    ((c0 : Term ringSig Θ PUnit.unit).translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ =
      Term.app (S := E448sig.tilde) (.inr (.inr RSym.zero)) Term.args0 := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  exact nomatch z

theorem E448_tv_c1 {Θ : Ctx ringSig} {Γ : Ctx E448sig.tilde} (σ : CtxHom Γ (Θ.map Sum.inr)) :
    ((c1 : Term ringSig Θ PUnit.unit).translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ =
      Term.app (S := E448sig.tilde) (.inr (.inr RSym.one)) Term.args0 := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  exact nomatch z

/-- A ring equation holds (translated) after any substitution. -/
theorem E448_ringPv {e : Equation ringSig} (he : e ∈ ringEqs)
    (σ : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X] (e.ctx.map Sum.inr)) :
    E448Pv ((e.lhs.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ)
      ((e.rhs.translateV (Signature.Hom.toKHom E448sig.inclSig)).subst σ) :=
  Provable.subst (Provable.translateV (ProfPresentation.inclSig_resp ringEqs E448pres)
    (Provable.ax e he)) σ

def E448tr1 (a : E448T) : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X]
    (([PUnit.unit] : Ctx ringSig).map Sum.inr) := fun _ x => match x with | .zero => a
def E448tr2 (a b : E448T) : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X]
    (([PUnit.unit, PUnit.unit] : Ctx ringSig).map Sum.inr) :=
  fun _ x => match x with | .zero => a | .succ .zero => b
def E448tr3 (a b c : E448T) : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X]
    ((ctx3 : Ctx ringSig).map Sum.inr) :=
  fun _ x => match x with | .zero => a | .succ .zero => b | .succ (.succ .zero) => c

theorem E448_L1 (a b c : E448T) :
    E448Pv (E448addT (E448addT a b) c) (E448addT a (E448addT b c)) := by
  have := E448_ringPv (e := eqn ctx3 (add (add v0 v1) v2) (add v0 (add v1 v2))) (Or.inl rfl)
    (E448tr3 a b c)
  simp only [eqn, E448_tv_add] at this
  exact this

theorem E448_L2 (a : E448T) : E448Pv (E448addT a E448zeroT) a := by
  have := E448_ringPv (e := eqn [PUnit.unit] (add v0 c0) v0) (Or.inr (Or.inl rfl)) (E448tr1 a)
  simp only [eqn, E448_tv_add, E448_tv_c0] at this
  exact this

theorem E448_L3 (a b : E448T) : E448Pv (E448addT a b) (E448addT b a) := by
  have := E448_ringPv (e := eqn [PUnit.unit, PUnit.unit] (add v0 v1) (add v1 v0))
    (Or.inr (Or.inr (Or.inl rfl))) (E448tr2 a b)
  simp only [eqn, E448_tv_add] at this
  exact this

theorem E448_L4 (a : E448T) : E448Pv (E448addT a (E448negT a)) E448zeroT := by
  have := E448_ringPv (e := eqn [PUnit.unit] (add v0 (neg v0)) c0)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (E448tr1 a)
  simp only [eqn, E448_tv_add, E448_tv_neg, E448_tv_c0] at this
  exact this

theorem E448_L5 (a b c : E448T) :
    E448Pv (E448mulT (E448mulT a b) c) (E448mulT a (E448mulT b c)) := by
  have := E448_ringPv (e := eqn ctx3 (mul (mul v0 v1) v2) (mul v0 (mul v1 v2)))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (E448tr3 a b c)
  simp only [eqn, E448_tv_mul] at this
  exact this

theorem E448_L6 (a : E448T) : E448Pv (E448mulT a E448oneT) a := by
  have := E448_ringPv (e := eqn [PUnit.unit] (mul v0 c1) v0)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (E448tr1 a)
  simp only [eqn, E448_tv_mul, E448_tv_c1] at this
  exact this

theorem E448_L7 (a b : E448T) : E448Pv (E448mulT a b) (E448mulT b a) := by
  have := E448_ringPv (e := eqn [PUnit.unit, PUnit.unit] (mul v0 v1) (mul v1 v0))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (E448tr2 a b)
  simp only [eqn, E448_tv_mul] at this
  exact this

theorem E448_L8 (a b c : E448T) :
    E448Pv (E448mulT a (E448addT b c)) (E448addT (E448mulT a b) (E448mulT a c)) := by
  have := E448_ringPv (e := eqn ctx3 (mul v0 (add v1 v2)) (add (mul v0 v1) (mul v0 v2)))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) (E448tr3 a b c)
  simp only [eqn, E448_tv_add, E448_tv_mul] at this
  exact this

theorem E448_cAdd {a a' b b' : E448T} (h : E448Pv a a') (h' : E448Pv b b') :
    E448Pv (E448addT a b) (E448addT a' b') :=
  Provable.congr (S := E448sig.tilde) (.inr (.inr RSym.add)) (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')

theorem E448_cMul {a a' b b' : E448T} (h : E448Pv a a') (h' : E448Pv b b') :
    E448Pv (E448mulT a b) (E448mulT a' b') :=
  Provable.congr (S := E448sig.tilde) (.inr (.inr RSym.mul)) (fun _ x => by
    match x with
    | .zero => exact h
    | .succ .zero => exact h')

theorem E448_cNeg {a a' : E448T} (h : E448Pv a a') : E448Pv (E448negT a) (E448negT a') :=
  Provable.congr (S := E448sig.tilde) (.inr (.inr RSym.neg)) (fun _ x => by
    match x with
    | .zero => exact h)
/-! ### The induced ring structure -/

theorem E448_exists_pair (w : E448M.obj (gObj [PUnit.unit, PUnit.unit])) :
    ∃ a b : E448T, w = E448pairC a b := by
  obtain ⟨m, hm⟩ : ∃ m : (⟨[Sum.inl E448V.X]⟩ : Cxt E448sig.tilde) ⟶
      ⟨[Sum.inr PUnit.unit, Sum.inr PUnit.unit]⟩, E448Q.map m = w :=
    ⟨Quot.out w, Quot.out_eq w⟩
  refine ⟨m .zero, m (.succ .zero), ?_⟩
  rw [← hm]
  unfold E448pairC
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => exact nomatch z

/-- A chosen representing term. -/
noncomputable def E448rep (q : E448carrier) : E448T := (E448_exists_gI q).choose

theorem E448rep_spec (q : E448carrier) : q = E448gI (E448rep q) :=
  (E448_exists_gI q).choose_spec

noncomputable def E448addC (q q' : E448carrier) : E448carrier :=
  E448M.map (single (add v0 v1)) (E448pairC (E448rep q) (E448rep q'))
noncomputable def E448mulC (q q' : E448carrier) : E448carrier :=
  E448M.map (single (mul v0 v1)) (E448pairC (E448rep q) (E448rep q'))
noncomputable def E448negC (q : E448carrier) : E448carrier :=
  E448M.map (single (neg v0)) q
noncomputable def E448zeroC : E448carrier := E448gI E448zeroT
noncomputable def E448oneC : E448carrier := E448gI E448oneT

theorem E448_rep_gI (a : E448T) : E448Pv (E448rep (E448gI a)) a :=
  (E448_gI_eq_iff _ _).1 (E448rep_spec (E448gI a)).symm

theorem E448_addC_gI (a b : E448T) : E448addC (E448gI a) (E448gI b) = E448gI (E448addT a b) := by
  unfold E448addC
  rw [E448_add2]
  exact (E448_gI_eq_iff _ _).2 (E448_cAdd (E448_rep_gI a) (E448_rep_gI b))
theorem E448_mulC_gI (a b : E448T) : E448mulC (E448gI a) (E448gI b) = E448gI (E448mulT a b) := by
  unfold E448mulC
  rw [E448_mul2]
  exact (E448_gI_eq_iff _ _).2 (E448_cMul (E448_rep_gI a) (E448_rep_gI b))
theorem E448_negC_gI (a : E448T) : E448negC (E448gI a) = E448gI (E448negT a) :=
  E448_neg1 a

/-- The induced commutative ring structure on the carrier. -/
noncomputable def E448ring : CommRing E448carrier := by
  letI : Add E448carrier := ⟨E448addC⟩
  letI : Mul E448carrier := ⟨E448mulC⟩
  letI : Neg E448carrier := ⟨E448negC⟩
  letI : Zero E448carrier := ⟨E448zeroC⟩
  letI : One E448carrier := ⟨E448oneC⟩
  have h1 : ∀ a b c : E448carrier, a + b + c = a + (b + c) := fun a b c => by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    obtain ⟨b, rfl⟩ := E448_exists_gI b
    obtain ⟨c, rfl⟩ := E448_exists_gI c
    show E448addC (E448addC _ _) _ = E448addC _ (E448addC _ _)
    rw [E448_addC_gI, E448_addC_gI, E448_addC_gI, E448_addC_gI]
    exact (E448_gI_eq_iff _ _).2 (E448_L1 a b c)
  have h2 : ∀ a : E448carrier, a + 0 = a := fun a => by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    show E448addC _ E448zeroC = _
    unfold E448zeroC
    rw [E448_addC_gI]
    exact (E448_gI_eq_iff _ _).2 (E448_L2 a)
  have h3 : ∀ a b : E448carrier, a + b = b + a := fun a b => by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    obtain ⟨b, rfl⟩ := E448_exists_gI b
    show E448addC _ _ = E448addC _ _
    rw [E448_addC_gI, E448_addC_gI]
    exact (E448_gI_eq_iff _ _).2 (E448_L3 a b)
  have h4 : ∀ a : E448carrier, a + -a = 0 := fun a => by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    show E448addC _ (E448negC _) = E448zeroC
    unfold E448zeroC
    rw [E448_negC_gI, E448_addC_gI]
    exact (E448_gI_eq_iff _ _).2 (E448_L4 a)
  have h5 : ∀ a b c : E448carrier, a * b * c = a * (b * c) := fun a b c => by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    obtain ⟨b, rfl⟩ := E448_exists_gI b
    obtain ⟨c, rfl⟩ := E448_exists_gI c
    show E448mulC (E448mulC _ _) _ = E448mulC _ (E448mulC _ _)
    rw [E448_mulC_gI, E448_mulC_gI, E448_mulC_gI, E448_mulC_gI]
    exact (E448_gI_eq_iff _ _).2 (E448_L5 a b c)
  have h6 : ∀ a : E448carrier, a * 1 = a := fun a => by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    show E448mulC _ E448oneC = _
    unfold E448oneC
    rw [E448_mulC_gI]
    exact (E448_gI_eq_iff _ _).2 (E448_L6 a)
  have h7 : ∀ a b : E448carrier, a * b = b * a := fun a b => by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    obtain ⟨b, rfl⟩ := E448_exists_gI b
    show E448mulC _ _ = E448mulC _ _
    rw [E448_mulC_gI, E448_mulC_gI]
    exact (E448_gI_eq_iff _ _).2 (E448_L7 a b)
  have h8 : ∀ a b c : E448carrier, a * (b + c) = a * b + a * c := fun a b c => by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    obtain ⟨b, rfl⟩ := E448_exists_gI b
    obtain ⟨c, rfl⟩ := E448_exists_gI c
    show E448mulC _ (E448addC _ _) = E448addC (E448mulC _ _) (E448mulC _ _)
    rw [E448_addC_gI, E448_mulC_gI, E448_mulC_gI, E448_mulC_gI, E448_addC_gI]
    exact (E448_gI_eq_iff _ _).2 (E448_L8 a b c)
  exact CommRing.ofMinimalAxioms h1 (fun a => (h3 _ _).trans (h2 a))
    (fun a => (h3 _ _).trans (h4 a)) h5 h7 (fun a => (h7 _ _).trans (h6 a)) h8

theorem E448ring_induced : E448Induced E448ring := by
  refine ⟨fun q q' w h h' => ?_, fun q q' w h h' => ?_, fun q => rfl, fun q => ?_, fun q => ?_⟩
  · obtain ⟨a, b, rfl⟩ := E448_exists_pair w
    rw [E448_proj0] at h
    rw [E448_proj1] at h'
    subst h; subst h'
    exact (E448_addC_gI a b).trans (E448_add2 a b).symm
  · obtain ⟨a, b, rfl⟩ := E448_exists_pair w
    rw [E448_proj0] at h
    rw [E448_proj1] at h'
    subst h; subst h'
    exact (E448_mulC_gI a b).trans (E448_mul2 a b).symm
  · obtain ⟨a, rfl⟩ := E448_exists_gI q
    exact (E448_c0 a).symm
  · obtain ⟨a, rfl⟩ := E448_exists_gI q
    exact (E448_c1 a).symm

/-! ### X-sorted terms: every `p s` is `x.p` or `x.f.p` -/

theorem E448_sub_p (u : E448TX) (σ : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X] [Sum.inl E448V.X]) :
    (E448pT u).subst σ = E448pT (u.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  cases z with
  | zero => rfl
  | succ z => exact nomatch z

theorem E448_sub_f (u : E448TX) (σ : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X] [Sum.inl E448V.X]) :
    (E448fT u).subst σ = E448fT (u.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  cases z with
  | zero => rfl
  | succ z => exact nomatch z

theorem E448_sub_mul (u v : E448T) (σ : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X] [Sum.inl E448V.X]) :
    (E448mulT u v).subst σ = E448mulT (u.subst σ) (v.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  cases z with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => exact nomatch z

theorem E448_EuPv (s : E448TX) :
    E448Pv (E448pT (E448fT s)) (E448mulT (E448pT s) (E448pT s)) := by
  have hax : E448Pv (Γ := [Sum.inl E448V.X]) E448xfp (E448mulT E448xp E448xp) :=
    Provable.ax (S := E448sig.tilde)
      (⟨[.inl E448V.X], .inr PUnit.unit, E448xfp, E448mulT E448xp E448xp⟩ : Equation E448sig.tilde)
      (Or.inr (Set.mem_singleton _))
  have h := Provable.subst (S := E448sig.tilde) hax (CtxHom.single (S := E448sig.tilde) s)
  have e1 : E448xfp = E448pT (E448fT E448x) := rfl
  have e2 : E448xp = E448pT E448x := rfl
  rw [e1, e2] at h
  simp only [E448_sub_p, E448_sub_f, E448_sub_mul] at h
  exact h
theorem E448_tvG_f (t : Term E448Gsig [E448V.X] E448V.X) :
    (E448fk t).translateV (Signature.Hom.toKHom E448sig.inclGraph) =
      E448fT (t.translateV (Signature.Hom.toKHom E448sig.inclGraph)) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  cases z with
  | zero => rfl
  | succ z => exact nomatch z

/-- `x.f = x.f.f`. -/
theorem E448_GrPv0 : E448Pv (Γ := [Sum.inl E448V.X]) (E448fT E448x) (E448fT (E448fT E448x)) := by
  have hax := (ProfPresentation.inclGraph_resp ringEqs E448pres)
    (⟨[E448V.X], E448V.X, E448fk (.var .zero), E448fk (E448fk (.var .zero))⟩ : Equation E448Gsig)
    (Set.mem_singleton _)
  have e1 := E448_tvG_f (Term.var .zero)
  have e2 := (E448_tvG_f (E448fk (Term.var .zero))).trans (congrArg E448fT e1)
  change E448Pv (Term.translateV (Signature.Hom.toKHom E448sig.inclGraph) (E448fk (Term.var .zero)))
    (Term.translateV (Signature.Hom.toKHom E448sig.inclGraph) (E448fk (E448fk (Term.var .zero)))) at hax
  rw [e1, e2] at hax
  exact hax

theorem E448_GrPv (s : E448TX) : E448Pv (E448fT (E448fT s)) (E448fT s) := by
  have h := Provable.subst (S := E448sig.tilde) E448_GrPv0 (CtxHom.single (S := E448sig.tilde) s)
  simp only [E448_sub_f] at h
  exact h.symm
theorem E448_pCong {s s' : E448TX} (h : E448Pv s s') : E448Pv (E448pT s) (E448pT s') :=
  Provable.congr (S := E448sig.tilde) (.inr (.inl PUnit.unit)) (fun _ x => by
    match x with
    | .zero => exact h)

/-- `x.f.p = (x.f.p)²`. -/
theorem E448_xfp_idem : E448Pv (E448pT (E448fT E448x)) (E448mulT (E448pT (E448fT E448x)) (E448pT (E448fT E448x))) :=
  (E448_pCong (E448_GrPv E448x).symm).trans (E448_EuPv (E448fT E448x))

/-- `x.f.p = x.p * x.p`. -/
theorem E448_xfp_sq : E448Pv (E448pT (E448fT E448x)) (E448mulT (E448pT E448x) (E448pT E448x)) :=
  E448_EuPv E448x

def E448Cprop : (σ : E448sig.tilde.Srt) → Term E448sig.tilde [.inl E448V.X] σ → Prop
  | .inl E448V.X, t => E448Pv (E448pT t) (E448pT E448x) ∨ E448Pv (E448pT t) (E448pT (E448fT E448x))
  | .inr _, _ => True

theorem E448_C {σ : E448sig.tilde.Srt} (t : Term E448sig.tilde [.inl E448V.X] σ) : E448Cprop σ t := by
  induction t with
  | var x =>
    cases x with
    | zero => exact Or.inl (Provable.refl _)
    | succ y => exact nomatch y
  | app f a ih =>
    cases f with
    | inl g =>
      rcases g with ⟨s, b, e⟩
      cases s; cases b
      change E448E _ _ at e
      cases e
      have ha : Term.app (S := E448sig.tilde) (.inl ⟨E448V.X, E448V.X, E448E.f⟩) a = E448fT (a .zero) := by
        show Term.app _ _ = Term.app _ _
        congr 1; funext s z
        cases z with
        | zero => rfl
        | succ z => exact nomatch z
      have ih0 : E448Pv (E448pT (a .zero)) (E448pT E448x) ∨
          E448Pv (E448pT (a .zero)) (E448pT (E448fT E448x)) := ih .zero
      show E448Cprop (.inl E448V.X) _
      rw [ha]
      show E448Pv (E448pT (E448fT (a .zero))) (E448pT E448x) ∨
        E448Pv (E448pT (E448fT (a .zero))) (E448pT (E448fT E448x))
      refine Or.inr ?_
      rcases ih0 with h | h
      · exact (E448_EuPv _).trans ((E448_cMul h h).trans E448_xfp_sq.symm)
      · exact (E448_EuPv _).trans ((E448_cMul h h).trans E448_xfp_idem.symm)
    | inr g =>
      cases g <;> exact trivial
/-! ### Operations of an induced ring structure on classes of terms -/

theorem E448_i_add [inst : CommRing E448carrier] (h : E448Induced inst) (a b : E448T) :
    (E448gI a + E448gI b : E448carrier) = E448gI (E448addT a b) :=
  (h.1 _ _ (E448pairC a b) (E448_proj0 a b) (E448_proj1 a b)).trans (E448_add2 a b)

theorem E448_i_mul [inst : CommRing E448carrier] (h : E448Induced inst) (a b : E448T) :
    (E448gI a * E448gI b : E448carrier) = E448gI (E448mulT a b) :=
  (h.2.1 _ _ (E448pairC a b) (E448_proj0 a b) (E448_proj1 a b)).trans (E448_mul2 a b)

theorem E448_i_neg [inst : CommRing E448carrier] (h : E448Induced inst) (a : E448T) :
    (-E448gI a : E448carrier) = E448gI (E448negT a) :=
  (h.2.2.1 _).trans (E448_neg1 a)

theorem E448_i_zero [inst : CommRing E448carrier] (h : E448Induced inst) :
    (0 : E448carrier) = E448gI E448zeroT :=
  (h.2.2.2.1 E448gen).trans (E448_c0 _)

theorem E448_i_one [inst : CommRing E448carrier] (h : E448Induced inst) :
    (1 : E448carrier) = E448gI E448oneT :=
  (h.2.2.2.2 E448gen).trans (E448_c1 _)

/-! ### Evaluation in the model -/

def E448env : Env E448Model.car [Sum.inl E448V.X] := fun _ x =>
  match x with | .zero => (false : Bool)

noncomputable def E448PhiT (t : E448T) : E448R := Term.eval E448Model E448env t

theorem E448_ev_add (a b : E448T) : E448PhiT (E448addT a b) = E448PhiT a + E448PhiT b := rfl
theorem E448_ev_mul (a b : E448T) : E448PhiT (E448mulT a b) = E448PhiT a * E448PhiT b := rfl
theorem E448_ev_neg (a : E448T) : E448PhiT (E448negT a) = - E448PhiT a := rfl
theorem E448_ev_zero : E448PhiT E448zeroT = 0 := rfl
theorem E448_ev_one : E448PhiT E448oneT = 1 := rfl
theorem E448_ev_xp : E448PhiT E448xp = E448y := rfl
theorem E448_ev_xfp : E448PhiT E448xfp = E448y ^ 2 := rfl

theorem E448_PhiT_resp {a b : E448T} (h : E448Pv a b) : E448PhiT a = E448PhiT b :=
  Interp.eval_eq_of_provable E448_model_sat h E448env

noncomputable def E448Phi (q : E448carrier) : E448R := E448PhiT (E448rep q)

theorem E448_Phi_gI (t : E448T) : E448Phi (E448gI t) = E448PhiT t :=
  E448_PhiT_resp (E448_rep_gI t)

noncomputable def E448PhiHom [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448carrier →+* E448R where
  toFun := E448Phi
  map_one' := by
    rw [E448_i_one h, E448_Phi_gI, E448_ev_one]
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    obtain ⟨b, rfl⟩ := E448_exists_gI b
    rw [E448_i_mul h, E448_Phi_gI, E448_Phi_gI, E448_Phi_gI, E448_ev_mul]
  map_zero' := by
    rw [E448_i_zero h, E448_Phi_gI, E448_ev_zero]
  map_add' a b := by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    obtain ⟨b, rfl⟩ := E448_exists_gI b
    rw [E448_i_add h, E448_Phi_gI, E448_Phi_gI, E448_Phi_gI, E448_ev_add]
/-! ### The inverse `ℤ[y]/(y² = y⁴) → carrier` -/

theorem E448_gen_sq [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448gen ^ 2 = E448gI E448xfp := by
  rw [pow_two, E448gen_eq, E448_i_mul h]
  exact ((E448_gI_eq_iff _ _).2 (E448_EuPv E448x)).symm

theorem E448_gen_pow4 [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448gen ^ 4 = E448gen ^ 2 := by
  have : E448gen ^ 4 = E448gen ^ 2 * E448gen ^ 2 := by ring
  rw [this, E448_gen_sq h, E448_i_mul h]
  exact ((E448_gI_eq_iff _ _).2 E448_xfp_idem).symm

noncomputable def E448Psi [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448R →+* E448carrier :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4})
    (Polynomial.eval₂RingHom (Int.castRingHom E448carrier) E448gen) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul]
      have : Polynomial.eval₂RingHom (Int.castRingHom E448carrier) E448gen
          ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4) = 0 := by
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
          Polynomial.eval₂_X]
        rw [E448_gen_pow4 h]; exact sub_self _
      rw [this, zero_mul])

theorem E448_Psi_y [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448Psi h E448y = E448gen := by
  unfold E448Psi E448y
  rw [Ideal.Quotient.lift_mk]
  simp

def E448Sprop [inst : CommRing E448carrier] (h : E448Induced inst) :
    (σ : E448sig.tilde.Srt) → Term E448sig.tilde [.inl E448V.X] σ → Prop
  | .inl _, _ => True
  | .inr PUnit.unit, t => ∃ r : E448R, E448Psi h r = E448gI t

theorem E448_S [inst : CommRing E448carrier] (h : E448Induced inst)
    {σ : E448sig.tilde.Srt} (t : Term E448sig.tilde [.inl E448V.X] σ) : E448Sprop h σ t := by
  induction t with
  | var x =>
    cases x with
    | zero => exact trivial
    | succ y => exact nomatch y
  | app f a ih =>
    cases f with
    | inl g => exact trivial
    | inr g =>
      cases g with
      | inl u =>
        have ha : Term.app (S := E448sig.tilde) (.inr (.inl PUnit.unit)) a = E448pT (a .zero) := by
          show Term.app _ _ = Term.app _ _
          congr 1; funext s z
          cases z with
          | zero => rfl
          | succ z => exact nomatch z
        show ∃ r : E448R, E448Psi h r = E448gI (Term.app (S := E448sig.tilde) (.inr (.inl PUnit.unit)) a)
        rw [ha]
        rcases E448_C (a .zero) with hh | hh
        · refine ⟨E448y, ?_⟩
          rw [E448_Psi_y h, E448gen_eq]
          exact ((E448_gI_eq_iff _ _).2 hh).symm
        · refine ⟨E448y ^ 2, ?_⟩
          rw [map_pow, E448_Psi_y h, E448_gen_sq h]
          exact ((E448_gI_eq_iff _ _).2 hh).symm
      | inr rs =>
        cases rs with
        | zero =>
          have ha : Term.app (S := E448sig.tilde) (.inr (.inr RSym.zero)) a = E448zeroT := by
            show Term.app _ _ = Term.app _ _
            congr 1; funext s z; exact nomatch z
          show ∃ r : E448R, E448Psi h r = E448gI (Term.app (S := E448sig.tilde) (.inr (.inr RSym.zero)) a)
          rw [ha]
          exact ⟨0, by rw [map_zero, E448_i_zero h]⟩
        | one =>
          have ha : Term.app (S := E448sig.tilde) (.inr (.inr RSym.one)) a = E448oneT := by
            show Term.app _ _ = Term.app _ _
            congr 1; funext s z; exact nomatch z
          show ∃ r : E448R, E448Psi h r = E448gI (Term.app (S := E448sig.tilde) (.inr (.inr RSym.one)) a)
          rw [ha]
          exact ⟨1, by rw [map_one, E448_i_one h]⟩
        | neg =>
          have ha : Term.app (S := E448sig.tilde) (.inr (.inr RSym.neg)) a = E448negT (a .zero) := by
            show Term.app _ _ = Term.app _ _
            congr 1; funext s z
            cases z with
            | zero => rfl
            | succ z => exact nomatch z
          show ∃ r : E448R, E448Psi h r = E448gI (Term.app (S := E448sig.tilde) (.inr (.inr RSym.neg)) a)
          rw [ha]
          obtain ⟨r, hr⟩ : ∃ r : E448R, E448Psi h r = E448gI (a .zero) := ih .zero
          exact ⟨-r, by rw [map_neg, hr, E448_i_neg h]⟩
        | add =>
          have ha : Term.app (S := E448sig.tilde) (.inr (.inr RSym.add)) a =
              E448addT (a .zero) (a (.succ .zero)) := by
            show Term.app _ _ = Term.app _ _
            congr 1; funext s z
            cases z with
            | zero => rfl
            | succ y => cases y with
              | zero => rfl
              | succ z => exact nomatch z
          show ∃ r : E448R, E448Psi h r = E448gI (Term.app (S := E448sig.tilde) (.inr (.inr RSym.add)) a)
          rw [ha]
          obtain ⟨r, hr⟩ : ∃ r : E448R, E448Psi h r = E448gI (a .zero) := ih .zero
          obtain ⟨r', hr'⟩ : ∃ r : E448R, E448Psi h r = E448gI (a (.succ .zero)) := ih (.succ .zero)
          exact ⟨r + r', by rw [map_add, hr, hr', E448_i_add h]⟩
        | mul =>
          have ha : Term.app (S := E448sig.tilde) (.inr (.inr RSym.mul)) a =
              E448mulT (a .zero) (a (.succ .zero)) := by
            show Term.app _ _ = Term.app _ _
            congr 1; funext s z
            cases z with
            | zero => rfl
            | succ y => cases y with
              | zero => rfl
              | succ z => exact nomatch z
          show ∃ r : E448R, E448Psi h r = E448gI (Term.app (S := E448sig.tilde) (.inr (.inr RSym.mul)) a)
          rw [ha]
          obtain ⟨r, hr⟩ : ∃ r : E448R, E448Psi h r = E448gI (a .zero) := ih .zero
          obtain ⟨r', hr'⟩ : ∃ r : E448R, E448Psi h r = E448gI (a (.succ .zero)) := ih (.succ .zero)
          exact ⟨r * r', by rw [map_mul, hr, hr', E448_i_mul h]⟩
/-! ### The ring isomorphism -/

theorem E448_Phi_gen [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448PhiHom h E448gen = E448y := by
  show E448Phi E448gen = _
  rw [E448gen_eq, E448_Phi_gI]; rfl

theorem E448_PhiPsi_hom [inst : CommRing E448carrier] (h : E448Induced inst) :
    (E448PhiHom h).comp (E448Psi h) = RingHom.id E448R := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    exact RingHom.congr_fun (RingHom.ext_int
      (((E448PhiHom h).comp (E448Psi h)).comp ((Ideal.Quotient.mk _).comp Polynomial.C))
      ((RingHom.id E448R).comp ((Ideal.Quotient.mk _).comp Polynomial.C))) a
  · show E448PhiHom h (E448Psi h E448y) = E448y
    rw [E448_Psi_y h, E448_Phi_gen h]

theorem E448_PsiPhi_hom [inst : CommRing E448carrier] (h : E448Induced inst) :
    (E448Psi h).comp (E448PhiHom h) = RingHom.id E448carrier := by
  ext q
  obtain ⟨t, rfl⟩ := E448_exists_gI q
  obtain ⟨r, hr⟩ : ∃ r : E448R, E448Psi h r = E448gI t := E448_S h t
  show E448Psi h (E448PhiHom h (E448gI t)) = E448gI t
  rw [← hr]
  have := congrArg (fun f => f r) (E448_PhiPsi_hom h)
  simp only [RingHom.comp_apply, RingHom.id_apply] at this
  rw [this]

noncomputable def E448Equiv [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448carrier ≃+* E448R :=
  RingEquiv.ofRingHom (E448PhiHom h) (E448Psi h) (E448_PhiPsi_hom h) (E448_PsiPhi_hom h)

theorem E448_Equiv_gen [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448Equiv h E448gen = E448y := E448_Phi_gen h
/-! ### The edge -/

theorem E448_Mf_gI (t : E448T) :
    E448Mf (E448gI t) = E448gI (t.subst (CtxHom.single (S := E448sig.tilde) (E448fT E448x))) := by
  show (ProfPresentation.nodeIncl ringEqs E448pres).map E448f ≫ E448Q.map _ = _
  unfold E448f ProfPresentation.nodeIncl ProfPresentation.graphIncl CxtE.mapK
  rw [Functor.comp_map]
  simp only [ObjectProperty.ι_map]
  change (CategoryTheory.Quotient.lift _ _ _).map ((Quotient.functor _).map _) ≫ _ = _
  erw [CategoryTheory.Quotient.lift_map_functor_map]
  erw [Functor.comp_map]
  refine (E448Q.map_comp _ _).symm.trans ?_
  unfold E448gI
  congr 1
  funext s x
  cases x with
  | zero =>
    show Term.subst t _ = Term.subst t _
    congr 1
    funext s' x'
    cases x' with
    | zero => exact E448_tvG_f (Term.var .zero)
    | succ y => exact nomatch y
  | succ y => exact nomatch y

theorem E448_sub_add (u v : E448T) (σ : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X] [Sum.inl E448V.X]) :
    (E448addT u v).subst σ = E448addT (u.subst σ) (v.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  cases z with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => exact nomatch z

theorem E448_sub_neg (u : E448T) (σ : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X] [Sum.inl E448V.X]) :
    (E448negT u).subst σ = E448negT (u.subst σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z
  cases z with
  | zero => rfl
  | succ z => exact nomatch z

theorem E448_sub_zero (σ : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X] [Sum.inl E448V.X]) :
    E448zeroT.subst σ = E448zeroT := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z; exact nomatch z

theorem E448_sub_one (σ : CtxHom (S := E448sig.tilde) [Sum.inl E448V.X] [Sum.inl E448V.X]) :
    E448oneT.subst σ = E448oneT := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s z; exact nomatch z

noncomputable def E448MfHom [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448carrier →+* E448carrier where
  toFun := E448Mf
  map_one' := by
    rw [E448_i_one h, E448_Mf_gI, E448_sub_one]
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    obtain ⟨b, rfl⟩ := E448_exists_gI b
    rw [E448_i_mul h, E448_Mf_gI, E448_Mf_gI, E448_Mf_gI, E448_sub_mul, E448_i_mul h]
  map_zero' := by
    rw [E448_i_zero h, E448_Mf_gI, E448_sub_zero]
  map_add' a b := by
    obtain ⟨a, rfl⟩ := E448_exists_gI a
    obtain ⟨b, rfl⟩ := E448_exists_gI b
    rw [E448_i_add h, E448_Mf_gI, E448_Mf_gI, E448_Mf_gI, E448_sub_add, E448_i_add h]

theorem E448_Mf_gen [inst : CommRing E448carrier] (h : E448Induced inst) :
    E448Mf E448gen = E448gen ^ 2 := by
  rw [E448_gen_sq h, E448gen_eq, E448_Mf_gI]
  exact congrArg E448gI (E448_sub_p E448x _)

theorem E448_hom_ext [inst : CommRing E448carrier] (h : E448Induced inst)
    (f g : E448carrier →+* E448R) (hg : f E448gen = g E448gen) : f = g := by
  have hP : f.comp (E448Psi h) = g.comp (E448Psi h) := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int
        (((f.comp (E448Psi h)).comp (Ideal.Quotient.mk _)).comp Polynomial.C)
        (((g.comp (E448Psi h)).comp (Ideal.Quotient.mk _)).comp Polynomial.C)) a
    · show f (E448Psi h E448y) = g (E448Psi h E448y)
      rw [E448_Psi_y h]; exact hg
  calc f = f.comp ((E448Psi h).comp (E448PhiHom h)) := by rw [E448_PsiPhi_hom h]; rfl
    _ = (f.comp (E448Psi h)).comp (E448PhiHom h) := rfl
    _ = (g.comp (E448Psi h)).comp (E448PhiHom h) := by rw [hP]
    _ = g.comp ((E448Psi h).comp (E448PhiHom h)) := rfl
    _ = g := by rw [E448_PsiPhi_hom h]; rfl

noncomputable def E448phi : E448R →+* E448R :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4})
    (Polynomial.eval₂RingHom (Int.castRingHom E448R) (E448y ^ 2)) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul]
      have : Polynomial.eval₂RingHom (Int.castRingHom E448R) (E448y ^ 2)
          ((Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4) = 0 := by
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
          Polynomial.eval₂_X]
        have h4 : (E448y ^ 2) ^ 4 = (E448y ^ 2) ^ 2 := by
          rw [← pow_mul, ← pow_mul]; norm_num
          have := E448_y4
          calc E448y ^ 8 = E448y ^ 4 * E448y ^ 4 := by ring
            _ = E448y ^ 4 := by rw [this, ← pow_add]; norm_num; rw [← this]
            _ = E448y ^ 4 := rfl
        rw [h4]; exact sub_self _
      rw [this, zero_mul])

theorem E448_phi_y : E448phi E448y = E448y ^ 2 := by
  show E448phi (Ideal.Quotient.mk _ Polynomial.X) = E448y ^ 2
  unfold E448phi
  rw [Ideal.Quotient.lift_mk]
  simp
/-- The commutative-ring structure induced on `M(X)(Int)` exists. -/
theorem E4_48_induced_exists : ∃ inst : CommRing E448carrier, E448Induced inst := by
  exact ⟨E448ring, E448ring_induced⟩

/-- **Example 4.48.** `M(X)` with its induced ring structure is `ℤ[y]/(y² = y⁴)`, by an iso
sending `y` to `x.p`. -/
theorem E4_48_ringEquiv [inst : CommRing E448carrier] (h : E448Induced inst) :
    ∃ e : E448carrier ≃+* (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4}),
      e E448gen = Ideal.Quotient.mk _ Polynomial.X := by
  exact ⟨E448Equiv h, E448_Equiv_gen h⟩

/-- **Example 4.48 (the edge).** Under any such iso, `M(f)` is a ring endomorphism of
`ℤ[y]/(y² = y⁴)` sending `y ↦ y²`. -/
theorem E4_48_edge [inst : CommRing E448carrier] (h : E448Induced inst)
    (e : E448carrier ≃+* (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4}))
    (he : e E448gen = Ideal.Quotient.mk _ Polynomial.X) :
    ∃ φ : (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4}) →+*
        (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.X ^ 4}),
      φ (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk _ Polynomial.X ^ 2 ∧
        ∀ q : E448carrier, e (E448Mf q) = φ (e q) := by
  refine ⟨E448phi, E448_phi_y, fun q => ?_⟩
  have hext := E448_hom_ext h ((e : E448carrier →+* E448R).comp (E448MfHom h))
    (E448phi.comp (e : E448carrier →+* E448R)) (by
      show e (E448Mf E448gen) = E448phi (e E448gen)
      rw [E448_Mf_gen h, map_pow, he]
      exact (congrArg (fun x => x ^ 2) rfl).trans E448_phi_y.symm)
  exact RingHom.congr_fun hext q

end AlgDB.Paper.E448
