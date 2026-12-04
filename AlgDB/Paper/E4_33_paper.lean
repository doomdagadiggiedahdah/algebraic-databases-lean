import AlgDB.Paper.E4_29_paper
import AlgDB.Paper.R4_34_paper
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Example 4.33 (`κ[x, y : Int]/{x³ = y²} = ℤ[x, y]/(x³ − y²)`)

Paper, Example 4.33, summary: with (Σ, E) the commutative-ring theory of Example 4.23 and Γ = (x, y : Int), κ[Γ] = ℤ[x, y] (Example 4.29); for e : x³ = y², κ[Γ]/{e} = ℤ[x, y]/(x³ − y²).
(`ref/paper.txt`, lines 2285-2287; Def 4.32 at lines 2272-2284.)

Encoding (same as Example 4.29, `E4_29_paper`):
* `Γ = (x, y : Int)` is the sorted set `E429Γ := fun _ => Fin 2` (generator 0 = x, 1 = y).
* `κ[Γ]/E'` is `ixKappa ringEqs E429Γ E'` (`R4_34_paper`): by Def 4.32 (concretely), its value at a
  context Θ is the set of `≈_{E ∪ E'}` classes of context morphisms Γ → Θ (`IXE`).
* The paper's `x³` and `y²` are the terms `(x·x)·x` and `y·y` (Σ has no power symbol).
* that it is the ring: the Int-sort carrier `κ[Γ]/{e}(x : Int)` with its induced commutative-ring
  structure (the operations are the algebra action of `[+]`, `[×]`, `[−]`, `[0]`, `[1]`,
  `E433Induced`, exactly as `E429Induced`) is isomorphic to `ℤ[x,y]/(x³ − y²)`, sending the
  generators x, y to the classes of the variables.
-/

universe u
namespace AlgDB.Paper.E433

open CategoryTheory AlgDB.Syntax AlgDB.Paper.E423 AlgDB.Paper.E429 MvPolynomial

/-- The variable `x` (generator 0 of `Γ`). -/
def E433x : E429T := ITerm.var (S := ringSig) (Γ := E429Γ) (s := PUnit.unit) (0 : Fin 2)

/-- The variable `y` (generator 1 of `Γ`). -/
def E433y : E429T := ITerm.var (S := ringSig) (Γ := E429Γ) (s := PUnit.unit) (1 : Fin 2)

/-- The equation `e`: `x, y : Int ⊢ x³ = y²`, i.e. `(x·x)·x = y·y`. -/
def E433e : IEqn (S := ringSig) E429Γ :=
  ⟨PUnit.unit, mkMul (mkMul E433x E433x) E433x, mkMul E433y E433y⟩

/-- `κ[Γ]/{e}` as an object of `𝒯-Alg` (Def 4.32). -/
noncomputable def E433alg : Alg ringTheory :=
  ⟨ixKappa ringEqs E429Γ {E433e}, ixKappa_preservesFiniteProducts ringEqs E429Γ {E433e}⟩

/-- The Int-sort carrier of `κ[Γ]/{e}`: classes of terms `x, y : Int ⊢ t : Int` modulo
`≈_{E ∪ {e}}`. -/
abbrev E433carrier : Type := IXE ringEqs E429Γ {E433e} [PUnit.unit]

/-- The generator `x` / `y` as an element of the carrier. -/
def E433gen (i : Fin 2) : E433carrier :=
  Quotient.mk _ (fun _ y =>
    match y with
    | .zero => .var i
    | .succ z => nomatch z)

/-- The commutative-ring operations on the carrier induced by the algebra structure: each
operation symbol acts by substituting the term `f(v₀,…)` (the action of the morphism `[f]`).
A `CommRing` structure is *the induced one* iff it satisfies these equations (as `E429Induced`). -/
def E433Induced (inst : CommRing E433carrier) : Prop :=
  (∀ q q' : E433carrier, inst.add q q' =
      IXE.map (CtxHom.single (add v0 v1)) (IXE.pair q q')) ∧
  (∀ q q' : E433carrier, inst.mul q q' =
      IXE.map (CtxHom.single (mul v0 v1)) (IXE.pair q q')) ∧
  (∀ q : E433carrier, inst.neg q = IXE.map (CtxHom.single (neg v0)) q) ∧
  (∀ q : E433carrier, inst.zero = IXE.map (CtxHom.single c0) q) ∧
  (∀ q : E433carrier, inst.one = IXE.map (CtxHom.single c1) q)

/-! ### Helpers -/

/-- The ideal `(x³ − y²)` of `ℤ[x, y]`. -/
noncomputable abbrev E433I : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {(X 0 : MvPolynomial (Fin 2) ℤ) ^ 3 - X 1 ^ 2}

theorem E433_ev_x : E429ev E433x = X 0 := rfl
theorem E433_ev_y : E429ev E433y = X 1 := rfl

/-- Soundness: `≈_{E ∪ {e}}` identifies terms with equal images in `ℤ[x,y]/(x³ − y²)`. -/
theorem E433_sound {s : ringSig.Srt} {t t' : ITerm (S := ringSig) E429Γ s}
    (h : IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) t t') :
    Ideal.Quotient.mk E433I (E429ev t) = Ideal.Quotient.mk E433I (E429ev t') := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr f _ ih =>
    cases f
    · rfl
    · rfl
    · show Ideal.Quotient.mk E433I (- E429ev _) = Ideal.Quotient.mk E433I (- E429ev _)
      rw [map_neg, map_neg, ih (s := PUnit.unit) .zero]
    · show Ideal.Quotient.mk E433I (E429ev _ + E429ev _) =
        Ideal.Quotient.mk E433I (E429ev _ + E429ev _)
      rw [map_add, map_add, ih (s := PUnit.unit) .zero, ih (s := PUnit.unit) (.succ .zero)]
    · show Ideal.Quotient.mk E433I (E429ev _ * E429ev _) =
        Ideal.Quotient.mk E433I (E429ev _ * E429ev _)
      rw [map_mul, map_mul, ih (s := PUnit.unit) .zero, ih (s := PUnit.unit) (.succ .zero)]
  | ax e he σ => exact congrArg (Ideal.Quotient.mk E433I) (E429ev_sound (IProvable.ax e he σ))
  | ax' e he =>
    obtain rfl := Set.mem_singleton_iff.1 he
    show Ideal.Quotient.mk E433I (E429ev (mkMul (mkMul E433x E433x) E433x)) =
      Ideal.Quotient.mk E433I (E429ev (mkMul E433y E433y))
    simp only [E429ev_mul, E433_ev_x, E433_ev_y]
    apply Ideal.Quotient.eq.2
    have key : (X 0 * X 0 * X 0 - X 1 * X 1 : MvPolynomial (Fin 2) ℤ) = X 0 ^ 3 - X 1 ^ 2 := by
      ring
    rw [key]
    exact Ideal.subset_span (Set.mem_singleton _)

/-- The class of a term. -/
def E433gI (t : E429T) : E433carrier :=
  Quotient.mk _ (fun _ y =>
    match y with
    | .zero => t
    | .succ z => nomatch z)

theorem E433_exists_gI (q : E433carrier) : ∃ t : E429T, q = E433gI t := by
  induction q using Quotient.inductionOn with
  | _ σ =>
    refine ⟨σ (s := PUnit.unit) .zero, ?_⟩
    show _ = Quotient.mk _ _
    congr 1
    funext s y
    cases y with
    | zero => rfl
    | succ z => exact nomatch z

theorem E433_gI_eq {t t' : E429T}
    (h : IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) t t') : E433gI t = E433gI t' :=
  Quotient.sound (fun s y => by cases y with | zero => exact h | succ z => exact nomatch z)

theorem E433_map2_gI (τ : Term ringSig [PUnit.unit, PUnit.unit] PUnit.unit) (a b : E429T) :
    IXE.map (CtxHom.single τ) (IXE.pair (E433gI a) (E433gI b)) =
      E433gI (τ.toI.subst (E429a2 a b)) := by
  refine Quotient.sound (fun s y => ?_)
  cases y with
  | zero =>
    refine ITerm.subst_congrX (E := ringEqs) τ.toI (fun s x => ?_)
    cases x with
    | zero => exact .refl _
    | succ x => cases x with
      | zero => exact .refl _
      | succ z => exact nomatch z
  | succ z => exact nomatch z

theorem E433_map1_gI (τ : Term ringSig [PUnit.unit] PUnit.unit) (a : E429T) :
    IXE.map (CtxHom.single τ) (E433gI a) = E433gI (τ.toI.subst (E429a1 a)) := by
  refine Quotient.sound (fun s y => ?_)
  cases y with
  | zero =>
    refine ITerm.subst_congrX (E := ringEqs) τ.toI (fun s x => ?_)
    cases x with
    | zero => exact .refl _
    | succ z => exact nomatch z
  | succ z => exact nomatch z

/-- `x + y` on carrier elements: the algebra action of `[a := v₀ + v₁]`. -/
noncomputable def E433addC (q q' : E433carrier) : E433carrier :=
  IXE.map (CtxHom.single (add v0 v1)) (IXE.pair q q')
noncomputable def E433mulC (q q' : E433carrier) : E433carrier :=
  IXE.map (CtxHom.single (mul v0 v1)) (IXE.pair q q')
noncomputable def E433negC (q : E433carrier) : E433carrier :=
  IXE.map (CtxHom.single (neg v0)) q
noncomputable def E433zeroC : E433carrier := E433gI mk0
noncomputable def E433oneC : E433carrier := E433gI mk1

theorem E433_addC_gI (a b : E429T) : E433addC (E433gI a) (E433gI b) = E433gI (mkAdd a b) := by
  unfold E433addC; rw [E433_map2_gI]; exact congrArg E433gI (E429_subst_add _ _ _)
theorem E433_mulC_gI (a b : E429T) : E433mulC (E433gI a) (E433gI b) = E433gI (mkMul a b) := by
  unfold E433mulC; rw [E433_map2_gI]; exact congrArg E433gI (E429_subst_mul _ _ _)
theorem E433_negC_gI (a : E429T) : E433negC (E433gI a) = E433gI (mkNeg a) := by
  unfold E433negC; rw [E433_map1_gI]; exact congrArg E433gI (E429_subst_neg _ _)
theorem E433_c0_gI (a : E429T) :
    IXE.map (CtxHom.single (c0 : Term ringSig [PUnit.unit] PUnit.unit)) (E433gI a) =
      E433zeroC := by
  rw [E433_map1_gI]; exact congrArg E433gI (E429_subst_c0 _)
theorem E433_c1_gI (a : E429T) :
    IXE.map (CtxHom.single (c1 : Term ringSig [PUnit.unit] PUnit.unit)) (E433gI a) =
      E433oneC := by
  rw [E433_map1_gI]; exact congrArg E433gI (E429_subst_c1 _)

theorem E433_L1 (a b c : E429T) :
    IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) (mkAdd (mkAdd a b) c) (mkAdd a (mkAdd b c)) :=
  IProvable.toX _ (E429_L1 a b c)
theorem E433_L2 (a : E429T) : IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) (mkAdd a mk0) a :=
  IProvable.toX _ (E429_L2 a)
theorem E433_L3 (a b : E429T) : IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) (mkAdd a b) (mkAdd b a) :=
  IProvable.toX _ (E429_L3 a b)
theorem E433_L4 (a : E429T) :
    IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) (mkAdd a (mkNeg a)) mk0 :=
  IProvable.toX _ (E429_L4 a)
theorem E433_L5 (a b c : E429T) :
    IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) (mkMul (mkMul a b) c) (mkMul a (mkMul b c)) :=
  IProvable.toX _ (E429_L5 a b c)
theorem E433_L6 (a : E429T) : IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) (mkMul a mk1) a :=
  IProvable.toX _ (E429_L6 a)
theorem E433_L7 (a b : E429T) : IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) (mkMul a b) (mkMul b a) :=
  IProvable.toX _ (E429_L7 a b)
theorem E433_L8 (a b c : E429T) :
    IProvX ringEqs ({E433e} : Set (IEqn E429Γ)) (mkMul a (mkAdd b c)) (mkAdd (mkMul a b) (mkMul a c)) :=
  IProvable.toX _ (E429_L8 a b c)

/-- The induced commutative ring structure on the carrier. -/
noncomputable def E433ring : CommRing E433carrier := by
  letI : Add E433carrier := ⟨E433addC⟩
  letI : Mul E433carrier := ⟨E433mulC⟩
  letI : Neg E433carrier := ⟨E433negC⟩
  letI : Zero E433carrier := ⟨E433zeroC⟩
  letI : One E433carrier := ⟨E433oneC⟩
  have h1 : ∀ a b c : E433carrier, a + b + c = a + (b + c) := fun a b c => by
    obtain ⟨a, rfl⟩ := E433_exists_gI a
    obtain ⟨b, rfl⟩ := E433_exists_gI b
    obtain ⟨c, rfl⟩ := E433_exists_gI c
    show E433addC (E433addC _ _) _ = E433addC _ (E433addC _ _)
    rw [E433_addC_gI, E433_addC_gI, E433_addC_gI, E433_addC_gI]
    exact E433_gI_eq (E433_L1 a b c)
  have h2 : ∀ a : E433carrier, a + 0 = a := fun a => by
    obtain ⟨a, rfl⟩ := E433_exists_gI a
    show E433addC _ E433zeroC = _
    unfold E433zeroC
    rw [E433_addC_gI]
    exact E433_gI_eq (E433_L2 a)
  have h3 : ∀ a b : E433carrier, a + b = b + a := fun a b => by
    obtain ⟨a, rfl⟩ := E433_exists_gI a
    obtain ⟨b, rfl⟩ := E433_exists_gI b
    show E433addC _ _ = E433addC _ _
    rw [E433_addC_gI, E433_addC_gI]
    exact E433_gI_eq (E433_L3 a b)
  have h4 : ∀ a : E433carrier, a + -a = 0 := fun a => by
    obtain ⟨a, rfl⟩ := E433_exists_gI a
    show E433addC _ (E433negC _) = E433zeroC
    unfold E433zeroC
    rw [E433_negC_gI, E433_addC_gI]
    exact E433_gI_eq (E433_L4 a)
  have h5 : ∀ a b c : E433carrier, a * b * c = a * (b * c) := fun a b c => by
    obtain ⟨a, rfl⟩ := E433_exists_gI a
    obtain ⟨b, rfl⟩ := E433_exists_gI b
    obtain ⟨c, rfl⟩ := E433_exists_gI c
    show E433mulC (E433mulC _ _) _ = E433mulC _ (E433mulC _ _)
    rw [E433_mulC_gI, E433_mulC_gI, E433_mulC_gI, E433_mulC_gI]
    exact E433_gI_eq (E433_L5 a b c)
  have h6 : ∀ a : E433carrier, a * 1 = a := fun a => by
    obtain ⟨a, rfl⟩ := E433_exists_gI a
    show E433mulC _ E433oneC = _
    unfold E433oneC
    rw [E433_mulC_gI]
    exact E433_gI_eq (E433_L6 a)
  have h7 : ∀ a b : E433carrier, a * b = b * a := fun a b => by
    obtain ⟨a, rfl⟩ := E433_exists_gI a
    obtain ⟨b, rfl⟩ := E433_exists_gI b
    show E433mulC _ _ = E433mulC _ _
    rw [E433_mulC_gI, E433_mulC_gI]
    exact E433_gI_eq (E433_L7 a b)
  have h8 : ∀ a b c : E433carrier, a * (b + c) = a * b + a * c := fun a b c => by
    obtain ⟨a, rfl⟩ := E433_exists_gI a
    obtain ⟨b, rfl⟩ := E433_exists_gI b
    obtain ⟨c, rfl⟩ := E433_exists_gI c
    show E433mulC _ (E433addC _ _) = E433addC (E433mulC _ _) (E433mulC _ _)
    rw [E433_addC_gI, E433_mulC_gI, E433_mulC_gI, E433_mulC_gI, E433_addC_gI]
    exact E433_gI_eq (E433_L8 a b c)
  exact CommRing.ofMinimalAxioms h1 (fun a => (h3 _ _).trans (h2 a))
    (fun a => (h3 _ _).trans (h4 a)) h5 h7 (fun a => (h7 _ _).trans (h6 a)) h8

theorem E433ring_induced : E433Induced E433ring := by
  refine ⟨fun q q' => rfl, fun q q' => rfl, fun q => rfl, fun q => ?_, fun q => ?_⟩
  · obtain ⟨a, rfl⟩ := E433_exists_gI q
    exact (E433_c0_gI a).symm
  · obtain ⟨a, rfl⟩ := E433_exists_gI q
    exact (E433_c1_gI a).symm

/-! #### The isomorphism with `ℤ[x,y]/(x³ − y²)` -/

/-- Evaluation of a class in the quotient `ℤ[x,y]/(x³ − y²)`. -/
noncomputable def E433Phi (q : E433carrier) : MvPolynomial (Fin 2) ℤ ⧸ E433I :=
  Quotient.lift (s := IXsetoid ringEqs E429Γ ({E433e} : Set (IEqn E429Γ)) [PUnit.unit])
    (fun σ : ICtxHom E429Γ [PUnit.unit] =>
      Ideal.Quotient.mk E433I (E429ev (σ (s := PUnit.unit) Var.zero)))
    (fun _ _ hab => E433_sound (hab Var.zero))
    (q : IXE ringEqs E429Γ ({E433e} : Set (IEqn E429Γ)) [PUnit.unit])

theorem E433Phi_gI (t : E429T) : E433Phi (E433gI t) = Ideal.Quotient.mk E433I (E429ev t) := rfl

theorem E433Phi_gen (i : Fin 2) : E433Phi (E433gen i) = Ideal.Quotient.mk E433I (X i) := rfl

section psi0
variable [inst : CommRing E433carrier]

/-- The polynomial-level inverse `ℤ[x,y] → κ[Γ]/{e}`, sending `x, y` to the generators. -/
noncomputable def E433psi0 : MvPolynomial (Fin 2) ℤ →+* E433carrier :=
  MvPolynomial.eval₂Hom (Int.castRingHom E433carrier) E433gen

theorem E433psi0_X (i : Fin 2) : E433psi0 (X i) = E433gen i := by
  simp [E433psi0]

end psi0

section generic
variable [inst : CommRing E433carrier] (h : E433Induced inst)
include h

theorem E433_hadd (a b : E429T) : E433gI a + E433gI b = E433gI (mkAdd a b) :=
  (h.1 _ _).trans (E433_addC_gI a b)
theorem E433_hmul (a b : E429T) : E433gI a * E433gI b = E433gI (mkMul a b) :=
  (h.2.1 _ _).trans (E433_mulC_gI a b)
theorem E433_hneg (a : E429T) : - E433gI a = E433gI (mkNeg a) :=
  (h.2.2.1 _).trans (E433_negC_gI a)
theorem E433_hzero : (0 : E433carrier) = E433gI mk0 :=
  (h.2.2.2.1 (E433gI mk0)).trans (E433_c0_gI _)
theorem E433_hone : (1 : E433carrier) = E433gI mk1 :=
  (h.2.2.2.2 (E433gI mk0)).trans (E433_c1_gI _)

/-- `Phi` is a ring homomorphism `κ[Γ]/{e} → ℤ[x,y]/(x³ − y²)`. -/
noncomputable def E433PhiHom : E433carrier →+* MvPolynomial (Fin 2) ℤ ⧸ E433I where
  toFun := E433Phi
  map_one' := by
    rw [E433_hone h]
    show Ideal.Quotient.mk E433I (E429ev mk1) = 1
    rw [E429ev_mk1, map_one]
  map_zero' := by
    rw [E433_hzero h]
    show Ideal.Quotient.mk E433I (E429ev mk0) = 0
    rw [E429ev_mk0, map_zero]
  map_add' := fun q q' => by
    obtain ⟨a, rfl⟩ := E433_exists_gI q
    obtain ⟨b, rfl⟩ := E433_exists_gI q'
    rw [E433_hadd h]
    show Ideal.Quotient.mk E433I (E429ev (mkAdd a b)) = _
    rw [E429ev_add, map_add]
    rfl
  map_mul' := fun q q' => by
    obtain ⟨a, rfl⟩ := E433_exists_gI q
    obtain ⟨b, rfl⟩ := E433_exists_gI q'
    rw [E433_hmul h]
    show Ideal.Quotient.mk E433I (E429ev (mkMul a b)) = _
    rw [E429ev_mul, map_mul]
    rfl

theorem E433_gen_rel : E433psi0 ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 3 - X 1 ^ 2) = 0 := by
  rw [map_sub, map_pow, map_pow, E433psi0_X, E433psi0_X, sub_eq_zero]
  have hx : E433gen 0 = E433gI E433x := rfl
  have hy : E433gen 1 = E433gI E433y := rfl
  have e3 : E433gen 0 ^ 3 = E433gen 0 * E433gen 0 * E433gen 0 := by ring
  have e2 : E433gen 1 ^ 2 = E433gen 1 * E433gen 1 := by ring
  rw [e3, e2, hx, hy, E433_hmul h, E433_hmul h, E433_hmul h]
  exact E433_gI_eq (IProvX.ax' E433e (Set.mem_singleton _))

theorem E433_rel (a : MvPolynomial (Fin 2) ℤ) (ha : a ∈ E433I) : E433psi0 a = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [map_mul, E433_gen_rel h, mul_zero]

/-- The inverse ring map `ℤ[x,y]/(x³ − y²) → κ[Γ]/{e}`. -/
noncomputable def E433Psi : MvPolynomial (Fin 2) ℤ ⧸ E433I →+* E433carrier :=
  Ideal.Quotient.lift E433I E433psi0 (fun a ha => E433_rel h a ha)

theorem E433Psi_mk (p : MvPolynomial (Fin 2) ℤ) :
    E433Psi h (Ideal.Quotient.mk E433I p) = E433psi0 p :=
  Ideal.Quotient.lift_mk _ _ _

theorem E433psi0_ev' : ∀ {s : ringSig.Srt} (t : ITerm (S := ringSig) E429Γ s) (e : s = PUnit.unit),
    E433psi0 (E429ev t) = E433gI (E429cast e t) := by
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
    · refine (congrArg (fun t => E433psi0 (E429ev t)) (E429_app_zero a)).trans ?_
      refine Eq.trans ?_ (congrArg E433gI (E429_app_zero a).symm)
      show E433psi0 0 = _
      rw [map_zero, E433_hzero h]
    · refine (congrArg (fun t => E433psi0 (E429ev t)) (E429_app_one a)).trans ?_
      refine Eq.trans ?_ (congrArg E433gI (E429_app_one a).symm)
      show E433psi0 1 = _
      rw [map_one, E433_hone h]
    · refine (congrArg (fun t => E433psi0 (E429ev t)) (E429_app_neg a)).trans ?_
      refine Eq.trans ?_ (congrArg E433gI (E429_app_neg a).symm)
      show E433psi0 (- E429ev (a (s := PUnit.unit) .zero)) = _
      rw [map_neg, ih (s := PUnit.unit) .zero rfl, E433_hneg h]
      rfl
    · refine (congrArg (fun t => E433psi0 (E429ev t)) (E429_app_add a)).trans ?_
      refine Eq.trans ?_ (congrArg E433gI (E429_app_add a).symm)
      show E433psi0 (E429ev (a (s := PUnit.unit) .zero) + E429ev (a (s := PUnit.unit) (.succ .zero))) = _
      rw [map_add, ih (s := PUnit.unit) .zero rfl, ih (s := PUnit.unit) (.succ .zero) rfl,
        E433_hadd h]
      rfl
    · refine (congrArg (fun t => E433psi0 (E429ev t)) (E429_app_mul a)).trans ?_
      refine Eq.trans ?_ (congrArg E433gI (E429_app_mul a).symm)
      show E433psi0 (E429ev (a (s := PUnit.unit) .zero) * E429ev (a (s := PUnit.unit) (.succ .zero))) = _
      rw [map_mul, ih (s := PUnit.unit) .zero rfl, ih (s := PUnit.unit) (.succ .zero) rfl,
        E433_hmul h]
      rfl

theorem E433psi0_ev (t : E429T) : E433psi0 (E429ev t) = E433gI t :=
  E433psi0_ev' h t rfl

/-- `ℤ[x,y] → κ[Γ]/{e} → ℤ[x,y]/(x³ − y²)` is the canonical projection. -/
theorem E433_Phi_psi0 : (E433PhiHom h).comp E433psi0 = Ideal.Quotient.mk E433I := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [E433psi0, E433PhiHom]
  · show E433Phi (E433psi0 (X i)) = _
    rw [E433psi0_X]
    rfl

theorem E433_PhiPsi : (E433PhiHom h).comp (E433Psi h) = RingHom.id _ := by
  refine Ideal.Quotient.ringHom_ext ?_
  have hPsi : (E433Psi h).comp (Ideal.Quotient.mk E433I) = E433psi0 :=
    RingHom.ext fun p => E433Psi_mk h p
  rw [RingHom.comp_assoc, hPsi, E433_Phi_psi0 h, RingHom.id_comp]

theorem E433_PsiPhi (q : E433carrier) : E433Psi h (E433PhiHom h q) = q := by
  obtain ⟨t, rfl⟩ := E433_exists_gI q
  show E433Psi h (Ideal.Quotient.mk E433I (E429ev t)) = E433gI t
  rw [E433Psi_mk]
  exact E433psi0_ev h t

/-- The ring isomorphism `κ[x,y:Int]/{e} ≃+* ℤ[x,y]/(x³ − y²)`. -/
noncomputable def E433Equiv : E433carrier ≃+* MvPolynomial (Fin 2) ℤ ⧸ E433I :=
  RingEquiv.ofRingHom (E433PhiHom h) (E433Psi h)
    (E433_PhiPsi h)
    (RingHom.ext fun q => E433_PsiPhi h q)

end generic

/-- The induced commutative-ring structure exists (`κ[Γ]/{e}` is a commutative ring). -/
theorem E4_33_induced_exists : ∃ inst : CommRing E433carrier, E433Induced inst :=
  ⟨E433ring, E433ring_induced⟩

/-- **Example 4.33.** `κ[x, y : Int]/{x³ = y²}` (with its induced ring structure) is
`ℤ[x, y]/(x³ − y²)`, by an iso sending the generators `x, y` to the classes of `X 0, X 1`. -/
theorem E4_33_ringEquiv [inst : CommRing E433carrier] (h : E433Induced inst) :
    ∃ e : E433carrier ≃+* (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℤ) ^ 3 - X 1 ^ 2}),
      ∀ i, e (E433gen i) = Ideal.Quotient.mk _ (X i) := by
  exact ⟨E433Equiv h, fun i => rfl⟩

end AlgDB.Paper.E433
