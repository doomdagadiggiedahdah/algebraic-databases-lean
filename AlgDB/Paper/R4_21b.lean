import AlgDB.Paper.D4_20

/-!
# Remark 4.21, second half (`Cxt : APr → ATh` is fully faithful): statement false as printed

Paper, Remark 4.21, l.2121-2122 (summary). The paper claims Cxt : APr → ATh is fully faithful
and so an equivalence. (`ref/paper.txt`, lines 2121-2122)

This is false as stated (paper Erratum B.1, worked as B.2): `Cxt` is not faithful. The unary
Warmup version is already proved (`AlgDB.Warmup.ErrataB2.cxt_not_faithful`). Here the same
counterexample is stated on the multisorted syntax and `cxtMap` of D4.20:
`P = (f : p → p; ∅)`, `Q = (g : q → q; g(x) = x)`, `F = (f ↦ g(x))`, `G = (f ↦ x)`.
-/

namespace AlgDB.Syntax

open CategoryTheory

namespace R4_21b

/-- One sort, one unary symbol. -/
def sig1 : Signature.{0} where
  Srt := Unit
  Sym := Unit
  dom _ := [()]
  cod _ := ()

/-- `x ⊢ g(x) = x`. -/
def eqnId : Equation sig1 :=
  ⟨[()], (), Term.app (S := sig1) () (fun _ x => .var x), .var .zero⟩

/-- `P = (f : p → p; ∅)`. -/
def P : APr.{0} := ⟨sig1, ∅⟩

/-- `Q = (g : q → q; g(x) = x)`. -/
def Q : APr.{0} := ⟨sig1, {eqnId}⟩

/-- `F : f ↦ g(x)`. -/
def F : P ⟶ Q :=
  ⟨⟨id, fun _ => Term.app (S := sig1) () (fun _ x => .var x)⟩, fun _ h => False.elim h⟩

/-- `G : f ↦ x`. -/
def G : P ⟶ Q :=
  ⟨⟨id, fun _ => .var .zero⟩, fun _ h => False.elim h⟩

theorem F_ne_G : F ≠ G := by
  intro h
  have h2 : (Term.app (S := sig1) () (fun _ x => Term.var x) : Term sig1 [()] ())
      = Term.var .zero := by
    have h1 : F.toKHom.onSym () = G.toKHom.onSym () := by rw [h]
    exact h1
  cases h2

/-- `g(T₁, …)` is provably equal to the single argument `T zero` (`g(x) = x`). -/
theorem app_unary_prov {Δ : Ctx sig1} (T : ∀ ⦃s : Unit⦄, Var [()] s → Term sig1 Δ ()) :
    Provable ({eqnId} : Set (Equation sig1)) (Term.app (S := sig1) () (fun _ x => T x)) (T .zero) :=
  Provable.subst (Provable.ax eqnId (Set.mem_singleton _)) T

/-- Under `F` and `G`, a term translates to something `≈_{g(x)=x}` the translation under `G`. -/
theorem key {Γ : Ctx sig1} {s : sig1.Srt} (t : Term sig1 Γ s) :
    Provable ({eqnId} : Set (Equation sig1)) (t.translateV F.toKHom) (t.translateV G.toKHom) := by
  induction t with
  | var _ => exact Provable.refl _
  | app f a ih =>
    have hL : (Term.app f a).translateV F.toKHom =
        Term.app (S := sig1) () (fun _ x => (a x).translateV F.toKHom) := by
      show Term.app (S := sig1) () (fun _ x => (Term.var x).subst _) = _
      congr 1
      funext s x
      cases x with
      | zero => rfl
      | succ z => nomatch z
    rw [hL]
    exact Provable.trans (app_unary_prov (fun _ y => (a y).translateV F.toKHom)) (ih .zero)

/-- Pointwise `≈`-relatedness lifts through `ofMap` on the list of unary variables. -/
theorem ofMap_prov {Δ : Ctx sig1} : (l : List Unit) →
    (h1 h2 : ∀ ⦃s : Unit⦄, Var l s → Term sig1 Δ ()) →
    (hyp : ∀ ⦃s : Unit⦄ (y : Var l s), Provable ({eqnId} : Set (Equation sig1)) (h1 y) (h2 y)) →
    ∀ ⦃s : Unit⦄ (x : Var (l.map _root_.id) s),
      Provable ({eqnId} : Set (Equation sig1))
        (CtxHom.ofMap (T := sig1) (Δ := Δ) _root_.id l h1 x)
        (CtxHom.ofMap (T := sig1) (Δ := Δ) _root_.id l h2 x)
  | [], _, _, _ => fun _ x => nomatch x
  | _ :: l, h1, h2, hyp => fun _ x => match x with
    | .zero => hyp .zero
    | .succ y => ofMap_prov l (fun _ z => h1 z.succ) (fun _ z => h2 z.succ)
        (fun _ z => hyp z.succ) y

theorem quot_eq : Cxt.mapK F.toKHom ⋙ Quotient.functor (homRel Q.eqns) =
    Cxt.mapK G.toKHom ⋙ Quotient.functor (homRel Q.eqns) := by
  apply CategoryTheory.Functor.ext
  · intro X Y f
    simp only [Functor.comp_map, eqToHom_refl]
    erw [Category.id_comp, Category.comp_id]
    refine (Quotient.functor_map_eq_iff _ _ _).2 ?_
    intro s x
    exact ofMap_prov _ (fun _ y => (f y).translateV F.toKHom)
      (fun _ y => (f y).translateV G.toKHom) (fun _ y => key (f y)) x
  · intro X
    rfl

theorem cxtMap_F_eq_G : cxtMap F = cxtMap G := by
  unfold cxtMap CxtE.mapK
  congr 1
  exact quot_eq

end R4_21b

/-- **Remark 4.21 (second half) is false**: `Cxt : APr → ATh` is not faithful
(paper Erratum B.1/B.2). -/
theorem R4_21b_false : ¬ ∀ ⦃P Q : APr.{0}⦄ (F G : P ⟶ Q), cxtMap F = cxtMap G → F = G :=
  fun h => R4_21b.F_ne_G (h R4_21b.F R4_21b.G R4_21b.cxtMap_F_eq_G)

end AlgDB.Syntax
