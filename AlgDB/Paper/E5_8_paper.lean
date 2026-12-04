import AlgDB.Pres.Twin

/-!
# Example 5.8 on the paper's presentation `E58` (Fig. 3)

Paper, Example 5.8, paraphrased: in context e : Emp, the terms e.mgr.wrk.sec.mgr.wrk and e.wrk are identified, giving e : Emp ⊢ (e.mgr.wrk.sec.mgr.wrk ≈ e.wrk) : Dept; and d : Dept ⊢ eq(d.name, Admin) is equivalent to d : Dept ⊢ (d.sec.sal ≤ d.sec.mgr.sal) ∧ eq(d.name, Admin) : Bool.
(`ref/paper.txt`, lines 2601-2612)

Lives in its own file because `AlgDB.Pres.Twin` (which defines `E58`) imports `AlgDB.Paper.E5_8`.
-/

namespace AlgDB.Paper.E5_8_paper

open AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.TypeSide

/-- The context `d : Dept` over `Ξ̃`. -/
abbrev dCtx : Ctx sig58.tilde := [.inl Ent58.dept]

/-- `d.name` -/
def dName : Term sig58.tilde dCtx (.inr TSort.str) :=
  Term.app (S := sig58.tilde) (.inr (.inl Att58.name)) (Term.args1 (Term.var Var.zero))

/-- `eq(d.name, adm)` -/
def eqName (adm : Term sig58.tilde dCtx (.inr TSort.str)) : Term sig58.tilde dCtx (.inr TSort.bool) :=
  Term.app (S := sig58.tilde) (.inr (.inr TSym.eq)) (Term.args2 dName adm)

/-- `d.sec.sal` and `d.sec.mgr.sal` -/
def secSal : Term sig58.tilde dCtx (.inr TSort.int) :=
  Term.app (S := sig58.tilde) (.inr (.inl Att58.sal)) (Term.args1
    (Term.app (S := sig58.tilde) (.inl ⟨.dept, .emp, Edge58.sec⟩) (Term.args1 (Term.var Var.zero))))

def secMgrSal : Term sig58.tilde dCtx (.inr TSort.int) :=
  Term.app (S := sig58.tilde) (.inr (.inl Att58.sal)) (Term.args1
    (Term.app (S := sig58.tilde) (.inl ⟨.emp, .emp, Edge58.mgr⟩) (Term.args1
      (Term.app (S := sig58.tilde) (.inl ⟨.dept, .emp, Edge58.sec⟩) (Term.args1 (Term.var Var.zero))))))

/-- `(d.sec.sal ≤ d.sec.mgr.sal) ∧ eq(d.name, adm)` -/
def obsRhs (adm : Term sig58.tilde dCtx (.inr TSort.str)) : Term sig58.tilde dCtx (.inr TSort.bool) :=
  Term.app (S := sig58.tilde) (.inr (.inr TSym.and)) (Term.args2
    (Term.app (S := sig58.tilde) (.inr (.inr TSym.le)) (Term.args2 secSal secMgrSal)) (eqName adm))

/-- **Example 5.8** (lines 2601-2606): `e : Emp ⊢ e.mgr.wrk.sec.mgr.wrk ≈ e.wrk`, derivable from `E_e`
of Fig. 3 alone (diagrammatic order: `mgr` applied first). -/
theorem E5_8_path_paper :
    Provable Ee
      (fk Edge58.wrk (fk Edge58.mgr (fk Edge58.sec (fk Edge58.wrk (fk Edge58.mgr
        (Term.var Var.zero : Term G [Ent58.emp] Ent58.emp))))))
      (fk Edge58.wrk (Term.var Var.zero : Term G [Ent58.emp] Ent58.emp)) := by
  open E58Twin in
  exact ((ax2 _).trans (ax3 _)).trans (ax2 _)


abbrev FF : Set (Equation E58.sig) := SchemaPres.Etot TypeEqs_strict_paper E58

/-- A type equation, instantiated at terms of `Υ̃`. -/
theorem instT (e : Equation TypeSig) (he : e ∈ TypeEqs_strict_paper)
    (σ : CtxHom (S := sig58.tilde) dCtx (e.ctx.map Sum.inr)) :
    Provable FF ((embS sig58 e.lhs).subst σ) ((embS sig58 e.rhs).subst σ) := by
  have h := Provable.subst (Provable.translateV
    (ProfPresentation.inclSig_resp TypeEqs_strict_paper E58.prof) (Provable.ax e he)) σ
  rwa [translateV_inclSig, translateV_inclSig] at h

abbrev topT : Term sig58.tilde dCtx (.inr TSort.bool) :=
  Term.app (S := sig58.tilde) (.inr (.inr TSym.top)) Term.args0
abbrev andT (a b : Term sig58.tilde dCtx (.inr TSort.bool)) : Term sig58.tilde dCtx (.inr TSort.bool) :=
  Term.app (S := sig58.tilde) (.inr (.inr TSym.and)) (Term.args2 a b)

theorem and_top (B : Term sig58.tilde dCtx (.inr TSort.bool)) : Provable FF (andT B topT) B := by
  have h := instT (eqn [.bool] .bool (and v0 top) v0) (Or.inl ⟨by simp [TypeEqs, boolEqs], by
      simp only [Set.mem_singleton_iff, cancelAx, eqn]; intro h; cases h⟩)
    (CtxHom.single B)
  have e1 : (embS sig58 (eqn [.bool] .bool (and v0 top) v0).lhs).subst (CtxHom.single B) = andT B topT := by
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ y => cases y with
      | zero =>
        show Term.app _ _ = Term.app _ _
        congr 1
        funext s x
        exact nomatch x
      | succ z => cases z
  rw [e1] at h
  exact h

/-- the two-variable substitution -/
def sub2 (A B : Term sig58.tilde dCtx (.inr TSort.bool)) :
    CtxHom (S := sig58.tilde) dCtx [.inr TSort.bool, .inr TSort.bool] := Term.args2 A B

theorem andComm (A B : Term sig58.tilde dCtx (.inr TSort.bool)) :
    Provable FF (andT A B) (andT B A) := by
  have h := instT (eqn [.bool, .bool] .bool (and v0 v1) (and v1 v0)) (Or.inl ⟨by simp [TypeEqs, boolEqs], by
      simp only [Set.mem_singleton_iff, cancelAx, eqn]; intro h; cases h⟩)
    (sub2 A B)
  have e1 : (embS sig58 (eqn [.bool, .bool] .bool (and v0 v1) (and v1 v0)).lhs).subst (sub2 A B) = andT A B := by
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ y => cases y with
      | zero => rfl
      | succ z => cases z
  have e2 : (embS sig58 (eqn [.bool, .bool] .bool (and v0 v1) (and v1 v0)).rhs).subst (sub2 A B) = andT B A := by
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ y => cases y with
      | zero => rfl
      | succ z => cases z
  rw [e1, e2] at h
  exact h

theorem and_congr {A A' B B' : Term sig58.tilde dCtx (.inr TSort.bool)}
    (h1 : Provable FF A A') (h2 : Provable FF B B') : Provable FF (andT A B) (andT A' B') := by
  refine Provable.congr _ fun s x => ?_
  cases x with
  | zero => exact h1
  | succ y => cases y with
    | zero => exact h2
    | succ z => cases z

theorem obs_top : Provable FF (Term.app (S := sig58.tilde) (.inr (.inr TSym.le)) (Term.args2 secSal secMgrSal)) topT := by
  let σ : CtxHom (S := sig58.tilde) dCtx [Sum.inl Ent58.emp] :=
    CtxHom.single (Term.app (S := sig58.tilde) (.inl ⟨.dept, .emp, Edge58.sec⟩) (Term.args1 (Term.var Var.zero)))
  have h : Provable FF (obsEq.lhs.subst σ) (obsEq.rhs.subst σ) := .subst (.ax obsEq (Or.inr rfl)) σ
  have e2 : obsEq.rhs.subst σ = topT := by
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    exact nomatch x
  have e1 : obsEq.lhs.subst σ = Term.app (S := sig58.tilde) (.inr (.inr TSym.le)) (Term.args2 secSal secMgrSal) := by
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero =>
      show Term.app _ _ = Term.app _ _
      congr 1
      funext s x
      cases x with
      | zero => rfl
      | succ y => cases y
    | succ y => cases y with
      | zero =>
        show Term.app _ _ = Term.app _ _
        congr 1
        funext s x
        cases x with
        | zero =>
          show Term.app _ _ = Term.app _ _
          congr 1
          funext s x
          cases x with
          | zero => rfl
          | succ y => cases y
        | succ y => cases y
      | succ z => cases z
  rw [e1, e2] at h
  exact h

/-- **Example 5.8** (lines 2613-2620): in `S_o(Dept, Bool)`, `d ⊢ eq(d.name, Admin)` equals
`d ⊢ (d.sec.sal ≤ d.sec.mgr.sal) ∧ eq(d.name, Admin)`. `adm` is the string term `Admin` in
context `d : Dept`. The erratum-corrected typeside `TypeEqs_strict_paper` supplies `x ∧ ⊤ = x`, commutativity of `∧` (Fig. 2). -/
theorem E5_8_obs_paper (adm : Term sig58.tilde dCtx (.inr TSort.str)) :
    Provable (SchemaPres.Etot TypeEqs_strict_paper E58)
      (eqName adm) (obsRhs adm) := by
  have h1 : Provable FF (andT topT (eqName adm)) (eqName adm) :=
    (andComm _ _).trans (and_top _)
  exact (and_congr obs_top (Provable.refl _)).trans h1 |>.symm

end AlgDB.Paper.E5_8_paper
