import AlgDB.Paper.Fig5_paper

/-!
# Literal tables for Example 6.16 / Figure 5, Example 6.17 and Example 6.18

Paper, Example 6.16 and Figure 5 (`ref/paper.txt` lines ~3094-3180): the presented instance
`I = <e : Emp, d : Dept> / E_I`; Example 6.17 (lines ~3186-3201): the three transforms `I -> J`;
Example 6.18 (lines ~3202-3222): transforms between `I'` and `I`.

Everything is stated about the real presented instances `I58`, `I'58` and the real instance
`J58` of `AlgDB.Paper.E6_17_paper`.  The row names below are the printed ones (in the printed
order of Fig. 5), written as constructor names such as `«e.wrk.sec»`.

* Fig. 5: the carriers of `I(Emp)`, `I(Dept)` are in bijection with the literal row types
  `EmpRow`, `DeptRow`; each foreign-key column is the literal function written below, and each
  attribute cell is the evaluation of the printed term.
* Ex. 6.17: the transforms `I -> J` are in bijection with the three listed pairs.
* Ex. 6.18: the model gives ONE transform `I' -> I` (the paper prints two); see `Ex618_*`.
-/

namespace AlgDB.Tables.I

open AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.AlgPresentation AlgDB.Paper.E6_17_paper
open CategoryTheory

/-! ## Figure 5: the rows -/

/-- The six rows of the `Emp` table, in the printed order. -/
inductive EmpRow
  | «e» | «e.mgr» | «d.sec» | «d.sec.mgr» | «e.wrk.sec» | «e.wrk.sec.mgr»
  deriving DecidableEq

/-- The two rows of the `Dept` table, in the printed order. -/
inductive DeptRow
  | «d» | «e.wrk»
  deriving DecidableEq

instance : Fintype EmpRow :=
  ⟨{.«e», .«e.mgr», .«d.sec», .«d.sec.mgr», .«e.wrk.sec», .«e.wrk.sec.mgr»}, fun x => by cases x <;> decide⟩
instance : Fintype DeptRow := ⟨{.«d», .«e.wrk»}, fun x => by cases x <;> decide⟩

/-! ### The printed foreign-key columns -/

/-- Column `wrk` of table `Emp`, row by row. -/
def wrkCol : EmpRow → DeptRow
  | .«e» => .«e.wrk»
  | .«e.mgr» => .«e.wrk»
  | .«d.sec» => .«d»              -- printed `d.sec.wrk = d`
  | .«d.sec.mgr» => .«d»
  | .«e.wrk.sec» => .«e.wrk»
  | .«e.wrk.sec.mgr» => .«e.wrk»

/-- Column `mgr` of table `Emp`, row by row. -/
def mgrCol : EmpRow → EmpRow
  | .«e» => .«e.mgr»
  | .«e.mgr» => .«e.mgr»
  | .«d.sec» => .«d.sec.mgr»
  | .«d.sec.mgr» => .«d.sec.mgr»
  | .«e.wrk.sec» => .«e.wrk.sec.mgr»
  | .«e.wrk.sec.mgr» => .«e.wrk.sec.mgr»

/-- Column `sec` of table `Dept`, row by row. -/
def secCol : DeptRow → EmpRow
  | .«d» => .«d.sec»
  | .«e.wrk» => .«e.wrk.sec»

/-! ### The printed labels, as ground terms over `Σ + Γ_I` -/

/-- The generator `d` as a ground term. -/
noncomputable def termD : Term (SigC presI) [] (.inl Ent58.dept) :=
  cst (s := .inl Ent58.dept) (Var.succ Var.zero : Var presI.ctx _)

/-- The label printed in the first column of table `Emp`, as a term. -/
noncomputable def termE : EmpRow → Term (SigC presI) [] (.inl Ent58.emp)
  | .«e» => cE
  | .«e.mgr» => fkC Edge58.mgr cE
  | .«d.sec» => fkC Edge58.sec termD
  | .«d.sec.mgr» => fkC Edge58.mgr (fkC Edge58.sec termD)
  | .«e.wrk.sec» => fkC Edge58.sec (fkC Edge58.wrk cE)
  | .«e.wrk.sec.mgr» => fkC Edge58.mgr (fkC Edge58.sec (fkC Edge58.wrk cE))

/-- The label printed in the first column of table `Dept`, as a term. -/
noncomputable def termDept : DeptRow → Term (SigC presI) [] (.inl Ent58.dept)
  | .«d» => termD
  | .«e.wrk» => fkC Edge58.wrk cE

/-! ### The bijections from the literal row types to the carriers of `I` -/

/-- Position of a printed `Emp` row in the `Fin 6` indexing of `Fig5_paper`. -/
def idxE : EmpRow → Fin 6
  | .«e» => 0 | .«e.mgr» => 1 | .«d.sec» => 4 | .«d.sec.mgr» => 5
  | .«e.wrk.sec» => 2 | .«e.wrk.sec.mgr» => 3

/-- Position of a printed `Dept` row in the `Fin 2` indexing of `Fig5_paper`. -/
def idxD : DeptRow → Fin 2
  | .«e.wrk» => 0 | .«d» => 1

theorem idxE_bij : Function.Bijective idxE := ⟨by decide, by decide⟩
theorem idxD_bij : Function.Bijective idxD := ⟨by decide, by decide⟩

/-- Row `r` of the `Emp` table, as an element of `I(Emp)`. -/
noncomputable def rowE : EmpRow ≃ F5Emp :=
  Equiv.ofBijective (fun r => F5_empRow (idxE r)) (Fig5_emp_bijective.comp idxE_bij)

/-- Row `r` of the `Dept` table, as an element of `I(Dept)`. -/
noncomputable def rowD : DeptRow ≃ F5Dept :=
  Equiv.ofBijective (fun r => F5_deptRow (idxD r)) (Fig5_dept_bijective.comp idxD_bij)

theorem rowE_apply (r : EmpRow) : rowE r = F5_empRow (idxE r) := rfl
theorem rowD_apply (r : DeptRow) : rowD r = F5_deptRow (idxD r) := rfl

/-- **Example 6.16 / Figure 5, the whole table.**  `rowE`, `rowD` identify the printed rows with
the elements of `I(Emp)`, `I(Dept)` (so the row sets are exactly the printed ones, with no
repetition); every row is the class of its printed term; and each printed column holds:
`wrk`, `mgr` (on `Emp`) and `sec` (on `Dept`) are the literal functions `wrkCol`, `mgrCol`,
`secCol`; the `last` and `sal` cells of row `x` are `x.last` and `x.sal`; the `name` cell is
`Admin` on row `e.wrk` and `d.name` on row `d`.  The figure's "..." cells are completed by the
same pattern. -/
theorem Fig5_table :
    (∀ r, rowE r = elt presI (termE r)) ∧
    (∀ r, rowD r = elt presI (termDept r)) ∧
    (∀ r, wrkM presI (rowE r) = rowD (wrkCol r)) ∧
    (∀ r, mgrM presI (rowE r) = rowE (mgrCol r)) ∧
    (∀ r, secM presI (rowD r) = rowE (secCol r)) ∧
    (∀ r, F5_att Att58.last (rowE r) = elt presI (attC' Att58.last (termE r))) ∧
    (∀ r, F5_att Att58.sal (rowE r) = elt presI (attC' Att58.sal (termE r))) ∧
    F5_att Att58.name (rowD .«e.wrk») = F5_admin ∧
    F5_att Att58.name (rowD .«d») = elt presI (attC' Att58.name termD) := by
  have hE : ∀ r, rowE r = elt presI (termE r) := fun r => by
    rw [rowE_apply]; cases r <;> exact F5_empRow_term _
  have hD : ∀ r, rowD r = elt presI (termDept r) := fun r => by
    rw [rowD_apply]; cases r <;> exact F5_deptRow_term _
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := Fig5_emp_wrk
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := Fig5_emp_mgr
  obtain ⟨n0, n1, s0, s1⟩ := Fig5_dept_cells
  refine ⟨hE, hD, ?_, ?_, ?_, ?_, ?_, n0, n1⟩
  · intro r; cases r
    exacts [w0, w1, w4, w5, w2, w3]
  · intro r; cases r
    exacts [m0, m1, m4, m5, m2, m3]
  · intro r; cases r
    exacts [s1, s0]
  · intro r; rw [hE]; exact (F5_att_elt _ _)
  · intro r; rw [hE]; exact (F5_att_elt _ _)

/-! ## Example 6.17: the transforms `I -> J` -/

/-- The seven rows of `J(Emp)` (Example 6.3), in order. -/
inductive JEmp | e1 | e2 | e3 | e4 | e5 | e6 | e7
  deriving DecidableEq

/-- The three rows of `J(Dept)` (Example 6.3), in order. -/
inductive JDept | d1 | d2 | d3
  deriving DecidableEq

instance : Fintype JEmp := ⟨{.e1, .e2, .e3, .e4, .e5, .e6, .e7}, fun x => by cases x <;> decide⟩
instance : Fintype JDept := ⟨{.d1, .d2, .d3}, fun x => by cases x <;> decide⟩

/-- Row names of `J(Emp)` as positions `0..6`. -/
def JEmp.toFin : JEmp → Fin 7
  | .e1 => 0 | .e2 => 1 | .e3 => 2 | .e4 => 3 | .e5 => 4 | .e6 => 5 | .e7 => 6

/-- Row names of `J(Dept)` as positions `0..2`. -/
def JDept.toFin : JDept → Fin 3
  | .d1 => 0 | .d2 => 1 | .d3 => 2

/-- The literal row types are the carriers of `J`. -/
noncomputable def JEmp.equiv : JEmp ≃ Fin 7 := Equiv.ofBijective JEmp.toFin ⟨by decide, by decide⟩

/-- Row `i` of `J(Dept)`. -/
noncomputable def JDept.equiv : JDept ≃ Fin 3 := Equiv.ofBijective JDept.toFin ⟨by decide, by decide⟩

@[simp] theorem JEmp.equiv_apply (a : JEmp) : JEmp.equiv a = a.toFin := rfl
@[simp] theorem JDept.equiv_apply (a : JDept) : JDept.equiv a = a.toFin := rfl

/-- A transform `I -> J` is determined by where it sends the generators `e` and `d`; this is that
pair, written with the printed names of the rows of `J`. -/
noncomputable def genPair (f : I58 ⟶ J58) : JEmp × JDept :=
  (JEmp.equiv.symm (J58_emp (f.hom.app _ F5_e)), JDept.equiv.symm (J58_dept (f.hom.app _ F5_d)))

theorem genPair_eq_iff (f : I58 ⟶ J58) (p : JEmp × JDept) :
    genPair f = p ↔ evalGen f = (JEmp.equiv p.1, JDept.equiv p.2) := by
  obtain ⟨a, b⟩ := p
  simp only [genPair, evalGen, Prod.mk.injEq, Equiv.symm_apply_eq]
  exact Iff.rfl

/-- **Example 6.17.**  Among the `21 = 7 · 3` pairs `(ε, δ)`, the pair is the image of a transform
`I -> J` exactly when it is one of `(e6, d1)`, `(e2, d1)`, `(e6, d2)`; and distinct transforms
have distinct pairs, so there are exactly three transforms.  In particular `(e7, d1)` is not
realised. -/
theorem Ex617_table :
    Nat.card (JEmp × JDept) = 21 ∧
    Function.Injective genPair ∧
    (∀ p : JEmp × JDept, (∃ f : I58 ⟶ J58, genPair f = p) ↔
      (p = (.e6, .d1) ∨ p = (.e2, .d1) ∨ p = (.e6, .d2))) ∧
    Nat.card (I58 ⟶ J58) = 3 := by
  refine ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_prod]; decide, ?_, ?_, E6_17_paper_card⟩
  · intro f g h
    refine E6_17_paper_inj ?_
    rw [(genPair_eq_iff f _).1 h, (genPair_eq_iff g _).1 rfl]
  · intro p
    simp only [genPair_eq_iff]
    constructor
    · rintro ⟨f, hf⟩
      have h : evalGen f ∈ Set.range evalGen := ⟨f, rfl⟩
      rw [E6_17_paper_range] at h
      rw [hf] at h
      obtain ⟨a, b⟩ := p
      cases a <;> cases b <;> simp_all [JEmp.toFin, JDept.toFin]
    · intro hp
      have : (JEmp.equiv p.1, JDept.equiv p.2) ∈ Set.range evalGen := by
        rw [E6_17_paper_range]
        obtain ⟨a, b⟩ := p
        rcases hp with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
          simp [JEmp.toFin, JDept.toFin]
      exact this

/-! ## Example 6.18 -/

/-- Printed label `e'`: the generator of `I'` as an element of `I'(Emp)`. -/
noncomputable def e' : I'58.obj.obj (P58.sortObj ES (.inl Ent58.emp)) :=
  genElem presI' (s := .inl Ent58.emp) .zero

/-- Printed label `e'.wrk.sec` in `I'`. -/
noncomputable def e'WrkSec : I'58.obj.obj (P58.sortObj ES (.inl Ent58.emp)) := eT'

/-- **Example 6.18, direction `I' -> I`** (the direction written in the paper).  A transform is
determined by the row of `I(Emp)` it assigns to `e'`.  The model has exactly one transform, with
`e' := e.wrk.sec`; the assignment `e' := e` is realised by no transform.  The paper prints
two transforms here, so this is a DISAGREEMENT with the paper (it is reported, not hidden). -/
theorem Ex618_table :
    Function.Injective evalGen' ∧
    Set.range evalGen' = {rowE .«e.wrk.sec»} ∧
    (¬ ∃ f : I'58 ⟶ I58, evalGen' f = rowE .«e») ∧
    Nat.card (I'58 ⟶ I58) = 1 ∧
    ¬ Nat.card (I'58 ⟶ I58) = 2 := by
  have h2 : eWrkSec = rowE .«e.wrk.sec» :=
    (eWrkSec_eq.trans (F5_empRow_term 2).symm).trans (rowE_apply .«e.wrk.sec»).symm
  refine ⟨range618.1, by rw [range618.2, h2], ?_, E6_18_paper_transforms, E6_18_paper_claim_false⟩
  rintro ⟨f, hf⟩
  have hm : evalGen' f ∈ Set.range evalGen' := ⟨f, rfl⟩
  rw [range618.2, Set.mem_singleton_iff, h2, hf] at hm
  exact absurd (rowE.injective hm) (by decide)

/-- **Example 6.18, the opposite direction `I -> I'`** has exactly two transforms: `e` goes to
`e'` or to `e'.wrk.sec`. -/
theorem Ex618_reverse_table :
    Function.Injective Phi ∧ Set.range Phi = {e', e'WrkSec} ∧ e' ≠ e'WrkSec ∧
    Nat.card (I58 ⟶ I'58) = 2 :=
  ⟨Phi_inj, Phi_range, e_ne_eT', E6_18_paper_reverse⟩

end AlgDB.Tables.I
