import AlgDB.Paper.E7_7_paper
import AlgDB.Paper.E7_8_paper

/-!
# Literal tables of Examples 7.7, 7.8, 7.10 (Figure 6 and the two tables of Section 7)

Paper, Example 7.7 / Figure 6 (ref/paper.txt ll. 3640-3725, 3733-3826), Example 7.8
(ll. 3827-3858), Example 7.10 (ll. 3866-3902).

Each theorem puts the paper's table next to the Lean model.  The table is plain Lean data
(row names `e1..e7`, `d1..d3`, `t1..t4`, `qr1..qr3`, columns as pattern-matching functions, one
line per row).  The model has generated ids and quotient carriers, so each statement says:
there is a bijection from the model's rows to the literal rows that commutes with every column.
Fig. 2 erratum: as everywhere in the project, `J` is over `TypeEqs_strict_paper` (`ES`).
-/

namespace AlgDB.Tables.Migration

open CategoryTheory AlgDB.Syntax AlgDB.Syntax.E77 AlgDB.Paper.E6_17_paper AlgDB.Paper.E7_7T
  AlgDB.Paper.E7_8_paper AlgDB.Syntax.E513 AlgDB.Syntax.TypeSide AlgDB.Syntax.SchemaPres

/-! ## The literal rows -/

/-- Row ids of the Emp table of Fig. 4 / Fig. 6. -/
inductive EmpRow | e1 | e2 | e3 | e4 | e5 | e6 | e7
  deriving DecidableEq, Repr

/-- Row ids of the Dept table. -/
inductive DeptRow | d1 | d2 | d3
  deriving DecidableEq, Repr

/-- Row ids of the Team table of Fig. 6. -/
inductive TeamRow | t1 | t2 | t3 | t4
  deriving DecidableEq, Repr

/-- Row ids of the QR table of Example 7.8 (and of the table A of Example 7.10). -/
inductive QRRow | qr1 | qr2 | qr3
  deriving DecidableEq, Repr

/-- A cell of the `sal` column: a number, or the labelled null `x` (Hypatia's salary). -/
inductive IntCell | num (z : ℤ) | x
  deriving DecidableEq, Repr

open EmpRow DeptRow TeamRow QRRow

/-- The three QR rows, as `Fin 3`. -/
def QRRow.equivFin : QRRow ≃ Fin 3 where
  toFun := fun | qr1 => 0 | qr2 => 1 | qr3 => 2
  invFun := ![qr1, qr2, qr3]
  left_inv := by intro r; cases r <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem QRRow.card : Nat.card QRRow = 3 := by
  rw [Nat.card_congr QRRow.equivFin]; simp

/-- `e_k ↦ k - 1`, the index used by the existing model (`Fin 7`). -/
def EmpRow.idx : EmpRow → Fin 7 | e1 => 0 | e2 => 1 | e3 => 2 | e4 => 3 | e5 => 4 | e6 => 5 | e7 => 6
/-- Inverse of `EmpRow.idx`. -/
def EmpRow.ofFin : Fin 7 → EmpRow := ![e1, e2, e3, e4, e5, e6, e7]
/-- `d_k ↦ k - 1`. -/
def DeptRow.idx : DeptRow → Fin 3 | d1 => 0 | d2 => 1 | d3 => 2
/-- Inverse of `DeptRow.idx`. -/
def DeptRow.ofFin : Fin 3 → DeptRow := ![d1, d2, d3]
/-- `t_k ↦ k - 1`. -/
def TeamRow.idx : TeamRow → Fin 4 | t1 => 0 | t2 => 1 | t3 => 2 | t4 => 3
/-- Inverse of `TeamRow.idx`. -/
def TeamRow.ofFin : Fin 4 → TeamRow := ![t1, t2, t3, t4]

/-- Row ids and indices correspond one-to-one. -/
def EmpRow.equivFin : EmpRow ≃ Fin 7 where
  toFun := idx
  invFun := ofFin
  left_inv := by intro r; cases r <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Row ids and indices correspond one-to-one. -/
def DeptRow.equivFin : DeptRow ≃ Fin 3 where
  toFun := idx
  invFun := ofFin
  left_inv := by intro r; cases r <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Row ids and indices correspond one-to-one. -/
def TeamRow.equivFin : TeamRow ≃ Fin 4 where
  toFun := idx
  invFun := ofFin
  left_inv := by intro r; cases r <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-! ## Figure 6 as data: the Emp, Dept, Team tables of `Σ_H J` -/

/-- Emp, column `last`. -/
def empLast : EmpRow → String
  | e1 => "Gauss" | e2 => "Noether" | e3 => "Einstein" | e4 => "Turing"
  | e5 => "Newton" | e6 => "Euclid" | e7 => "Hypatia"
/-- Emp, column `wrk`. -/
def empWrk : EmpRow → DeptRow
  | e1 => d3 | e2 => d2 | e3 => d1 | e4 => d2 | e5 => d3 | e6 => d2 | e7 => d2
/-- Emp, column `mgr`. -/
def empMgr : EmpRow → EmpRow
  | e1 => e1 | e2 => e4 | e3 => e3 | e4 => e4 | e5 => e1 | e6 => e7 | e7 => e7
/-- Emp, column `sal`. -/
def empSal : EmpRow → IntCell
  | e1 => .num 250 | e2 => .num 200 | e3 => .num 300 | e4 => .num 400
  | e5 => .num 100 | e6 => .num 150 | e7 => .x
/-- Emp, column `on` (new in Fig. 6). -/
def empOn : EmpRow → TeamRow
  | e1 => t1 | e2 => t2 | e3 => t3 | e4 => t2 | e5 => t1 | e6 => t4 | e7 => t4

/-- Dept, column `name`. -/
def deptName : DeptRow → String | d1 => "HR" | d2 => "Admin" | d3 => "IT"
/-- Dept, column `sec`. -/
def deptSec : DeptRow → EmpRow | d1 => e3 | d2 => e6 | d3 => e5

/-- Team, column `bel` (new in Fig. 6).  Column `col` holds the fresh terms `t1.col, ..., t4.col`;
see `fig6_Sigma_H_J` for how that is stated. -/
def teamBel : TeamRow → DeptRow | t1 => d3 | t2 => d2 | t3 => d1 | t4 => d2

/-! ## Reading the model `Σ_H J` -/

/-- The constant `z` of `J`'s type algebra, as an element of `Σ_H J` (via the unit). -/
noncomputable def numS (z : ℤ) : SJ.obj.obj (L77.sortObj ES (.inr TSort.int)) :=
  η (.inr TSort.int) ((J58data.sortEquiv J58_sat (.inr TSort.int)).symm (numC z))

/-- The null `x` of `J`'s type algebra, as an element of `Σ_H J`. -/
noncomputable def xS : SJ.obj.obj (L77.sortObj ES (.inr TSort.int)) :=
  η (.inr TSort.int) ((J58data.sortEquiv J58_sat (.inr TSort.int)).symm xnull)

/-- The string constant `s` of `J`'s type algebra, as an element of `Σ_H J`. -/
noncomputable def strS (s : String) : SJ.obj.obj (L77.sortObj ES (.inr TSort.str)) :=
  η (.inr TSort.str) ((J58data.sortEquiv J58_sat (.inr TSort.str)).symm (strC s))

/-- Value of a `sal` cell in `Σ_H J`. -/
noncomputable def IntCell.toS : IntCell → SJ.obj.obj (L77.sortObj ES (.inr TSort.int))
  | .num z => numS z
  | .x => xS

/-- The attribute `sal : Emp → Int` of `L` as a morphism of the collage. -/
def salMor : L77.sortObj ES (.inl Ent.emp) ⟶ L77.sortObj ES (.inr TSort.int) :=
  SchemaPres.obsClass (ES := ES) (P := L77) Ent.emp TSort.int (SchemaPres.attGen (P := L77) Att.sal)
/-- The attribute `last : Emp → Str` of `L` as a morphism of the collage. -/
def lastMor : L77.sortObj ES (.inl Ent.emp) ⟶ L77.sortObj ES (.inr TSort.str) :=
  SchemaPres.obsClass (ES := ES) (P := L77) Ent.emp TSort.str (SchemaPres.attGen (P := L77) Att.last)
/-- The attribute `name : Dept → Str` of `L` as a morphism of the collage. -/
def nameMor : L77.sortObj ES (.inl Ent.dept) ⟶ L77.sortObj ES (.inr TSort.str) :=
  SchemaPres.obsClass (ES := ES) (P := L77) Ent.dept TSort.str (SchemaPres.attGen (P := L77) Att.name)

theorem Mig_E_sal (y : SJ.obj.obj (L77.sortObj ES (.inl Ent.emp))) :
    E7_7_E (.inr TSort.int) (SJ.obj.map salMor y) = E7_7_Kdata.att Att.sal (E7_7_E (.inl Ent.emp) y) := by
  show E7_7_Kdata.sortEquiv E7_7_K_sat _ (E7_7_psi.hom.hom.app _ (SJ.obj.map salMor y)) = _
  rw [E7_7_psi_nat]
  exact E7_7_Kdata.att_spec E7_7_K_sat Att.sal _

theorem Mig_E_last (y : SJ.obj.obj (L77.sortObj ES (.inl Ent.emp))) :
    E7_7_E (.inr TSort.str) (SJ.obj.map lastMor y) = E7_7_Kdata.att Att.last (E7_7_E (.inl Ent.emp) y) := by
  show E7_7_Kdata.sortEquiv E7_7_K_sat _ (E7_7_psi.hom.hom.app _ (SJ.obj.map lastMor y)) = _
  rw [E7_7_psi_nat]
  exact E7_7_Kdata.att_spec E7_7_K_sat Att.last _

theorem Mig_E_name (y : SJ.obj.obj (L77.sortObj ES (.inl Ent.dept))) :
    E7_7_E (.inr TSort.str) (SJ.obj.map nameMor y) = E7_7_Kdata.att Att.name (E7_7_E (.inl Ent.dept) y) := by
  show E7_7_Kdata.sortEquiv E7_7_K_sat _ (E7_7_psi.hom.hom.app _ (SJ.obj.map nameMor y)) = _
  rw [E7_7_psi_nat]
  exact E7_7_Kdata.att_spec E7_7_K_sat Att.name _

theorem Mig_E_numS (z : ℤ) : E7_7_E (.inr TSort.int) (numS z) = iota.hom.app TSort.int (numC z) :=
  (E7_7_elem_ty TSort.int _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

theorem Mig_E_xS : E7_7_E (.inr TSort.int) xS = iota.hom.app TSort.int xnull :=
  (E7_7_elem_ty TSort.int _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

theorem Mig_E_strS (s : String) : E7_7_E (.inr TSort.str) (strS s) = iota.hom.app TSort.str (strC s) :=
  (E7_7_elem_ty TSort.str _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

/-- Row index of an Emp row of `Σ_H J` (the `Fin 7` of the existing model). -/
noncomputable def EE (x : SJ.obj.obj (L77.sortObj ES (.inl Ent.emp))) : Fin 7 := E7_7_E (.inl Ent.emp) x
/-- Row index of a Dept row. -/
noncomputable def ED (x : SJ.obj.obj (L77.sortObj ES (.inl Ent.dept))) : Fin 3 := E7_7_E (.inl Ent.dept) x
/-- Row index of a Team row. -/
noncomputable def ET (x : SJ.obj.obj (L77.sortObj ES (.inl Ent.team))) : Fin 4 := E7_7_E (.inl Ent.team) x

/-- The row bijections of Fig. 6, read off the model. -/
noncomputable def φEmp : SJ.obj.obj (L77.sortObj ES (.inl Ent.emp)) ≃ EmpRow :=
  (E7_7_E (.inl Ent.emp)).trans EmpRow.equivFin.symm
/-- See `φEmp`. -/
noncomputable def φDept : SJ.obj.obj (L77.sortObj ES (.inl Ent.dept)) ≃ DeptRow :=
  (E7_7_E (.inl Ent.dept)).trans DeptRow.equivFin.symm
/-- See `φEmp`. -/
noncomputable def φTeam : SJ.obj.obj (L77.sortObj ES (.inl Ent.team)) ≃ TeamRow :=
  (E7_7_E (.inl Ent.team)).trans TeamRow.equivFin.symm

theorem φEmp_eq (x) : φEmp x = EmpRow.ofFin (EE x) := rfl
theorem φDept_eq (x) : φDept x = DeptRow.ofFin (ED x) := rfl
theorem φTeam_eq (x) : φTeam x = TeamRow.ofFin (ET x) := rfl

/-- **Example 7.7, Figure 6** (paper ll. 3640-3725, 3733-3826).  The tables of `Σ_H J` are, up to
renaming the rows, the tables of the figure: there are bijections from the Emp, Dept and Team rows
of the model onto `e1..e7`, `d1..d3`, `t1..t4` such that
* the original rows keep their names (`ηEmp i ↦ e_(i+1)`, `ηDept i ↦ d_(i+1)`);
* every foreign key (`mgr`, `wrk`, `on`, `sec`, `bel`) is the printed function, row by row;
* every attribute (`sal`, `last`, `name`) is the printed cell: numerals and strings are the
  constants of `J`'s type algebra, `sal(e7)` is the null `x`;
* the column `col` consists of four pairwise different cells, none equal to any element of the
  image of `J`'s type algebra (in particular none is a string constant): the fresh terms
  `t1.col, ..., t4.col`. -/
theorem fig6_Sigma_H_J :
    ∃ (φE : SJ.obj.obj (L77.sortObj ES (.inl Ent.emp)) ≃ EmpRow)
      (φD : SJ.obj.obj (L77.sortObj ES (.inl Ent.dept)) ≃ DeptRow)
      (φT : SJ.obj.obj (L77.sortObj ES (.inl Ent.team)) ≃ TeamRow),
      (∀ i : Fin 7, φE (ηEmp i) = EmpRow.ofFin i) ∧
      (∀ i : Fin 3, φD (ηDept i) = DeptRow.ofFin i) ∧
      -- Emp
      (∀ x, φE (SJ.obj.map (edgeMor ES (a := .emp) (b := .emp) Edge.mgr) x) = empMgr (φE x)) ∧
      (∀ x, φD (SJ.obj.map (edgeMor ES (a := .emp) (b := .dept) Edge.wrk) x) = empWrk (φE x)) ∧
      (∀ x, φT (SJ.obj.map (edgeMor ES (a := .emp) (b := .team) Edge.on) x) = empOn (φE x)) ∧
      (∀ x, SJ.obj.map salMor x = (empSal (φE x)).toS) ∧
      (∀ x, SJ.obj.map lastMor x = strS (empLast (φE x))) ∧
      -- Dept
      (∀ d, SJ.obj.map nameMor d = strS (deptName (φD d))) ∧
      (∀ d, φE (SJ.obj.map (edgeMor ES (a := .dept) (b := .emp) Edge.sec) d) = deptSec (φD d)) ∧
      -- Team
      (∀ t, φD (SJ.obj.map (edgeMor ES (a := .team) (b := .dept) Edge.bel) t) = teamBel (φT t)) ∧
      (∀ t t', SJ.obj.map (colMor ES) t = SJ.obj.map (colMor ES) t' → t = t') ∧
      (∀ t, SJ.obj.map (colMor ES) t ∉ Set.range (η (.inr TSort.str))) := by
  refine ⟨φEmp, φDept, φTeam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [φEmp_eq]; show EmpRow.ofFin (E7_7_E (.inl Ent.emp) (ηEmp i)) = _
    rw [E7_7_E_ηEmp]
  · intro i
    rw [φDept_eq]; show DeptRow.ofFin (E7_7_E (.inl Ent.dept) (ηDept i)) = _
    rw [E7_7_E_ηDept]
  · intro x
    rw [φEmp_eq, φEmp_eq]
    have h : EE (SJ.obj.map (edgeMor ES (a := .emp) (b := .emp) Edge.mgr) x) =
        AlgDB.Tests.Ex.jmgr (EE x) := E7_7_E_edge Edge.mgr x
    rw [h]
    generalize EE x = i
    revert i; decide
  · intro x
    rw [φDept_eq, φEmp_eq]
    have h : ED (SJ.obj.map (edgeMor ES (a := .emp) (b := .dept) Edge.wrk) x) =
        AlgDB.Tests.Ex.jwrk (EE x) := E7_7_E_edge Edge.wrk x
    rw [h]
    generalize EE x = i
    revert i; decide
  · intro x
    rw [φTeam_eq, φEmp_eq]
    have h : ET (SJ.obj.map (edgeMor ES (a := .emp) (b := .team) Edge.on) x) =
        E7_7_teamOf (EE x) := E7_7_E_edge Edge.on x
    rw [h]
    generalize EE x = i
    revert i; decide
  · intro x
    apply (E7_7_E (.inr TSort.int)).injective
    rw [Mig_E_sal, φEmp_eq]
    show iota.hom.app TSort.int (J58data.att E58.Att58.sal (EE x)) = E7_7_E _ (IntCell.toS (empSal (EmpRow.ofFin (EE x))))
    generalize EE x = i
    fin_cases i
    · exact (Mig_E_numS 250).symm
    · exact (Mig_E_numS 200).symm
    · exact (Mig_E_numS 300).symm
    · exact (Mig_E_numS 400).symm
    · exact (Mig_E_numS 100).symm
    · exact (Mig_E_numS 150).symm
    · exact (Mig_E_xS).symm
  · intro x
    apply (E7_7_E (.inr TSort.str)).injective
    rw [Mig_E_last, Mig_E_strS, φEmp_eq]
    show iota.hom.app TSort.str (J58data.att E58.Att58.last (EE x)) = _
    generalize EE x = i
    fin_cases i <;> rfl
  · intro d
    apply (E7_7_E (.inr TSort.str)).injective
    rw [Mig_E_name, Mig_E_strS, φDept_eq]
    show iota.hom.app TSort.str (J58data.att E58.Att58.name (ED d)) = _
    generalize ED d = i
    fin_cases i <;> rfl
  · intro d
    rw [φEmp_eq, φDept_eq]
    have h : EE (SJ.obj.map (edgeMor ES (a := .dept) (b := .emp) Edge.sec) d) =
        AlgDB.Tests.Ex.jsec (ED d) := E7_7_E_edge Edge.sec d
    rw [h]
    generalize ED d = i
    revert i; decide
  · intro t
    rw [φDept_eq, φTeam_eq]
    have h : ED (SJ.obj.map (edgeMor ES (a := .team) (b := .dept) Edge.bel) t) =
        E7_7_belF (ET t) := E7_7_E_edge Edge.bel t
    rw [h]
    generalize ET t = i
    revert i; decide
  · intro t t' h
    apply (E7_7_E (.inl Ent.team)).injective
    apply cgen_injective
    rw [← E7_7_E_col, ← E7_7_E_col, h]
  · exact E7_7_unit_aux.2.2

/-! ## Rows of a model versus rows of a literal table -/

/-- A finite model table with a column map `f` matching a literal table `lit` (injective, with the
same image) is in bijection with the literal rows, compatibly with the column map. -/
theorem Mig_rows_equiv {D R α : Type*} (f : D → α) (lit : R → α) (hl : Function.Injective lit)
    (hr : Set.range f = Set.range lit) (hc : Nat.card D = Nat.card R) (hR : Nat.card R ≠ 0) :
    ∃ φ : D ≃ R, ∀ d, f d = lit (φ d) := by
  haveI : Finite R := Nat.finite_of_card_ne_zero hR
  haveI : Finite D := Nat.finite_of_card_ne_zero (hc ▸ hR)
  have hd : ∀ d, ∃ r, lit r = f d := fun d => by
    have : f d ∈ Set.range lit := hr ▸ ⟨d, rfl⟩
    exact this
  choose g hg using hd
  have hs : Function.Surjective g := fun r => by
    have : lit r ∈ Set.range f := hr ▸ ⟨r, rfl⟩
    obtain ⟨d, hd'⟩ := this
    exact ⟨d, hl ((hg d).trans hd')⟩
  have hb : Function.Bijective g := hs.bijective_of_nat_card_le hc.le
  exact ⟨Equiv.ofBijective g hb, fun d => (hg d).symm⟩

/-! ## Example 7.8: the QR table of `Π_G J` -/

/-- QR, column `f` (Example 7.8): `qr1 ↦ e2`, `qr2 ↦ e6`, `qr3 ↦ e6`. -/
def qrF : QRRow → EmpRow | qr1 => e2 | qr2 => e6 | qr3 => e6
/-- QR, column `g`: `qr1 ↦ d1`, `qr2 ↦ d1`, `qr3 ↦ d2`. -/
def qrG : QRRow → DeptRow | qr1 => d1 | qr2 => d1 | qr3 => d2

/-- The pair of indices of a QR row, as read by `qrRow`. -/
def qrIdx (q : QRRow) : Fin 7 × Fin 3 := ((qrF q).idx, (qrG q).idx)

theorem qrIdx_injective : Function.Injective qrIdx := by
  intro a b h; cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

theorem qrIdx_range : Set.range qrIdx = {(1, 0), (5, 0), (5, 1)} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩; cases q <;> simp [qrIdx, qrF, qrG, EmpRow.idx, DeptRow.idx]
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨qr1, rfl⟩
    · exact ⟨qr2, rfl⟩
    · exact ⟨qr3, rfl⟩

/-- **Example 7.8** (paper ll. 3827-3858): the table QR of `K = Π_G J` has the three rows
`qr1 = (e2,d1)`, `qr2 = (e6,d1)`, `qr3 = (e6,d2)` (up to renaming the rows, as the paper says the
names are not canonical): there is a bijection from the model's QR rows onto `qr1, qr2, qr3`
under which the columns `f` and `g` (the projections to `Emp` and `Dept`, read in `J` through the
counit) are the printed ones. The Emp and Dept tables of `K` are those of `J`: the counit
`Δ_G K ⟶ J` is bijective at `Emp` and at `Dept`. -/
theorem fig_7_8_Pi_G_J :
    (∃ φ : K58.obj.obj (T13.sortObj ES (.inl Ent13.qr)) ≃ QRRow, ∀ r,
        (J58_emp (ε58.hom.app _ (K58.obj.map (edgeArrow (P := T13) (a := Ent13.qr) (b := Ent13.emp) Edge13.f) r)) =
            (qrF (φ r)).idx) ∧
        (J58_dept (ε58.hom.app _ (K58.obj.map (edgeArrow (ES := ES) Edge13.g) r)) =
            (qrG (φ r)).idx)) ∧
      (∀ a : E58.Ent58, Function.Bijective (ε58.hom.app (E58.sortObj ES (.inl a)))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := Mig_rows_equiv qrRow qrIdx qrIdx_injective
      (E7_8_paper_rows.trans qrIdx_range.symm) (E7_8_paper_card.trans QRRow.card.symm) (by rw [QRRow.card]; simp)
    exact ⟨φ, fun r => ⟨congrArg Prod.fst (hφ r), congrArg Prod.snd (hφ r)⟩⟩
  · intro a
    haveI := E7_8_paper_counit_iso
    haveI : IsIso ε58.hom := (ObjectProperty.ι _).map_isIso ε58
    haveI : IsIso (ε58.hom.app (E58.sortObj ES (.inl a))) := NatIso.isIso_app_of_isIso ε58.hom _
    exact (isIso_iff_bijective _).1 inferInstance

/-! ## Example 7.10: the table A of `Δ_F K` -/

/-- A, column `emp_last`. -/
def aEmpLast : QRRow → String | qr1 => "Noether" | qr2 => "Euclid" | qr3 => "Euclid"
/-- A, column `dept_name`. -/
def aDeptName : QRRow → String | qr1 => "HR" | qr2 => "HR" | qr3 => "Admin"
/-- A, column `diff`. -/
def aDiff : QRRow → ℤ | qr1 => 100 | qr2 => 150 | qr3 => 0

/-- **Example 7.10** (paper ll. 3866-3902): the table A of `Δ_F K` has the three rows
`qr1 = (Noether, HR, 100)`, `qr2 = (Euclid, HR, 150)`, `qr3 = (Euclid, Admin, 0)`.  The bijection
from the model's A rows to `qr1, qr2, qr3` is the one of `fig_7_8_Pi_G_J` (A and QR are the same
set of rows, `Δ_F` only precomposes), and the three columns, read in `J`'s type algebra, are the
printed cells (constants `strC`, `numC`). -/
theorem fig_7_10_Delta_F_K :
    ∃ φ : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A)) ≃ QRRow, ∀ r,
      ((J58_emp (ε58.hom.app _ (K58.obj.map (edgeArrow (P := T13) (a := Ent13.qr) (b := Ent13.emp) Edge13.f) r)) =
            (qrF (φ r)).idx) ∧
        (J58_dept (ε58.hom.app _ (K58.obj.map (edgeArrow (ES := ES) Edge13.g) r)) =
            (qrG (φ r)).idx)) ∧
      ((aVal .empLast r : Mt58.obj.car TypeSide.TSort.str) = strC (aEmpLast (φ r)) ∧
       (aVal .deptName r : Mt58.obj.car TypeSide.TSort.str) = strC (aDeptName (φ r)) ∧
       (aVal .diff r : Mt58.obj.car TypeSide.TSort.int) = numC (aDiff (φ r))) := by
  obtain ⟨φ, hφ⟩ := Mig_rows_equiv qrRow qrIdx qrIdx_injective
      (E7_8_paper_rows.trans qrIdx_range.symm) (E7_8_paper_card.trans QRRow.card.symm) (by rw [QRRow.card]; simp)
  refine ⟨φ, fun r => ⟨⟨congrArg Prod.fst (hφ r), congrArg Prod.snd (hφ r)⟩, ?_⟩⟩
  have h := E78_trip r
  rw [hφ r] at h
  have key : E78_Ftrip (qrIdx (φ r)) = (strC (aEmpLast (φ r)), strC (aDeptName (φ r)), numC (aDiff (φ r))) := by
    cases φ r
    · exact E78_Ftrip10
    · exact E78_Ftrip50
    · exact E78_Ftrip51
  rw [key] at h
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

end AlgDB.Tables.Migration
