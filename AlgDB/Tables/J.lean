import AlgDB.Paper.E6_4

/-!
# Literal tables for Example 6.3 (Figure 4, instance J) and Example 6.4 (instance J-bar)

Paper, Example 6.3 / Figure 4 (`ref/paper.txt` ~2870-2935, 2955-2975) and Example 6.4
(`ref/paper.txt` 2981-2983).

The instances `J58` and `JbarOf m h` are functors, so their rows are not literally `e1, e2, ...`.
Each theorem below therefore says: there is a bijection from the instance's rows to the row names
written here as plain Lean data, and under these bijections every column of the paper table is the
literal function printed here.  Compare each `match` below with the corresponding paper column.
-/

namespace AlgDB.Tables.J

open AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith SchemaPres
  CategoryTheory AlgDB.Paper.E6_17_paper

/-- Row names of table `Emp` in Figure 4. -/
inductive Emp | e1 | e2 | e3 | e4 | e5 | e6 | e7
  deriving DecidableEq

/-- Row names of table `Dept` in Figure 4. -/
inductive Dept | d1 | d2 | d3
  deriving DecidableEq

open Emp Dept

/-- Column `wrk` of table `Emp`. -/
def wrk : Emp → Dept
  | e1 => d3 | e2 => d2 | e3 => d1 | e4 => d2 | e5 => d3 | e6 => d2 | e7 => d2

/-- Column `mgr` of table `Emp`. -/
def mgr : Emp → Emp
  | e1 => e1 | e2 => e4 | e3 => e3 | e4 => e4 | e5 => e1 | e6 => e7 | e7 => e7

/-- Column `sec` of table `Dept`. -/
def sec : Dept → Emp
  | d1 => e3 | d2 => e6 | d3 => e5

/-- Column `sal` of table `Emp`; Hypatia's salary is the labelled null `x`. -/
noncomputable def sal : Emp → Mt58.obj.car TSort.int
  | e1 => numC 250 | e2 => numC 200 | e3 => numC 300 | e4 => numC 400
  | e5 => numC 100 | e6 => numC 150 | e7 => xnull

/-- Column `last` of table `Emp`. -/
noncomputable def last : Emp → Mt58.obj.car TSort.str
  | e1 => strC "Gauss" | e2 => strC "Noether" | e3 => strC "Einstein" | e4 => strC "Turing"
  | e5 => strC "Newton" | e6 => strC "Euclid" | e7 => strC "Hypatia"

/-- Column `name` of table `Dept`. -/
noncomputable def name : Dept → Mt58.obj.car TSort.str
  | d1 => strC "HR" | d2 => strC "Admin" | d3 => strC "IT"

/-- Numbering of the Fig. 4 rows used by the concrete model (`e_i` is index `i-1`). -/
def empEquiv : Fin 7 ≃ Emp where
  toFun i := ![e1, e2, e3, e4, e5, e6, e7] i
  invFun r := match r with | e1 => 0 | e2 => 1 | e3 => 2 | e4 => 3 | e5 => 4 | e6 => 5 | e7 => 6
  left_inv i := by fin_cases i <;> rfl
  right_inv r := by cases r <;> rfl

/-- Numbering of the Fig. 4 department rows (`d_i` is index `i-1`). -/
def deptEquiv : Fin 3 ≃ Dept where
  toFun i := ![d1, d2, d3] i
  invFun r := match r with | d1 => 0 | d2 => 1 | d3 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv r := by cases r <;> rfl

/-- **Example 6.3 / Figure 4.** The instance `J` has exactly the rows `e1..e7` and `d1..d3`
(bijections `fE`, `fD`), and every column of the two tables is the literal one above:
`wrk`, `mgr`, `sal`, `last` on `Emp`; `sec`, `name` on `Dept`.  The attribute values live in the
type algebra of `J`, where `x` is the labelled null and `250, 200, ...` are numerals. -/
theorem J_table :
    ∃ (fE : J58.obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.emp)) ≃ Emp)
      (fD : J58.obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.dept)) ≃ Dept),
      (∀ r, fD (J58.obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
          (Edge58.wrk : Ent58.emp ⟶ Ent58.dept)) r) = wrk (fE r)) ∧
      (∀ r, fE (J58.obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
          (Edge58.mgr : Ent58.emp ⟶ Ent58.emp)) r) = mgr (fE r)) ∧
      (∀ r, fE (J58.obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
          (Edge58.sec : Ent58.dept ⟶ Ent58.emp)) r) = sec (fD r)) ∧
      (∀ r, J58data.sortEquiv J58_sat (.inr TSort.int)
          (J58.obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.sal) r) = sal (fE r)) ∧
      (∀ r, J58data.sortEquiv J58_sat (.inr TSort.str)
          (J58.obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.last) r) = last (fE r)) ∧
      (∀ r, J58data.sortEquiv J58_sat (.inr TSort.str)
          (J58.obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.name) r) = name (fD r)) := by
  refine ⟨J58_emp.trans empEquiv, J58_dept.trans deptEquiv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have h : J58_dept (J58.obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
        (Edge58.wrk : Ent58.emp ⟶ Ent58.dept)) r) =
        J58data.edge (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) (J58_emp r) :=
      SchemaPres.TableData.edge_spec J58data J58_sat (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) r
    simp only [Equiv.trans_apply]
    rw [h]
    generalize J58_emp r = i
    fin_cases i <;> rfl
  · intro r
    have h : J58_emp (J58.obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
        (Edge58.mgr : Ent58.emp ⟶ Ent58.emp)) r) =
        J58data.edge (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) (J58_emp r) :=
      SchemaPres.TableData.edge_spec J58data J58_sat (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) r
    simp only [Equiv.trans_apply]
    rw [h]
    generalize J58_emp r = i
    fin_cases i <;> rfl
  · intro r
    have h : J58_emp (J58.obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
        (Edge58.sec : Ent58.dept ⟶ Ent58.emp)) r) =
        J58data.edge (Edge58.sec : Ent58.dept ⟶ Ent58.emp) (J58_dept r) :=
      SchemaPres.TableData.edge_spec J58data J58_sat (Edge58.sec : Ent58.dept ⟶ Ent58.emp) r
    simp only [Equiv.trans_apply]
    rw [h]
    generalize J58_dept r = i
    fin_cases i <;> rfl
  · intro r
    have h : J58data.sortEquiv J58_sat (.inr TSort.int)
        (J58.obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.sal) r) =
        J58data.att Att58.sal (J58_emp r) :=
      SchemaPres.TableData.att_spec J58data J58_sat Att58.sal r
    refine h.trans ?_
    change J58data.att Att58.sal (J58_emp r) = sal (empEquiv (J58_emp r))
    generalize J58_emp r = i
    fin_cases i <;> rfl
  · intro r
    have h : J58data.sortEquiv J58_sat (.inr TSort.str)
        (J58.obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.last) r) =
        J58data.att Att58.last (J58_emp r) :=
      SchemaPres.TableData.att_spec J58data J58_sat Att58.last r
    refine h.trans ?_
    change J58data.att Att58.last (J58_emp r) = last (empEquiv (J58_emp r))
    generalize J58_emp r = i
    fin_cases i <;> rfl
  · intro r
    have h : J58data.sortEquiv J58_sat (.inr TSort.str)
        (J58.obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.name) r) =
        J58data.att Att58.name (J58_dept r) :=
      SchemaPres.TableData.att_spec J58data J58_sat Att58.name r
    refine h.trans ?_
    change J58data.att Att58.name (J58_dept r) = name (deptEquiv (J58_dept r))
    generalize J58_dept r = i
    fin_cases i <;> rfl

/-! ### Example 6.4: the ground instance J-bar -/

/-- Row names of `Emp` in J-bar: those of J without `e7`. -/
inductive EmpBar | e1 | e2 | e3 | e4 | e5 | e6
  deriving DecidableEq

/-- Numbering of the J-bar employee rows (`e_i` is index `i-1`). -/
def empBarEquiv : Fin 6 ≃ EmpBar where
  toFun i := ![.e1, .e2, .e3, .e4, .e5, .e6] i
  invFun r := match r with | .e1 => 0 | .e2 => 1 | .e3 => 2 | .e4 => 3 | .e5 => 4 | .e6 => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv r := by cases r <;> rfl

/-- J-bar, column `wrk`: as in J. -/
def wrkBar : EmpBar → Dept
  | .e1 => d3 | .e2 => d2 | .e3 => d1 | .e4 => d2 | .e5 => d3 | .e6 => d2

/-- J-bar, column `sec`: as in J (it never mentions `e7`). -/
def secBar : Dept → EmpBar
  | d1 => .e3 | d2 => .e6 | d3 => .e5

/-- J-bar, column `mgr`.  In J, `e6.mgr = e7`, which no longer exists, so the paper does not say
what `e6.mgr` is; it is the parameter `m` (a repair).  Rows `e1..e5` are as in J. -/
def mgrBar (m : EmpBar) : EmpBar → EmpBar
  | .e1 => .e1 | .e2 => .e4 | .e3 => .e3 | .e4 => .e4 | .e5 => .e1 | .e6 => m

/-- J-bar, column `sal`: all constants (no null). -/
noncomputable def salBar : EmpBar → MtBar.obj.car TSort.int
  | .e1 => numCbar 250 | .e2 => numCbar 200 | .e3 => numCbar 300 | .e4 => numCbar 400
  | .e5 => numCbar 100 | .e6 => numCbar 150

/-- J-bar, column `last`. -/
noncomputable def lastBar : EmpBar → MtBar.obj.car TSort.str
  | .e1 => strCbar "Gauss" | .e2 => strCbar "Noether" | .e3 => strCbar "Einstein"
  | .e4 => strCbar "Turing" | .e5 => strCbar "Newton" | .e6 => strCbar "Euclid"

/-- J-bar, column `name`. -/
noncomputable def nameBar : Dept → MtBar.obj.car TSort.str
  | d1 => strCbar "HR" | d2 => strCbar "Admin" | d3 => strCbar "IT"

/-- **Example 6.4.** For each repair `m` of `e6.mgr` that satisfies the schema equations
(`ValidRepair m`, i.e. `e4` or `e6`), the instance J-bar has exactly the rows `e1..e6`, `d1..d3`,
and each column is the literal one above (J's, minus `e7`, with `e6.mgr = m`).  Its type algebra is
the constants only, so `sal`, `last`, `name` are plain numerals and strings. -/
theorem Jbar_table (m : Fin 6) (hm : ValidRepair m) :
    ∃ (fE : (JbarOf m hm).obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.emp)) ≃ EmpBar)
      (fD : (JbarOf m hm).obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.dept)) ≃ Dept),
      (∀ r, fD ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
          (Edge58.wrk : Ent58.emp ⟶ Ent58.dept)) r) = wrkBar (fE r)) ∧
      (∀ r, fE ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
          (Edge58.mgr : Ent58.emp ⟶ Ent58.emp)) r) = mgrBar (empBarEquiv m) (fE r)) ∧
      (∀ r, fE ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
          (Edge58.sec : Ent58.dept ⟶ Ent58.emp)) r) = secBar (fD r)) ∧
      (∀ r, (JbardataOf m).sortEquiv hm (.inr TSort.int)
          ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.sal) r) = salBar (fE r)) ∧
      (∀ r, (JbardataOf m).sortEquiv hm (.inr TSort.str)
          ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.last) r) = lastBar (fE r)) ∧
      (∀ r, (JbardataOf m).sortEquiv hm (.inr TSort.str)
          ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.name) r) = nameBar (fD r)) := by
  refine ⟨((JbardataOf m).sortEquiv hm (.inl Ent58.emp)).trans empBarEquiv,
    ((JbardataOf m).sortEquiv hm (.inl Ent58.dept)).trans deptEquiv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have h : ((JbardataOf m).sortEquiv hm (.inl Ent58.dept)) ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
        (Edge58.wrk : Ent58.emp ⟶ Ent58.dept)) r) =
        (JbardataOf m).edge (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r) :=
      SchemaPres.TableData.edge_spec (JbardataOf m) hm (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) r
    refine (congrArg deptEquiv h).trans ?_
    change deptEquiv ((JbardataOf m).edge (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r)) = wrkBar (empBarEquiv (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r))
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, j = ((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r := ⟨_, rfl⟩
    rw [← hj]
    fin_cases j <;> rfl
  · intro r
    have h : ((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
        (Edge58.mgr : Ent58.emp ⟶ Ent58.emp)) r) =
        (JbardataOf m).edge (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r) :=
      SchemaPres.TableData.edge_spec (JbardataOf m) hm (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) r
    refine (congrArg empBarEquiv h).trans ?_
    change empBarEquiv ((JbardataOf m).edge (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r)) = mgrBar (empBarEquiv m) (empBarEquiv (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r))
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, j = ((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r := ⟨_, rfl⟩
    rw [← hj]
    fin_cases j <;> rfl
  · intro r
    have h : ((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).edgeArrow (ES := ES)
        (Edge58.sec : Ent58.dept ⟶ Ent58.emp)) r) =
        (JbardataOf m).edge (Edge58.sec : Ent58.dept ⟶ Ent58.emp) (((JbardataOf m).sortEquiv hm (.inl Ent58.dept)) r) :=
      SchemaPres.TableData.edge_spec (JbardataOf m) hm (Edge58.sec : Ent58.dept ⟶ Ent58.emp) r
    refine (congrArg empBarEquiv h).trans ?_
    change empBarEquiv ((JbardataOf m).edge (Edge58.sec : Ent58.dept ⟶ Ent58.emp) (((JbardataOf m).sortEquiv hm (.inl Ent58.dept)) r)) = secBar (deptEquiv (((JbardataOf m).sortEquiv hm (.inl Ent58.dept)) r))
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j = ((JbardataOf m).sortEquiv hm (.inl Ent58.dept)) r := ⟨_, rfl⟩
    rw [← hj]
    fin_cases j <;> rfl
  · intro r
    have h : (JbardataOf m).sortEquiv hm (.inr TSort.int)
        ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.sal) r) =
        (JbardataOf m).att Att58.sal (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r) :=
      SchemaPres.TableData.att_spec (JbardataOf m) hm Att58.sal r
    refine h.trans ?_
    change (JbardataOf m).att Att58.sal (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r) = salBar (empBarEquiv (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r))
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, j = ((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r := ⟨_, rfl⟩
    rw [← hj]
    fin_cases j <;> rfl
  · intro r
    have h : (JbardataOf m).sortEquiv hm (.inr TSort.str)
        ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.last) r) =
        (JbardataOf m).att Att58.last (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r) :=
      SchemaPres.TableData.att_spec (JbardataOf m) hm Att58.last r
    refine h.trans ?_
    change (JbardataOf m).att Att58.last (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r) = lastBar (empBarEquiv (((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r))
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, j = ((JbardataOf m).sortEquiv hm (.inl Ent58.emp)) r := ⟨_, rfl⟩
    rw [← hj]
    fin_cases j <;> rfl
  · intro r
    have h : (JbardataOf m).sortEquiv hm (.inr TSort.str)
        ((JbarOf m hm).obj.map ((AlgDB.Syntax.E58).attObs (ES := ES) Att58.name) r) =
        (JbardataOf m).att Att58.name (((JbardataOf m).sortEquiv hm (.inl Ent58.dept)) r) :=
      SchemaPres.TableData.att_spec (JbardataOf m) hm Att58.name r
    refine h.trans ?_
    change (JbardataOf m).att Att58.name (((JbardataOf m).sortEquiv hm (.inl Ent58.dept)) r) = nameBar (deptEquiv (((JbardataOf m).sortEquiv hm (.inl Ent58.dept)) r))
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j = ((JbardataOf m).sortEquiv hm (.inl Ent58.dept)) r := ⟨_, rfl⟩
    rw [← hj]
    fin_cases j <;> rfl

end AlgDB.Tables.J
