import AlgDB.Paper.E9_5_paper
import AlgDB.Paper.E9_9_paper

/-!
# Literal result tables of the query examples (Examples 9.5 and 9.9)

Each theorem below states a printed table of the paper as plain Lean data, so the statement can
be read beside the paper.  The model produces rows as generated elements, so the statements are
"there is a bijection between the rows of the computed result and the printed row ids, and under
it every column is the printed cell".

* Example 9.5 (`ref/paper.txt` l.5660-5675): `Γ_Q(J)(∗)`, columns `emp_last, dept_name, diff`,
  row ids 1, 2, 3.
* Example 9.9 (`ref/paper.txt` l.5800-5830): `Γ_N(J)`, table `A` (ids 1, 2, 3; columns
  `dept_name, diff`) and table `A'` (id 0; column `last`; foreign key `f` into `A`).

Cells are read as elements of the type algebra `J_t` of Example 6.3: `strC s` is the string
constant `s` and `numC n` the integer constant `n`.  The columns are read through the type part of
the bimodule (`gammaTypeIso`) at the attribute arrow of the result schema, exactly as the paper
reads them off through `M_r`.

Notes on the sources: `J` is `J58` (Example 6.3), the typeside is the corrected `ES`
(see `ERRATA.md`), and the paper's unmatched ids are only labels (the paper says the
row ids are arbitrary), hence the bijections are existential.  The paper's own formula for
`dept_name` in the 9.9 RETURN clause disagrees with its printed table; the table is what is stated.
-/

namespace AlgDB.Tables.Query

open CategoryTheory Opposite AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.TypeSide
  AlgDB.Paper.E9_3 AlgDB.Paper.E6_17_paper AlgDB.Paper.E9_9_paper AlgDB.Paper.E9_5_paper

/-! ## Example 9.5: the table `∗` -/

/-- Row ids of the printed table in Example 9.5. -/
inductive Q95Row : Type
  | r1 | r2 | r3
  deriving DecidableEq

/-- Printed table of Example 9.5, plain data:
`(emp_last, dept_name, diff)` of each row id.

| id | emp_last | dept_name | diff |
|----|----------|-----------|------|
| 1  | Noether  | HR        | 100  |
| 2  | Euclid   | HR        | 150  |
| 3  | Euclid   | Admin     | 0    | -/
def q95Table : Q95Row → String × String × ℤ
  | .r1 => ("Noether", "HR", 100)
  | .r2 => ("Euclid", "HR", 150)
  | .r3 => ("Euclid", "Admin", 0)

/-- The cell of attribute `y` (a return variable of `Q`) in a row of `Γ_Q(J)(∗)`: the attribute
value read in `J_t`. -/
noncomputable def q95Cell {τ : TypeSide.TSort} (y : Var Q93.Qa τ)
    (row : ((Q93.eval ES).obj J58).obj.obj (Q93.resultSchema.sortObj ES (.inl ResNode.star))) :
    Mt58.obj.car τ :=
  J58data.sortEquiv J58_sat (.inr τ)
    (((Q93.bimodule ES).gammaTypeIso.hom.app J58).app
      ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
      (((Q93.eval ES).obj J58).obj.map (Q93.attArrow ES y) row))

/-- **Paper, Example 9.5 (table, l.5660-5675).** The result `Γ_Q(J)(∗)` of the query `Q` of
Example 9.3 on the instance `J` of Example 6.3 is, up to a bijection with the printed row ids
1, 2, 3, the printed table: for each row `r`, the three attribute cells are exactly the row of
`q95Table`.  (The bijection witnesses both that there are exactly these three rows and that they
are pairwise distinct.) -/
theorem q95_table :
    ∃ e : ((Q93.eval ES).obj J58).obj.obj (Q93.resultSchema.sortObj ES (.inl ResNode.star)) ≃ Q95Row,
      ∀ row,
        (q95Cell empLast row, q95Cell deptName row, q95Cell diff row) =
          (strC (q95Table (e row)).1, strC (q95Table (e row)).2.1,
            numC (q95Table (e row)).2.2) := by
  obtain ⟨e, he⟩ := E9_5_paper_table
  let g : Fin 3 ≃ Q95Row :=
    { toFun := ![.r1, .r2, .r3]
      invFun := fun r => match r with | .r1 => 0 | .r2 => 1 | .r3 => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun r => by cases r <;> rfl }
  refine ⟨e.trans g, fun row => ?_⟩
  have h := he (e row)
  rw [Equiv.symm_apply_apply] at h
  simp only [Equiv.trans_apply]
  generalize e row = i at h
  refine h.trans ?_
  fin_cases i <;> rfl

/-! ## Example 9.9: the tables `A'` and `A` -/

/-- Row ids of table `A` printed in Example 9.9. -/
inductive Q99ARow : Type
  | a1 | a2 | a3
  deriving DecidableEq

/-- Row ids of table `A'` printed in Example 9.9 (a single row, id 0). -/
inductive Q99ApRow : Type
  | a0
  deriving DecidableEq

/-- Printed table `A` of Example 9.9, plain data: `(dept_name, diff)`.

| id | dept_name | diff |
|----|-----------|------|
| 1  | HR        | 100  |
| 2  | HR        | 150  |
| 3  | Admin     | 0    | -/
def q99A : Q99ARow → String × ℤ
  | .a1 => ("HR", 100)
  | .a2 => ("HR", 150)
  | .a3 => ("Admin", 0)

/-- Printed table `A'` of Example 9.9, plain data: the `last` column, and the foreign key `f`
into `A`.

| id | last   | f |
|----|--------|---|
| 0  | Euclid | 3 | -/
def q99Ap : Q99ApRow → String × Q99ARow
  | .a0 => ("Euclid", .a3)

/-- The cell of attribute `y` (a return variable of the node `n`) in a row of `Γ_N(J)(n)`. -/
noncomputable def q99Cell {n : E9_9_paper_Node} {τ : TypeSide.TSort}
    (y : Var (E9_9_paper_uber.node n).Qa τ)
    (row : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl n))) :
    Mt58.obj.car τ :=
  J58data.sortEquiv J58_sat (.inr τ)
    (((E9_9_paper_uber.bimodule ES).gammaTypeIso.hom.app J58).app
      ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
      ((E9_9_paper_Gamma).obj.map (E9_9_paper_uber.attArrow ES n y) row))

/-- The foreign key `f : A' → A` of the computed result `Γ_N(J)`. -/
noncomputable def q99Key
    (r : (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap))) :
    (E9_9_paper_Gamma).obj.obj (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A)) :=
  (E9_9_paper_Gamma).obj.map
    (E9_9_paper_uber.edgeArrow ES (E9_9_paper_Edge.f : E9_9_paper_Node.Ap ⟶ .A)) r

/-- **Paper, Example 9.9 (result `Γ_N(J)`, l.5800-5830).** There are bijections `eA` and `eAp`
between the rows of the computed tables `A` and `A'` and the printed row ids, such that
* every `A` row `r` has `(dept_name, diff)` equal to the row `eA r` of `q99A`;
* every `A'` row `r` has `last` equal to the `last` cell of the row `eAp r` of `q99Ap`, and its
  foreign key `f` lands on the `A` row whose printed id is the `f` cell of `q99Ap (eAp r)`.
Which is: tables `A` = {1: (HR,100), 2: (HR,150), 3: (Admin,0)}, `A'` = {0: (Euclid, f=3)}. -/
theorem q99_tables :
    ∃ (eA : (E9_9_paper_Gamma).obj.obj
            (E9_9_paper_uber.resultSchema.sortObj ES (.inl .A)) ≃ Q99ARow)
      (eAp : (E9_9_paper_Gamma).obj.obj
            (E9_9_paper_uber.resultSchema.sortObj ES (.inl .Ap)) ≃ Q99ApRow),
      (∀ row,
        (q99Cell (n := .A) (.zero : Var (E9_9_paper_uber.node .A).Qa TSort.str) row,
         q99Cell (n := .A) (.succ .zero : Var (E9_9_paper_uber.node .A).Qa TSort.int) row) =
          (strC (q99A (eA row)).1, numC (q99A (eA row)).2)) ∧
      (∀ r,
        q99Cell (n := .Ap) (.zero : Var (E9_9_paper_uber.node .Ap).Qa TSort.str) r =
            strC (q99Ap (eAp r)).1 ∧
          eA (q99Key r) = (q99Ap (eAp r)).2) := by
  obtain ⟨eA, eAp, hA, hAp⟩ := E9_9_paper_table
  let gA : Fin 3 ≃ Q99ARow :=
    { toFun := ![.a1, .a2, .a3]
      invFun := fun r => match r with | .a1 => 0 | .a2 => 1 | .a3 => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun r => by cases r <;> rfl }
  let gAp : Fin 1 ≃ Q99ApRow :=
    { toFun := fun _ => .a0
      invFun := fun _ => 0
      left_inv := fun i => Subsingleton.elim _ _
      right_inv := fun r => by cases r; rfl }
  refine ⟨eA.trans gA, eAp.trans gAp, fun row => ?_, fun r => ?_⟩
  · have h := hA (eA row)
    rw [Equiv.symm_apply_apply] at h
    simp only [Equiv.trans_apply]
    generalize eA row = i at h
    refine h.trans ?_
    fin_cases i <;> rfl
  · obtain ⟨h1, h2⟩ := hAp r
    refine ⟨?_, ?_⟩
    · refine h1.trans ?_
      have : eAp r = 0 := Subsingleton.elim _ _
      show _ = strC "Euclid"
      rfl
    · have h2' : eA (q99Key r) = 2 := h2
      simp only [Equiv.trans_apply]
      rw [h2']; rfl

end AlgDB.Tables.Query
