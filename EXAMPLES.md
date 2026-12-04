# The paper's worked examples, table by table

This page is for a reader who wants to check the formalisation against the paper without opening
Lean. For each worked example that prints a table, it shows the table (re-typeset from the Lean
data, row ids and cells as in the Lean file), the Lean theorem that pins it down, and anything that
differs from the paper. The theorems live in four files:

| file | examples |
|---|---|
| `AlgDB/Tables/J.lean` | 6.3 / Fig. 4 (instance `J`), 6.4 (instance `J̄`) |
| `AlgDB/Tables/I.lean` | 6.16 / Fig. 5, 6.17, 6.18 |
| `AlgDB/Tables/Migration.lean` | 7.7 / Fig. 6, 7.8, 7.10 |
| `AlgDB/Tables/Query.lean` | 9.5, 9.9 |

Line numbers refer to `ref/paper.txt` (not included; `scripts/get-paper.sh` downloads arXiv v3 and creates it). The independent CQL runs mentioned below are in
[oracle/](oracle/README.md); the full comparison is [oracle/COMPARISON.md](oracle/COMPARISON.md).

## How to read a table theorem

The model's rows are not literally `e1, e2, ...`: they are objects of functors, elements of
quotients, or generated ids. So every theorem here has one of two shapes.

- **"There is a bijection `φ` from the model's rows to the literal rows below, and under `φ` every
  column of the model is the printed column."** Because the bijection is part of the statement, it
  fixes the number of rows and shows that the printed rows are pairwise distinct. The paper says the
  row ids are labels (for 9.5 it says so explicitly), so the bijection is existential, not a
  specific naming.
- **Cells of a type sort** (strings, integers) are elements of the type algebra of the instance, not
  raw Lean strings. `strC "HR"` is the string constant `HR` and `numC 100` the integer constant
  `100` of that algebra; `x` is the labelled null (`xnull`).

Three encoding facts apply to every example below (see also [ENCODING.md](ENCODING.md)).

1. **Corrected typeside.** All instances are over the repaired typeside `ES` (`TypeEqs_strict_paper`),
   because Fig. 2 as printed is inconsistent. See [ERRATA.md](ERRATA.md), "Fig. 2 (the typeside)".
2. **Null cells.** Hypatia's salary is the labelled null `x`. It is a generator of the type algebra
   `κ[x : Int]/(150 ≤ x = ⊤)`, not a number, and no comparison `x ≤ 300` or `x ≤ 150` is provable.
3. **Fresh terms.** Where the paper prints `t1.col, ..., t4.col` (Fig. 6), the Lean statement says
   that the four cells are pairwise different and none is a constant of `J`'s type algebra.

---

## Example 6.3 / Figure 4: the instance `J`

Paper lines 2870-2935 (tables), 2955-2975 (type algebra).
Lean: `AlgDB.Tables.J.J_table`, file `AlgDB/Tables/J.lean`.

Emp:

| id | last | wrk | mgr | sal |
|----|------|-----|-----|-----|
| e1 | Gauss | d3 | e1 | 250 |
| e2 | Noether | d2 | e4 | 200 |
| e3 | Einstein | d1 | e3 | 300 |
| e4 | Turing | d2 | e4 | 400 |
| e5 | Newton | d3 | e1 | 100 |
| e6 | Euclid | d2 | e7 | 150 |
| e7 | Hypatia | d2 | e7 | x |

Dept:

| id | name | sec |
|----|------|-----|
| d1 | HR | e3 |
| d2 | Admin | e6 |
| d3 | IT | e5 |

**What `J_table` proves.** There are bijections from the rows of `J(Emp)` and `J(Dept)` to the seven
`Emp` and three `Dept` names above, and under them the foreign keys `wrk`, `mgr`, `sec` are the
literal functions `wrk`, `mgr`, `sec` of the file, and the attributes `sal`, `last`, `name` are the
literal cells read in `J`'s type algebra.

**Encoding.** `sal(e7)` is `xnull`. The type algebra is `κ[x : Int]/(150 ≤ x = ⊤)` over the corrected
typeside.

**Disagreement with the paper.** None.

**Oracle.** CQL accepts `J` as a model of the schema and finds an isomorphism with the paper's
tables (Emp 7 rows, Dept 3 rows, all attribute columns equal, foreign keys preserved): MATCH. Its
type algebra has `150 ≤ x = true`, as in the paper.

## Example 6.4: the instance `J̄`

Paper lines 2981-2983.
Lean: `AlgDB.Tables.J.Jbar_table`, file `AlgDB/Tables/J.lean`.

`J̄` is `J` with `e7` removed. Its tables are those of Fig. 4 without the row `e7`, and with the
type algebra of constants only (so `sal`, `last`, `name` are plain numerals and strings):

| id | last | wrk | mgr | sal |
|----|------|-----|-----|-----|
| e1 | Gauss | d3 | e1 | 250 |
| e2 | Noether | d2 | e4 | 200 |
| e3 | Einstein | d1 | e3 | 300 |
| e4 | Turing | d2 | e4 | 400 |
| e5 | Newton | d3 | e1 | 100 |
| e6 | Euclid | d2 | **m** | 150 |

The `Dept` table is as in Fig. 4 (`sec` still points to `e3`, `e6`, `e5`).

**What `Jbar_table` proves.** For every `m` with `ValidRepair m`, there are bijections onto
`e1..e6`, `d1..d3`, and each column is the literal one above with `e6.mgr = m`.

**Encoding: the repair parameter.** In `J`, `e6.mgr = e7`. After removing `e7` the paper does not say
what `e6.mgr` is, so `J̄` as printed is not an instance. The theorem is parametric in the choice
`m`, constrained by `ValidRepair m`, which says the data satisfy the four equations of Example 5.8.
Working these out by hand gives exactly `m ∈ {e4, e6}`; the theorem holds for both. The hypothesis is
satisfiable (`E6_4_exists_instance`) and forced by the paper's own equations, not an extra assumption.

**Disagreement with the paper.** Yes: the printed `J̄` is ill-defined. See [ERRATA.md](ERRATA.md),
"6.4 and 6.5: the instance `J̄`". The literal reading is refuted by `Jbar_literal_illdefined`.

**Oracle.** None (the oracle covers `J`, not `J̄`).

---

## Example 6.16 / Figure 5: the presented instance `I`

Paper lines ~3094-3180.
Lean: `AlgDB.Tables.I.Fig5_table`, file `AlgDB/Tables/I.lean`.

`I = <e : Emp, d : Dept> / E_I`. The row labels are the printed terms. The table below is the
literal data `wrkCol`, `mgrCol`, `secCol`, `termE`, `termDept`.

Emp:

| id | wrk | mgr | last | sal |
|----|-----|-----|------|-----|
| e | e.wrk | e.mgr | e.last | e.sal |
| e.mgr | e.wrk | e.mgr | e.mgr.last | e.mgr.sal |
| d.sec | d | d.sec.mgr | d.sec.last | d.sec.sal |
| d.sec.mgr | d | d.sec.mgr | d.sec.mgr.last | d.sec.mgr.sal |
| e.wrk.sec | e.wrk | e.wrk.sec.mgr | e.wrk.sec.last | e.wrk.sec.sal |
| e.wrk.sec.mgr | e.wrk | e.wrk.sec.mgr | e.wrk.sec.mgr.last | e.wrk.sec.mgr.sal |

Dept:

| id | name | sec |
|----|------|-----|
| d | d.name | d.sec |
| e.wrk | Admin | e.wrk.sec |

(The `last` and `sal` cells of row `x` are the terms `x.last` and `x.sal`; the paper prints "..." in
the last rows and the Lean file completes them by the same pattern.)

**What `Fig5_table` proves.** `rowE` and `rowD` are bijections from the six `Emp` and two `Dept`
names to the elements of `I(Emp)`, `I(Dept)`, so there are exactly these rows and no repeats. Each
row is the class of its printed term; `wrk`, `mgr` (on `Emp`) and `sec` (on `Dept`) are the literal
functions; `last` and `sal` of row `x` are `x.last`, `x.sal`; the `name` cell is `Admin` on `e.wrk`
and `d.name` on `d`.

**Encoding.** The carrier is a quotient of terms, so the statement goes through the explicit
bijections `rowE`, `rowD`. The `d.sec.wrk` cell, printed as "d.sec.wrk = d", is the entry `d`.

**Disagreement with the paper.** None.

**Oracle.** None.

## Example 6.17: the transforms `I → J`

Paper lines ~3186-3201.
Lean: `AlgDB.Tables.I.Ex617_table`, file `AlgDB/Tables/I.lean`.

A transform `I → J` is determined by where it sends `e` and `d`, i.e. by a pair `(ε, δ)` of rows
of `J(Emp) × J(Dept)` (21 pairs). The valid pairs are:

| ε (image of e) | δ (image of d) |
|----|----|
| e6 | d1 |
| e2 | d1 |
| e6 | d2 |

**What `Ex617_table` proves.** `Nat.card (JEmp × JDept) = 21`; the map `genPair` from transforms to
pairs is injective; a pair is realised by a transform exactly when it is one of the three above (so
`(e7, d1)` is not realised); and `Nat.card (I58 ⟶ J58) = 3`.

**Encoding.** The row names of `J` are the literal inductives `JEmp`, `JDept`, identified with the
carriers by `JEmp.equiv`, `JDept.equiv`.

**Disagreement with the paper.** None; the paper's count is right.

**Oracle.** None directly. (The `x ≤ ...` cells for Hypatia drop out for the same reason as in 7.8:
the inequality is not derivable.)

## Example 6.18: transforms between `I'` and `I`

Paper lines ~3202-3222.
Lean: `AlgDB.Tables.I.Ex618_table` and `AlgDB.Tables.I.Ex618_reverse_table`, file `AlgDB/Tables/I.lean`.

`I' = <e' : Emp> / {e'.wrk.name = Admin, (e'.sal ≤ e'.wrk.sec.sal) = ⊤}`. The paper says there are
exactly two transforms `I' → I`, namely `[e' := e]` and `[e' := e.wrk.sec]`.

| direction | transforms found in Lean |
|---|---|
| `I' → I` (as printed) | exactly one: `e' := e.wrk.sec` |
| `I → I'` (opposite) | exactly two: `e := e'` and `e := e'.wrk.sec` |

**What `Ex618_table` proves.** `evalGen'` is injective; its range is `{e.wrk.sec}`; the assignment
`e' := e` is realised by no transform; `Nat.card (I'58 ⟶ I58) = 1` and it is not `2`.
**What `Ex618_reverse_table` proves.** `Phi` is injective with range `{e', e'.wrk.sec}`, these two are
different, and `Nat.card (I58 ⟶ I'58) = 2`.

**Why `[e' := e]` fails.** It would need `e.sal ≤ e.wrk.sec.sal`, but `I` only knows
`e.sal ≤ d.sec.sal`, and `e.wrk` and `d` are distinct rows of Fig. 5.

**DISAGREEMENT with the paper.** The paper's "exactly two" is false in the direction printed; the
two it lists are right in the other direction. See [ERRATA.md](ERRATA.md), "6.18: exactly two
transforms". The Lean file reports this and does not hide it.

**Oracle.** None.

---

## Example 7.7 / Figure 6: `Σ_H J`

Paper lines 3640-3725, 3733-3826.
Lean: `AlgDB.Tables.Migration.fig6_Sigma_H_J`, file `AlgDB/Tables/Migration.lean`.

Emp (new column: `on`):

| id | last | wrk | mgr | sal | on |
|----|------|-----|-----|-----|----|
| e1 | Gauss | d3 | e1 | 250 | t1 |
| e2 | Noether | d2 | e4 | 200 | t2 |
| e3 | Einstein | d1 | e3 | 300 | t3 |
| e4 | Turing | d2 | e4 | 400 | t2 |
| e5 | Newton | d3 | e1 | 100 | t1 |
| e6 | Euclid | d2 | e7 | 150 | t4 |
| e7 | Hypatia | d2 | e7 | x | t4 |

Dept:

| id | name | sec |
|----|------|-----|
| d1 | HR | e3 |
| d2 | Admin | e6 |
| d3 | IT | e5 |

Team (new table):

| id | bel | col |
|----|-----|-----|
| t1 | d3 | t1.col |
| t2 | d2 | t2.col |
| t3 | d1 | t3.col |
| t4 | d2 | t4.col |

**What `fig6_Sigma_H_J` proves.** There are bijections from the Emp, Dept and Team rows of `Σ_H J`
onto `e1..e7`, `d1..d3`, `t1..t4` such that: the original rows keep their names (`ηEmp i ↦ e_(i+1)`,
`ηDept i ↦ d_(i+1)`); every foreign key (`mgr`, `wrk`, `on`, `sec`, `bel`) is the printed function
row by row; every attribute (`sal`, `last`, `name`) is the printed cell, with `sal(e7)` the null `x`;
and the column `col` has four pairwise different cells, none in the image of `J`'s string constants.

**Encoding.** The `col` cells are the fresh terms `t1.col..t4.col`. The Lean statement does not name
them; it states the property that makes them fresh (pairwise different, not constants). This is
equivalent given freeness of the new type-algebra generators.

**Disagreement with the paper.** None.

**Oracle.** MATCH. CQL yields 4 teams, with `col` as four fresh `Str` indeterminates; team membership
is {Gauss, Newton} (the IT team), {Noether, Turing} and {Euclid, Hypatia} (two Admin teams),
{Einstein} (HR). The type algebra keeps `J`'s two equations and adds none.

## Example 7.8: the table QR of `Π_G J`

Paper lines 3827-3858.
Lean: `AlgDB.Tables.Migration.fig_7_8_Pi_G_J`, file `AlgDB/Tables/Migration.lean`.

| id | f (Emp) | g (Dept) |
|----|---------|----------|
| qr1 | e2 | d1 |
| qr2 | e6 | d1 |
| qr3 | e6 | d2 |

**What `fig_7_8_Pi_G_J` proves.** There is a bijection from the model's QR rows onto `qr1, qr2, qr3`
under which the columns `f` and `g` (read in `J` through the counit) are the printed ones; and the
counit `Δ_G K → J` is bijective at `Emp` and at `Dept`, which is the paper's statement that the Emp
and Dept tables of `Π_G J` are those of `J`.

**Encoding.** The paper says the names `qr_i` are not canonical, hence the existential bijection. The
bijection is built from `Mig_rows_equiv`: the model's pair-of-indices map is injective and has the
same image as the literal rows.

**Note on Hypatia.** The pairs involving `e7` drop out because `x ≤ 300` and `x ≤ 150` are not
derivable in `κ[x]/(150 ≤ x = ⊤)` (they are not false). A semantics that evaluates `x` as a number
would get an `x`-dependent QR.

**Disagreement with the paper.** None.

**Oracle.** MATCH (QR has 3 rows, Emp 7, Dept 3; isomorphism found). CQL's own check by hand over all
12 Admin-employee/department pairs gives the same three rows.

## Example 7.10: the table A of `Δ_F Π_G J`

Paper lines 3866-3902.
Lean: `AlgDB.Tables.Migration.fig_7_10_Delta_F_K`, file `AlgDB/Tables/Migration.lean`.

| id | emp_last | dept_name | diff |
|----|----------|-----------|------|
| qr1 | Noether | HR | 100 |
| qr2 | Euclid | HR | 150 |
| qr3 | Euclid | Admin | 0 |

**What `fig_7_10_Delta_F_K` proves.** There is a bijection from the model's `A` rows onto
`qr1, qr2, qr3`, the one of `fig_7_8_Pi_G_J` (`Δ_F` only precomposes, so `A` and `QR` are the same
set of rows), and the three columns, read in `J`'s type algebra, are the printed cells (`strC` for
the two name columns, `numC` for `diff`).

**Encoding.** `diff` is `d.sec.sal − e.sal` computed in `J`'s algebra. All three values are ground
(no row involves `x`).

**Disagreement with the paper.** None.

**Oracle.** MATCH (A has 3 rows; no foreign keys).

---

## Example 9.5: the query result `Γ_Q(J)(∗)`

Paper lines 5660-5675.
Lean: `AlgDB.Tables.Query.q95_table`, file `AlgDB/Tables/Query.lean`.

| id | emp_last | dept_name | diff |
|----|----------|-----------|------|
| 1 | Noether | HR | 100 |
| 2 | Euclid | HR | 150 |
| 3 | Euclid | Admin | 0 |

**What `q95_table` proves.** There is a bijection from the rows of the computed `Γ_Q(J)(∗)` onto the
ids `1, 2, 3` such that, for each row, the triple of cells `(emp_last, dept_name, diff)`, read in
`J`'s type algebra, is the printed row (`q95Table`). The bijection fixes the number of rows at three
and shows they are distinct.

**Encoding.** Cells are read through the type part of the bimodule (`gammaTypeIso`) at the attribute
arrow of the result schema, as the paper reads them off through `M_r`. They are compared with
`strC` / `numC`, not with raw Lean values. The bijection is existential, since the paper says the
row ids are arbitrary.

**Disagreement with the paper.** The result table itself matches. ERRATA.md records a slip in the
worked example around it (in 9.5(b), the first row of the worked table names `e1` where `e2` is
meant), which is corrected in the formalisation. See [ERRATA.md](ERRATA.md), "9.5(b) and 9.9: worked
tables".

**Oracle.** None directly. The same three rows are the table of Example 7.10 (above), which CQL
reproduces.

## Example 9.9: the result `Γ_N(J)`

Paper lines 5800-5830.
Lean: `AlgDB.Tables.Query.q99_tables`, file `AlgDB/Tables/Query.lean`.

Table `A`:

| id | dept_name | diff |
|----|-----------|------|
| 1 | HR | 100 |
| 2 | HR | 150 |
| 3 | Admin | 0 |

Table `A'` (foreign key `f` into `A`):

| id | last | f |
|----|------|---|
| 0 | Euclid | 3 |

**What `q99_tables` proves.** There are bijections `eA`, `eAp` from the computed rows of `A` and `A'`
onto the printed ids such that every `A` row has `(dept_name, diff)` equal to the printed row; every
`A'` row has `last` equal to the printed cell, and its foreign key `f` lands on the `A` row whose
printed id is the `f` cell of the printed row (so row 0 points to row 3).

**Encoding.** As for 9.5. The columns `dept_name`, `diff` are the return variables of the node `A`
(`Var.zero : str`, `Var.succ Var.zero : int`).

**Disagreement with the paper.** Yes, two slips in the query text, not in the table. The printed
`dept_name := e.wrk.name` contradicts the paper's own table (it would give `Admin` throughout); the
formalised query uses `d.name`, as in 9.5, and the theorem follows the printed table. Also, the
direction of `N(f)` is reversed in the formalisation (it goes from `I` to `I'`). See
[ERRATA.md](ERRATA.md), "9.5(b) and 9.9: worked tables".

**Oracle.** None.

---

## How to check

Build the module for an example and print the axioms of its theorem. Each should show only the
standard three (`propext`, `Classical.choice`, `Quot.sound`).

```
lake build AlgDB.Tables.J
lake build AlgDB.Tables.I
lake build AlgDB.Tables.Migration
lake build AlgDB.Tables.Query
lake build AlgDB.All
```

and, in a file that imports the module:

```lean
import AlgDB.Tables.Query   -- or whichever module holds the theorem
#print axioms AlgDB.Tables.J.J_table
#print axioms AlgDB.Tables.J.Jbar_table
#print axioms AlgDB.Tables.I.Fig5_table
#print axioms AlgDB.Tables.I.Ex617_table
#print axioms AlgDB.Tables.I.Ex618_table
#print axioms AlgDB.Tables.I.Ex618_reverse_table
#print axioms AlgDB.Tables.Migration.fig6_Sigma_H_J
#print axioms AlgDB.Tables.Migration.fig_7_8_Pi_G_J
#print axioms AlgDB.Tables.Migration.fig_7_10_Delta_F_K
#print axioms AlgDB.Tables.Query.q95_table
#print axioms AlgDB.Tables.Query.q99_tables
```

To re-run the CQL answer keys, see [oracle/README.md](oracle/README.md).
