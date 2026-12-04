# CQL output vs the paper's printed tables

Method: `runner/compare.py` checks (1) columns per entity, (2) row counts per entity, (3) the
multiset of values in every attribute column (labelled nulls abstracted), and (4) searches for an
isomorphism: a bijection on row IDs per entity and on labelled nulls that preserves every
attribute cell and every foreign-key cell. Raw output: `out/compare.txt`. Run 2026-12-01 with CQL
`83768e7` plus the opt-in precedence patch (see README).

## Summary

| example | CQL program | rows per entity (paper = CQL) | attrs | FK iso | verdict |
|---|---|---|---|---|---|
| Ex 6.3 / Fig. 4, J | `cql/fig4_J.cql` | Emp 7, Dept 3 | OK | found | **MATCH** |
| Ex 7.8, Π_G J | `cql/ex7_8_PiG_J.cql` | Emp 7, Dept 3, QR 3 | OK | found | **MATCH** |
| Ex 7.10, Δ_F Π_G J | `cql/ex7_10_DeltaF_PiG_J.cql` | A 3 | OK | found (no FKs) | **MATCH** |
| Ex 7.7 / Fig. 6, Σ_H J | `cql/ex7_7_SigmaH_J.cql` | Emp 7, Dept 3, Team 4 | OK | found | **MATCH** |

No mismatches. Nothing in the paper's four tables disagrees with CQL.

## Per example

**Fig. 4, J.** Isomorphism d1↦2, d2↦1, d3↦0, e1..e7 ↦ 3,5,9,6,4,7,8, x ↦ ?0. CQL accepts J as
a model of S (all three path equations and the observation equation hold). CQL's type algebra:
`150 ≤ x = true`, `x ≤ x = true`. This agrees with the paper's `κ[x : Int]/(150 ≤ x = ⊤)` (line
~2958): the first equation is the e6 instance of `sal ≤ mgr.sal`, the second the e7 instance, which
is a theorem of the paper's ordered-ring typeside anyway.

**Ex 7.8, Π_G J (priority).** QR = {(e2,d1), (e6,d1), (e6,d2)}, i.e. qr1↦11, qr2↦12, qr3↦10;
Emp and Dept are unchanged, as the paper says; the type algebra is unchanged (Remark 7.6). The
paper's wording ("the ones that satisfy the supplementary equations") checks by hand on all
4 Admin employees × 3 departments:

| f \ g (sec.sal) | d1 (300) | d2 (150) | d3 (100) |
|---|---|---|---|
| e2 Noether 200 | ⊤ in | ⊥ | ⊥ |
| e4 Turing 400 | ⊥ | ⊥ | ⊥ |
| e6 Euclid 150 | ⊤ in | ⊤ in | ⊥ |
| e7 Hypatia x | `x ≤ 300` not provable | `x ≤ 150` not provable | `x ≤ 100` refutable only with ring axioms; not provable |

The rows for Hypatia are worth knowing for the Lean statement: they drop out because `x ≤ 300`
and `x ≤ 150` are **not derivable** in `κ[x]/(150 ≤ x = ⊤)` (x = 400 and x = 200 are models), not
because they are false. The Π-row condition is "equation provable in J's type algebra". CQL's java
typeside is weaker than Fig. 2 (no symbolic ordered-ring axioms), but since none of the three
Hypatia conditions is provable in the stronger theory either, the result is the same. A Lean
formalisation that uses ℤ-valued semantics (evaluating x) instead of the presented algebra would
get a different, x-dependent QR.

**Ex 7.10, Δ_F Π_G J.** A = {(Noether, HR, 100), (Euclid, HR, 150), (Euclid, Admin, 0)};
qr1↦1, qr2↦2, qr3↦0. `diff = g.sec.sal − f.sal` was encoded as `plus(g.sec.sal, neg(f.sal))`.
All values are ground (no Hypatia rows), so the type algebra plays no role in the printed values.

**Ex 7.7, Σ_H J.** 4 teams with t1↦10, t2↦12, t3↦13, t4↦11; nulls t_i.col ↦ ?1..?4 (four fresh
Str indeterminates, as the paper says). Team membership: {Gauss, Newton} (IT), {Noether, Turing}
(Admin), {Euclid, Hypatia} (Admin), {Einstein} (HR), matching the paper's "one team for HR, one
for IT, two for Admin". The Σ type algebra keeps J's two equations and adds no new ones.

## Caveats (not mismatches)
- The answer key depends on one local patch to CQL's completion prover (precedence padding, see
  README). It changes rule orientation only, not the theory. Without it, `pi` refuses to run on
  this schema.
- Paper's Fig. 6 header lists Team columns as `col, bel` and the Emp column `on`. The transcription
  in `paper-tables/ex7_7_SigmaH_J.json` uses those names; CQL uses the same names.
- The paper prints only QR for Π_G J; the Emp/Dept tables in `paper-tables/ex7_8_PiG_J.json` are
  copied from Fig. 4 per the paper's text (Π_G(J)(Emp) = J(Emp), Π_G(J)(Dept) = J(Dept)).
