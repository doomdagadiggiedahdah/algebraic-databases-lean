# Errata found in "Algebraic Databases"

These are places where the paper (Schultz, Spivak, Vasilakopoulou, Wisnesky, arXiv:1602.03501v3)
says something that is false or inconsistent as printed. We found them by trying to prove the printed
statements in Lean. Item numbers are the paper's.

For each real error the Lean library holds three things, not a silent correction:

1. the statement **as printed**, stated faithfully (a definition of type `Prop`, since it is false);
2. a **proof that it fails**, with a counterexample;
3. a **repaired statement**, proved, with the smallest change that makes it true.

How the names work is explained at the end of [ENCODING.md](ENCODING.md). Names below are the short
forms of the Lean declarations; use the search of your editor, or `scripts/verify/rows.tsv`, to find
them.

There are three kinds:

- **Mathematical error:** the printed claim is false.
- **Typo:** a symbol or word that contradicts the paper's own formulas. We formalise the consistent
  reading.
- **Wording / judgement call:** the printed sentence is false in the generality we read it, but a
  narrower reading, which the authors very likely meant, is true. Only 8.36 is of this kind.

None of this has yet been sent to the authors.

---

## A. Already acknowledged in the paper's Appendix B

These three the authors list themselves. We confirm them in Lean, and supply the repair they
sketch (B.3 describes two ways to repair; we prove the first).

### 4.21 (b): the functor from presentations to theories is not faithful (B.1, B.2)

**Printed.** Remark 4.21 says that the functor `Cxt` from algebraic presentations to algebraic
theories is fully faithful, hence an equivalence.
**Counterexample.** Take the presentation `P` with one sort `p` and one unary symbol `f`, and
`Q` with one sort `q`, one unary symbol `g` and the equation `g(x) = x`. The two maps sending `f` to
`g(x)` and to `x` are different morphisms `P → Q`, but give the same map of theories.
**Repair.** Identify morphisms that are provably equal (a quotient by a congruence). The quotient
is equivalent to the category of theories. Because our `ATheory` has morphisms that preserve finite
products only up to isomorphism, the equivalence is proved with strict morphisms, matching what the
paper means (morphisms on a free monoid of sorts sending base sorts to base sorts).
**Lean.** literal: `R4_21b_paper_claim`; refutation: `R4_21b_paper_claim_false`; repair:
`RB_3_strict_equivalence`, `RB_3_strict_equiv_nonempty`. The appendix example itself is `EB3.errataB3`.

### 4.34: presentations of algebras are not equivalent to the category of algebras (B.1, B.3)

**Printed.** Remark 4.34 says the category of algebra presentations (Def 4.32, with the morphisms of
that definition) is equivalent to `𝒯`-Alg via `κ[Γ]/E'`.
**Counterexample.** One unary function symbol, no equations, with one-variable contexts: the
substitutions `[x := y]` and `[x := f(y)]` are different morphisms of presentations but induce the
same map of algebras once `f(y) = y` is imposed.
**Repair.** The comparison functor is full and essentially surjective. Morphisms up to provable
equality form a quotient category, and that is equivalent to `𝒯`-Alg. A canonical presentation of
any algebra is also proved.
**Lean.** literal: `R4_34_literal`; refutation: `R4_34_literal_false`, `R4_34_not_faithful`; repair:
`R4_34_quot_equivalence` (with `R4_34_toAlg_full`, `R4_34_toAlg_essSurj`, `R4_34_canonical_iso`).
The appendix example itself: `EB3.errataB3` (statement B.3).

### 8.16: the formula for the right closure of bimodules (B.9)

**Printed.** Section 8.16 says the horizontal bicategory is right closed, with `N ▷ P := Γ_N ∘ P`.
Appendix B.9 already says the formula is incorrect.
**Counterexample.** In a schema with one type and one entity, take `P` the unit bimodule. Then
`Γ_N ∘ P` sends an element to the empty set, so it is not a bimodule even up to isomorphism.
**Repair.** Take `Γ_N ∘ P` on entities and `P` on types (the formula of A.4). With it,
postcomposition with `N` has a right adjoint, as claimed.
**Lean.** refutation: `P8_16_erratum` (formula: `P8_16_formula`); repair: `P8_16`,
`rightClosure`, `rightClosure_adjoint`. B.9's non-equivalence remark: `P8_16_nonequiv`.

---

## B. New: mathematical errors we found

### Fig. 2 (the typeside): inconsistent as printed

**Printed.** The fifth axiom of the preordered-ring part reads
`x, y, z : Int ⊢ not((x*z ≤ y*z) and (0 ≤ z)) or (x ≤ y) = T`.
**Counterexample.** Put `z = 0`. Then the premise `x*0 ≤ y*0 and 0 ≤ 0` is true for all `x, y`, so
`x ≤ y = T` for all `x, y`. In particular `1 ≤ 0 = T`, and by the other axioms `1 ≤ 0 = F`, so
`T = F`.
**Repair.** Add the side condition `not(z ≤ 0)` (that is, `0 < z`). The corrected theory is satisfied
by the standard model.
**Lean.** literal: `cancelAx`, `TypeEqs`; refutation: `TypeEqs_inconsistent`; repair: `cancelAxStrict`,
`TypeEqs_strict_paper`, `stdInterp_sat_strict_paper`.
All later examples that use this typeside (5.8(c), 6.3, 7.9, 9.x) use the repair.

### 4.24: the ground terms of `Bool` collapse

**Printed.** Example 4.24 says the ground terms of the typeside are exactly `Bool = {T, F}`, the
strings, and the integers.
**Counterexample.** This is a consequence of the Fig. 2 error: with the printed equations, `T = F`,
so the homs into `Bool` form a one-element set.
**Repair.** Use the repaired Fig. 2. Then the ground terms are in bijection with `Bool`, with
`List (Fin 52)`, and with `Int`. (Strings and integers also work literally.)
**Lean.** literal: `E4_24_bool_literal` (and `_str_literal`, `_int_literal`); repair: `E4_24_bool_paper`,
`E4_24_str_paper`, `E4_24_int_paper`.

### 4.17: the rules 3a, 3b do not generate the relation of Definition 4.16

**Printed.** Remark 4.17 says the substitution rule (3) in Definition 4.16 is equivalent to the pair
of rules 3a (weakening) and 3b (substitute one variable by a term in a separate context).
**Counterexample.** The rules 1, 2, 3a, 3b never contract or duplicate variables, so they cannot
derive what rule 3 derives along a map that identifies two variables. Hence the two relations differ.
**Repair.** State 3b with the term `u` over the same context as the result (`Θ, Ψ`). This is
equivalent to rule 3.
**Lean.** literal: `PrintedIff`, `LiteralClosed`, `LiteralEquiv`; refutation:
`literal_subst_closed_iff_false`; repair: `subst_closed_iff`, `literal_of_repaired`.

### 4.19: a presentation misses the unit law

**Printed.** The presentation of monoid actions (page with Example 4.19) lists the associativity
law of the action, but not the unit law `α(η, p) = p`.
**Counterexample.** Let the monoid be trivial, the sort `Bool`, and `α` constantly `false`. It
satisfies every printed equation, but `α(η, true) = false ≠ true`, so it is not a monoid action.
**Repair.** Add the unit equation.
**Lean.** literal: `E4_19_paper_claim`; refutation: `E4_19_counterexample`, `E4_19_paper_claim_false`;
repair: `monActEqsFixed`, `E4_19_repaired`.

### 6.15: the canonical presentation of an instance

**Printed.** Remark 6.15 presents any instance `I` by one-variable equations `x.f = I(f)(x)`.
**Counterexample.** If the type side has an operation of arity greater than one, for example
addition, the presented instance has a type algebra different from that of `I`, so it is not
isomorphic to `I`.
**Repair.** Also add the type-side equations of Remark 4.34. Then the presentation is isomorphic to `I`.
**Lean.** literal: `R6_15_canonicalPres` (unamended), refutation: `R6_15_literal_false`;
repair: `R6_15_canonicalPres_paper`, `R6_15_canonical_iso_paper`.

### 6.18: "exactly two transforms"

**Printed.** Example 6.18 says there are exactly two transformations `I' ⇒ I`, namely
`[e' := e]` and `[e' := e.wrk.sec]`.
**Counterexample.** The substitution `[e' := e]` is not a valid transformation, and there is exactly
one transformation `I' ⇒ I`. In the opposite direction, `I ⇒ I'`, there are exactly two, which is
probably what was meant.
**Repair.** Say "exactly one" in the printed direction, or reverse the direction.
**Lean.** refutation: `E6_18_paper_claim_false`; repairs: `E6_18_paper_transforms`,
`E6_18_paper_range`, `E6_18_paper_reverse`.

### 6.4 and 6.5: the instance `J̄`

**Printed.** Example 6.4 defines `J̄` as `J` with the employee `e7` removed.
**Counterexample.** In `J`, the manager of `e6` is `e7`. After removing `e7`, `mgr(e6)` is undefined,
so `J̄` is not an instance.
**Repair.** Choose a new manager for `e6`. The only choices that satisfy the equations of Example 5.8
are `e4` and `e6`. Example 6.5 (`J̄` is ground, `J` is not) is proved for each valid choice.
**Lean.** `Jbar_literal_illdefined`, `validRepair_iff`, and the statements in the 6.4 and 6.5 rows.

### 8.35 (right-hand case): the span form

**Printed.** Corollary 8.35 says that the right adjoints between instance categories over a typeside
are exactly the functors of the form `Π_G ∘ Δ_F`, given by a span of schema maps, and that this
inclusion is an equivalence.
**Counterexample.** Take a legitimate typeside with finite products, a schema `S` with no entities
and a schema `R` with one entity. Every span form gives a subsingleton at `r`, but `Δ ∘ Π` along a
cospan gives two rows. The paper's own proof (via 8.34) produces a cospan, not a span.
**Repair.** The form is `Π_F ; Δ_G` over a cospan. This is proved to be an equivalence. The left-hand
case (8.35(L)) is true as printed.
**Lean.** literal: `C8_35_right_paper`, refutation: `C8_35_right_paper_false_fp`;
repair: `C8_35_right`.

### 9.5(b) and 9.9: worked tables

Three slips in the worked examples. They are corrected in the formalised tables.

- 9.5(b): the first row of the worked table names `e1` where `e2` is meant.
- 9.9: the direction of `N(f)` is reversed (it goes from `I` to `I'` in the formalisation).
- 9.9: `dept_name := e.wrk.name` contradicts the paper's own table, which shows the department name
  `d.name`.

**Lean.** `E9_5_paper_table`, `E9_9_paper_table`, `E9_9_paper_uber`.

---

## C. Wording / judgement call

### 8.36: parametric right adjoints

**Printed.** Remark 8.36 says every parametric right adjoint from `R`-instances to `S`-instances is
isomorphic to `Σ_dopf ∘ Δ ∘ Π`.
**Counterexample.** A constant functor is a parametric right adjoint but is not of that form.
**Repair.** Require the functor to commute with the type algebras: `H ∘ restrictAlg S ≅ restrictAlg R`,
as in Corollary 8.35. With that, the statement is proved.
**Why this is a wording judgement.** The paper works throughout over a fixed typeside, so a functor
that ignores the type algebras is outside "our setting". The authors most likely meant the typed
reading. We cannot decide that for them, so we mark the row as a judgement call, not an error.
**Lean.** literal: `R8_36_paper`; refutation: `R8_36_refutation`, `R8_36_paper_refuted`;
repair: `R8_36_paper_typed`.

---

## D. Typos

| Item | Printed | Intended |
|---|---|---|
| 2.5 | "right action of 𝒟 on M, left action on N" | the opposite, as in the coequaliser maps and the paper's own convention in Section 2.3 |
| 2.9 | "left adjoint" | right adjoint (the displayed bijection gives a right adjoint) |
| 2.11 | the text types the proarrows as `M : A ⇸ B`, `N : C ⇸ D` for frames `f : A → B`, `g : C → D` | the figure and formula (8) need `M : A ⇸ C` and `N : B ⇸ D`; we use these |
| 7.7 | the printed claim that this instance has a larger Type-algebra than `I` | `J` (the instance of Example 6.3) |
| 8.25(b) | `Γ_N(I) ≅ J ▷ N` | `N ▷ I` (`J` is not bound; `▷` needs a shared codomain) |

**Lean.** 2.5: `S2_5`; 2.9: `RightClosed`, `LeftClosed`; 8.25(b): `S8_25`, `gamma_iso_rightClosure`;
7.7: the Example 7.7 rows.

---

## E. Looked wrong, is true

- In Section 4.46, the claim that the collage of a presented profunctor is a full subcategory looked
  suspicious, because the presentation might equate sorts across the two sides. It is true: the
  presentation has no constants of the second side's sorts, so equations only relate terms of the
  first side. Proved by induction on derivations (`ProfPresentation.prof`, row 4.46).

## F. Not errata: encoding differences

Two statements fail only because our Lean setting is more general than the paper's. They are not
paper errors. They are listed in [ENCODING.md](ENCODING.md):
4.14 (the adjunction fails for non-strict morphisms; the paper's theories are strict, and the strict
statement is proved) and 4.43 (the adjunction restricts only for the canonical adjoint).

The Lean names above were checked against the source, except those in the 6.4 and 6.5 entry
and the abbreviated ones in section D, which name the group of declarations of that item.
