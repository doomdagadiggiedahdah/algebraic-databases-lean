# Encoding choices

A formal statement can differ in form from the paper's sentence and still say the same thing. This page
lists every such choice that recurs. For each one: what the paper says, what Lean does, why it is
harmless, and which paper items it touches. Item numbers are the paper's. The per-item table
`scripts/verify/rows.tsv` maps every paper item to its Lean declarations.

None of these is a paper error. For those, see [ERRATA.md](ERRATA.md).

## 1. Up to isomorphism, where the paper is strict

**Paper.** Many equations between functors, bimodules or 1-cells are written as equalities.
**Lean.** The statement asks for a natural isomorphism, given as data, or a weak (bicategorical)
structure with isomorphisms in place of equalities. Strictness is proved separately where it is cheap
(for example `Bicategory.Strict` instances for 8.9, and the strictification theorem B.8).
**Why harmless.** The paper's own Appendix B concedes that bimodules compose only up to isomorphism
(B.4 to B.6), and categorical statements are invariant under isomorphism. For strict bimodules as
printed (Def 8.3 and Prop 8.24) the strict statement is also stated.
**Rows.** 2.8, 2.21, 3.1(b), 4.5, 8.3, 8.4, 8.9, 8.10, 8.11, B.5, B.6, B.8, 8.25(a), X8.a.

## 2. "Equivalence" where the paper says "isomorphism" of categories

**Paper.** Several results are written as an isomorphism of categories (an inverse pair of functors
with equalities).
**Lean.** The same functors are shown to be equivalences of categories.
**Why harmless.** This is strictly weaker than the printed claim. It is the natural notion for the weak
bimodules above, and it is what the paper's applications use. We say it plainly: where the printed
claim is a strict isomorphism of categories, our statement is weaker.
**Rows.** 6.10(b), 4.30 (finiteness moved onto the Kleisli object; re-audited), 6.6, 7.2, 8.10, 8.20.

## 3. Isomorphisms stated as existence, naturality not stated

**Paper.** "X is isomorphic to Y", often meaning naturally isomorphic.
**Lean.** Often `Nonempty (X ≅ Y)` for each object. In many rows a natural isomorphism is given, in
others only objectwise.
**Why harmless.** For the downstream uses in the paper an objectwise isomorphism suffices. Where the
paper's later argument needs naturality, a sibling statement with naturality was added (rule below).
The weakness is real, though: a reader who wants naturality must check that the row has it.
**Rows.** 2.2 (formulas (1) and (2) are objectwise), 2.5 (naturality siblings added), 4.36, 6.11(a),
7.3(c), 7.11 (no naturality-in-I statement), 8.18.

## 4. Contexts: finite lists, plus a general-context sibling

**Paper.** Contexts may be any `S`-sorted set of variables (Def 4.6), possibly infinite. Definitions
4.13 and 4.32 and Remark 4.34 use them.
**Lean.** The main development uses finite contexts, as lists of sorts with de Bruijn variables.
For possibly infinite contexts there is a second development (`ICtx`, `ICxt`, `IAlgPres`, and
`AlgDB/Paper/D4_32_general.lean`), and the two are related by full and faithful embeddings.
**Why harmless.** Finite contexts are the case used in all the paper's examples. For 4.32 the general
statement is proved in the sibling, so the finite one is a special case, not a replacement.
**Rows.** 4.6, 4.10, 4.13, 4.32, 4.34.

## 5. Added hypothesis `HasFiniteProducts`

**Paper.** Sections 8.25 and 8.26 speak of "the" identification of bimodules with instances, with no
comment on products in the type theory.
**Lean.** The category `𝒯` (the paper's `Type`) is assumed to have finite products where the
argument builds the identification.
**Why harmless.** A (finitely presented) algebraic theory has finite products by Definition 3.1,
so the hypothesis holds in the paper's setting. Stating it makes the dependency visible.
**Rows.** 8.25, 8.26, 3.4, 3.5.

## 6. One universe, small categories, more general theories

**Paper.** Category theory is done without universe bookkeeping; "small" is used loosely.
**Lean.** Small categories are `Type u`-small, with one universe `u` for objects and morphism sets
(and `Type w` for profunctors). Some results are stated for every small category `𝒯` in place of an
algebraic theory (more general, so the paper's case is a special case); where the paper's category is
a strict theory or a full subcategory, a `_paper` sibling (see the naming rule below) gives it exactly.
**Why harmless.** Generalising a hypothesis only strengthens a theorem. The sibling restores the exact
printed object when the result is about the category itself and not about every object in it.
**Rows.** 2.2, 2.13, 3.1(b), 3.7, 3.9(a), 5.2, 6.6.

## 7. The double category of 2.30 may have extra objects

**Paper.** For a double category with the stated property, `H(D)` has exactly the objects of `D`.
**Lean.** The general structure (`PseudoDoubleCat`) lets the horizontal bicategory have objects
outside the image of `ob : V → H`. The statement for 2.30 therefore assumes that `ob` is surjective,
which is the paper's situation.
**Why harmless.** The extra hypothesis is exactly what the paper's sentence presupposes.
**Rows.** 2.30, 2.31.

## 8. Two parallel worlds, joined by bridge theorems

**Paper.** Schemas and instances are defined semantically (as functors, Sections 5 to 8) and also
presented by equations (Sections 4, 6, 9), and the two are freely identified.
**Lean.** `AlgDB/Defs` holds the semantic definitions, `AlgDB/Syntax` and `AlgDB/Pres` hold the
presented ones. Bridge theorems relate them: the presented instance interpreted in the semantic world
(`instSem`, Remark 6.13) and the equivalences of 4.22, 6.7 and 6.19.
**Why harmless.** The identification is a theorem here, not an assumption. A few examples are
formalised on one side only; where this is so, the row says so.
**Rows.** 4.22, 6.6, 6.7, 6.13, 6.19, 9.5(a), 9.6(b).

## 9. Smaller recurring choices

- **Curried profunctors.** `Prof C D := Cᵒᵖ ⥤ D ⥤ Type`, equivalent to the paper's functors out of a
  product (2.1, 3.10, 5.2). Rows: 2.1, 5.2, 5.10.
- **Presentation encoding.** De Bruijn variables for contexts, and `Fin 52` for the 52 letters
  of the string type. Rows: 4.6, 4.10, Fig. 2, 9.2, 9.3.
- **Dense, Kan and coend phrasing.** A coend or colimit written in the paper is stated as a pointwise
  Kan extension or a colimit over the category of elements, proved equal to the coend where the
  paper's text uses the coend. Rows: 2.2, 3.7, 6.11(b), 7.4(b), 8.5.
- **"Is of the form" as equality with chosen adjoints.** Rows: 8.35(L).
- **Typeside corrected before use.** Examples that need the paper's Fig. 2 typeside use the repaired
  version (see ERRATA.md, Fig. 2). Rows: 5.8(c), 6.3, 7.9.
- **Items stated without a part of the claim.** Where an audit found that a row omits a clause of
  the paper (for example that two cells form a simplex in 8.19), the row says so. Rows: 2.29, 8.19,
  8.20, 8.21.

## Naming rule for refuted statements

When a statement as printed is false, three Lean names are attached to it:

| Name pattern | Meaning |
|---|---|
| `…_literal`, `…_paper_claim`, or a `Prop`-valued definition such as `R4_34_literal` | The statement **as printed**, stated faithfully. Where it is false it is a definition of type `Prop`, not a theorem. |
| `…_false`, `…_refuted`, `…_refutation`, `…_not_…` | The theorem that **refutes** it, with a counterexample. |
| `…_strict`, `…_fixed`, `…_repaired`, `…_typed`, `…_canonical_iso`, or the item's plain name | The **repair**: the smallest change that makes the claim true, proved. |

The suffix `_paper` is used in two ways, and is not decisive on its own. It can mean "the paper's
exact, more special object", placed next to a more general Lean one (Section 6 above, and 3.1(b),
4.14). In a few erratum rows (4.24, 5.8(c), 6.18) it names the corrected reading. The first line of
each such docstring says which, and says "FALSE as printed" when the statement is refuted.

The list of such cases, with the Lean names, is in [ERRATA.md](ERRATA.md). Two cases are not errata:
the literal readings of 4.14 (adjunction over non-strict morphisms) and 4.43 are false only
because our encoding is more general than the paper's setting (strict theories, a canonical
adjoint). Each has a refutation of the general form and a proved statement of the paper's form,
and is listed here, not there.
