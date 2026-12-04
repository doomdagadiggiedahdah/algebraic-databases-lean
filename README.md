# AlgDB: a Lean 4 formalisation of "Algebraic Databases"

This repository is a formalisation, in Lean 4 with Mathlib, of the paper
[*Algebraic Databases*](https://arxiv.org/abs/1602.03501) by Patrick Schultz, David I. Spivak,
Christina Vasilakopoulou and Ryan Wisnesky (arXiv:1602.03501). It goes through the paper item by item
(definitions, propositions, theorems, remarks, examples and the errata appendix). Each item is either
stated and proved in Lean, or listed below as an exception. Where the paper is wrong as printed, the
printed statement and a proof that it fails are both in Lean, together with a repaired statement that
is proved. The project builds with no `sorry` and no extra axioms.

## What is not covered

- **Remark 2.26, general statement.** It is a speculative remark. We set it aside. Only the
  instance for profunctors is formalised (`R2_26_prof_adj`, `R2_26_prof_isEquivalence`).
- **27 items have no formal content.** They are prose, motivation, notation or pointers, and there is
  nothing to state. They are marked `NOFORMAL` in `scripts/verify/rows.tsv`. The ids are:
  2.3, 2.7, 2.15, 2.20, 2.28, 3.2, 3.8, 4.1, 4.7, 4.35, 4.39, 4.44, 5.1, 5.5, 5.9, 6.1, 6.12, 8.1,
  8.2, B.4, 8.27, 8.33, 8.37, 9.1, 10.1, 10.2, B.10.
  Two of these (2.3 and B.4) were judged borderline and are the most open to a different call.
  Section 10 (outlook) is covered only by the ids 10.1 and 10.2 above.
- **Errata.** Some statements in the paper are false as printed. [ERRATA.md](ERRATA.md) lists them,
  with the counterexample and the repair for each.
- **Encoding choices.** In some places the Lean statement differs in form from the paper's
  (for example "equivalent" where the paper says "isomorphic"). [ENCODING.md](ENCODING.md) lists
  every recurring choice, and says why it is harmless.

## Status

Counts from the table `scripts/verify/rows.tsv` after the full verification run
(build of every module, a scan of the sources, and an axiom scan of all 14996 project constants):

| Status | Rows |
|---|---|
| Verified (statement faithful, proof checked, no `sorry`) | 209 |
| Erratum verified (printed claim refuted or ill-defined, repair proved; includes 8.36, see ERRATA.md) | 11 |
| No formal content (`NOFORMAL`) | 27 |
| Set aside (2.26, general form) | 1 |
| **Total rows** | **248** |

Declarations containing `sorry`: 0.

## Build

You need a Unix-like system with `git` and `curl`, about 8 GB of free disk (mostly the prebuilt
Mathlib) and 8 GB of RAM or more. On an 8-thread desktop a fresh build takes about 7 minutes.

```
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh   # install elan, the Lean version manager
source ~/.elan/env                                                                     # or open a new shell, so `lake` is on PATH
git clone https://github.com/doomdagadiggiedahdah/algebraic-databases-lean && cd algebraic-databases-lean
lake exe cache get                                                                     # download the prebuilt Mathlib
lake build                                                                             # build every module of this project
```

The toolchain is pinned in `lean-toolchain` and `lake-manifest.json` (Lean 4.36.0, Mathlib v4.36.0),
so the build is repeatable. `lake build` prints many linter warnings; they are harmless. It must end
with `Build completed successfully`.

To list the axioms behind every declaration in the project (not only the headline ones in
`AlgDB/Headline.lean`), run after the build:

```
ALGDB_VERIFY_OUT=scan.tsv lake env lean scripts/verify/AxiomScan.lean
cut -f5 scan.tsv | tr , '\n' | sort | uniq -c
```

This writes one line per declaration (about 15,000). The axioms column should contain only Lean's
three standard axioms: `propext`, `Classical.choice`, `Quot.sound`. No declaration uses `sorry`.

As an optional independent re-check, run

```
lake check --paranoid
```

This builds the project in a sandbox, re-checks every proof in a separate kernel process, runs
independently written checkers, and fails on any axiom beyond the three standard ones. It needs a
large machine: five of the six checkers accept the project, but one (nanoda) ran out of memory on a
31 GB machine, so this check has not yet completed in full.

To read the paper's line numbers used throughout (`ref/paper.txt`), run `scripts/get-paper.sh`
(needs `pdftotext`, from the poppler-utils package). It downloads arXiv:1602.03501v3 and converts it.

## How it was made, and who has checked it

The Lean code was written by a swarm of AI agents (Claude, from Anthropic), working from the paper.
The statements, not only the proofs, were checked as follows.

1. **The kernel checks every proof.** If a proof compiles, it proves the statement it is attached to.
2. **Every formal statement was read twice by AI auditors** that were shown the paper and the Lean
   statement but not the proof. They were asked whether the Lean statement says what the paper says,
   and whether it could be true for a silly reason (for example because its hypotheses can never
   hold). The result of the second round: no statement judged unfaithful, none judged vacuous.
   Many are marked "faithful with encoding": see ENCODING.md.

## Where to start

- `AlgDB/Headline.lean`: the headline theorems, each restated and followed by a pinned
  `#print axioms` check (`AlgDB/Statements.lean` keeps the older shared statements that other files import).
- `scripts/verify/rows.tsv`: the table that maps every paper item to its Lean declarations,
  with the file and line and a fidelity verdict.
- [EXAMPLES.md](EXAMPLES.md): the paper's worked tables next to what Lean computes.
- [ENCODING.md](ENCODING.md) and [ERRATA.md](ERRATA.md), as above.

Layout of `AlgDB/`: `Defs/` holds the "semantic" definitions (schemas and instances as functors),
`Syntax/` and `Pres/` hold the "presented" side (signatures, terms, equations), and `Paper/` holds
one file per paper item or group of items. Bridge theorems join the two sides.

## A note on unusual options

A few files set options such as `allowUnsafeReducibility`, `backward.isDefEq.respectTransparency`,
`backward.defeqAttrib.useBackward`, `hygiene` and `quotPrecheck`, and some raise `maxHeartbeats`
(at most 2,000,000). These options change how Lean elaborates (how it unfolds definitions and how
long it may search). They cannot make a wrong proof pass: the kernel re-checks every proof term
afterwards. You can count them with
`grep -rn "set_option" AlgDB | sed 's/.*set_option/set_option/' | sort | uniq -c`.

## Licence and credits

Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
Copyright 2026 The AlgDB formalisation contributors.

All mathematics is due to Schultz, Spivak, Vasilakopoulou and Wisnesky. This repository does not
contain the paper; please read it at [arXiv:1602.03501](https://arxiv.org/abs/1602.03501).
It builds on [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).
Any mistake in a Lean statement is ours, not the paper's authors'.
