# oracle/ — CQL answer keys for the paper's worked examples

CQL (the paper authors' Java tool, https://github.com/CategoricalData/CQL) run headlessly,
plus hand transcriptions of the paper's tables, plus a comparison. Result: all four examples
match the paper up to renaming of IDs and labelled nulls. See `COMPARISON.md`.

## Layout
| path | what |
|---|---|
| `cql-src/` | shallow clone of CQL at `83768e7` (2026-11-27), git-ignored, 343 MB with build |
| `cql-src/build/libs/CQL-dev-all.jar` | the runnable shadow jar (built with the patch below) |
| `patches/completion-precedence-pad.diff` | the one local patch to CQL (see "Patch") |
| `runner/RunCql.java` | headless runner: runs one `.cql` file and writes an HTML page shaped like CI's `AqlExamples` pages, plus each instance's type algebra |
| `runner/html2json.py` | page to JSON (`expected/*.json`), keeping CQL's raw row IDs |
| `runner/compare.py` | paper table vs CQL output, up to renaming: row counts, attribute-value multisets, and a full isomorphism search (IDs + nulls, preserving attributes and FKs) |
| `cql/00_typeside_schemas.cql` | shared prelude: typeside, schemas S, T, R, mappings G, F, instance J |
| `cql/<example>.cql` | per-example program (prelude is prepended by `run.sh`) |
| `expected/<example>.json` | CQL output (answer key) |
| `paper-tables/<example>.json` | tables transcribed from the paper, with row counts, FK columns and nulls |
| `out/` | scratch: concatenated `.full.cql`, raw HTML pages, java logs |

Examples: `fig4_J` (Ex 6.3 / Fig. 4), `ex7_8_PiG_J` (Ex 7.8, Π_G J), `ex7_10_DeltaF_PiG_J`
(Ex 7.10, Δ_F Π_G J), `ex7_7_SigmaH_J` (Ex 7.7 / Fig. 6, Σ_H J).

## Run
```bash
cd oracle
./run.sh                              # all four examples -> expected/*.json (~10 s total)
./run.sh ex7_8_PiG_J                  # just one
for p in "fig4_J J" "ex7_8_PiG_J PiGJ" "ex7_10_DeltaF_PiG_J DeltaF_PiGJ" "ex7_7_SigmaH_J SigmaHJ"; do
  python3 runner/compare.py $p; done
```
Single program by hand:
```bash
java -Djava.awt.headless=true -Dcql.precedence.padConstants=1 \
  --add-opens java.base/java.lang=ALL-UNNAMED \
  -cp cql-src/build/libs/CQL-dev-all.jar runner/RunCql.java in.cql out.html
```
The jar's `Main-Class` is the Swing IDE (`catdata.ide.IDE`); `RunCql.java` is the headless entry.
CI itself runs built-in examples via `./gradlew generateExamples` (`catdata.cql.exp.AqlExamples`)
and compares with `.github/scripts/check_examples.py`; our runner reuses that page format.

## Build
Needs a JDK 21 (a JRE alone is not enough: Gradle needs `javac`). Clone CQL into `oracle/cql-src`
(we used commit `83768e7`), apply the patch, and build:
```bash
git clone https://github.com/CategoricalData/CQL oracle/cql-src && cd oracle/cql-src
git checkout 83768e7 && git apply ../patches/completion-precedence-pad.diff
export JAVA_HOME=/path/to/jdk-21 PATH=$JAVA_HOME/bin:$PATH
./gradlew -Dorg.gradle.java.installations.paths=$JAVA_HOME shadowJar   # ~1 min
```

## Patch (one, opt-in)
CQL is the authors' tool (https://github.com/CategoricalData/CQL), under its own licence (BSD-3 for non-commercial and evaluative use); the patch and runner here are only for re-running the paper's examples.

`patches/completion-precedence-pad.diff` changes `CompletionProver`: when the user gives a
`completion_precedence` that misses 0-ary symbols (java literals such as `true@Bool`, `Admin@Str`,
which the option parser cannot name, and generators CQL invents inside `pi`), those constants are
put at the bottom of the precedence instead of raising "Incorrect precedence". It is active only
with `-Dcql.precedence.padConstants=1`. It changes only how Knuth-Bendix completion orients
rules, not the equational theory, so a successful run decides the same theory. Without it, `pi`
cannot run on this schema: the schema's observation equation `leq(e.sal, e.mgr.sal) = true` is
not left-linear (rules out the `program` prover), automatic LPO inference fails, and a manual
precedence cannot list the java literals.

## Encoding choices (read before trusting the answer key)
- **Typeside.** Fig. 2's `Type` is encoded as a CQL java typeside: Int/Str/Bool are
  `java.lang.Integer/String/Boolean`; `plus, times, neg, leq, eq, cat, and, or, not` are JavaScript
  functions. CQL evaluates them on constants and leaves terms with labelled nulls symbolic. It
  does **not** know Fig. 2's ordered-ring/Boolean axioms symbolically (e.g. transitivity of ≤).
  For these examples that makes no difference (see COMPARISON.md), but it would for an example
  that needs, say, `150 ≤ x ⊢ 100 ≤ x`.
- `diff ↦ g.sec.sal − f.sal` is encoded as `plus(g.sec.sal, neg(f.sal))` (paper footnote 3).
- J's unknown salary is a type-sort generator `x : Int`; CQL prints it as `?0`. CQL derives J's
  type algebra `{150 ≤ x = true, x ≤ x = true}`, the paper's `κ[x]/(150 ≤ x = ⊤)` (x ≤ x is a
  theorem in the paper's theory, an explicit equation in CQL's).
- Global options: `prover = completion`, `require_consistency = false` (needed because J's type
  algebra has equations). J, `pi` and `sigma` carry an explicit `completion_precedence`.
- Row IDs in `expected/*.json` are CQL's internal numbers, not canonical; nulls are `?N`.
