import AlgDB.Paper.S8_5

/-!
# 9.8: uber-queries (S9.8)

Paper, Section 9.8, l.5725-5729 (paraphrased; `ref/paper.txt`). If queries correspond to (R, S)-bimodules
with R having only one entity, more general bimodules are needed; these are called uber-queries. An uber-query
is roughly a diagram of queries. Its morphisms are called Keys, and the syntax extends to For-Where-Keys-Return.

Semantics only: an uber-query is a (weak, DB.5) bimodule, and its evaluation is `Γ_M`
(paper 8.5, (37)). The For-Where-Keys-Return syntax is not formalised.
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- An uber-query `R ⇸ S` is a bimodule (paper 9.8). -/
abbrev UberQuery (R S : Schema 𝒯) := Bimodule R S

/-- Evaluation of an uber-query on an `S`-instance: `Γ_M : S-Inst ⥤ R-Inst`. -/
def UberQuery.eval {R S : Schema 𝒯} (Q : UberQuery R S) : Instance S ⥤ Instance R :=
  Q.Gamma

/-- Evaluation of an uber-query is `Γ_M` (paper 8.5 (37)). -/
theorem UberQuery.eval_eq_gamma {R S : Schema 𝒯} (Q : UberQuery R S) :
    Q.eval = Bimodule.Gamma Q := rfl

end AlgDB
