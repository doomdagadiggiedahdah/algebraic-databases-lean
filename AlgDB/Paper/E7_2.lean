import AlgDB.Statements
import AlgDB.Paper.E6_10b
import AlgDB.Paper.R6_11a
import AlgDB.Paper.R7_6

/-!
# Example 7.2

Example 7.2: for a schema S, the unique mapping ! : ∅ → S gives Δ! : S-Inst → Type-Alg, which extracts the Type-algebra of an instance: Δ!_S(I) ≅ I_t.
(`ref/paper.txt`, line 3374)
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- `Δ_! ⋙ (∅-Inst ≌ 𝒯-Alg) ≅ (I ↦ I_t)`, for any (hence the unique) mapping `! : ∅ → S`. -/
theorem delta_bang_iso (bang : SchemaMapping (emptySchema 𝒯) S) :
    Nonempty (delta bang ⋙ restrictAlg (emptySchema 𝒯) ≅ restrictAlg S) :=
  delta_restrict_iso bang

end AlgDB
