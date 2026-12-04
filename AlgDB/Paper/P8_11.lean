import AlgDB.Paper.P8_11_init
import AlgDB.Paper.P8_11_pushout
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# P8.11: `R Bimod S` has finite colimits

Paper `ref/paper.txt` line 4326:

Proposition 8.11. For any schemas R and S, the category R Bimod S has finite colimits.

`R Bimod S` is the category of weak bimodules (Def B.5, `AlgDB.Bimodule`). Proof as in the
paper: an initial object (Lan along `i_Tᵒᵖ`, `P8_11_init`) and pointwise pushouts
(`P8_11_pushout`).
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- **Proposition 8.11.** For any schemas `R` and `S`, `R Bimod S` has finite colimits. -/
theorem bimodule_hasFiniteColimits (R S : Schema 𝒯) : HasFiniteColimits (Bimodule R S) := by
  have : HasInitial (Bimodule R S) :=
    (Bimodule.initial_isInitial R S).some.hasInitial
  have : ∀ {X Y Z : Bimodule R S} {f : X ⟶ Y} {g : X ⟶ Z}, HasColimit (span f g) :=
    fun {_ _ _ f g} => HasColimit.mk
      ⟨Bimodule.pushoutBimodCocone f g, (Bimodule.pushoutBimodCocone_isColimit f g).some⟩
  have : HasPushouts (Bimodule R S) := hasPushouts_of_hasColimit_span (Bimodule R S)
  exact hasFiniteColimits_of_hasInitial_and_pushouts

end AlgDB
