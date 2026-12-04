import Mathlib.CategoryTheory.Profunctor.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Definition S2.1: profunctors `𝒞 ⇸ 𝒟`

Paper §2: a profunctor `M : 𝒞 ⇸ 𝒟` is a functor `𝒞ᵒᵖ × 𝒟 → Set`. The project uses the curried
form `Cᵒᵖ ⥤ D ⥤ Type w` (`Prof`). Mathlib's `Profunctor X Y := X ⥤ Yᵒᵖ ⥤ Type w` has the
opposite variance, so the paper's `𝒞 ⇸ 𝒟` is Mathlib's `Profunctor Cᵒᵖ Dᵒᵖ`.
The bridge `profEquiv` is the one bridge lemma used by all other §2 items.
-/

namespace AlgDB.Paper

open CategoryTheory Opposite

universe w v₁ v₂ u₁ u₂

/-- The paper's profunctor `𝒞 ⇸ 𝒟`, curried. -/
abbrev Prof (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :=
  Cᵒᵖ ⥤ D ⥤ Type w

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- Bridge: the paper's `𝒞 ⇸ 𝒟` is Mathlib's `Profunctor Cᵒᵖ Dᵒᵖ`. -/
noncomputable def profEquiv : Prof.{w} C D ≌ Profunctor.{w} Cᵒᵖ Dᵒᵖ :=
  Equivalence.congrRight ((opOpEquivalence D).congrLeft (E := Type w)).symm

/-- **S2.1** (the bridge exists, and is the identity on the underlying bifunctor up to the
double-opposite equivalence on `D`). -/
theorem S2_1 : Nonempty (Prof.{w} C D ≌ Profunctor.{w} Cᵒᵖ Dᵒᵖ) :=
  ⟨profEquiv C D⟩

end AlgDB.Paper
