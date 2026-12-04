import AlgDB.Paper.S2_1
import Mathlib.CategoryTheory.Yoneda

/-!
# Definition S2.4: representable profunctors `𝒟(F, –)` and `𝒟(–, F)`

For `F : 𝒞 → 𝒟`, `𝒟(F, –) : 𝒞 ⇸ 𝒟` is `(c, d) ↦ 𝒟(Fc, d)` and `𝒟(–, F) : 𝒟 ⇸ 𝒞` is
`(d, c) ↦ 𝒟(d, Fc)`. In the curried form `Prof` they are `F.op ⋙ coyoneda` and
`(F ⋙ yoneda).flip`. Mathlib's `Functor.toProfunctorRev` / `toProfunctor` are the same
bifunctors with arguments swapped, so they correspond after `flip`.
-/

namespace AlgDB.Paper

open CategoryTheory Opposite

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- `𝒟(F, –) : 𝒞 ⇸ 𝒟`. -/
def repFrom (F : C ⥤ D) : Prof.{v₂} C D := F.op ⋙ coyoneda

/-- `𝒟(–, F) : 𝒟 ⇸ 𝒞`. -/
def repTo (F : C ⥤ D) : Prof.{v₂} D C := (F ⋙ yoneda).flip

/-- **S2.4**: the representable profunctors are Mathlib's `toProfunctorRev` / `toProfunctor`,
flipped into the curried paper convention. -/
theorem S2_4 (F : C ⥤ D) :
    Nonempty (repFrom F ≅ F.toProfunctorRev.flip) ∧ Nonempty (repTo F ≅ F.toProfunctor.flip) := by
  exact ⟨⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

end AlgDB.Paper
