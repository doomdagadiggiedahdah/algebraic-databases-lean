import AlgDB.Double.RestrictPaste
import AlgDB.Double.RestrictPasteInv

/-!
# Restriction as a companion-conjoint sandwich (D2.10)

Paper `ref/paper.txt` D2.10 (lines ~464-480). Assembled from `RestrictPaste.lean` (L2a) and
`RestrictPasteInv.lean` (L2b).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- **Restriction as a companion-conjoint sandwich** (D2.10): the source `M` of a cartesian
filler `θ : N(f,g) ⇒ N` over `(f, g)` is `f̂ ⊙ N ⊙ ǧ`, up to a globular iso. -/
theorem restriction_iso_companion_conjoint {A B C D : V} {f : A ⟶ C} {g : B ⟶ D}
    {M : ob A ⟶ ob B} {N : ob C ⟶ ob D} {θ : Cell f g M N} (hθ : IsCartesian θ)
    (cf : Companion f) (cg : Conjoint g) :
    Nonempty (M ≅ cf.hat ≫ N ≫ cg.check) := by
  obtain ⟨ψ, hψ, -⟩ := hθ (𝟙 A) (𝟙 B) (cf.hat ≫ N ≫ cg.check)
    (reframe (Category.id_comp f).symm (Category.id_comp g).symm (restrictPaste cf N cg))
  have h1 := restrictPasteInv_gcomp_factor hθ cf cg ψ hψ
  have h2 := factor_gcomp_restrictPasteInv θ cf cg ψ hψ
  refine ⟨⟨globular (restrictPasteInv θ cf cg), globular ψ, ?_, ?_⟩⟩
  · rw [← globular_gcomp, h1, globular_vid]
  · rw [← globular_gcomp, h2, globular_vid]

end AlgDB.Double
