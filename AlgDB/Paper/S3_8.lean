import AlgDB.Paper.T3_5iii
import AlgDB.Paper.S2_2
import Mathlib.CategoryTheory.Functor.KanExtension.Basic

/-!
# S3.8: the functor `Λ×_N : Set^𝒟 → 𝒯-Alg`

Paper `ref/paper.txt` line 1895 ff. (§3.8): "Let 𝒟 be a category, 𝒯 an algebraic theory, and
`N : 𝒟 ⇸ 𝒯` an algebraic profunctor. By Lemma 3.9, we can consider `N` to be a functor
`N : 𝒟ᵒᵖ → 𝒯-Alg`. Define the functor `Λ×_N : Set^𝒟 → 𝒯-Alg` by the coend formula
`Λ×_N(J) = ∫^{d∈𝒟} J(d) · N(d)` computed in 𝒯-Alg, where it exists since 𝒯-Alg has all
colimits."

DEVIATION (definitional form): we define `Λ×_N` as the left Kan extension of `N` along the
co-Yoneda embedding `𝒟ᵒᵖ ⥤ (𝒟 ⥤ Type u)`, which exists because `𝒯-Alg` is cocomplete
(T3.5iii). This avoids explicit coends; the pointwise formula is the colimit over the category
of elements of `J`, which is the coend `∫^d J(d) · N(d)`. Properties are in X3.b.
The link to the paper's coend is stated formally as `lambdaTimes_obj_iso_coend` below.
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯] {𝒟 : Type u} [SmallCategory 𝒟]

attribute [local instance] alg_hasColimits

/-- `Λ×_N : Set^𝒟 → 𝒯-Alg` (paper §3.8), as the left Kan extension of `N` along co-Yoneda. -/
noncomputable def lambdaTimes (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) : (𝒟 ⥤ Type u) ⥤ Alg 𝒯 :=
  (coyoneda : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u).lan.obj N

/-- **S3.8 (link to the paper's coend definition).** `Λ×_N(J) ≅ ∫^{d∈𝒟} J(d) · N(d)`, the coend
taken in `𝒯-Alg` (Mathlib `Limits.coend`; the integrand is `(d', d) ↦ J(d) · N(d')`). -/
theorem lambdaTimes_obj_iso_coend (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) (J : 𝒟 ⥤ Type u) :
    Nonempty ((lambdaTimes N).obj J ≅ coend (Paper.copowerIntegrand N J)) := by
  exact ⟨LanCoyo.coendIso N J⟩

end AlgDB
