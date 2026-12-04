import AlgDB.Defs.Instance
import AlgDB.Defs.Errata
import AlgDB.Paper.P7_3
import AlgDB.Paper.P7_4
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Core statements and chosen adjoints (upstream of the paper modules)

Schultz-Spivak-Vasilakopoulou-Wisnesky, *Algebraic Databases*, arXiv 1602.03501v3.
This file holds the early statements that many later modules import (`thm_3_5_i`, `prop_7_3`,
`prop_7_4`, the chosen adjoints `Pi`, `Sigma` and the adjunctions `adjPi`, `adjSigma`, and the
toy `errata_B2`). It must stay small and upstream of `AlgDB/Paper/*`. The reader-facing list of
headline results, which restates them together with later results, is `AlgDB/Headline.lean`.

`𝒯` (the paper's `Type`) is a small category standing in for an algebraic theory (Def 3.1).
`[HasFiniteProducts 𝒯]` is assumed only where needed (Thm 3.5). Props 7.3/7.4 are stated for every
small `𝒯`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- **Theorem 3.5 (first bullet).** "Let 𝒯 be any algebraic theory. The Yoneda embedding
`y : 𝒯ᵒᵖ → 𝒯-Alg` is dense (𝒯-Alg being a full subcategory of [𝒯, Set])." -/
theorem thm_3_5_i [HasFiniteProducts 𝒯] : (yAlg 𝒯).IsDense := P7_3.yAlg_isDense

variable {S T : Schema 𝒯}

/-- **Proposition 7.3 (key step).** "The right Kan extension `Ran_F̃ : [S̃, Set] → [T̃, Set]` takes
S-instances to T-instances." -/
theorem prop_7_3_ran (F : SchemaMapping S T) (I : S.Collage ⥤ Type u) (hI : IsInstance S I) :
    IsInstance T (F.collage.ran.obj I) := P7_3.ran_isInstance F I hI

/-- **Proposition 7.3.** For a schema mapping F : S → T, right Kan extension along F̃ gives a
right adjoint Π_F to Δ_F, i.e. `Δ_F : T-Inst ⇆ S-Inst : Π_F`. -/
theorem prop_7_3 (F : SchemaMapping S T) : (delta F).IsLeftAdjoint := P7_3.delta_isLeftAdjoint F

/-- **Proposition 7.4.** "For any schema mapping F : S → T, the functor Δ_F has a left adjoint
`Σ_F : S-Inst ⇆ T-Inst : Δ_F`." -/
theorem prop_7_4 (F : SchemaMapping S T) : (delta F).IsRightAdjoint :=
  delta_isRightAdjoint F

/-- The right pushforward `Π_F` (a choice of right adjoint of `Δ_F`, Prop 7.3). -/
noncomputable def Pi (F : SchemaMapping S T) : Instance S ⥤ Instance T :=
  haveI := prop_7_3 F; (delta F).rightAdjoint

/-- The left pushforward `Σ_F` (a choice of left adjoint of `Δ_F`, Prop 7.4). -/
noncomputable def Sigma (F : SchemaMapping S T) : Instance S ⥤ Instance T :=
  haveI := prop_7_4 F; (delta F).leftAdjoint

/-- `Δ_F ⊣ Π_F`. -/
noncomputable def adjPi (F : SchemaMapping S T) : delta F ⊣ Pi F :=
  haveI := prop_7_3 F; Adjunction.ofIsLeftAdjoint (delta F)

/-- `Σ_F ⊣ Δ_F`. -/
noncomputable def adjSigma (F : SchemaMapping S T) : Sigma F ⊣ delta F :=
  haveI := prop_7_4 F; Adjunction.ofIsRightAdjoint (delta F)

/-- **Errata B.2.** "Let P be the algebraic presentation with one sort, p, one function symbol,
f : (p) → p, and no equations. Let Q be [...] one function symbol, g : (q) → q, and one equation
x : q ⊢ g(x) = x. [...] F(f) := (x : q ⊢ g(x)), G(f) := (x : q ⊢ x). Then F ≠ G while
Cxt(F) = Cxt(G), so Cxt is not faithful." (one-variable fragment, see `AlgDB/Defs/Errata.lean`) -/
theorem errata_B2 : Errata.F ≠ Errata.G ∧ Errata.cxt Errata.F = Errata.cxt Errata.G := P7_3.errata_B2'

end AlgDB
