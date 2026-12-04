import AlgDB.Paper.X6_a
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Proposition 7.4: Δ_F has a left adjoint Σ_F

Paper `ref/paper.txt` line 3518 ff. (Prop 7.4). Route (proof-plan (b), route 1): with
`L_T ⊣ ι_T` the reflection of X6.a, `Lan_F̃ ⋙ L_T ⊣ ι_T ⋙ (F̃ ⋙ -)` by composing with
`lanAdjunction`; then restrict the left side along the fully faithful `ι_S`
(`Adjunction.restrictFullyFaithful`), using `delta F ⋙ ι_S = ι_T ⋙ (F̃ ⋙ -)`.
So `Σ_F = ι_S ⋙ Lan_F̃ ⋙ L_T`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- The reflector `[T̃, Set] ⥤ T-Inst`, left adjoint to the inclusion (X6.a). -/
noncomputable def instReflector (T : Schema 𝒯) : (T.Collage ⥤ Type u) ⥤ Instance T :=
  haveI := isRightAdjoint_instanceι T; (IsInstance T).ι.leftAdjoint

/-- `L_T ⊣ ι_T`. -/
noncomputable def instReflectorAdj (T : Schema 𝒯) : instReflector T ⊣ (IsInstance T).ι :=
  haveI := isRightAdjoint_instanceι T; Adjunction.ofIsRightAdjoint _

/-- `Σ_F := ι_S ⋙ Lan_F̃ ⋙ L_T` (paper Prop 7.4). -/
noncomputable def sigmaFun (F : SchemaMapping S T) : Instance S ⥤ Instance T :=
  (IsInstance S).ι ⋙ F.collage.lan ⋙ instReflector T

/-- `Σ_F ⊣ Δ_F` (paper Prop 7.4). -/
noncomputable def sigmaAdj (F : SchemaMapping S T) : sigmaFun F ⊣ delta F :=
  Adjunction.restrictFullyFaithful (iC := (IsInstance S).ι) (iD := 𝟭 _)
    ((F.collage.lanAdjunction (Type u)).comp (instReflectorAdj T))
    (ObjectProperty.fullyFaithfulι _) (Functor.FullyFaithful.id _)
    (Functor.rightUnitor _).symm (Iso.refl _)

/-- **Proposition 7.4.** `Δ_F` has a left adjoint. -/
theorem delta_isRightAdjoint (F : SchemaMapping S T) : (delta F).IsRightAdjoint :=
  (sigmaAdj F).isRightAdjoint

end AlgDB
