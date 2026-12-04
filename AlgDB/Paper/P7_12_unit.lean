import AlgDB.Statements
import AlgDB.Paper.P7_4b
import AlgDB.Paper.P7_12_aux

/-!
# P7.12, part B: the unit of `Σ_F ⊣ Δ_F` at representables, on the type side

Under Yoneda, `η_{y s} : y s ⟶ Δ_F Σ_F y s ≅ Δ_F y(F̃ s)` is `F̃ : S̃(s,-) ⟶ T̃(F̃ s, F̃ -)` (P7.4b).
On the type side this is the identity for `s = ty τ` and `F_o(c, -)` for `s = ent c`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- Type-side part of the unit of `Σ_F ⊣ Δ_F` at `I`. -/
noncomputable def unitT (F : SchemaMapping S T) (I : Instance S) :
    S.ιT ⋙ I.obj ⟶ S.ιT ⋙ ((delta F).obj ((Sigma F).obj I)).obj :=
  Functor.whiskerLeft S.ιT ((adjSigma F).unit.app I).hom

theorem unitT_iff (F : SchemaMapping S T) (I : Instance S) :
    IsIso (unitT F I) ↔ ∀ t : 𝒯, IsIso (((adjSigma F).unit.app I).hom.app (Schema.Collage.ty t)) := by
  unfold unitT
  rw [NatTrans.isIso_iff_isIso_app]
  rfl

theorem unitT_ty (F : SchemaMapping S T) (τ : 𝒯) :
    IsIso (unitT F ((yInst S).obj (op (Schema.Collage.ty τ)))) := by
  rw [unitT_iff]
  intro t
  rw [unit_ty_bijective_iff]
  exact Function.bijective_id

theorem unitT_ent (F : SchemaMapping S T) (c : S.E) :
    IsIso (unitT F ((yInst S).obj (op (Schema.Collage.ent c)))) ↔
      IsIso (F.O.app (op c)) := by
  rw [unitT_iff]
  simp only [unit_ty_bijective_iff]
  rw [NatTrans.isIso_iff_isIso_app]
  simp only [isIso_iff_bijective]
  exact ⟨fun h t => h t, fun h t => h t⟩

end AlgDB
