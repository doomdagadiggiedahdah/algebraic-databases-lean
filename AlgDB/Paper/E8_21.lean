import AlgDB.Paper.S8_29
import AlgDB.Paper.R8_15d
import AlgDB.Paper.DB_5

/-!
# Example 8.21: decompositions of units, companions and conjoints

`ref/paper.txt` lines 4777-4833:

Paper, Example 8.21 (`ref/paper.txt` lines 4777-4833). For any schema R, the unit bimodule U_R : R ⇸ R has components (44): (U_R)_e = R̂_e (the hom profunctor), (U_R)_t = R_o, (U_R)_r = id, and (U_R)_o = id, the action R̂_e ⊙ R_o → R_o. For a schema mapping F = (F_e, F_o) : R → S, the companion and conjoint decompose as follows. F̂: F̂_e = (F_e)^ : R_e ⇸ S_e, F̂_t = F̂_e ⊙ S_o, F̂_r = F_o, F̂_o = id. F̌: F̌_e = (F_e)ˇ : S_e ⇸ R_e, F̌_t = S_o, F̌_r = id, F̌_o = F̂_o (⇑). The 2-cells F̂_o and F̌_o are those of Section 2.11 for ℙrof, taken componentwise as in Remark 8.15.

Encoded element-wise on the S8.19/S8.29 components (`Mee`, `Met`, `Mr`, `Mo`): each clause is
an iso of the `e` and `t` components with the named profunctors, under which `Mr` and `Mo`
become the named maps. `F̂_e ⊙ S_o ≅ S_o(F_e -, -)` by co-Yoneda, so `F̂_t` is stated as
`F_eᵒᵖ ⋙ S_o`; the action `ℙrof`-cells are written out (`S_o(f)(o)`, `S_o(f)(F_o o)`).
-/

universe u

namespace AlgDB

open CategoryTheory Opposite Bimodule

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

/-- **8.21, (44).** `U_R = (R̂_e, R_o, id, action)`. -/
theorem E8_21_unit (R : Schema 𝒯) :
    ∃ (ee : Mee (unit R) ≅ coyoneda) (et : Met (unit R) ≅ R.O),
      (∀ (r : R.E) (t : 𝒯) (o : (R.O.obj (op r)).obj t),
        (et.hom.app (op r)).app t (((Mr (unit R)).app (op r)).app t o) = o) ∧
      (∀ (r s : R.E) (t : 𝒯) (x : ((Mee (unit R)).obj (op r)).obj s)
          (o : (R.O.obj (op s)).obj t),
        (et.hom.app (op r)).app t (Mo (unit R) r s t x o) =
          (R.O.map ((ee.hom.app (op r)).app s x).op).app t o) := by
  refine ⟨Iso.refl _, Iso.refl _, ?_, ?_⟩
  · intro r t o
    exact Category.comp_id (obj := R.Collage) (show Schema.Collage.ent r ⟶ Schema.Collage.ty t from o)
  · intro r s t x o
    rfl

/-- **8.21, companion.** `F̂ = ((F_e)^, S_o(F_e -, -), F_o, action)`. -/
theorem E8_21_companion (F : SchemaMapping R S) :
    ∃ (ee : Mee F.companion ≅ F.E.op ⋙ coyoneda) (et : Met F.companion ≅ F.E.op ⋙ S.O),
      (∀ (r : R.E) (t : 𝒯) (o : (R.O.obj (op r)).obj t),
        (et.hom.app (op r)).app t (((Mr F.companion).app (op r)).app t o) =
          (F.O.app (op r)).app t o) ∧
      (∀ (r : R.E) (s : S.E) (t : 𝒯) (x : ((Mee F.companion).obj (op r)).obj s)
          (o : (S.O.obj (op s)).obj t),
        (et.hom.app (op r)).app t (Mo F.companion r s t x o) =
          (S.O.map ((ee.hom.app (op r)).app s x).op).app t o) := by
  refine ⟨Iso.refl _, Iso.refl _, ?_, ?_⟩
  · intro r t o
    exact Category.comp_id (obj := S.Collage)
      (show Schema.Collage.ent (F.E.obj r) ⟶ Schema.Collage.ty t from (F.O.app (op r)).app t o)
  · intro r s t x o
    rfl

/-- **8.21, conjoint.** `F̌ = ((F_e)ˇ, S_o, id, (x, o) ↦ S_o(x)(F_o o))`. -/
theorem E8_21_conjoint (F : SchemaMapping R S) :
    ∃ (ee : Mee F.conjoint ≅ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj F.E)
      (et : Met F.conjoint ≅ S.O),
      (∀ (s : S.E) (t : 𝒯) (o : (S.O.obj (op s)).obj t),
        (et.hom.app (op s)).app t (((Mr F.conjoint).app (op s)).app t o) = o) ∧
      (∀ (s : S.E) (r : R.E) (t : 𝒯) (x : ((Mee F.conjoint).obj (op s)).obj r)
          (o : (R.O.obj (op r)).obj t),
        (et.hom.app (op s)).app t (Mo F.conjoint s r t x o) =
          (S.O.map ((ee.hom.app (op s)).app r x).op).app t ((F.O.app (op r)).app t o)) := by
  refine ⟨Iso.refl _, Iso.refl _, ?_, ?_⟩
  · intro s t o
    exact Category.comp_id (obj := S.Collage) (show Schema.Collage.ent s ⟶ Schema.Collage.ty t from o)
  · intro s r t x o
    rfl

end AlgDB
