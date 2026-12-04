import AlgDB.Defs.Schema

/-!
# R5.12a: `F ↦ F̃` is functorial

Paper `ref/paper.txt` line 2669 (Remark 5.12): by the collage universal property (Definition 2.16)
in Prof, a schema mapping F : S → T is the same as a functor F̃ of collages over 2 (identity on
the type side). Functoriality: identities
and composites of schema mappings go to identities and composites of collage functors.
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace SchemaMapping

/-- Identity schema mapping. -/
def id (S : Schema 𝒯) : SchemaMapping S S where
  E := 𝟭 S.E
  O := 𝟙 S.O

/-- Composition of schema mappings. -/
def comp {S T U : Schema 𝒯} (F : SchemaMapping S T) (G : SchemaMapping T U) :
    SchemaMapping S U where
  E := F.E ⋙ G.E
  O := F.O ≫ Functor.whiskerLeft F.E.op G.O

/-- `F ↦ F̃` sends identities to identities. -/
theorem collage_id (S : Schema 𝒯) : (SchemaMapping.id S).collage = 𝟭 S.Collage := by
  refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
  · cases X <;> rfl
  · cases X <;> cases Y
    · (erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    · (erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    · exact PEmpty.elim (show PEmpty from f)
    · (erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

/-- `F ↦ F̃` respects composition. -/
theorem collage_comp {S T U : Schema 𝒯} (F : SchemaMapping S T) (G : SchemaMapping T U) :
    (F.comp G).collage = F.collage ⋙ G.collage := by
  refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
  · cases X <;> rfl
  · cases X <;> cases Y
    · (erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    · (erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    · exact PEmpty.elim (show PEmpty from f)
    · (erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

end SchemaMapping

end AlgDB
