import AlgDB.Defs.Schema

/-!
# R5.3b: the collage maps to the walking arrow 2

Paper `ref/paper.txt` line 2477 (Remark 5.3): S̃ is the collage of the profunctor S_o; by (13) it
maps to 2, and the two pullbacks of that map are called the entity side and the type side (S_e
and Type are the fibres over 0 and 1; `i_S`, `i_T` are the inclusions of the fibres).
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace Schema

variable (S : Schema 𝒯)

/-- The map `S̃ → 2`, with `2 = Fin 2` as a preorder: entities go to 0, types to 1. -/
def collageToTwo : S.Collage ⥤ Fin 2 where
  obj | .ent _ => 0 | .ty _ => 1
  map {X Y} _ := match X, Y with
    | .ent _, .ent _ => homOfLE (le_refl _)
    | .ty _, .ty _ => homOfLE (le_refl _)
    | .ent _, .ty _ => homOfLE (show (0 : Fin 2) ≤ 1 by decide)
    | .ty _, .ent _ => PEmpty.elim ‹_›
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The entity-side inclusion `i_S` lands in the fibre over 0. -/
theorem ιE_toTwo : S.ιE ⋙ S.collageToTwo = (Functor.const S.E).obj 0 :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The type-side inclusion `i_T` lands in the fibre over 1. -/
theorem ιT_toTwo : (S.ιT : 𝒯 ⥤ S.Collage) ⋙ S.collageToTwo = (Functor.const 𝒯).obj 1 :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- `i_S : S_e → S̃` is fully faithful. -/
theorem ιE_fullyFaithful : Nonempty S.ιE.FullyFaithful :=
  ⟨{ preimage := fun f => f, map_preimage := fun _ => rfl, preimage_map := fun _ => rfl }⟩

/-- `i_T : Type → S̃` is fully faithful. -/
theorem ιT_fullyFaithful : Nonempty (S.ιT : 𝒯 ⥤ S.Collage).FullyFaithful :=
  ⟨{ preimage := fun f => f, map_preimage := fun _ => rfl, preimage_map := fun _ => rfl }⟩

/-- There are no maps from the type side to the entity side of the collage. -/
theorem no_hom_ty_ent (t : 𝒯) (c : S.E) :
    IsEmpty ((Collage.ty t : S.Collage) ⟶ Collage.ent c) :=
  ⟨fun f => PEmpty.elim (show PEmpty from f)⟩

end Schema

end AlgDB
