import AlgDB.Defs.Schema
import AlgDB.Paper.R5_12a

/-!
# D5.11: the category Schema

Paper `ref/paper.txt` line 2667 (Definition 5.11): `Schema` is the category whose objects are
database schemas and whose morphisms are schema mappings.
Identities and composition are `SchemaMapping.id` and `SchemaMapping.comp` from `R5_12a`.
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- The (large) category `Schema` of schemas over `𝒯` and schema mappings (paper Def 5.11). -/
instance schemaCategory : Category.{u, u + 1} (Schema 𝒯) where
  Hom S T := SchemaMapping S T
  id S := SchemaMapping.id S
  comp F G := SchemaMapping.comp F G
  id_comp := by
    intro S T F
    obtain ⟨E, O⟩ := F
    show SchemaMapping.comp (SchemaMapping.id S) ⟨E, O⟩ = ⟨E, O⟩
    simp only [SchemaMapping.comp, SchemaMapping.id]
    congr 1
  comp_id := by
    intro S T F
    obtain ⟨E, O⟩ := F
    show SchemaMapping.comp ⟨E, O⟩ (SchemaMapping.id T) = ⟨E, O⟩
    simp only [SchemaMapping.comp, SchemaMapping.id]
    congr 1
  assoc := by
    intro S T U V F G H
    obtain ⟨E, O⟩ := F
    obtain ⟨E', O'⟩ := G
    obtain ⟨E'', O''⟩ := H
    show SchemaMapping.comp (SchemaMapping.comp ⟨E, O⟩ ⟨E', O'⟩) ⟨E'', O''⟩ =
      SchemaMapping.comp ⟨E, O⟩ (SchemaMapping.comp ⟨E', O'⟩ ⟨E'', O''⟩)
    simp only [SchemaMapping.comp]
    congr 1

/-- Morphisms of `Schema 𝒯` are schema mappings. -/
theorem schema_hom_eq (S T : Schema 𝒯) : (S ⟶ T) = SchemaMapping S T := rfl

end AlgDB
