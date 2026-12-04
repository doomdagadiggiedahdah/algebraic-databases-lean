import AlgDB.Paper.D8_13

/-!
# Restriction coherence (phase 2, item 3)

`ref/paper.txt` 8.12-8.13 (lines 4356-4530): restriction `F N G = Δ_G ∘ N ∘ F̃ᵒᵖ` is
"evidently" functorial in the frames. Here: the identity-component isos `restrictIdIso`,
`restrictCompIso` of `D8_13` are coherent:

* unit (triangle-style): restricting along `id ; F` (resp. `F ; id`) agrees with `restrictIdIso`;
* associativity (pentagon-style square): the two ways of restricting along `F ; F' ; F''` agree.

`SchemaMapping.comp` is unital and associative *definitionally* (`id.comp F`, `F.comp id`,
`(F.comp F').comp F''` reduce to `F`, `F`, `F.comp (F'.comp F'')`; checked by `rfl` below), so the
coherence laws are plain equations of bimodule morphisms with no `eqToHom`. In particular the
`reframe`/`▸` transports used by `Double.PseudoDoubleCat` reduce to the identity on 𝔻ata cells
(`Eq` has K-like reduction), so these are exactly what `vcomp_id_left/right/assoc` (item 4) and the
`dataDouble` instance (item 9) consume.
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace SchemaMapping

variable {R S T U : Schema 𝒯}

/-- `id ; F = F` holds definitionally. -/
theorem id_comp_eq (F : SchemaMapping R S) : (SchemaMapping.id R).comp F = F := rfl

/-- `F ; id = F` holds definitionally. -/
theorem comp_id_eq (F : SchemaMapping R S) : F.comp (SchemaMapping.id S) = F := rfl

/-- `(F ; G) ; H = F ; (G ; H)` holds definitionally. -/
theorem comp_assoc_eq (F : SchemaMapping R S) (G : SchemaMapping S T) (H : SchemaMapping T U) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

end SchemaMapping

namespace Bimodule

variable {R S R' S' R'' S'' R''' S''' : Schema 𝒯}

/-- **Left unit coherence.** Restricting along `id ; F`, `id ; G` via `restrictCompIso` is
`restrictIdIso` of `F N G`. -/
theorem restrictCompIso_id_left (N : Bimodule R' S') (F : SchemaMapping R R')
    (G : SchemaMapping S S') :
    (restrictCompIso N (SchemaMapping.id R) F (SchemaMapping.id S) G).hom =
      (restrictIdIso (restrict N F G)).hom := by
  -- componentwise: every component is an identity (by cases on the collage)
  apply hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨X⟩ := X
  apply ObjectProperty.hom_ext
  ext Y y
  cases X <;> cases Y <;> simp [restrictCompIso, restrictIdIso, isoMk,
      HData.collageIdIso, HData.collageCompIso, HData.deltaIdIso, HData.deltaCompIso, restrict] <;>
    (repeat erw [CategoryTheory.op_id]) <;> (repeat erw [CategoryTheory.Functor.map_id]) <;> rfl

/-- **Right unit coherence.** Restricting along `F ; id`, `G ; id` via `restrictCompIso` is
`F (restrictIdIso N) G`. -/
theorem restrictCompIso_id_right (N : Bimodule R' S') (F : SchemaMapping R R')
    (G : SchemaMapping S S') :
    (restrictCompIso N F (SchemaMapping.id R') G (SchemaMapping.id S')).hom =
      restrictMap F G (restrictIdIso N).hom := by
  -- componentwise: every component is an identity (by cases on the collage)
  apply hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨X⟩ := X
  apply ObjectProperty.hom_ext
  ext Y y
  cases X <;> cases Y <;> simp [restrictCompIso, restrictIdIso, isoMk,
      HData.collageIdIso, HData.collageCompIso, HData.deltaIdIso, HData.deltaCompIso, restrict,
      restrictMap] <;>
    (repeat erw [CategoryTheory.op_id]) <;> (repeat erw [CategoryTheory.Functor.map_id]) <;> rfl

/-- **Associativity coherence.** The two ways of collapsing `F (F' (F'' Q G'') G') G` to
`(F;F';F'') Q (G;G';G'')` agree. -/
theorem restrictCompIso_assoc (Q : Bimodule R''' S''') (F : SchemaMapping R R')
    (F' : SchemaMapping R' R'') (F'' : SchemaMapping R'' R''') (G : SchemaMapping S S')
    (G' : SchemaMapping S' S'') (G'' : SchemaMapping S'' S''') :
    restrictMap F G (restrictCompIso Q F' F'' G' G'').hom ≫
        (restrictCompIso Q F (F'.comp F'') G (G'.comp G'')).hom =
      (restrictCompIso (restrict Q F'' G'') F F' G G').hom ≫
        (restrictCompIso Q (F.comp F') F'' (G.comp G') G'').hom := by
  -- componentwise: every component is an identity (by cases on the collage)
  apply hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨X⟩ := X
  apply ObjectProperty.hom_ext
  ext Y y
  cases X <;> cases Y <;> simp [restrictCompIso, restrictMap, isoMk,
      HData.collageCompIso, HData.deltaCompIso, restrict] <;>
    (repeat erw [CategoryTheory.op_id]) <;> (repeat erw [CategoryTheory.Functor.map_id]) <;> rfl

end Bimodule

end AlgDB
