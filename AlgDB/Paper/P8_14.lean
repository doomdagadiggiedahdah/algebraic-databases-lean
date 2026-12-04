import AlgDB.Bicat.Equipment

/-!
# Proposition 8.14: `𝔻ata` is an equipment (Wood form)

`ref/paper.txt` lines 4554-4560:

Proposition 8.14. The double category 𝔻ata is an equipment. Proof sketch: from the definition of 2-cells in 𝔻ata, given a niche F : R → R′, G : S → S′ and N : R′ ⇸ S′, there is a cartesian filler, with bimodule F N G from Section 8.12 on top.

Phase 1 form (see `AlgDB/Bicat/Equipment.lean`): the double category 𝔻ata is not built yet, so
The notion of equipment is stated in Wood's style on the horizontal bicategory `H(𝔻ata)` (`HData`, a
`Bicategory` instance with all coherence laws proved): every schema mapping `F` has a companion
1-cell `F̂`, pseudo-functorial in `F` (unit and composition comparisons), with a right adjoint
`F̌` in `H(𝔻ata)`; and the cartesian filler of a niche `(F, G, N)` is the restriction `F N G`
(S8.12), which is `F̂ ⊙ N ⊙ Ǧ`. Since a 2-cell of 𝔻ata with boundary `(F, G)` is by definition
(D8.13) a bimodule morphism `M ⟶ F N G` (`HData.DataCell`), the last clause is the cartesian
universal property: cells `M ⇒ N` over `(F, G)` are globular cells `M ⇒ F̂ ⊙ N ⊙ Ǧ`.
The equivalence of Wood equipments with framed bicategories (Shulman) is cited, not formalised.
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

/-- **Proposition 8.14 (Wood form).** `𝔻ata` is an equipment: in `H(𝔻ata)` every schema mapping
has a companion `F̂` with right adjoint (conjoint) `F̌`, companions are pseudo-functorial, and the
cartesian filler of a niche `(F, G, N)` is `F N G ≅ F̂ ⊙ N ⊙ Ǧ`. -/
theorem P8_14 :
    (∀ {R S : Schema 𝒯} (F : SchemaMapping R S),
      Nonempty (Bicategory.Adjunction (hat F) (check F))) ∧
    (∀ R : Schema 𝒯, Nonempty (hat (SchemaMapping.id R) ≅ 𝟙 (of R))) ∧
    (∀ {R S T : Schema 𝒯} (F : SchemaMapping R S) (G : SchemaMapping S T),
      Nonempty (hat (F.comp G) ≅ hat F ≫ hat G)) ∧
    (∀ {R S R' S' : Schema 𝒯} (F : SchemaMapping R R') (G : SchemaMapping S S')
      (N : of R' ⟶ of S'),
      Nonempty ((show of R ⟶ of S from Bimodule.restrict N F G) ≅ hat F ≫ N ≫ check G)) :=
  ⟨fun F => companion_adj_conjoint F, hat_id, fun F G => hat_comp F G,
    fun F G N => restrict_iso F G N⟩

end HData

end AlgDB
