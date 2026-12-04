import AlgDB.Paper.DB_5
import AlgDB.Paper.R7_6

/-!
# 8.12: restriction of a bimodule along schema mappings (S8.12)

Paper, Section 8.12, l.4356-4380 (paraphrased; `ref/paper.txt`). Given a bimodule N : R' ⇸ S' and schema
mappings F : R → R', G : S → S', view N as a functor N : R̃'ᵒᵖ → S'-Inst (Definition 8.3). The composite
R̃ᵒᵖ → R̃'ᵒᵖ → S'-Inst → S-Inst, namely F N G := Δ_G ∘ N ∘ F̃ᵒᵖ, is again a bimodule. This is because
Δ_G y(τ) ≅ y(τ) (`alphaT`, R7.6) and F̃ ∘ i_T = i_T. With the weak bimodules of DB.5 the type-side condition
is an isomorphism, so no equality is needed. Also Δ_G ∘ y ∘ i_Tᵒᵖ ≅ y ∘ i_Tᵒᵖ, which the F̌ definition (R8.15) uses.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S S' : Schema 𝒯}

/-- `Δ_G (y(ty t)) ≅ y(ty t)` in `S-Inst`, for `G : S → S'`. -/
noncomputable def deltaYIso (G : SchemaMapping S S') (t : 𝒯) :
    (delta G).obj ((yInst S').obj (op (Schema.Collage.ty t))) ≅
      (yInst S).obj (op (Schema.Collage.ty t)) :=
  (IsInstance S).isoMk
    (NatIso.ofComponents
      (fun x => match x with
        | .ent c => Equiv.toIso
            { toFun := fun h => PEmpty.elim (show PEmpty from h)
              invFun := fun h => PEmpty.elim (show PEmpty from h)
              left_inv := fun h => PEmpty.elim (show PEmpty from h)
              right_inv := fun h => PEmpty.elim (show PEmpty from h) }
        | .ty s => Iso.refl _)
      (by
        rintro (a | s) (b | s') f
        · ext h; exact PEmpty.elim (show PEmpty from h)
        · ext h; exact PEmpty.elim (show PEmpty from h)
        · exact PEmpty.elim (show PEmpty from f)
        · rfl))

/-- `Δ_G ∘ y_{S'} ∘ i_Tᵒᵖ ≅ y_S ∘ i_Tᵒᵖ` (natural in the type `t`). -/
noncomputable def deltaYNatIso (G : SchemaMapping S S') :
    S'.ιT.op ⋙ yInst S' ⋙ delta G ≅ S.ιT.op ⋙ yInst S :=
  NatIso.ofComponents (fun t => deltaYIso G t.unop) (by
    intro t t' g
    apply ObjectProperty.hom_ext
    ext x h
    cases x with
    | ent c => exact PEmpty.elim (show PEmpty from h)
    | ty s => rfl)

namespace Bimodule

/-- **Restriction of a bimodule** `F N G := Δ_G ∘ N ∘ F̃ᵒᵖ : R ⇸ S`, for `N : R' ⇸ S'`,
`F : R → R'`, `G : S → S'` (paper 8.12). -/
noncomputable def restrict {R R' : Schema 𝒯} (N : Bimodule R' S') (F : SchemaMapping R R')
    (G : SchemaMapping S S') : Bimodule R S where
  M := F.collage.op ⋙ N.M ⋙ delta G
  α := Iso.refl _ ≪≫ Functor.isoWhiskerRight N.α (delta G) ≪≫ deltaYNatIso G

end Bimodule

end AlgDB
