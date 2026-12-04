import AlgDB.Statements
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Bridge test: with the empty typeside, the paper's data migration is ordinary Kan extension

Take `𝒯 := Discrete PEmpty` (no types at all). Then the collage of a schema with entity
category `C` is just `C`, the product condition of Def 6.2 is vacuous (a functor out of an empty
category preserves every limit), so `S-Inst ≃ [C, Set]`, and `Δ_F`, `Π_F`, `Σ_F` must agree with
precomposition, `Ran`, `Lan` (Mathlib's `whiskeringLeft`, `Functor.ran`, `Functor.lan`, whose
adjunctions are `ranAdjunction`/`lanAdjunction`). This pins the meaning of `delta`, `Pi`,
`Sigma` in `AlgDB/Statements.lean` to the standard functorial data migration.

DEVIATION from the brief: the brief suggested the *trivial* theory (one object). There
`I(ty ⋆)` is forced to be a singleton but is still part of the data, so the equivalence would
need a quotienting step; the empty theory (PILOT.md, "empty typeside") avoids it.
-/

universe u

namespace AlgDB.Bridge

open CategoryTheory Limits Opposite

/-- The empty typeside. -/
abbrev Empty : Type u := Discrete PEmpty.{u+1}

/-- Any functor out of the empty category preserves finite products (all cones are empty). -/
theorem pfp_of_empty {D : Type*} [Category D] (G : Empty.{u} ⥤ D) : PreservesFiniteProducts G :=
  ⟨fun _ => ⟨fun {_} => ⟨fun {c} _ => c.pt.as.elim⟩⟩⟩

/-- The schema with entity category `C` and no attributes. -/
def ofCat (C : Type u) [SmallCategory C] : Schema Empty.{u} where
  E := C
  O := (Functor.const _).obj (Functor.empty _)
  alg _ := pfp_of_empty _

/-- A functor `φ : C ⥤ D` as a schema mapping `ofCat C → ofCat D`. -/
def ofFunctor {C D : Type u} [SmallCategory C] [SmallCategory D] (φ : C ⥤ D) :
    SchemaMapping (ofCat C) (ofCat D) where
  E := φ
  O := { app := fun _ => 𝟙 _ }

/-- Every functor on the collage is an instance. -/
theorem isInstance_ofCat (C : Type u) [SmallCategory C] (I : (ofCat C).Collage ⥤ Type u) :
    IsInstance (ofCat C) I :=
  pfp_of_empty _

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- With the empty typeside, `i_S : C ⥤ Ŝ` is fully faithful. -/
def ιE_fullyFaithful : (ofCat C).ιE.FullyFaithful where
  preimage {_ _} f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

instance ιE_isEquivalence : (ofCat C).ιE.IsEquivalence :=
  haveI := (ιE_fullyFaithful (C := C)).full
  haveI := (ιE_fullyFaithful (C := C)).faithful
  haveI : (ofCat C).ιE.EssSurj := ⟨fun X => match X with
    | .ent c => ⟨c, ⟨Iso.refl _⟩⟩
    | .ty t => t.as.elim⟩
  { }

instance ι_isEquivalence : (IsInstance (ofCat C)).ι.IsEquivalence :=
  haveI : (IsInstance (ofCat C)).ι.EssSurj :=
    ⟨fun I => ⟨⟨I, isInstance_ofCat C I⟩, ⟨Iso.refl _⟩⟩⟩
  { }

/-- `S-Inst ≃ [S_e, Set]` via restriction to entities. -/
theorem restrictE_isEquivalence : (restrictE (ofCat C)).IsEquivalence :=
  inferInstanceAs ((IsInstance (ofCat C)).ι ⋙
    (Functor.whiskeringLeft _ _ (Type u)).obj (ofCat C).ιE).IsEquivalence

/-- `Δ_F` is precomposition with `F_e` (here even definitionally). -/
def deltaIso (φ : C ⥤ D) :
    delta (ofFunctor φ) ⋙ restrictE _ ≅ restrictE _ ⋙ (Functor.whiskeringLeft _ _ _).obj φ :=
  Iso.refl _

/-- `Π_F` is the right Kan extension `Ran_φ` (Mathlib `Functor.ran`, adjoint via `ranAdjunction`). -/
theorem pi_iso_ran (φ : C ⥤ D) :
    Nonempty (Pi (ofFunctor φ) ⋙ restrictE _ ≅ restrictE _ ⋙ φ.ran) := by
  have := restrictE_isEquivalence (C := C)
  have := restrictE_isEquivalence (C := D)
  let eC := (restrictE (ofCat C)).asEquivalence
  let eD := (restrictE (ofCat D)).asEquivalence
  -- `Δ_φ ≅ eD ⋙ (− ∘ φ) ⋙ eC⁻¹`
  let iso : eD.functor ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj φ ⋙ eC.inverse ≅
      delta (ofFunctor φ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (deltaIso φ).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eC.unitIso.symm ≪≫
      Functor.rightUnitor _
  let adj : delta (ofFunctor φ) ⊣ eC.functor ⋙ φ.ran ⋙ eD.inverse :=
    (eD.toAdjunction.comp ((φ.ranAdjunction (Type u)).comp eC.symm.toAdjunction)).ofNatIsoLeft
      iso
  exact ⟨Functor.isoWhiskerRight (Adjunction.rightAdjointUniq (adjPi (ofFunctor φ)) adj) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ eD.counitIso) ≪≫
    Functor.isoWhiskerLeft _ (Functor.rightUnitor _)⟩

/-- `Σ_F` is the left Kan extension `Lan_φ` (Mathlib `Functor.lan`, adjoint via `lanAdjunction`). -/
theorem sigma_iso_lan (φ : C ⥤ D) :
    Nonempty (Sigma (ofFunctor φ) ⋙ restrictE _ ≅ restrictE _ ⋙ φ.lan) := by
  have := restrictE_isEquivalence (C := C)
  have := restrictE_isEquivalence (C := D)
  let eC := (restrictE (ofCat C)).asEquivalence
  let eD := (restrictE (ofCat D)).asEquivalence
  let iso : eD.functor ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj φ ⋙ eC.inverse ≅
      delta (ofFunctor φ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (deltaIso φ).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eC.unitIso.symm ≪≫
      Functor.rightUnitor _
  let adj : eC.functor ⋙ φ.lan ⋙ eD.inverse ⊣ delta (ofFunctor φ) :=
    (eC.toAdjunction.comp ((φ.lanAdjunction (Type u)).comp eD.symm.toAdjunction)).ofNatIsoRight
      iso
  exact ⟨Functor.isoWhiskerRight (Adjunction.leftAdjointUniq (adjSigma (ofFunctor φ)) adj) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ eD.counitIso) ≪≫
    Functor.isoWhiskerLeft _ (Functor.rightUnitor _)⟩

/-- Sanity: an instance on `ofCat C` really is just a functor `C ⥤ Type`. -/
example (X : C ⥤ Type u) : Instance (ofCat C) :=
  ⟨Schema.liftCollage _ X (Functor.empty _) (fun _ t => t.as.elim) (fun _ t => t.as.elim)
    (fun _ {t} => t.as.elim), isInstance_ofCat C _⟩

end AlgDB.Bridge
