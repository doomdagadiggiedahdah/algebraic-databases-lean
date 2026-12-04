import AlgDB.Defs.Instance
import AlgDB.Paper.E6_10a

/-!
# E6.10b: the collage of the empty schema is the typeside; ∅-Inst ≌ 𝒯-Alg

Paper `ref/paper.txt` line 3025 (Example 6.10): for the initial schema ∅ (empty entity category),
the collage ∅̃ is isomorphic to Type, hence ∅-Inst ≅ Type-Alg.

Faithfulness choices: "≅ Type" is formalised as `i_T : 𝒯 ⥤ ∅̃` being an equivalence of
categories (it is in fact bijective on objects; `Collage` is an inductive type so an equivalence
is the practical form). "∅-Inst ≅ Type-Alg" is formalised as: the restriction `I ↦ I ∘ i_T`,
landing in `Alg 𝒯`, is an equivalence (this is the concrete form needed for Example 7.2).
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- Restriction `I ↦ I_t = I ∘ i_T`, as a functor into `𝒯-Alg` (Def 6.2: `I_t` preserves finite
products). -/
def restrictAlg (S : Schema 𝒯) : Instance S ⥤ Alg 𝒯 :=
  (IsAlg 𝒯).lift (restrictT S) (fun I => (I.property : PreservesFiniteProducts (S.ιT ⋙ I.obj)))

/-- `∅̃ ≃ Type`: the type-side inclusion into the collage of the empty schema is an
equivalence. -/
theorem emptySchema_ιT_isEquivalence :
    ((emptySchema 𝒯).ιT : 𝒯 ⥤ (emptySchema 𝒯).Collage).IsEquivalence := by
  haveI : ((emptySchema 𝒯).ιT : 𝒯 ⥤ (emptySchema 𝒯).Collage).Full :=
    ⟨fun f => ⟨f, rfl⟩⟩
  haveI : ((emptySchema 𝒯).ιT : 𝒯 ⥤ (emptySchema 𝒯).Collage).Faithful :=
    ⟨fun h => h⟩
  haveI : ((emptySchema 𝒯).ιT : 𝒯 ⥤ (emptySchema 𝒯).Collage).EssSurj :=
    ⟨fun X => by
      cases X with
      | ent c => exact PEmpty.elim c.as
      | ty t => exact ⟨t, ⟨Iso.refl _⟩⟩⟩
  exact { }

/-- `∅-Inst ≃ Type-Alg`, realised by restriction to the type side. -/
theorem emptySchema_restrictAlg_isEquivalence :
    (restrictAlg (emptySchema 𝒯)).IsEquivalence := by
  haveI := emptySchema_ιT_isEquivalence (𝒯 := 𝒯)
  let W := (Functor.whiskeringLeft 𝒯 (emptySchema 𝒯).Collage (Type u)).obj (emptySchema 𝒯).ιT
  haveI : W.IsEquivalence := inferInstance
  haveI : (restrictAlg (emptySchema 𝒯)).Full :=
    ⟨fun {I J} f => by
      obtain ⟨φ, hφ⟩ := W.map_surjective (X := I.obj) (Y := J.obj) f.hom
      exact ⟨ObjectProperty.homMk φ, by
        apply ObjectProperty.hom_ext
        exact hφ⟩⟩
  haveI : (restrictAlg (emptySchema 𝒯)).Faithful :=
    ⟨fun {I J f g} h => by
      apply (IsInstance (emptySchema 𝒯)).ι.map_injective
      apply W.map_injective
      exact (IsAlg 𝒯).ι.congr_map h⟩
  haveI : (restrictAlg (emptySchema 𝒯)).EssSurj :=
    ⟨fun A => by
      let e := (emptySchema 𝒯).ιT.asEquivalence
      let iso : (emptySchema 𝒯).ιT ⋙ (e.inverse ⋙ A.obj) ≅ A.obj :=
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm A.obj ≪≫
          Functor.leftUnitor _
      have hA : PreservesFiniteProducts A.obj := A.property
      have hP : PreservesFiniteProducts ((emptySchema 𝒯).ιT ⋙ (e.inverse ⋙ A.obj)) :=
        preservesFiniteProducts_of_iso iso.symm
      exact ⟨⟨e.inverse ⋙ A.obj, hP⟩, ⟨(IsAlg 𝒯).isoMk iso⟩⟩⟩
  exact { }

end AlgDB
