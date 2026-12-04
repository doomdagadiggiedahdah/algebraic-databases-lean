import AlgDB.Paper.DB_7

/-!
# Lemma B.8: strictification (LB.8)

`ref/paper.txt` lines 6283-6291:

B.8 (Lemma), five claims: (i) a canonical iso M ≅ M̃; (ii) M ↦ M̃ is functorial from weak to strict bimodules; (iii) the iso of (i) is natural in M; (iv) strictification is quasi-inverse to the inclusion of strict into weak bimodules, with that iso as witness; (v) so the two categories of bimodules are equivalent.

Formalised as one existence statement: the strictification of every weak bimodule is strict
(`Bimodule.IsStrict`, Def 8.3); there is a functor `F` from weak bimodules to the full subcategory
of strict ones, whose underlying object on `M` is `M.strictification` (DB.7), together with a
natural isomorphism `η : 𝟭 ≅ F ⋙ ι` (the canonical isomorphisms `M ≅ M̃`, natural in `M`),
and a natural isomorphism `ι ⋙ F ≅ 𝟭` (so `F` is quasi-inverse to the forgetful functor `ι`),
hence `ι` is an equivalence.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace Bimodule

variable {R S : Schema 𝒯}

/-- The strictification is strict (`α = id`). -/
theorem strictification_isStrict (M : Bimodule R S) : M.strictification.IsStrict := ⟨rfl, rfl⟩

/-- Components of the canonical iso `M ≅ M̃`: identity on entities, `α_M` on types. -/
def strictIsoApp (M : Bimodule R S) : ∀ x : R.Collageᵒᵖ, M.M.obj x ≅ M.strictification.M.obj x
  | ⟨.ent _⟩ => Iso.refl _
  | ⟨.ty t⟩ => M.α.app (op t)

/-- The canonical natural iso `M ≅ M̃` of underlying functors. -/
def strictNatIso (M : Bimodule R S) : M.M ≅ M.strictification.M :=
  NatIso.ofComponents M.strictIsoApp (by
    rintro ⟨X⟩ ⟨Y⟩ f
    cases X with
    | ent a =>
      cases Y with
      | ent b => exact (Category.comp_id _).trans (Category.id_comp _).symm
      | ty t => exact PEmpty.elim (show PEmpty from f.unop)
    | ty t =>
      cases Y with
      | ent b =>
        change M.M.map f ≫ 𝟙 _ = M.α.hom.app (op t) ≫ (M.α.inv.app (op t) ≫ M.M.map f)
        simp only [Category.comp_id, Iso.hom_inv_id_app_assoc]
        rfl
      | ty t' => exact M.α.hom.naturality f)

/-- The canonical isomorphism `M ≅ M̃` of weak bimodules (first item of Lemma B.8). -/
def strictIso (M : Bimodule R S) : M ≅ M.strictification where
  hom := ⟨M.strictNatIso.hom, NatTrans.ext (funext fun t => Category.comp_id _)⟩
  inv := ⟨M.strictNatIso.inv, NatTrans.ext (funext fun t => M.α.inv_hom_id_app t)⟩
  hom_inv_id := Bimodule.hom_ext M.strictNatIso.hom_inv_id
  inv_hom_id := Bimodule.hom_ext M.strictNatIso.inv_hom_id

variable (R S) in
/-- Strictification as a functor into strict bimodules; on morphisms, conjugation by the
canonical isos. -/
def strictFunctor :
    Bimodule R S ⥤ ObjectProperty.FullSubcategory (fun M : Bimodule R S => M.IsStrict) where
  obj M := ⟨M.strictification, M.strictification_isStrict⟩
  map {M N} f := ObjectProperty.homMk ((strictIso M).inv ≫ f ≫ (strictIso N).hom)
  map_id M := ObjectProperty.hom_ext _ (by simp)
  map_comp f g := ObjectProperty.hom_ext _ (by simp)

end Bimodule

/-- **Lemma B.8.** -/
theorem strictification_lemma (R S : Schema 𝒯) :
    (∀ M : Bimodule R S, M.strictification.IsStrict) ∧
    ∃ (F : Bimodule R S ⥤ ObjectProperty.FullSubcategory
              (fun M : Bimodule R S => M.IsStrict))
      (η : 𝟭 (Bimodule R S) ≅ F ⋙ ObjectProperty.ι _),
      (∀ M : Bimodule R S, (F.obj M).obj = M.strictification) ∧
      Nonempty (ObjectProperty.ι (fun M : Bimodule R S => M.IsStrict) ⋙ F ≅ 𝟭 _) ∧
      (ObjectProperty.ι (fun M : Bimodule R S => M.IsStrict)).IsEquivalence := by
  let F := Bimodule.strictFunctor R S
  let η : 𝟭 (Bimodule R S) ≅ F ⋙ ObjectProperty.ι _ :=
    NatIso.ofComponents (fun M => Bimodule.strictIso M) (fun f => by
      exact (Iso.hom_inv_id_assoc (Bimodule.strictIso _) _).symm)
  refine ⟨fun M => M.strictification_isStrict, F, η, fun M => rfl, ⟨?_⟩, ?_⟩
  · exact NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (Bimodule.strictIso M.obj).symm)
      (fun {X Y} f => ObjectProperty.hom_ext _ (by
        change ((Bimodule.strictIso X.obj).inv ≫ f.hom ≫ (Bimodule.strictIso Y.obj).hom) ≫
          (Bimodule.strictIso Y.obj).inv = (Bimodule.strictIso X.obj).inv ≫ f.hom
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  · exact ⟨inferInstance, inferInstance, ⟨fun M => ⟨F.obj M, ⟨(η.app M).symm⟩⟩⟩⟩

end AlgDB
