import AlgDB.Paper.S2_1
import Mathlib.CategoryTheory.Profunctor.Comp

/-!
# Definition S2.5: tensor of profunctors `M ⊙ N`; `Hom` is the unit

`M ⊙ N` for `M : 𝒞 ⇸ 𝒟`, `N : 𝒟 ⇸ ℰ` is the coend `∫^d M(–, d) × N(d, –)`. We transport
Mathlib's `Profunctor.comp` along the bridge `profEquiv` of S2.1.
-/

namespace AlgDB.Paper

open CategoryTheory Opposite

universe u

variable {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]

/-- `M ⊙ N`. -/
noncomputable def tensor (M : Prof.{u} C D) (N : Prof.{u} D E) : Prof.{u} C E :=
  (profEquiv C E).inverse.obj
    (Profunctor.comp ((profEquiv C D).functor.obj M) ((profEquiv D E).functor.obj N))

/-- The unit profunctor `Hom : 𝒞 ⇸ 𝒞`, `(c, c') ↦ 𝒞(c, c')`. -/
def homProf (C : Type u) [SmallCategory C] : Prof.{u} C C := coyoneda

/-- The unit profunctor goes to Mathlib's identity profunctor under the bridge. -/
noncomputable def homIso (X : Type u) [SmallCategory X] :
    (profEquiv X X).functor.obj (homProf X) ≅ Profunctor.id :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents
      (fun y => Equiv.toIso
        { toFun := fun f => Quiver.Hom.op f
          invFun := fun g => Quiver.Hom.unop g
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      (by intros; ext; rfl))
    (by intros; ext; rfl)

/-- Whiskering on the right by an iso. -/
noncomputable def compIsoLeft {A B : Profunctor.{u} C D} (i : A ≅ B) (R : Profunctor.{u} D E) :
    A.comp R ≅ B.comp R where
  hom := Profunctor.whiskerRight R i.hom
  inv := Profunctor.whiskerRight R i.inv
  hom_inv_id := by rw [← Profunctor.comp_whiskerRight, i.hom_inv_id, Profunctor.id_whiskerRight]
  inv_hom_id := by rw [← Profunctor.comp_whiskerRight, i.inv_hom_id, Profunctor.id_whiskerRight]

/-- Whiskering on the left by an iso. -/
noncomputable def compIsoRight (P : Profunctor.{u} C D) {A B : Profunctor.{u} D E} (i : A ≅ B) :
    P.comp A ≅ P.comp B where
  hom := Profunctor.whiskerLeft P i.hom
  inv := Profunctor.whiskerLeft P i.inv
  hom_inv_id := by rw [← Profunctor.whiskerLeft_comp, i.hom_inv_id, Profunctor.whiskerLeft_id]
  inv_hom_id := by rw [← Profunctor.whiskerLeft_comp, i.inv_hom_id, Profunctor.whiskerLeft_id]

/-- **S2.5**: `Hom` is a left and right unit for `⊙` (up to natural isomorphism). -/
theorem S2_5 (M : Prof.{u} C D) :
    Nonempty (tensor (homProf C) M ≅ M) ∧ Nonempty (tensor M (homProf D) ≅ M) := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · exact (profEquiv C D).inverse.mapIso
      (compIsoLeft (homIso C) _ ≪≫ Profunctor.leftUnitor _) ≪≫
      ((profEquiv C D).unitIso.app M).symm
  · exact (profEquiv C D).inverse.mapIso
      (compIsoRight _ (homIso D) ≪≫ Profunctor.rightUnitor _) ≪≫
      ((profEquiv C D).unitIso.app M).symm

end AlgDB.Paper
