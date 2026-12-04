import AlgDB.Paper.S2_6
import AlgDB.Paper.S2_5

/-!
# S2.6 (bicategory part): `Prof` is a bicategory, with `⊙` as composition and `Hom` as identity

Paper `ref/paper.txt` 371-389 (§2.6): morphisms of profunctors M, N : 𝒞 ⇸ 𝒟 are natural
transformations of the underlying set-valued functors, and categories with profunctors and
these morphisms form a bicategory Prof. The composition of 1-cells is the
tensor `⊙` of §2.5 (l.289-330), the identities are `Hom_𝒞` (l.360-366).

The locked `S2_6` only gives the hom-category equivalences `Prof C D ≌ ProfCat(Cᵒᵖ, Dᵒᵖ)`.
This sibling states the missing structure as a **pseudofunctor from the paper's `Prof` to
Mathlib's bicategory `ProfCat`** (on opposites), in unbundled form:

* `tensorFunctor`: `⊙` is functorial in both variables (the 2-cell part of composition);
* `tensorCompIso`: natural iso `profEquiv (M ⊙ N) ≅ profEquiv M ≫ profEquiv N` (lax/pseudo
  composition constraint) and its naturality `S2_6_tensor_natIso`;
* `homUnitIso`: `profEquiv Hom ≅ 𝟙` (pseudo unit constraint);
* `S2_6_assoc`, `S2_6_leftUnitor`, `S2_6_rightUnitor`: the paper-side associator and unitors
  exist and satisfy the pseudofunctor coherence axioms against Mathlib's associator/unitors.
Since `profEquiv` is an equivalence on every hom-category (`S2_6`, `S2_1`), this makes `Prof` a
bicategory biequivalent to `ProfCat`, with composition `⊙` and identity `Hom`.
-/

namespace AlgDB.Paper

open CategoryTheory Opposite Bicategory

universe u

variable {C D E F : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory F]

/-- The image of a paper profunctor `M : 𝒞 ⇸ 𝒟` as a 1-cell of Mathlib's bicategory `ProfCat`
(from `𝒞ᵒᵖ` to `𝒟ᵒᵖ`), via the bridge `profEquiv`. -/
noncomputable abbrev toProfCat (M : Prof.{u} C D) : ProfCat.of Cᵒᵖ ⟶ ProfCat.of Dᵒᵖ :=
  (profEquiv C D).functor.obj M

/-- Composition of 1-cells of a bicategory, as a functor on hom-categories (`hcomp`). -/
def bicatCompFunctor {B : Type*} [Bicategory B] (X Y Z : B) :
    (X ⟶ Y) × (Y ⟶ Z) ⥤ (X ⟶ Z) where
  obj p := p.1 ≫ p.2
  map f := f.1 ▷ _ ≫ _ ◁ f.2
  map_id _ := by simp
  map_comp _ _ := by
    dsimp
    simp [whisker_exchange_assoc]

/-- `⊙` as a functor `Prof(𝒞,𝒟) × Prof(𝒟,ℰ) ⥤ Prof(𝒞,ℰ)`: on 1-cells `M ⊙ N` (S2.5), on
2-cells the horizontal composite of natural transformations. -/
noncomputable def tensorFunctor (C D E : Type u) [SmallCategory C] [SmallCategory D]
    [SmallCategory E] : (Prof.{u} C D) × (Prof.{u} D E) ⥤ Prof.{u} C E :=
  ((profEquiv C D).functor.prod (profEquiv D E).functor) ⋙
    bicatCompFunctor (ProfCat.of Cᵒᵖ) (ProfCat.of Dᵒᵖ) (ProfCat.of Eᵒᵖ) ⋙ (profEquiv C E).inverse

/-- The composition constraint: `profEquiv (M ⊙ N) ≅ profEquiv M ≫ profEquiv N`. -/
noncomputable def tensorCompIso (M : Prof.{u} C D) (N : Prof.{u} D E) :
    toProfCat (tensor M N) ≅ toProfCat M ≫ toProfCat N :=
  (profEquiv C E).counitIso.app _

/-- The unit constraint: `profEquiv Hom_𝒞 ≅ 𝟙_{𝒞ᵒᵖ}` in `ProfCat`. -/
noncomputable def homUnitIso (C : Type u) [SmallCategory C] :
    toProfCat (homProf C) ≅ 𝟙 (ProfCat.of Cᵒᵖ) :=
  homIso C

/-- **S2.6 (composition, 2-cell level)**: `⊙` (with its action on profunctor morphisms) corresponds
to composition in `ProfCat`: the iso `tensorCompIso` is natural in both `M` and `N`. -/
theorem S2_6_tensor_natIso (C D E : Type u) [SmallCategory C] [SmallCategory D] [SmallCategory E] :
    ∀ {M M' : Prof.{u} C D} {N N' : Prof.{u} D E} (a : M ⟶ M') (b : N ⟶ N'),
      (profEquiv C E).functor.map
          ((tensorFunctor C D E).map (X := (M, N)) (Y := (M', N')) (a, b)) ≫
          (tensorCompIso M' N').hom =
        (tensorCompIso M N).hom ≫
          (((profEquiv C D).functor.map a ▷ toProfCat N) ≫ (toProfCat M' ◁ (profEquiv D E).functor.map b)) := by
  intro M M' N N' a b
  exact (profEquiv C E).counitIso.hom.naturality _

/-- **S2.6 (associator)**: the paper's `⊙` has an associator `(M ⊙ N) ⊙ P ≅ M ⊙ (N ⊙ P)` that is
compatible, via `tensorCompIso`, with Mathlib's associator of `ProfCat` (pseudofunctor
associativity axiom). -/
theorem S2_6_assoc (M : Prof.{u} C D) (N : Prof.{u} D E) (P : Prof.{u} E F) :
    ∃ α : tensor (tensor M N) P ≅ tensor M (tensor N P),
      (profEquiv C F).functor.map α.hom ≫ (tensorCompIso M (tensor N P)).hom ≫
          (toProfCat M ◁ (tensorCompIso N P).hom) =
        (tensorCompIso (tensor M N) P).hom ≫ ((tensorCompIso M N).hom ▷ toProfCat P) ≫
          (α_ (toProfCat M) (toProfCat N) (toProfCat P)).hom := by
  let ψ : toProfCat (tensor (tensor M N) P) ≅ toProfCat (tensor M (tensor N P)) :=
    tensorCompIso (tensor M N) P ≪≫ whiskerRightIso (tensorCompIso M N) (toProfCat P) ≪≫
      α_ (toProfCat M) (toProfCat N) (toProfCat P) ≪≫
      (whiskerLeftIso (toProfCat M) (tensorCompIso N P)).symm ≪≫ (tensorCompIso M (tensor N P)).symm
  refine ⟨(profEquiv C F).functor.preimageIso ψ, ?_⟩
  have h : (profEquiv C F).functor.map ((profEquiv C F).functor.preimageIso ψ).hom = ψ.hom :=
    (profEquiv C F).functor.map_preimage _
  rw [h]
  simp only [ψ, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id]
  simp

/-- **S2.6 (left unitor)**: `Hom_𝒞 ⊙ M ≅ M`, compatible with Mathlib's left unitor. -/
theorem S2_6_leftUnitor (M : Prof.{u} C D) :
    ∃ l : tensor (homProf C) M ≅ M,
      (profEquiv C D).functor.map l.hom =
        (tensorCompIso (homProf C) M).hom ≫ ((homUnitIso C).hom ▷ toProfCat M) ≫
          (λ_ (toProfCat M)).hom := by
  let ψ : toProfCat (tensor (homProf C) M) ≅ toProfCat M :=
    tensorCompIso (homProf C) M ≪≫ whiskerRightIso (homUnitIso C) (toProfCat M) ≪≫
      λ_ (toProfCat M)
  refine ⟨(profEquiv C D).functor.preimageIso ψ, ?_⟩
  exact (profEquiv C D).functor.map_preimage _

/-- **S2.6 (right unitor)**: `M ⊙ Hom_𝒟 ≅ M`, compatible with Mathlib's right unitor. -/
theorem S2_6_rightUnitor (M : Prof.{u} C D) :
    ∃ r : tensor M (homProf D) ≅ M,
      (profEquiv C D).functor.map r.hom =
        (tensorCompIso M (homProf D)).hom ≫ (toProfCat M ◁ (homUnitIso D).hom) ≫
          (ρ_ (toProfCat M)).hom := by
  let ψ : toProfCat (tensor M (homProf D)) ≅ toProfCat M :=
    tensorCompIso M (homProf D) ≪≫ whiskerLeftIso (toProfCat M) (homUnitIso D) ≪≫
      ρ_ (toProfCat M)
  refine ⟨(profEquiv C D).functor.preimageIso ψ, ?_⟩
  exact (profEquiv C D).functor.map_preimage _

/-- Non-vacuity: the associator statement instantiated at the one-object category. -/
example : ∃ _ : tensor (tensor (homProf PUnit.{u+1}) (homProf PUnit.{u+1})) (homProf PUnit.{u+1}) ≅
    tensor (homProf PUnit.{u+1}) (tensor (homProf PUnit.{u+1}) (homProf PUnit.{u+1})), True :=
  (S2_6_assoc (homProf PUnit.{u+1}) (homProf PUnit.{u+1}) (homProf PUnit.{u+1})).imp fun _ _ => trivial

end AlgDB.Paper
