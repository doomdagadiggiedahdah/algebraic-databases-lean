import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# L3.7: four equivalent definitions of a dense functor

Paper `ref/paper.txt` l.1790-1802 (Remark 3.7).  Bullet 1 is Mathlib's `Functor.IsDense`
(the canonical cocone over `CostructuredArrow.proj F C ⋙ F` is a colimit, for every `C`).
Bullets 2-4 are stated as equivalences, for a general `F` (no fullness assumed).
Bullet 3 uses Mathlib's `restrictedYoneda F : 𝒞 ⥤ 𝒜ᵒᵖ ⥤ Type _`, `C ↦ 𝒞(F -, C)`.
Bullet 4: the coend `∫^A 𝒞(FA,C) · FA` is encoded as Mathlib's `Limits.coend` of the bifunctor
`(A', A) ↦ ∐_{h : F A' ⟶ C} F A` (the copower, built from `Sigma.map'`).
-/

namespace AlgDB

open CategoryTheory Limits Opposite

universe v u₁ u₂

section Bullets23

variable {𝒜 : Type u₁} [Category.{v} 𝒜] {𝒞 : Type u₂} [Category.{v} 𝒞]

/-- Bullet 2: `F.IsDense` iff `𝟭 𝒞` is a pointwise left Kan extension of `F` along `F`
(with the unit `F ⟶ F ⋙ 𝟭 𝒞` the identity). -/
theorem L3_7_isDense_iff_lan (F : 𝒜 ⥤ 𝒞) :
    F.IsDense ↔
      Nonempty ((Functor.LeftExtension.mk (𝟭 𝒞) (Functor.rightUnitor F).inv).IsPointwiseLeftKanExtension) :=
  Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension F

/-- The canonical cocone over `CostructuredArrow.proj F Y ⋙ F` with legs `j.hom`. -/
@[simps]
def L3_7_canCocone (F : 𝒜 ⥤ 𝒞) (Y : 𝒞) : Cocone (CostructuredArrow.proj F Y ⋙ F) where
  pt := Y
  ι := { app := fun j => j.hom
         naturality := fun j₁ j₂ φ => by
           have := CostructuredArrow.w φ
           simp [this] }

/-- `F.IsDense` iff each canonical cocone is a colimit. -/
theorem L3_7_isDense_iff_canCocone (F : 𝒜 ⥤ 𝒞) :
    F.IsDense ↔ ∀ Y, Nonempty (IsColimit (L3_7_canCocone F Y)) := by
  constructor
  · intro h Y
    obtain ⟨t⟩ := Functor.IsDense.isDenseAt F Y
    exact ⟨IsColimit.ofIsoColimit t (Cocone.ext (Iso.refl _) (fun j => by simp; exact Category.comp_id _))⟩
  · intro h
    refine ⟨fun Y => ?_⟩
    obtain ⟨t⟩ := h Y
    exact ⟨IsColimit.ofIsoColimit t (Cocone.ext (Iso.refl _) (fun j => by simp; exact Category.comp_id _))⟩

/-- Bullet 3: `F.IsDense` iff the restricted Yoneda functor `𝒞 ⥤ 𝒜ᵒᵖ ⥤ Type _`,
`C ↦ 𝒞(F -, C)`, is fully faithful.  (Mathlib has this under an extra `[F.Full]`; the paper
states it for general `F`.) -/
theorem L3_7_isDense_iff_restrictedYoneda_fullyFaithful (F : 𝒜 ⥤ 𝒞) :
    F.IsDense ↔ Nonempty (Presheaf.restrictedYoneda F).FullyFaithful := by
  constructor
  · intro hF
    have : (Presheaf.restrictedYoneda F).Faithful :=
      Functor.Faithful.of_iso (Presheaf.restrictedYonedaIso F).symm
    have : (Presheaf.restrictedYoneda F).Full :=
      Functor.Full.of_iso (Presheaf.restrictedYonedaIso F).symm
    exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩
  · rintro ⟨h⟩
    rw [L3_7_isDense_iff_canCocone]
    intro Y
    let φ (s : Cocone (CostructuredArrow.proj F Y ⋙ F)) :
        (Presheaf.restrictedYoneda F).obj Y ⟶ (Presheaf.restrictedYoneda F).obj s.pt :=
      { app := fun X => (↾(fun x : F.obj X.unop ⟶ Y => (s.ι.app (CostructuredArrow.mk x) : F.obj X.unop ⟶ s.pt)) :
            (F.obj X.unop ⟶ Y) ⟶ (F.obj X.unop ⟶ s.pt))
        naturality := fun X₁ X₂ f => by
          ext x
          have := s.w (CostructuredArrow.homMk (f.unop) (by simp) :
            CostructuredArrow.mk (F.map f.unop ≫ x) ⟶ CostructuredArrow.mk x)
          simp at this ⊢
          exact this.symm }
    refine ⟨{ desc := fun s => h.preimage (X := Y) (Y := s.pt) (φ s)
              fac := fun s j => ?_
              uniq := fun s m hm => ?_ }⟩
    · have := ConcreteCategory.congr_hom (congr_app (h.map_preimage (X := Y) (Y := s.pt) (φ s)) (Opposite.op j.left)) j.hom
      exact this
    · apply h.map_injective
      refine Eq.trans ?_ (h.map_preimage (X := Y) (Y := s.pt) (φ s)).symm
      ext X x
      have := hm (CostructuredArrow.mk x)
      exact this

end Bullets23

section Bullet4

variable {𝒜 : Type v} [SmallCategory 𝒜] {𝒞 : Type u₂} [Category.{v} 𝒞]
  [HasColimits 𝒞] (F : 𝒜 ⥤ 𝒞) (C : 𝒞)

/-- The bifunctor `(A', A) ↦ 𝒞(F A', C) · F A` (copower), as a functor `𝒜ᵒᵖ ⥤ 𝒜 ⥤ 𝒞`. -/
noncomputable def L3_7_copowerBifunctor : 𝒜ᵒᵖ ⥤ 𝒜 ⥤ 𝒞 :=
  Functor.curry.obj
    { obj := fun p => ∐ (fun _ : (F.obj p.1.unop ⟶ C) => F.obj p.2)
      map := fun {p q} fg =>
        Sigma.map' (fun h => F.map fg.1.unop ≫ h) (fun _ => F.map fg.2)
      map_id := by intro p; ext; simp
      map_comp := by intro p q r f g; ext; simp }

/-- The canonical map `∫^A 𝒞(FA, C) · FA ⟶ C`. -/
noncomputable def L3_7_coendHom : coend (L3_7_copowerBifunctor F C) ⟶ C :=
  coend.desc (fun A => Sigma.desc (fun h => h)) (by
    intro i j g
    dsimp [L3_7_copowerBifunctor]
    refine Sigma.hom_ext _ _ (fun h => ?_)
    simp)

/-- Cocone with point the coend. -/
noncomputable def L3_7_coendCocone : Cocone (CostructuredArrow.proj F C ⋙ F) where
  pt := coend (L3_7_copowerBifunctor F C)
  ι :=
    { app := fun j => Sigma.ι (fun _ : (F.obj j.left ⟶ C) => F.obj j.left) j.hom ≫
        coend.ι (L3_7_copowerBifunctor F C) j.left
      naturality := fun j₁ j₂ φ => by
        have c := Sigma.ι (fun _ : (F.obj j₂.left ⟶ C) => F.obj j₁.left) j₂.hom ≫=
          coend.condition (L3_7_copowerBifunctor F C) φ.left
        have w := CostructuredArrow.w φ
        dsimp [L3_7_copowerBifunctor] at c w ⊢
        simp at c w ⊢
        exact c.symm }

/-- The coend cocone is a colimit. -/
noncomputable def L3_7_coendCoconeIsColimit : IsColimit (L3_7_coendCocone F C) where
  desc s := coend.desc (fun A => Sigma.desc (fun h => s.ι.app (CostructuredArrow.mk h))) (by
    intro i j g
    dsimp [L3_7_copowerBifunctor]
    refine Sigma.hom_ext _ _ (fun h => ?_)
    simp
    have := s.w (CostructuredArrow.homMk g (by simp) :
      CostructuredArrow.mk (F.map g ≫ h) ⟶ CostructuredArrow.mk h)
    simpa using this.symm)
  fac s j := by
    dsimp only [L3_7_coendCocone]
    erw [Category.assoc]
    erw [coend.ι_desc]
    erw [Sigma.ι_comp_desc]
    rfl
  uniq s m hm := by
    apply coend.hom_ext
    intro A
    refine Sigma.hom_ext _ _ (fun h => ?_)
    have := hm (CostructuredArrow.mk h)
    erw [coend.ι_desc]
    erw [Sigma.ι_comp_desc]
    dsimp only [L3_7_coendCocone] at this
    erw [Category.assoc] at this
    exact this

/-- Bullet 4: for `𝒞` cocomplete, `F.IsDense` iff the canonical map
`∫^A 𝒞(FA, C) · FA ⟶ C` is an isomorphism for every `C`. -/
theorem L3_7_isDense_iff_coend (F : 𝒜 ⥤ 𝒞) :
    F.IsDense ↔ ∀ C : 𝒞, IsIso (L3_7_coendHom F C) := by
  have key : ∀ (C : 𝒞) (j : CostructuredArrow F C),
      (L3_7_coendCocone F C).ι.app j ≫ L3_7_coendHom F C = (L3_7_canCocone F C).ι.app j := by
    intro C j
    dsimp only [L3_7_coendCocone, L3_7_canCocone]
    erw [Category.assoc]
    erw [L3_7_coendHom, coend.ι_desc]
    erw [Sigma.ι_comp_desc]
  rw [L3_7_isDense_iff_canCocone]
  constructor
  · intro h C
    obtain ⟨t⟩ := h C
    have e : L3_7_coendHom F C =
        (IsColimit.coconePointUniqueUpToIso (L3_7_coendCoconeIsColimit F C) t).hom := by
      apply (L3_7_coendCoconeIsColimit F C).hom_ext
      intro j
      rw [key]
      exact ((IsColimit.comp_coconePointUniqueUpToIso_hom
        (L3_7_coendCoconeIsColimit F C) t j).symm)
    rw [e]
    exact Iso.isIso_hom _
  · intro h C
    exact ⟨IsColimit.ofIsoColimit (L3_7_coendCoconeIsColimit F C)
      (Cocone.ext (@asIso _ _ _ _ (L3_7_coendHom F C) (h C)) (key C))⟩

end Bullet4

end AlgDB
