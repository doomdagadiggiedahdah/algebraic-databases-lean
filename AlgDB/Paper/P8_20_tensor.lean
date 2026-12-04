import AlgDB.Paper.P8_20_nvFun
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# P8.20, step 3: transposing `M_o` across `Λ×_{S_o} ⊣ nerve` (sub-lemma)

`M_o : M_e ⟶ M_t ⋙ nerveAlg S_o` corresponds to `M_o : M_e ⊗ S_o = M_e ⋙ Λ×_{S_o} ⟶ M_t`
under the adjunction `Λ×_{S_o} ⊣ nerveAlg S_o` (X3.b, `lambdaTimes_adj`) whiskered over `R_eᵒᵖ`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace P8_20

/-- Triples `(M_e, M_t, M_o : M_e ⊗ S_o ⟶ M_t)` (the `BimTuple` without `M_r`). -/
structure TensorTriple (R S : Schema 𝒯) where
  Me : R.Eᵒᵖ ⥤ S.E ⥤ Type u
  Mt : R.Eᵒᵖ ⥤ Alg 𝒯
  Mo : leftTensor Me S.OAlg ⟶ Mt

namespace TensorTriple

variable {R S : Schema 𝒯}

@[ext]
structure Hom (X Y : TensorTriple R S) where
  θe : X.Me ⟶ Y.Me
  θt : X.Mt ⟶ Y.Mt
  comm : X.Mo ≫ θt = leftTensorMapL θe S.OAlg ≫ Y.Mo

noncomputable instance : Category (TensorTriple R S) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, by
    simp only [leftTensorMapL, Functor.whiskerRight_id', Category.comp_id]
    exact (Category.id_comp _).symm⟩
  comp f g := ⟨f.θe ≫ g.θe, f.θt ≫ g.θt, by
      rw [← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc]
      congr 1
      exact (Functor.whiskerRight_comp _ _ _).symm⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The `M_e` component. -/
noncomputable def projMe : TensorTriple R S ⥤ (R.Eᵒᵖ ⥤ S.E ⥤ Type u) where
  obj X := X.Me
  map f := f.θe

/-- The `M_t` component. -/
noncomputable def projMt : TensorTriple R S ⥤ (R.Eᵒᵖ ⥤ Alg 𝒯) where
  obj X := X.Mt
  map f := f.θt

variable (R S) in
/-- `P2 : TensorTriple ⥤ (R_eᵒᵖ ⥤ Set^Type)`, the underlying type part. -/
noncomputable abbrev P2 : TensorTriple R S ⥤ (R.Eᵒᵖ ⥤ 𝒯 ⥤ Type u) :=
  projMt ⋙ (Functor.whiskeringRight _ _ _).obj (IsAlg 𝒯).ι

end TensorTriple

variable (R S : Schema 𝒯)

namespace TensorEquiv

/-- `Λ×_{S_o} ⊣ nerveAlg S_o`, whiskered over `R_eᵒᵖ`. -/
noncomputable abbrev adjW := ((lambdaTimes_adj S.OAlg).some).whiskerRight R.Eᵒᵖ

variable {R S}

/-- Transpose nerve form → tensor form. -/
noncomputable def toT (X : NerveTriple R S) : leftTensor X.Me S.OAlg ⟶ X.Mt :=
  ((adjW R S).homEquiv X.Me X.Mt).symm X.Mo

/-- Transpose tensor form → nerve form. -/
noncomputable def toN (X : TensorTriple R S) : X.Me ⟶ X.Mt ⋙ nerveAlg S.OAlg :=
  (adjW R S).homEquiv X.Me X.Mt X.Mo

theorem toT_comm {X Y : NerveTriple R S} (f : X ⟶ Y) :
    toT X ≫ f.θt = leftTensorMapL f.θe S.OAlg ≫ toT Y := by
  have h1 := (adjW R S).homEquiv_naturality_right_symm (X := X.Me) (Y := X.Mt) (Y' := Y.Mt)
    X.Mo f.θt
  have h2 := (adjW R S).homEquiv_naturality_left_symm (X' := X.Me) (X := Y.Me) (Y := Y.Mt)
    f.θe Y.Mo
  have hc : X.Mo ≫ ((Functor.whiskeringRight R.Eᵒᵖ _ _).obj (nerveAlg S.OAlg)).map f.θt =
      f.θe ≫ Y.Mo := f.comm
  rw [hc] at h1
  exact h1.symm.trans h2

theorem toN_comm {X Y : TensorTriple R S} (f : X ⟶ Y) :
    toN X ≫ Functor.whiskerRight f.θt (nerveAlg S.OAlg) = f.θe ≫ toN Y := by
  have h1 := (adjW R S).homEquiv_naturality_right (X := X.Me) (Y := X.Mt) (Y' := Y.Mt)
    X.Mo f.θt
  have h2 := (adjW R S).homEquiv_naturality_left (X' := X.Me) (X := Y.Me) (Y := Y.Mt)
    f.θe Y.Mo
  have hc : X.Mo ≫ f.θt =
      ((Functor.whiskeringRight R.Eᵒᵖ _ _).obj (lambdaTimes S.OAlg)).map f.θe ≫ Y.Mo := f.comm
  exact h1.symm.trans ((congrArg ((adjW R S).homEquiv X.Me Y.Mt) hc).trans h2)

/-- Forward functor (transpose `M_o`). -/
noncomputable def fwd : NerveTriple R S ⥤ TensorTriple R S where
  obj X := ⟨X.Me, X.Mt, toT X⟩
  map f := ⟨f.θe, f.θt, toT_comm f⟩
  map_id _ := TensorTriple.Hom.ext rfl rfl
  map_comp _ _ := TensorTriple.Hom.ext rfl rfl

/-- Backward functor. -/
noncomputable def bwd : TensorTriple R S ⥤ NerveTriple R S where
  obj X := ⟨X.Me, X.Mt, toN X⟩
  map f := ⟨f.θe, f.θt, toN_comm f⟩
  map_id _ := NerveTriple.Hom.ext rfl rfl
  map_comp _ _ := NerveTriple.Hom.ext rfl rfl

theorem toN_toT (X : NerveTriple R S) : toN (fwd.obj X) = X.Mo :=
  Equiv.apply_symm_apply ((adjW R S).homEquiv X.Me X.Mt) X.Mo

theorem toT_toN (X : TensorTriple R S) : toT (bwd.obj X) = X.Mo :=
  Equiv.symm_apply_apply ((adjW R S).homEquiv X.Me X.Mt) X.Mo

/-- Identity-component iso between nerve triples with equal `M_o`. -/
def nIsoMo {Me : R.Eᵒᵖ ⥤ S.E ⥤ Type u} {Mt : R.Eᵒᵖ ⥤ Alg 𝒯}
    {Mo Mo' : Me ⟶ Mt ⋙ nerveAlg S.OAlg} (h : Mo = Mo') :
    (⟨Me, Mt, Mo⟩ : NerveTriple R S) ≅ ⟨Me, Mt, Mo'⟩ where
  hom := ⟨𝟙 _, 𝟙 _, by
    show Mo ≫ Functor.whiskerRight (𝟙 Mt) (nerveAlg S.OAlg) = 𝟙 Me ≫ Mo'
    rw [Functor.whiskerRight_id', Category.comp_id, Category.id_comp, h]⟩
  inv := ⟨𝟙 _, 𝟙 _, by
    show Mo' ≫ Functor.whiskerRight (𝟙 Mt) (nerveAlg S.OAlg) = 𝟙 Me ≫ Mo
    rw [Functor.whiskerRight_id', Category.comp_id, Category.id_comp, h]⟩
  hom_inv_id := NerveTriple.Hom.ext (Category.id_comp _) (Category.id_comp _)
  inv_hom_id := NerveTriple.Hom.ext (Category.id_comp _) (Category.id_comp _)

/-- Identity-component iso between tensor triples with equal `M_o`. -/
noncomputable def tIsoMo {Me : R.Eᵒᵖ ⥤ S.E ⥤ Type u} {Mt : R.Eᵒᵖ ⥤ Alg 𝒯}
    {Mo Mo' : leftTensor Me S.OAlg ⟶ Mt} (h : Mo = Mo') :
    (⟨Me, Mt, Mo⟩ : TensorTriple R S) ≅ ⟨Me, Mt, Mo'⟩ where
  hom := ⟨𝟙 _, 𝟙 _, by
    show Mo ≫ 𝟙 Mt = leftTensorMapL (𝟙 Me) S.OAlg ≫ Mo'
    rw [leftTensorMapL, Functor.whiskerRight_id', Category.comp_id, h]
    exact (Category.id_comp Mo').symm⟩
  inv := ⟨𝟙 _, 𝟙 _, by
    show Mo' ≫ 𝟙 Mt = leftTensorMapL (𝟙 Me) S.OAlg ≫ Mo
    rw [leftTensorMapL, Functor.whiskerRight_id', Category.comp_id, h]
    exact (Category.id_comp Mo').symm⟩
  hom_inv_id := TensorTriple.Hom.ext (Category.id_comp _) (Category.id_comp _)
  inv_hom_id := TensorTriple.Hom.ext (Category.id_comp _) (Category.id_comp _)

end TensorEquiv

open TensorEquiv in
/-- **Sub-lemma P8_20_tensor (medium).** Transposition gives an equivalence
`NerveTriple R S ≌ TensorTriple R S` that is the identity on `M_e` and `M_t`.
Route: `adj := (lambdaTimes_adj S.OAlg).some`, `adj.whiskerRight` (Mathlib
`Adjunction.whiskerRight`, functor categories over `R_eᵒᵖ`); map `Mo ↦ (homEquiv _ _).symm Mo`,
and the `comm` equations correspond by `homEquiv_naturality_left_symm` /
`homEquiv_naturality_right_symm`. Functor and inverse are both identity on `(θ_e, θ_t)`. -/
theorem nerve_equiv_tensor :
    ∃ e : NerveTriple R S ≌ TensorTriple R S,
      Nonempty (e.functor ⋙ TensorTriple.projMe ≅ NerveTriple.projMe) ∧
      Nonempty (e.functor ⋙ TensorTriple.projMt ≅ NerveTriple.projMt) := by
  refine ⟨CategoryTheory.Equivalence.mk fwd bwd
    (NatIso.ofComponents (fun X => nIsoMo (Me := X.Me) (Mt := X.Mt) (toN_toT X).symm)
      (fun f => NerveTriple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents (fun X => tIsoMo (Me := X.Me) (Mt := X.Mt) (toT_toN X))
      (fun f => TensorTriple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))),
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

end P8_20

end AlgDB
