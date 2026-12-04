import AlgDB.Paper.P8_20_defs
import AlgDB.Paper.X3_b
import AlgDB.Paper.E6_10b

/-!
# P8.20, step 2 (data): `R_eᵒᵖ ⥤ S-Inst` as triples `(M_e, M_t, M_o : M_e ⇒ 𝒯-Alg(S_o –, M_t))`

A functor `F : R_eᵒᵖ ⥤ S-Inst` is, by §6.19 applied pointwise in `r`, an entity part
`M_e = F ⋙ restrictE`, a type part `M_t = F ⋙ restrictAlg` and a values assignment, here in the
transposed ("nerve") form `M_e ⟶ M_t ⋙ nerveAlg S_o` (X3.b), i.e. for each `x ∈ M_e(r, s)` an
algebra map `S_o(s, –) ⟶ M_t(r)`. Step 3 (`P8_20_tensor`) transposes it to `M_e ⊗ S_o ⟶ M_t`.

This file: the structure `NerveTriple` and the forward functor `nvFun`; its naturality
obligations are sub-lemmas (all **easy**).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace P8_20

/-- Triples `(M_e, M_t, M_o)` with `M_o` in nerve form. -/
structure NerveTriple (R S : Schema 𝒯) where
  Me : R.Eᵒᵖ ⥤ S.E ⥤ Type u
  Mt : R.Eᵒᵖ ⥤ Alg 𝒯
  Mo : Me ⟶ Mt ⋙ nerveAlg S.OAlg

namespace NerveTriple

variable {R S : Schema 𝒯}

@[ext]
structure Hom (X Y : NerveTriple R S) where
  θe : X.Me ⟶ Y.Me
  θt : X.Mt ⟶ Y.Mt
  comm : X.Mo ≫ Functor.whiskerRight θt (nerveAlg S.OAlg) = θe ≫ Y.Mo

instance : Category (NerveTriple R S) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, by rw [Functor.whiskerRight_id', Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.θe ≫ g.θe, f.θt ≫ g.θt, by
    rw [Functor.whiskerRight_comp, ← Category.assoc, f.comm, Category.assoc, g.comm,
      Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The `M_e` component. -/
def projMe : NerveTriple R S ⥤ (R.Eᵒᵖ ⥤ S.E ⥤ Type u) where
  obj X := X.Me
  map f := f.θe

/-- The `M_t` component. -/
def projMt : NerveTriple R S ⥤ (R.Eᵒᵖ ⥤ Alg 𝒯) where
  obj X := X.Mt
  map f := f.θt

variable (R S) in
/-- `P1 : NerveTriple ⥤ (R_eᵒᵖ ⥤ Set^Type)`, the underlying type part. -/
abbrev P1 : NerveTriple R S ⥤ (R.Eᵒᵖ ⥤ 𝒯 ⥤ Type u) :=
  projMt ⋙ (Functor.whiskeringRight _ _ _).obj (IsAlg 𝒯).ι

end NerveTriple

variable {R S : Schema 𝒯}

/-- **Sub-lemma P8_20_nvFun.attrNat (easy).** For `x ∈ I(s)`, `o ↦ I(o)(x)` is natural in
the type `t` (functoriality of `I` on `attr o ≫ i_T g`). -/
theorem attrAct_nat (I : Instance S) (s : S.E) (x : I.obj.obj (Schema.Collage.ent s))
    {t t' : 𝒯} (g : t ⟶ t') (o : (S.O.obj (op s)).obj t) :
    I.obj.map (S.attr ((S.O.obj (op s)).map g o)) x = I.obj.map (S.ιT.map g) (I.obj.map (S.attr o) x) := by
  exact types_congr_hom (I.obj.map_comp (X := Schema.Collage.ent s) (Y := Schema.Collage.ty t)
    (Z := Schema.Collage.ty t') (S.attr o) (S.ιT.map g)) x

/-- For `x ∈ I(s)`, the algebra map `S_o(s, –) ⟶ I_t`, `o ↦ I(o)(x)`. -/
def attrAlgHom (I : Instance S) (s : S.E) (x : I.obj.obj (Schema.Collage.ent s)) :
    S.OAlg.obj (op s) ⟶ (restrictAlg S).obj I :=
  ObjectProperty.homMk
    { app := fun t => TypeCat.ofHom (fun o => I.obj.map (S.attr o) x)
      naturality := fun t t' g => by
        ext o
        exact attrAct_nat I s x g o }

/-- **Sub-lemma P8_20_nvFun.natS (easy).** `attrAlgHom` is natural in `s`
(i.e. `x ↦ attrAlgHom I s x` is a transformation `I_e ⟶ nerve(I_t)`). -/
theorem attrAlgHom_natS (I : Instance S) {s s' : S.E} (f : s ⟶ s')
    (x : I.obj.obj (Schema.Collage.ent s)) :
    attrAlgHom I s' (I.obj.map (S.ιE.map f) x) = S.OAlg.map f.op ≫ attrAlgHom I s x := by
  ext t o
  exact (types_congr_hom (I.obj.map_comp (X := Schema.Collage.ent s)
    (Y := Schema.Collage.ent s') (Z := Schema.Collage.ty t) (S.ιE.map f) (S.attr o)) x).symm

/-- **Sub-lemma P8_20_nvFun.natI (easy).** `attrAlgHom` is natural in the instance. -/
theorem attrAlgHom_natI {I J : Instance S} (φ : I ⟶ J) (s : S.E)
    (x : I.obj.obj (Schema.Collage.ent s)) :
    attrAlgHom J s (φ.hom.app _ x) = attrAlgHom I s x ≫ (restrictAlg S).map φ := by
  ext t o
  exact (NatTrans.naturality_apply φ.hom (S.attr o) x).symm

/-- The values assignment of `F`, in nerve form. -/
def nvMo (F : R.Eᵒᵖ ⥤ Instance S) :
    F ⋙ restrictE S ⟶ (F ⋙ restrictAlg S) ⋙ nerveAlg S.OAlg where
  app r :=
    { app := fun s => TypeCat.ofHom (fun x => attrAlgHom (F.obj r) s x)
      naturality := fun s s' f => by
        ext x
        exact attrAlgHom_natS (F.obj r) f x }
  naturality := fun r r' g => by
    ext s x
    exact attrAlgHom_natI (F.map g) s x

/-- **Sub-lemma P8_20_nvFun.w (easy).** `nvMo` is natural in `F`. -/
theorem nvMo_w {F G : R.Eᵒᵖ ⥤ Instance S} (θ : F ⟶ G) :
    nvMo F ≫ Functor.whiskerRight (Functor.whiskerRight θ (restrictAlg S)) (nerveAlg S.OAlg) =
      Functor.whiskerRight θ (restrictE S) ≫ nvMo G := by
  ext r s x
  exact (attrAlgHom_natI (θ.app r) s x).symm

variable (R S)

/-- Step 2 forward functor `(R_eᵒᵖ ⥤ S-Inst) ⥤ NerveTriple R S`. -/
def nvFun : (R.Eᵒᵖ ⥤ Instance S) ⥤ NerveTriple R S where
  obj F := ⟨F ⋙ restrictE S, F ⋙ restrictAlg S, nvMo F⟩
  map θ := ⟨Functor.whiskerRight θ (restrictE S), Functor.whiskerRight θ (restrictAlg S), nvMo_w θ⟩
  map_id _ := NerveTriple.Hom.ext rfl rfl
  map_comp _ _ := NerveTriple.Hom.ext rfl rfl

/-- `nvFun` is compatible with the entity parts (holds by `Iso.refl`). -/
def nvFun_projMe : nvFun R S ⋙ NerveTriple.projMe ≅
    (Functor.whiskeringRight _ _ _).obj (restrictE S) := Iso.refl _

/-- `nvFun` is compatible with the type parts (holds by `Iso.refl`). -/
def nvFun_P1 : nvFun R S ⋙ NerveTriple.P1 R S ≅
    (Functor.whiskeringRight _ _ _).obj (restrictT S) := Iso.refl _

end P8_20

end AlgDB
