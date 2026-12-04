import AlgDB.Paper.DB_5

/-!
# Remark 8.4: a bimodule as a profunctor `R̃ ⇸ S̃` (R8.4)

Paper, Remark 8.4, l.4040-4056 (paraphrased; `ref/paper.txt`). Definition 8.3 has a more symmetric form.
A bimodule M : R ⇸ S is equivalently a profunctor M̃ : R̃ ⇸ S̃ between collages such that (i) the
composite profunctor R̃ ⇸ S̃ ⇸ Type (via i_T) is algebraic, and (ii) the composite Type ⇸ R̃ ⇸ S̃ is
isomorphic to the representable î_T : Type ⇸ S̃. Morphisms φ : M → N of (R, S)-bimodules are
equivalently profunctor transformations φ̃ : M̃ ⇒ Ñ with î_T ⊙ φ̃ = id.

Formalised for weak bimodules (DB.5): the profunctor is the curried `P : R̃ᵒᵖ ⥤ S̃ ⥤ Set`;
"algebraic" is that each `P(r, i_T –)` preserves finite products; the second condition is
an isomorphism `α : P ∘ i_Tᵒᵖ ≅ coyoneda ∘ i_Tᵒᵖ` (data, as in DB.5), and morphisms are
transformations compatible with `α`. The faithful form is an equivalence of categories.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- A profunctor `R̃ ⇸ S̃` satisfying the two conditions of Remark 8.4. -/
structure ProfBimodule (R S : Schema 𝒯) where
  /-- the profunctor `M̃`, curried -/
  P : R.Collageᵒᵖ ⥤ S.Collage ⥤ Type u
  /-- algebraic on the type side of `S̃` -/
  alg : ∀ r, PreservesFiniteProducts (S.ιT ⋙ P.obj r)
  /-- `i_T ⊙ M̃ ≅ î_T` -/
  α : R.ιT.op ⋙ P ≅ S.ιT.op ⋙ coyoneda

namespace ProfBimodule

variable {R S : Schema 𝒯}

/-- A profunctor transformation `M̃ ⇒ Ñ` compatible with the type-side isos. -/
@[ext]
structure Hom (M N : ProfBimodule R S) where
  φ : M.P ⟶ N.P
  comm : Functor.whiskerLeft R.ιT.op φ ≫ N.α.hom = M.α.hom

instance : Category (ProfBimodule R S) where
  Hom := Hom
  id M := ⟨𝟙 M.P, by simp⟩
  comp f g := ⟨f.φ ≫ g.φ, by
    rw [Functor.whiskerLeft_comp, Category.assoc, g.comm, f.comm]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The underlying profunctor. -/
def projP : ProfBimodule R S ⥤ (R.Collageᵒᵖ ⥤ S.Collage ⥤ Type u) where
  obj M := M.P
  map f := f.φ

end ProfBimodule

namespace ProfBimodule

variable {R S : Schema 𝒯}

/-- A weak bimodule viewed as a profunctor. -/
def ofBimodule : Bimodule R S ⥤ ProfBimodule R S where
  obj M :=
    { P := M.M ⋙ (IsInstance S).ι
      alg := fun r => (M.M.obj r).property
      α := Functor.isoWhiskerRight M.α (IsInstance S).ι }
  map {M N} φ :=
    { φ := Functor.whiskerRight φ.φ (IsInstance S).ι
      comm := congrArg (fun k => Functor.whiskerRight k (IsInstance S).ι) φ.comm }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reassemble a profunctor into a bimodule. -/
def toBimodule (X : ProfBimodule R S) : Bimodule R S where
  M := (IsInstance S).lift X.P X.alg
  α := (IsInstance S).fullyFaithfulι.whiskeringRight _ |>.preimageIso X.α

end ProfBimodule

/-- **Remark 8.4.** Weak bimodules `R ⇸ S` are equivalent, as a category, to profunctors
`R̃ ⇸ S̃` with the two conditions, compatibly with the underlying functor. -/
theorem bimodule_equiv_prof (R S : Schema 𝒯) :
    ∃ e : Bimodule R S ≌ ProfBimodule R S,
      Nonempty (e.functor ⋙ ProfBimodule.projP ≅
        Bimodule.forget R S ⋙ (Functor.whiskeringRight _ _ _).obj (IsInstance S).ι) := by
  let FF := (IsInstance S).fullyFaithfulι.whiskeringRight R.Collageᵒᵖ
  let FT := (IsInstance S).fullyFaithfulι.whiskeringRight 𝒯ᵒᵖ
  haveI : (ProfBimodule.ofBimodule (R := R) (S := S)).Faithful :=
    ⟨fun {M N} f g h => Bimodule.hom_ext (FF.map_injective (congrArg ProfBimodule.Hom.φ h))⟩
  haveI : (ProfBimodule.ofBimodule (R := R) (S := S)).Full := ⟨fun {M N} ψ => by
    refine ⟨⟨FF.preimage ψ.φ, ?_⟩, ProfBimodule.Hom.ext (FF.map_preimage _)⟩
    apply FT.map_injective
    have h := ψ.comm
    have e : Functor.whiskerRight (FF.preimage ψ.φ) (IsInstance S).ι = ψ.φ := FF.map_preimage _
    rw [← e] at h
    exact h⟩
  haveI : (ProfBimodule.ofBimodule (R := R) (S := S)).EssSurj :=
    ⟨fun X => ⟨ProfBimodule.toBimodule X, ⟨
      { hom := ⟨𝟙 _, (Category.id_comp _).trans (FT.map_preimage (X := R.ιT.op ⋙ (IsInstance S).lift X.P X.alg) (Y := S.ιT.op ⋙ yInst S) X.α.hom).symm⟩
        inv := ⟨𝟙 _, (Category.id_comp _).trans (FT.map_preimage (X := R.ιT.op ⋙ (IsInstance S).lift X.P X.alg) (Y := S.ιT.op ⋙ yInst S) X.α.hom)⟩
        hom_inv_id := ProfBimodule.Hom.ext (Category.id_comp _)
        inv_hom_id := ProfBimodule.Hom.ext (Category.id_comp _) }⟩⟩⟩
  haveI : (ProfBimodule.ofBimodule (R := R) (S := S)).IsEquivalence := ⟨‹_›, ‹_›, ‹_›⟩
  exact ⟨(ProfBimodule.ofBimodule).asEquivalence, ⟨Iso.refl _⟩⟩

end AlgDB
