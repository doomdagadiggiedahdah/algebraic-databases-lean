import AlgDB.Paper.R6_11a

/-!
# Definition B.5: weak bimodules (used in place of Definition 8.3)

`ref/paper.txt` lines 6195-6215 (Erratum B.4, Def B.5):

Paper, Def B.5, summary: a weak bimodule M : R ⇸ S is a functor R̃ᵒᵖ → S-Inst with a natural iso α_M : M ∘ i_Tᵒᵖ ≅ y ∘ i_Tᵒᵖ (52), i.e. M(τ) ≅ y(τ) naturally in τ ∈ Type. A bimodule morphism φ : M → N is a natural transformation M ⇒ N compatible with the α's: α_N ∘ φ_τ = α_M for all τ.

Strict bimodules (Def 8.3, `M ∘ i_Tᵒᵖ = y ∘ i_Tᵒᵖ`) are not closed under composition
(Erratum B.4); the project's notion of bimodule is the weak one. `IsStrict` records Def 8.3 as a
predicate (`α` is an `eqToIso`).
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- A weak `(R, S)`-bimodule `M : R ⇸ S` (paper Def B.5): a functor `R̃ᵒᵖ ⥤ S-Inst` with a
natural iso `α_M : M ∘ i_Tᵒᵖ ≅ y ∘ i_Tᵒᵖ` as data. -/
structure Bimodule (R S : Schema 𝒯) where
  /-- the underlying functor `M : R̃ᵒᵖ ⥤ S-Inst` -/
  M : R.Collageᵒᵖ ⥤ Instance S
  /-- `α_M : M(τ) ≅ y(τ)`, natural in `τ ∈ Type` (paper (52)) -/
  α : R.ιT.op ⋙ M ≅ S.ιT.op ⋙ yInst S

namespace Bimodule

variable {R S : Schema 𝒯}

/-- A bimodule is *strict* (paper Def 8.3) if `M ∘ i_Tᵒᵖ = y ∘ i_Tᵒᵖ` and `α_M` is the identity
along that equality. -/
def IsStrict (M : Bimodule R S) : Prop :=
  ∃ h : R.ιT.op ⋙ M.M = S.ιT.op ⋙ yInst S, M.α = eqToIso h

variable (S) in
/-- The unit bimodule `U_S := y : S̃ᵒᵖ ⥤ S-Inst` (paper Def 8.13), strict, with `α = id`. -/
def unit : Bimodule S S := ⟨yInst S, Iso.refl _⟩

/-- A morphism of weak bimodules (paper Def B.5): `φ : M ⇒ N` with `α_N ∘ φ_τ = α_M`. -/
@[ext]
structure Hom (M N : Bimodule R S) where
  /-- the natural transformation `φ : M ⇒ N` -/
  φ : M.M ⟶ N.M
  /-- compatibility with the type-side isos: `α_N ∘ φ ∘ i_Tᵒᵖ = α_M` -/
  comm : Functor.whiskerLeft R.ιT.op φ ≫ N.α.hom = M.α.hom

/-- The category `R Bimod S` of weak bimodules. -/
instance category : Category (Bimodule R S) where
  Hom := Hom
  id M := ⟨𝟙 M.M, by simp⟩
  comp f g := ⟨f.φ ≫ g.φ, by
    rw [Functor.whiskerLeft_comp, Category.assoc, g.comm, f.comm]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[ext]
theorem hom_ext {M N : Bimodule R S} {f g : M ⟶ N} (h : f.φ = g.φ) : f = g := Hom.ext h

/-- The forgetful functor `R Bimod S ⥤ [R̃ᵒᵖ, S-Inst]`. -/
def forget (R S : Schema 𝒯) : Bimodule R S ⥤ (R.Collageᵒᵖ ⥤ Instance S) where
  obj M := M.M
  map f := f.φ

/-- The forgetful functor to `[R̃ᵒᵖ, S-Inst]` is faithful. -/
theorem forget_faithful : (forget R S).Faithful := by
  exact ⟨fun h => Hom.ext h⟩

end Bimodule

end AlgDB
