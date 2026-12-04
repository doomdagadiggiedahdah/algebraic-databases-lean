import AlgDB.Paper.T8_10_LKan
import AlgDB.Paper.L8_7

/-!
# Theorem 8.10, part (1)/(2) ⇔ (4): `R Bimod S ≌ LAdj_Type(R-Inst, S-Inst)`

Sub-lemmas of T8.10 (architect: w-arch1). The paper uses `(– ∘ y) : LAdj_Type ⥤ (2)` with
inverse `Λ_–`. Here `(– ∘ y)` lands directly in `Bimodule R S` (= item (2) up to the
definitional equivalence of `T8_10_Coslice`), and we show it is fully faithful and essentially
surjective:
* faithful / full: a left adjoint `L` is `Lan_y (y ⋙ L)` (`T8_10_LKan`), so transformations
  `L ⟶ L'` are the transformations `y ⋙ L ⟶ y ⋙ L'` (`Functor.homEquivOfIsLeftKanExtension`,
  `Functor.hom_ext_of_isLeftKanExtension`);
* essentially surjective: `M ≅ (– ∘ y)(Λ_M)` via the iso `lambdaUnit` (S8.5), with `Λ_M` a left
  adjoint by P8.6 and its type iso `lambdaTypeIso` (L8.7 file).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace LAdjType

variable (R S : Schema 𝒯)

/-- The paper's `(– ∘ y) : LAdj_Type(R-Inst, S-Inst) ⥤ R Bimod S`, `L ↦ L ∘ y`. -/
def restrictY : LAdjType R S ⥤ Bimodule R S where
  obj X := ⟨yInst R ⋙ X.obj.H, X.obj.iso⟩
  map f := ⟨Functor.whiskerLeft (yInst R) f.hom.τ, f.hom.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **T8.10 sub-lemma.** [easy, given `T8_10_isLeftKanExtension_of_isLeftAdjoint`]
`(– ∘ y)` is faithful. -/
theorem T8_10_restrictY_faithful : (restrictY R S).Faithful := by
  refine ⟨fun {X Y} f g h => ?_⟩
  haveI : X.obj.H.IsLeftAdjoint := X.property
  haveI := T8_10_isLeftKanExtension_of_isLeftAdjoint R X.obj.H
  have h' : Functor.whiskerLeft (yInst R) f.hom.τ = Functor.whiskerLeft (yInst R) g.hom.τ :=
    congrArg Bimodule.Hom.φ h
  exact ObjectProperty.hom_ext _ (CosliceHom.hom_ext
    (X.obj.H.hom_ext_of_isLeftKanExtension (𝟙 (yInst R ⋙ X.obj.H)) _ _ (by simpa using h')))

/-- **T8.10 sub-lemma.** [medium] `(– ∘ y)` is full: a compatible `φ : y ⋙ L ⟶ y ⋙ L'` lifts
to `L ⟶ L'` (Kan extension), and the lift is again compatible with the type isos. -/
theorem T8_10_restrictY_full : (restrictY R S).Full := by
  refine ⟨fun {X Y} ψ => ?_⟩
  haveI : X.obj.H.IsLeftAdjoint := X.property
  haveI := T8_10_isLeftKanExtension_of_isLeftAdjoint R X.obj.H
  let τ := X.obj.H.descOfIsLeftKanExtension (𝟙 (yInst R ⋙ X.obj.H)) Y.obj.H ψ.φ
  have hτ : Functor.whiskerLeft (yInst R) τ = ψ.φ := by
    simpa using X.obj.H.descOfIsLeftKanExtension_fac (𝟙 (yInst R ⋙ X.obj.H)) Y.obj.H ψ.φ
  refine ⟨ObjectProperty.homMk (CosliceHom.Hom.mk τ ?_), Bimodule.hom_ext hτ⟩
  change Functor.whiskerLeft R.ιT.op (Functor.whiskerLeft (yInst R) τ) ≫ _ = _
  rw [hτ]
  exact ψ.comm

/-- **T8.10 sub-lemma.** [medium] `(– ∘ y)` is essentially surjective: `M ≅ Λ_M ∘ y`. Use the
object `⟨⟨M.Lambda, M.lambdaTypeIso⟩, (M.lambda_adj_gamma.some).isLeftAdjoint⟩` and the iso
`asIso M.lambdaUnit` (`M.isIso_lambdaUnit`); compatibility with `α` is by unfolding
`lambdaTypeIso`. -/
theorem T8_10_restrictY_essSurj : (restrictY R S).EssSurj := by
  refine ⟨fun M => ?_⟩
  have hI := M.isIso_lambdaUnit
  let X : LAdjType R S := ⟨⟨M.Lambda, M.lambdaTypeIso⟩,
    show M.Lambda.IsLeftAdjoint from (M.lambda_adj_gamma.some).isLeftAdjoint⟩
  refine ⟨X, ⟨?_⟩⟩
  let e : yInst R ⋙ M.Lambda ≅ M.M := (@asIso _ _ _ _ M.lambdaUnit hI).symm
  have he : M.lambdaTypeIso = Functor.isoWhiskerLeft R.ιT.op e ≪≫ M.α := rfl
  exact
    { hom := Bimodule.Hom.mk e.hom (by
        change Functor.whiskerLeft R.ιT.op e.hom ≫ M.α.hom = M.lambdaTypeIso.hom
        rw [he]; rfl)
      inv := Bimodule.Hom.mk e.inv (by
        change Functor.whiskerLeft R.ιT.op e.inv ≫ M.lambdaTypeIso.hom = M.α.hom
        rw [he, Iso.trans_hom, Functor.isoWhiskerLeft_hom, ← Category.assoc,
          ← Functor.whiskerLeft_comp, e.inv_hom_id, Functor.whiskerLeft_id', Category.id_comp])
      hom_inv_id := Bimodule.hom_ext e.hom_inv_id
      inv_hom_id := Bimodule.hom_ext e.inv_hom_id }

end LAdjType

/-- **T8.10 (1) ⇔ (4).** `R Bimod S ≌ LAdj_Type(R-Inst, S-Inst)` (assembled; no sorry here). -/
theorem T8_10_bimodule_equiv_ladj (R S : Schema 𝒯) :
    Nonempty (Bimodule R S ≌ LAdjType R S) := by
  haveI := LAdjType.T8_10_restrictY_faithful R S
  haveI := LAdjType.T8_10_restrictY_full R S
  haveI := LAdjType.T8_10_restrictY_essSurj R S
  haveI : (LAdjType.restrictY R S).IsEquivalence := ⟨‹_›, ‹_›, ‹_›⟩
  exact ⟨(LAdjType.restrictY R S).asEquivalence.symm⟩

end AlgDB
