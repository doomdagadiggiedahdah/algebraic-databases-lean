import AlgDB.Statements
import AlgDB.Paper.E6_10b
import AlgDB.Paper.R6_11a

/-!
# Formula (29)

Formula (29), computing Π_F pointwise (Proposition 7.3, around l.3400 of `ref/paper.txt`):
Π_F(I)(x) ≅ [S̃, Set](T̃(x, F̃ –), I).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

theorem homEquiv_symm_map_comp {C D : Type*} [Category C] [Category D] {G : C ⥤ D}
    (hG : G.FullyFaithful) {A B Z : C} (p : A ⟶ B) (c : G.obj B ⟶ G.obj Z) :
    hG.homEquiv.symm (G.map p ≫ c) = p ≫ hG.homEquiv.symm c := by
  apply hG.map_injective
  simp

theorem homEquiv_symm_comp_map {C D : Type*} [Category C] [Category D] {G : C ⥤ D}
    (hG : G.FullyFaithful) {A B Z : C} (c : G.obj A ⟶ G.obj B) (p : B ⟶ Z) :
    hG.homEquiv.symm (c ≫ G.map p) = hG.homEquiv.symm c ≫ p := by
  apply hG.map_injective
  simp

/-- The functor `I ↦ (x ↦ [S̃, Set](T̃(x, F̃ –), I))`, `[S̃, Set] ⥤ [T̃, Set]`. -/
noncomputable def piFormula (F : SchemaMapping S T) : (S.Collage ⥤ Type u) ⥤ (T.Collage ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
    (coyoneda ⋙ (Functor.whiskeringLeft S.Collage T.Collage (Type u)).obj F.collage).rightOp

/-- The pointwise equivalence `Π_F(I)(x) ≃ [S̃, Set](T̃(x, F̃ –), I)`. -/
noncomputable def piE (F : SchemaMapping S T) (I : Instance S) (x : T.Collage) :
    ((Pi F).obj I).obj.obj x ≃ ((coyoneda ⋙ (Functor.whiskeringLeft S.Collage T.Collage (Type u)).obj
      F.collage).obj (Opposite.op x) ⟶ I.obj) :=
  (coyonedaEquiv (X := x) (F := ((Pi F).obj I).obj)).symm.trans
    (((IsInstance T).fullyFaithfulι.homEquiv (X := (yInst T).obj (Opposite.op x))
      (Y := (Pi F).obj I)).symm.trans
    (((adjPi F).homEquiv ((yInst T).obj (Opposite.op x)) I).symm.trans
      ((IsInstance S).fullyFaithfulι.homEquiv (X := (delta F).obj ((yInst T).obj (Opposite.op x)))
        (Y := I))))

theorem piE_map (F : SchemaMapping S T) (I : Instance S) {x x' : T.Collage} (f : x ⟶ x')
    (g : ((Pi F).obj I).obj.obj x) :
    piE F I x' (((Pi F).obj I).obj.map f g) =
      F.collage.whiskerLeft (coyoneda.map f.op) ≫ piE F I x g := by
  simp only [piE]
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply]
  erw [coyonedaEquiv_symm_map]
  erw [homEquiv_symm_map_comp (IsInstance T).fullyFaithfulι ((yInst T).map f.op),
    (adjPi F).homEquiv_naturality_left_symm]
  rfl

theorem piE_map_I (F : SchemaMapping S T) {I I' : Instance S} (φ : I ⟶ I') (x : T.Collage)
    (g : ((Pi F).obj I).obj.obj x) :
    piE F I' x ((((Pi F).map φ).hom.app x) g) = piE F I x g ≫ φ.hom := by
  simp only [piE]
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.trans_apply]
  have h : coyonedaEquiv.symm ((((Pi F).map φ).hom.app x) g) =
      coyonedaEquiv.symm g ≫ ((Pi F).map φ).hom := by
    apply coyonedaEquiv.injective
    rw [Equiv.apply_symm_apply, coyonedaEquiv_comp, Equiv.apply_symm_apply]
  erw [h, homEquiv_symm_comp_map (IsInstance T).fullyFaithfulι _ ((Pi F).map φ),
    (adjPi F).homEquiv_naturality_right_symm]
  rfl

/-- `Π_F(I)(x) ≅ [S̃, Set](T̃(x, F̃ –), I)`, naturally in `x` and `I`. -/
theorem pi_formula (F : SchemaMapping S T) :
    Nonempty (Pi F ⋙ (IsInstance T).ι ≅ (IsInstance S).ι ⋙ piFormula F) := by
  refine ⟨NatIso.ofComponents (fun I => NatIso.ofComponents (fun x => Equiv.toIso (piE F I x)) ?_) ?_⟩
  · intro x x' f
    ext g
    simp [piFormula]
    exact piE_map F I f g
  · intro I I' φ
    ext x g
    simp [piFormula]
    exact piE_map_I F φ x g

end AlgDB
