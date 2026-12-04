import AlgDB.Statements
import AlgDB.Paper.E6_10b
import AlgDB.Paper.R6_11a
import AlgDB.Paper.X7_a

/-!
# Remark 7.6

Paper, Remark 7.6, l.3623 (paraphrased; `ref/paper.txt`). For a schema mapping F : S → T, the functors
Π_F and Δ_F preserve Type-algebras: (Π_F I)_t ≅ I_t and (Δ_F J)_t ≅ J_t.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- The comparison `S̃(ty t, –) ⟶ T̃(ty t, F̃ –)` induced by `F̃`. -/
def alphaT (F : SchemaMapping S T) (t : 𝒯) :
    coyoneda.obj (Opposite.op (Schema.Collage.ty t : S.Collage)) ⟶
      F.collage ⋙ coyoneda.obj (Opposite.op (Schema.Collage.ty t : T.Collage)) where
  app x := TypeCat.ofHom (fun h => F.collage.map h)
  naturality x y f := by
    ext h
    exact F.collage.map_comp h f

instance (F : SchemaMapping S T) (t : 𝒯) : IsIso (alphaT F t) := by
  haveI : ∀ x, IsIso ((alphaT F t).app x) := by
    intro x
    rw [isIso_iff_bijective]
    cases x with
    | ent c =>
      constructor
      · intro a; exact PEmpty.elim (show PEmpty from a)
      · intro b; exact PEmpty.elim (show PEmpty from b)
    | ty t' => exact Function.bijective_id
  exact NatIso.isIso_of_isIso_app _

/-- The equivalence `Π_F(I)(ty t) ≃ I(ty t)`. -/
noncomputable def rhoE (F : SchemaMapping S T) (I : Instance S) (t : 𝒯) :
    ((Pi F).obj I).obj.obj (Schema.Collage.ty t) ≃ I.obj.obj (Schema.Collage.ty t) :=
  (piE F I (Schema.Collage.ty t)).trans
    ((show (F.collage ⋙ coyoneda.obj (Opposite.op (Schema.Collage.ty t : T.Collage)) ⟶ I.obj) ≃
        (coyoneda.obj (Opposite.op (Schema.Collage.ty t : S.Collage)) ⟶ I.obj) from
      { toFun := fun η => alphaT F t ≫ η
        invFun := fun η => inv (alphaT F t) ≫ η
        left_inv := fun η => by simp
        right_inv := fun η => by simp }).trans coyonedaEquiv)

theorem rhoE_apply (F : SchemaMapping S T) (I : Instance S) (t : 𝒯)
    (g : ((Pi F).obj I).obj.obj (Schema.Collage.ty t)) :
    rhoE F I t g = (piE F I (Schema.Collage.ty t) g).app (Schema.Collage.ty t) (𝟙 _) := rfl

theorem rhoE_map_I (F : SchemaMapping S T) {I I' : Instance S} (φ : I ⟶ I') (t : 𝒯)
    (g : ((Pi F).obj I).obj.obj (Schema.Collage.ty t)) :
    rhoE F I' t ((((Pi F).map φ).hom.app (Schema.Collage.ty t)) g) =
      φ.hom.app (Schema.Collage.ty t) (rhoE F I t g) := by
  rw [rhoE_apply, rhoE_apply, piE_map_I F φ]
  rfl

theorem rhoE_map (F : SchemaMapping S T) (I : Instance S) {t t' : 𝒯} (f : t ⟶ t')
    (g : ((Pi F).obj I).obj.obj (Schema.Collage.ty t)) :
    rhoE F I t' (((Pi F).obj I).obj.map (T.ιT.map f) g) =
      I.obj.map (S.ιT.map f) (rhoE F I t g) := by
  rw [rhoE_apply F I t]
  erw [rhoE_apply F I t', piE_map F I (T.ιT.map f) g]
  have hn := NatTrans.naturality_apply (piE F I (Schema.Collage.ty t) g) (S.ιT.map f)
    (show (Schema.Collage.ty t : T.Collage) ⟶ F.collage.obj (Schema.Collage.ty t) from 𝟙 _)
  refine Eq.trans ?_ hn
  exact congrArg (fun h => (((piE F I (Schema.Collage.ty t)) g).app (S.ιT.obj t')) h)
    (by
      show (T.ιT.map f ≫ 𝟙 _ : (Schema.Collage.ty t : T.Collage) ⟶ Schema.Collage.ty t') =
        𝟙 _ ≫ T.ιT.map f
      exact (Category.comp_id (T.ιT.map f)).trans (Category.id_comp (T.ιT.map f)).symm)

/-- `(Π_F I)_t ≅ I_t`, naturally in `I`. -/
theorem pi_restrict_iso (F : SchemaMapping S T) :
    Nonempty (Pi F ⋙ restrictAlg T ≅ restrictAlg S) := by
  refine ⟨NatIso.ofComponents (fun I => (IsAlg 𝒯).isoMk
    (NatIso.ofComponents (fun t => Equiv.toIso (rhoE F I t)) ?_)) ?_⟩
  · intro t t' f
    ext g
    exact rhoE_map F I f g
  · intro I I' φ
    apply ObjectProperty.hom_ext
    ext t g
    exact rhoE_map_I F φ t g

/-- `(Δ_F J)_t ≅ J_t`, naturally in `J`. -/
theorem delta_restrict_iso (F : SchemaMapping S T) :
    Nonempty (delta F ⋙ restrictAlg S ≅ restrictAlg T) :=
  ⟨Iso.refl _⟩

end AlgDB
