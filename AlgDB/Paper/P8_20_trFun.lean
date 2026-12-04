import AlgDB.Paper.P8_20_defs
import AlgDB.Paper.P8_6

/-!
# P8.20, step 1 (data): triples `(M_o, M_t, α, M_r)` → pairs `(M_o, M_r : R_o ⇒ (M_o)_t)`

Step 1 of P8.20 strictifies the type side of an LB.6 triple and applies Yoneda to `M_r`:
`M_r(o) : M_t(t) ⟶ M_o(e)` in `S-Inst` becomes the element `M_r(o)(α(id_t)) ∈ M_o(e)(t)`.
The target is the comma category `BimPair R S := StructuredArrow R.O P0`, whose objects are
functors `M_o : R_eᵒᵖ ⥤ S-Inst` with a transformation `R_o ⟶ M_o ⋙ restrictT S`.

This file holds the forward functor; its naturality obligations are sub-lemmas (all **easy**).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace P8_20

variable (R S : Schema 𝒯)

/-- `P0 : (R_eᵒᵖ ⥤ S-Inst) ⥤ (R_eᵒᵖ ⥤ Set^Type)`, post-composition with `I ↦ I_t`. -/
abbrev restrictTFun : (R.Eᵒᵖ ⥤ Instance S) ⥤ (R.Eᵒᵖ ⥤ 𝒯 ⥤ Type u) :=
  (Functor.whiskeringRight _ _ _).obj (restrictT S)

/-- Pairs `(M_o, M_r : R_o ⇒ (M_o)_t)`. -/
abbrev BimPair := StructuredArrow R.O (restrictTFun R S)

variable {R S}

/-- Yoneda transform of `M_r`: the element `(α_t ≫ M_r(o))(id_t) ∈ M_o(e)(t)`. -/
noncomputable def mrElt (X : BimTriple R S) (e : R.E) (t : 𝒯) (o : (R.O.obj (op e)).obj t) :
    (X.Mo.obj (op e)).obj.obj (S.ιT.obj t) :=
  Bimodule.yE (X := X.Mo.obj (op e)) (op (S.ιT.obj t)) (X.α.hom.app (op t) ≫ X.Mr e t o)

/-- **Sub-lemma P8_20_trFun.natT (easy).** Naturality of `mrElt` in `t` (uses `X.hT`,
`X.α` naturality, `Bimodule.yE_naturality_left`, `Bimodule.yE_comp`). -/
theorem mrElt_natT (X : BimTriple R S) (e : R.E) {t t' : 𝒯} (g : t ⟶ t')
    (o : (R.O.obj (op e)).obj t) :
    mrElt X e t' ((R.O.obj (op e)).map g o) =
      (X.Mo.obj (op e)).obj.map (S.ιT.map g) (mrElt X e t o) := by
  have hα : (yInst S).map (S.ιT.map g).op ≫ X.α.hom.app (op t) =
      X.α.hom.app (op t') ≫ X.Mt.map g.op :=
    X.α.hom.naturality g.op
  have key : X.α.hom.app (op t') ≫ (X.Mt.map g.op ≫ X.Mr e t o) =
      (yInst S).map (S.ιT.map g).op ≫ (X.α.hom.app (op t) ≫ X.Mr e t o) := by
    rw [← Category.assoc, ← hα, Category.assoc]
  unfold mrElt
  rw [X.hT e g o, key]
  exact Bimodule.yE_naturality_left (X := X.Mo.obj (op e)) (S.ιT.map g).op _

/-- **Sub-lemma P8_20_trFun.natE (easy).** Naturality of `mrElt` in `e` (uses `X.hE`,
`Bimodule.yE_comp`). -/
theorem mrElt_natE (X : BimTriple R S) {e e' : R.E} (f : e ⟶ e') (t : 𝒯)
    (o : (R.O.obj (op e')).obj t) :
    mrElt X e t ((R.O.map f.op).app t o) = (X.Mo.map f.op).hom.app (S.ιT.obj t) (mrElt X e' t o) := by
  unfold mrElt
  rw [X.hE f t o, ← Category.assoc, Bimodule.yE_comp]

/-- `M_r` as a transformation `R_o ⟶ M_o ⋙ restrictT S`. -/
noncomputable def trHom (X : BimTriple R S) : R.O ⟶ (restrictTFun R S).obj X.Mo where
  app e :=
    { app := fun t => TypeCat.ofHom (fun o => mrElt X e.unop t o)
      naturality := fun t t' g => by
        ext o
        exact mrElt_natT X e.unop g o }
  naturality := fun e e' f => by
    ext t o
    exact mrElt_natE X f.unop t o

/-- Pointwise form of `trHom_w`: a triple morphism preserves `mrElt`. -/
theorem trHom_w_pt {X Y : BimTriple R S} (f : X ⟶ Y) (e : R.E) (t : 𝒯)
    (o : (R.O.obj (op e)).obj t) :
    (f.φo.app (op e)).hom.app (S.ιT.obj t) (mrElt X e t o) = mrElt Y e t o := by
  have h2 : X.α.hom.app (op t) ≫ f.φt.app (op t) = Y.α.hom.app (op t) :=
    congrArg (fun n => NatTrans.app n (op t)) f.commα
  unfold mrElt
  rw [← Bimodule.yE_comp, Category.assoc, f.commr e t o, ← Category.assoc, h2]

/-- **Sub-lemma P8_20_trFun.w (easy).** A triple morphism commutes with `trHom` (uses
`f.commα`, `f.commr`, `Bimodule.yE_comp`). -/
theorem trHom_w {X Y : BimTriple R S} (f : X ⟶ Y) :
    trHom X ≫ (restrictTFun R S).map f.φo = trHom Y := by
  ext e t o
  exact trHom_w_pt f e.unop t o

variable (R S)

/-- Step 1 forward functor: `BimTriple R S ⥤ BimPair R S`. -/
noncomputable def trFun : BimTriple R S ⥤ BimPair R S where
  obj X := StructuredArrow.mk (trHom X)
  map f := StructuredArrow.homMk f.φo (trHom_w f)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

end P8_20

end AlgDB
