import AlgDB.Statements
import AlgDB.Paper.P7_4b
import AlgDB.Paper.R6_11b

/-! Helper lemmas for P7.12 (unit of `Σ_F ⊣ Δ_F` at representables). -/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- `θ_s : y(F̃ s) ⟶ Σ_F y(s)`, the element `sigE (𝟙)`. -/
noncomputable def theta (F : SchemaMapping S T) (s : S.Collageᵒᵖ) :
    (yInst T).obj (F.collage.op.obj s) ⟶ (Sigma F).obj ((yInst S).obj s) :=
  sigE F s ((Sigma F).obj ((yInst S).obj s)) (𝟙 _)

theorem theta_isIso (F : SchemaMapping S T) (s : S.Collageᵒᵖ) : IsIso (theta F s) := by
  have key : ∀ (J : Instance T) (a : (Sigma F).obj ((yInst S).obj s) ⟶ J),
      sigE F s J a = theta F s ≫ a := fun J a => by
    have := sigE_map_J F s a (𝟙 _)
    simpa [theta] using this
  haveI : IsIso (coyoneda.map (theta F s).op) := by
    haveI : ∀ J, IsIso ((coyoneda.map (theta F s).op).app J) := fun J => by
      rw [isIso_iff_bijective]
      have : (coyoneda.map (theta F s).op).app J = TypeCat.ofHom (fun a => theta F s ≫ a) := rfl
      rw [this]
      have h2 := (sigE F s J).bijective
      have h3 : (sigE F s J : _ → _) = fun a => theta F s ≫ a := funext (key J)
      rw [h3] at h2
      exact h2
    exact NatIso.isIso_of_isIso_app _
  exact (Coyoneda.fullyFaithful (C := Instance T)).isIso_of_isIso_map (theta F s).op |> fun h =>
    (isIso_op_iff _).1 h

theorem theta_app (F : SchemaMapping S T) (s : S.Collageᵒᵖ) (Y : T.Collage)
    (h : F.collage.obj s.unop ⟶ Y) :
    (theta F s).hom.app Y h = ((Sigma F).obj ((yInst S).obj s)).obj.map h
      (((adjSigma F).unit.app ((yInst S).obj s)).hom.app s.unop (𝟙 _)) := by
  simp only [theta, sigE]
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply]
  rw [Adjunction.homEquiv_unit]
  simp
  rfl

/-- The unit at `y s`, at an object `X`, is `g ↦ θ(F̃ g)`. -/
theorem unit_app_eq (F : SchemaMapping S T) (s : S.Collageᵒᵖ) (X : S.Collage)
    (g : s.unop ⟶ X) :
    ((adjSigma F).unit.app ((yInst S).obj s)).hom.app X g =
      (theta F s).hom.app (F.collage.obj X) (F.collage.map g) := by
  rw [theta_app]
  have h1 := NatTrans.naturality_apply ((adjSigma F).unit.app ((yInst S).obj s)).hom g
    (𝟙 s.unop)
  have h2 : (((yInst S).obj s).obj.map g) (𝟙 s.unop) = g := Category.id_comp g
  erw [h2] at h1
  erw [h1]
  rfl

/-- Type-side unit component at `t` is bijective iff `F̃ : S̃(s, ty t) → T̃(F̃ s, ty t)` is. -/
theorem unit_ty_bijective_iff (F : SchemaMapping S T) (s : S.Collageᵒᵖ) (t : 𝒯) :
    IsIso (((adjSigma F).unit.app ((yInst S).obj s)).hom.app (Schema.Collage.ty t)) ↔
      Function.Bijective
        (fun g : s.unop ⟶ Schema.Collage.ty t => F.collage.map g) := by
  haveI := theta_isIso F s
  haveI : IsIso (theta F s).hom := (inferInstance : IsIso ((IsInstance T).ι.map (theta F s)))
  haveI : IsIso ((theta F s).hom.app (F.collage.obj (Schema.Collage.ty t))) :=
    inferInstance
  have hb : Function.Bijective
      ((theta F s).hom.app (F.collage.obj (Schema.Collage.ty t))) :=
    (isIso_iff_bijective _).1 this
  rw [isIso_iff_bijective]
  have e : (fun g : s.unop ⟶ Schema.Collage.ty t =>
      ((adjSigma F).unit.app ((yInst S).obj s)).hom.app (Schema.Collage.ty t) g) =
      ((theta F s).hom.app (F.collage.obj (Schema.Collage.ty t))) ∘
        (fun g : s.unop ⟶ Schema.Collage.ty t => F.collage.map g) :=
    funext fun g => unit_app_eq F s _ g
  change Function.Bijective (fun g : s.unop ⟶ Schema.Collage.ty t =>
      ((adjSigma F).unit.app ((yInst S).obj s)).hom.app (Schema.Collage.ty t) g) ↔ _
  rw [e]
  exact Function.Bijective.of_comp_iff' hb _

end AlgDB
