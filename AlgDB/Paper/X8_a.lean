import AlgDB.Paper.S8_29
import AlgDB.Paper.S8_12

/-!
# X8.a: a bimodule is the restriction of the unit bimodule of its collage

Paper, Section 8.30, l.5163-5222 (paraphrased; `ref/paper.txt`). The 2-cell μ : M ⇒ U_{Col(M)} for the
bimodule collage square (48) is defined in decomposed form (Proposition 8.22) as a pair (μ_e, μ_t). Here μ_e is the
universal 2-cell for M̃_e in Prof, and μ_t is the cartesian square (47). Both satisfy (45), via
the unit bimodule decomposition (44) and the lax colimit's universal property (20).

A 2-cell `μ : M ⇒ U_X` into the unit bimodule of `X` along `F : R → X`, `G : S → X` is a map of
bimodules `M ⇒ U_X(F, G)`, where `U_X(F, G) = Δ_G ∘ y_X ∘ F̃ᵒᵖ`. The 2-cell `μ` of (48) is then
the one with `F = i_R`, `G = i_S`, and it is invertible: `M(r) ≅ Δ_{i_S}(y_{Col(M)}(i_R r))`,
naturally in `r ∈ R̃`. (Pointwise: `Δ_{i_S}(y(i_R r))(s) = Col(M)-hom(i_R r, i_S s) = M(r)(s)`,
and on the type side `M(r)(t) = y(r)(t)`-values by the cartesian cell `μ_t`.)
-/

universe u

namespace AlgDB.Bimodule

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯} (M : Bimodule R S)

/-- The target functor `Δ_{i_S} ∘ y_{Col(M)} ∘ ĩ_Rᵒᵖ`. -/
noncomputable abbrev unitRestr : R.Collageᵒᵖ ⥤ Instance S := (iR M).collage.op ⋙ yInst (colSchema M) ⋙ delta (iS M)

/-- Entity components: `M(e) ≅ Δ_{i_S} y(i_R e)`, pointwise the identity. -/
noncomputable def compE (e : R.E) :
    M.M.obj (op (Schema.Collage.ent e)) ≅ (unitRestr M).obj (op (Schema.Collage.ent e)) :=
  (IsInstance S).isoMk
    (NatIso.ofComponents
      (fun Y => match Y with
        | .ent s => Iso.refl _
        | .ty t => Iso.refl _)
      (by
        rintro (a | s) (b | t) f
        · rfl
        · rfl
        · exact PEmpty.elim (show PEmpty from f)
        · rfl))

/-- Type components: `M(t) ≅ y(t) ≅ Δ_{i_S} y(t)`. -/
noncomputable def compT (t : 𝒯) :
    M.M.obj (op (Schema.Collage.ty t)) ≅ (unitRestr M).obj (op (Schema.Collage.ty t)) :=
  M.α.app (op t) ≪≫ (deltaYIso (iS M) t).symm

theorem key_ent_ty (a : R.E) (t t' : 𝒯) (o : (R.O.obj (op a)).obj t)
    (m : (M.M.obj (op (Schema.Collage.ty t))).obj.obj (Schema.Collage.ty t')) :
    (M.M.map (R.attr o).op).hom.app (Schema.Collage.ty t') m =
      ((Met M).obj (op a)).map ((M.α.hom.app (op t)).hom.app (Schema.Collage.ty t') m : t ⟶ t')
        (MrElt M a t o) := by
  set h : t ⟶ t' := (M.α.hom.app (op t)).hom.app (Schema.Collage.ty t') m with hh
  have e1 : (M.α.inv.app (op t)).hom.app (Schema.Collage.ty t') h = m :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (M.α.hom_inv_id_app (op t))) (Schema.Collage.ty t')) m
  have e2 : (M.α.inv.app (op t)).hom.app (Schema.Collage.ty t') h =
      (M.M.obj (op (Schema.Collage.ty t))).obj.map (S.ιT.map h)
        ((M.α.inv.app (op t)).hom.app (Schema.Collage.ty t) (𝟙 (Schema.Collage.ty t))) := by
    have := ConcreteCategory.congr_hom ((M.α.inv.app (op t)).hom.naturality (S.ιT.map h))
      (𝟙 (Schema.Collage.ty t))
    exact (congrArg (fun x : t ⟶ t' =>
      ConcreteCategory.hom ((M.α.inv.app (op t)).hom.app (Schema.Collage.ty t'))
        (x : Schema.Collage.ty t ⟶ Schema.Collage.ty t')) (Category.id_comp h).symm).trans this
  rw [← e1, e2]
  exact ConcreteCategory.congr_hom ((M.M.map (R.attr o).op).hom.naturality (S.ιT.map h)) _

/-- The components, assembled. -/
noncomputable def isoComp : (X : R.Collageᵒᵖ) → (M.M.obj X ≅ (unitRestr M).obj X)
  | ⟨.ent e⟩ => compE M e
  | ⟨.ty t⟩ => compT M t

theorem comp_nat {X X' : R.Collageᵒᵖ} (f : X ⟶ X') :
    M.M.map f ≫ (isoComp M X').hom = (isoComp M X).hom ≫ (unitRestr M).map f := by
  obtain ⟨x⟩ := X
  obtain ⟨x'⟩ := X'
  obtain ⟨f, rfl⟩ : ∃ f' : x' ⟶ x, f = f'.op := ⟨f.unop, rfl⟩
  cases x' with
  | ent a' =>
    cases x with
    | ent a =>
      apply ObjectProperty.hom_ext
      ext Y m
      cases Y <;> rfl
    | ty t =>
      apply ObjectProperty.hom_ext
      ext Y m
      cases Y with
      | ent s => exact ((simplex M).1 t s).elim m
      | ty t' => exact key_ent_ty M a' t t' _ m
  | ty t' =>
    cases x with
    | ent a => exact PEmpty.elim (show PEmpty from f)
    | ty t =>
      let g : t' ⟶ t := f
      have n1 : M.M.map (R.ιT.map g).op ≫ M.α.hom.app (op t') =
          M.α.hom.app (op t) ≫ (S.ιT.op ⋙ yInst S).map g.op := M.α.hom.naturality g.op
      have n2 := (deltaYNatIso (iS M)).inv.naturality g.op
      change M.M.map (R.ιT.map g).op ≫ (M.α.hom.app (op t') ≫ (deltaYNatIso (iS M)).inv.app (op t')) =
        (M.α.hom.app (op t) ≫ (deltaYNatIso (iS M)).inv.app (op t)) ≫
          ((colSchema M).ιT.op ⋙ yInst (colSchema M) ⋙ delta (iS M)).map g.op
      rw [← Category.assoc, n1, Category.assoc, n2, Category.assoc]

/-- The functor-level iso. -/
noncomputable def isoFun : M.M ≅ unitRestr M := NatIso.ofComponents (isoComp M) (comp_nat M)

theorem isoFun_comm :
    Functor.whiskerLeft R.ιT.op (isoFun M).hom ≫
      (Bimodule.restrict (Bimodule.unit (colSchema M)) (iR M) (iS M)).α.hom = M.α.hom := by
  refine NatTrans.ext (funext fun t => ?_)
  obtain ⟨t⟩ := t
  change (compT M t).hom ≫ (Bimodule.restrict (Bimodule.unit (colSchema M)) (iR M) (iS M)).α.hom.app
    (op t) = M.α.hom.app (op t)
  change (M.α.hom.app (op t) ≫ (deltaYIso (iS M) t).inv) ≫
    (𝟙 _ ≫ (deltaYIso (iS M) t).hom) = M.α.hom.app (op t)
  erw [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **X8.a.** `M ≅ i_R M_unit i_S`: the bimodule `M` is isomorphic, in the category of weak
bimodules (so compatibly with `α`), to the restriction `Δ_{i_S} ∘ U_{Col(M)} ∘ ĩ_Rᵒᵖ` of the unit
bimodule `U_{Col(M)} = y` along `i_R` and `i_S` (paper 8.12, 8.13). -/
theorem iso_restrict_unit :
    Nonempty (M ≅ Bimodule.restrict (Bimodule.unit (colSchema M)) (iR M) (iS M)) := by
  refine ⟨{ hom := ⟨(isoFun M).hom, isoFun_comm M⟩
            inv := ⟨(isoFun M).inv, ?_⟩
            hom_inv_id := Bimodule.hom_ext (isoFun M).hom_inv_id
            inv_hom_id := Bimodule.hom_ext (isoFun M).inv_hom_id }⟩
  calc Functor.whiskerLeft R.ιT.op (isoFun M).inv ≫ M.α.hom
      = Functor.whiskerLeft R.ιT.op (isoFun M).inv ≫ (Functor.whiskerLeft R.ιT.op (isoFun M).hom ≫
        (Bimodule.restrict (Bimodule.unit (colSchema M)) (iR M) (iS M)).α.hom) := by
        rw [isoFun_comm]
    _ = _ := by
        erw [← Category.assoc, ← Functor.whiskerLeft_comp, (isoFun M).inv_hom_id]; exact Category.id_comp _

/-- **X8.a** at the level of functors: `M ≅ Δ_{i_S} ∘ y_{Col(M)} ∘ ĩ_Rᵒᵖ` as functors
`R̃ᵒᵖ ⥤ S-Inst`. -/
theorem restriction_of_unit :
    Nonempty (M.M ≅ (iR M).collage.op ⋙ yInst (colSchema M) ⋙ delta (iS M)) :=
  ⟨(Bimodule.forget R S).mapIso (iso_restrict_unit M).some⟩

end AlgDB.Bimodule
