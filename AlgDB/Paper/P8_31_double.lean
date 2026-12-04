import AlgDB.Paper.S8_30_double
import AlgDB.Paper.P8_31
import AlgDB.Paper.D8_13
import AlgDB.Double.DataH

/-!
# Proposition 8.31 (double form): 𝔻ata has collages, eq. (11)

`ref/paper.txt` lines 5233-5240:

Proposition 8.31. The equipment 𝔻ata has normal collages.
Proof idea: first check that 𝔻ata has collages, i.e. that the 2-cell 𝝁 of (48) has the universal property (11): for a schema X and a 2-cell 𝝓 : M ⇒ U_X into the unit bimodule, 𝝓 factors uniquely through 𝝁, as in the diagram: φ (frames F, G) = μ (frames i_R, i_S) stacked over U_φ̄ (frames φ̄, φ̄), with i_R ; φ̄ = F and i_S ; φ̄ = G.

Double form: for every `φ : Cell F G M U_X` there is a
unique `φ̄ : Col(M) → X` with `i_R ; φ̄ = F`, `i_S ; φ̄ = G` and `φ = reframe (μ ; U_φ̄)`.

**Encoding notes.**
* `Cell` is `DataCell` and `vcomp` is D8_13's `HData.vcomp`, pending the `dataDouble` instance
  (item 9).
* `hU F : U_A ⇒ U_C` is the locked unit cell of 𝔻ata, `AlgDB.HData.hU` (`Double/DataH.lean`,
  items 5+6, lock d30a8c1).
* `reframeD` is the `DataCell` copy of `PseudoDoubleCat.reframe` (same `▸` definition).

Not yet stated: the *normal* half of P8.31 in double form (`μ` cartesian, via
`isCartesian_double_iff` and the locked `P8_31_normal`); to be added as `P8_31_double_normal`
once the `dataDouble` instance (item 9) provides `IsCartesian` for `DataCell`.

Bridge to the locked componentwise `P8_31_collage`: direction **componentwise ⇒ double**
(`P8_31_double_of_collage`), through the component lemmas for `μ ; U_φ̄` and the injectivity
of the P8.22 decomposition (`dataCell_ext`).
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

namespace HData

open Bimodule

/-- Transport a `DataCell` along equalities of its vertical frames (`PseudoDoubleCat.reframe`). -/
def reframeD {R' S' : Schema 𝒯} {F F' : SchemaMapping R R'} {G G' : SchemaMapping S S'}
    {M : of R ⟶ of S} {N : of R' ⟶ of S'} (h₁ : F = F') (h₂ : G = G')
    (θ : DataCell F G M N) : DataCell F' G' M N :=
  h₁ ▸ h₂ ▸ θ

/-! ### Helpers: the unit cell `U_F` on elements -/

section helpers

open Bicategory

theorem hU_φ_app {R R' : Schema 𝒯} (F : SchemaMapping R R') (a : R.Collage) :
    (hU F).φ.app (op a) =
      (haveI := F.companion.isIso_lambdaUnit
       (hatAdj F).unit.app ((yInst R).obj (op a)) ≫
        (delta F).map ((asIso F.companion.lambdaUnit).inv.app (op a))) := by
  have := F.companion.isIso_lambdaUnit
  have := F.conjoint.isIso_lambdaUnit
  have := ((Bimodule.unit R').comp F.conjoint).isIso_lambdaUnit
  set X : R'.Collageᵒᵖ := op (F.collage.obj a)
  -- B: the whiskered inverse unitor is the unit of `U ⊙ F̌`
  have hB : (Bimodule.whiskerLeft F.companion (Bimodule.leftUnitor F.conjoint).inv).φ.app (op a) =
      ((Bimodule.unit R').comp F.conjoint).lambdaUnit.app X := by
    rw [Bimodule.whiskerLeft_φ_app]
    have h2 := inv_lambdaUnit_app (Bimodule.leftUnitor F.conjoint).inv X
    rw [IsIso.comp_inv_eq, Bimodule.leftUnitor_inv_φ_app] at h2
    erw [IsIso.inv_hom_id, Category.id_comp] at h2
    exact h2
  -- C: the inverse of the restriction iso
  have hC : (restrictIso F F (Bimodule.unit R')).hom.φ.app (op a) =
      F.conjoint.lambdaUnit.app X ≫ ((Bimodule.unit R').comp F.conjoint).lambdaUnit.app X := by
    change 𝟙 _ ≫ (conjLambdaIso F).inv.app _ ≫ _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    erw [Category.id_comp, Category.comp_id, conjLambdaIso_inv_app]
    rfl
  have hHI : (restrictIso F F (Bimodule.unit R')).hom.φ.app (op a) ≫
      (restrictIso F F (Bimodule.unit R')).inv.φ.app (op a) = 𝟙 _ :=
    congrArg (fun f => f.φ.app (op a)) (restrictIso F F (Bimodule.unit R')).hom_inv_id
  have hA : (adjUnit F).φ.app (op a) =
      (hatAdj F).unit.app ((yInst R).obj (op a)) ≫
        (delta F).map ((asIso F.companion.lambdaUnit).inv.app (op a)) ≫
          F.conjoint.lambdaUnit.app X := by
    change _ ≫ _ ≫ (conjLambdaIso F).inv.app _ = _
    erw [conjLambdaIso_inv_app]
    rfl
  change (adjUnit F).φ.app (op a) ≫
      (Bimodule.whiskerLeft F.companion (Bimodule.leftUnitor F.conjoint).inv).φ.app (op a) ≫
      (restrictIso F F (Bimodule.unit R')).inv.φ.app (op a) = _
  have e : F.conjoint.lambdaUnit.app X ≫ ((Bimodule.unit R').comp F.conjoint).lambdaUnit.app X ≫
      (restrictIso F F (Bimodule.unit R')).inv.φ.app (op a) = 𝟙 _ := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hC.symm).trans hHI)
  rw [hA, hB]
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) e).trans ?_
  exact Category.comp_id _

theorem yE_hatAdj_unit {R R' : Schema 𝒯} (F : SchemaMapping R R') (a : R.Collage) :
    Bimodule.yE (op a)
      (haveI := F.companion.isIso_lambdaUnit
       (hatAdj F).unit.app ((yInst R).obj (op a)) ≫
        (delta F).map ((asIso F.companion.lambdaUnit).inv.app (op a))) =
      (𝟙 (F.collage.obj a) : F.collage.obj a ⟶ _) := by
  have := F.companion.isIso_lambdaUnit
  have hc : (Bimodule.lamCocone F.companion ((yInst R).obj (op a))).ι.app
      (CostructuredArrow.mk (𝟙 _)) ≫ (asIso F.companion.lambdaUnit).inv.app (op a) = 𝟙 _ := by
    rw [lamCocone_mk_id]
    exact (asIso F.companion.lambdaUnit).hom_inv_id_app _
  rw [← Adjunction.homEquiv_unit, hatAdj_homEquiv, Bimodule.yE_comp, yE_lamHomEquiv, hc]
  rfl

theorem yE_hU {R R' : Schema 𝒯} (F : SchemaMapping R R') (a : R.Collage) :
    Bimodule.yE (op a) ((hU F).φ.app (op a)) = (𝟙 (F.collage.obj a) : F.collage.obj a ⟶ _) := by
  rw [hU_φ_app]; exact yE_hatAdj_unit F a

theorem hU_apply {R R' : Schema 𝒯} (F : SchemaMapping R R') {a b : R.Collage} (f : a ⟶ b) :
    ((hU F).φ.app (op a)).hom.app b f = F.collage.map f := by
  have h := Bimodule.yE_naturality_left f.op ((hU F).φ.app (op a))
  rw [yE_hU] at h
  have h1 : Bimodule.yE (X := (yInst R).obj (op a)) (op b) ((yInst R).map f.op) = f :=
    Category.comp_id f
  refine (congrArg (((hU F).φ.app (op a)).hom.app b) h1.symm).trans ?_
  exact h.trans (Category.id_comp (F.collage.map f))

theorem thetaE_mu_hU_aux (M : Bimodule R S) {X : Schema 𝒯} (φbar : SchemaMapping (colSchema M) X)
    (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s) :
    HEq (((thetaE (vcomp (muCell M) (hU φbar))).app (op r)).app s x)
      (φbar.E.map (X := MCol.inl r) (Y := MCol.inr s) x) := by
  apply heq_of_eq
  have h := hU_apply φbar
    (show (Schema.Collage.ent (MCol.inl r) : (colSchema M).Collage) ⟶
      Schema.Collage.ent (MCol.inr s) from x)
  have h2 : (𝟙 (φbar.collage.obj (Schema.Collage.ent (MCol.inl r))) ≫
      ((hU φbar).φ.app (op (Schema.Collage.ent (MCol.inl r)))).hom.app
        (Schema.Collage.ent (MCol.inr s)) x) = φbar.E.map (X := MCol.inl r) (Y := MCol.inr s) x :=
    (Category.id_comp _).trans h
  exact h2

theorem thetaT_mu_hU_aux (M : Bimodule R S) {X : Schema 𝒯} (φbar : SchemaMapping (colSchema M) X)
    (r : R.E) (t : 𝒯) (y : ((Met M).obj (op r)).obj t) :
    HEq (((thetaT (vcomp (muCell M) (hU φbar))).app (op r)).app t y)
      ((φbar.O.app (op (MCol.inl r))).app t y) := by
  apply heq_of_eq
  have h := hU_apply φbar
    (show (Schema.Collage.ent (MCol.inl r) : (colSchema M).Collage) ⟶
      Schema.Collage.ty t from y)
  have h2 : (𝟙 (φbar.collage.obj (Schema.Collage.ent (MCol.inl r))) ≫
      ((hU φbar).φ.app (op (Schema.Collage.ent (MCol.inl r)))).hom.app
        (Schema.Collage.ty t) y) = (φbar.O.app (op (MCol.inl r))).app t y :=
    (Category.id_comp _).trans h
  exact h2

end helpers

/-- **P8.31, collages (eq. (11)), double form.** Every `φ : M ⇒ U_X` factors uniquely as
`μ ; U_φ̄`. -/
theorem P8_31_double (M : Bimodule R S) (X : Schema 𝒯) {F : SchemaMapping R X}
    {G : SchemaMapping S X} (φ : DataCell F G M (𝟙 (of X))) :
    ∃! φbar : SchemaMapping (colSchema M) X,
      ∃ (hF : (iR M).comp φbar = F) (hG : (iS M).comp φbar = G),
        φ = reframeD hF hG (vcomp (muCell M) (hU φbar)) := by
  obtain ⟨φbar, ⟨hF, hG, hE, hT⟩, huniq⟩ := P8_31_collage M X φ
  refine ⟨φbar, ⟨hF, hG, ?_⟩, ?_⟩
  · subst hF hG
    show φ = vcomp (muCell M) (hU φbar)
    apply cellEquiv.injective
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext ⟨r⟩ s x
      exact eq_of_heq ((hE r s x).trans (thetaE_mu_hU_aux M φbar r s x).symm)
    · ext ⟨r⟩ t y
      exact eq_of_heq ((hT r t y).trans (thetaT_mu_hU_aux M φbar r t y).symm)
  · rintro ψ ⟨hF', hG', hφ⟩
    subst hF' hG'
    change φ = vcomp (muCell M) (hU ψ) at hφ
    subst hφ
    exact huniq ψ ⟨rfl, rfl, thetaE_mu_hU_aux M ψ, thetaT_mu_hU_aux M ψ⟩

/-! ### Bridge lemmas (componentwise ⇒ double) -/

/-- A `DataCell` is determined by its P8.22 components. -/
theorem dataCell_ext {R' S' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {M : of R ⟶ of S} {N : of R' ⟶ of S'} {θ θ' : DataCell F G M N}
    (hE : thetaE θ = thetaE θ') (hT : thetaT θ = thetaT θ') : θ = θ' := by
  apply cellEquiv.injective
  exact Subtype.ext (Prod.ext hE hT)

/-- Entity components of `μ ; U_φ̄`: `(μ ; U_φ̄)_e(x) = φ̄_e(x)`. -/
theorem thetaE_mu_hU (M : Bimodule R S) {X : Schema 𝒯} (φbar : SchemaMapping (colSchema M) X)
    (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s) :
    HEq (((thetaE (vcomp (muCell M) (hU φbar))).app (op r)).app s x)
      (φbar.E.map (X := MCol.inl r) (Y := MCol.inr s) x) := by
  exact thetaE_mu_hU_aux M φbar r s x

/-- Attribute components of `μ ; U_φ̄`: `(μ ; U_φ̄)_t(y) = φ̄_o(y)`. -/
theorem thetaT_mu_hU (M : Bimodule R S) {X : Schema 𝒯} (φbar : SchemaMapping (colSchema M) X)
    (r : R.E) (t : 𝒯) (y : ((Met M).obj (op r)).obj t) :
    HEq (((thetaT (vcomp (muCell M) (hU φbar))).app (op r)).app t y)
      ((φbar.O.app (op (MCol.inl r))).app t y) := by
  exact thetaT_mu_hU_aux M φbar r t y

/-- The double form follows from the locked componentwise `P8_31_collage`. -/
theorem P8_31_double_of_collage (M : Bimodule R S) (X : Schema 𝒯) {F : SchemaMapping R X}
    {G : SchemaMapping S X} (φ : DataCell F G M (𝟙 (of X))) :
    ∃! φbar : SchemaMapping (colSchema M) X,
      ∃ (hF : (iR M).comp φbar = F) (hG : (iS M).comp φbar = G),
        φ = reframeD hF hG (vcomp (muCell M) (hU φbar)) := by
  exact P8_31_double M X φ

end HData

end AlgDB
