import AlgDB.Double.DataH
import AlgDB.Double.DataQuint
import AlgDB.Paper.P7_4
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# `hcomp` versus the paper pasting (41) (phase 1: statement only)
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

variable {R S T R' S' T' : Schema 𝒯}

/-- `Λ_φ : Λ_{M'} ⇒ Δ_H ∘ Λ_{N'} ∘ Σ_G` (paper (41), the cell "φ extended along Λ"), with
`Σ_G := Λ_Ĝ` (the left adjoint of `Δ_G` in the repo, `hatAdj G`).  Defined by the universal
property of `Λ_{M'} = Lan_y M'`: on `y` it is `φ` followed by `Δ_H` of
`N'(Gx) → Λ_{N'}(y(Gx)) → Λ_{N'}(Λ_Ĝ(y x))`. -/
noncomputable def lambdaPhi {G : SchemaMapping S S'} {H : SchemaMapping T T'}
    {M' : of S ⟶ of T} {N' : of S' ⟶ of T'} (φ : DataCell G H M' N') :
    M'.Lambda ⟶ G.companion.Lambda ⋙ N'.Lambda ⋙ delta H :=
  haveI := M'.lambda_isLeftKanExtension
  M'.Lambda.descOfIsLeftKanExtension M'.lambdaUnit (G.companion.Lambda ⋙ N'.Lambda ⋙ delta H)
    ((φ.φ : M'.M ⟶ G.collage.op ⋙ N'.M ⋙ delta H) ≫
      Functor.whiskerLeft G.collage.op (Functor.whiskerRight N'.lambdaUnit (delta H)) ≫
      Functor.whiskerRight (Functor.whiskerRight G.companion.lambdaUnit N'.Lambda) (delta H))

/-- The middle of (41): `Δ_G ⋙ Λ_{M'} ⇒ Λ_{N'} ⋙ Δ_H`, i.e. `Λ_φ` whiskered by `Δ_G`, then the
counit of `Σ_G ⊣ Δ_G` (`hatAdj G`). -/
noncomputable def pasteMid {G : SchemaMapping S S'} {H : SchemaMapping T T'}
    {M' : of S ⟶ of T} {N' : of S' ⟶ of T'} (φ : DataCell G H M' N') :
    delta G ⋙ M'.Lambda ⟶ N'.Lambda ⋙ delta H :=
  Functor.whiskerLeft (delta G) (lambdaPhi φ) ≫
    Functor.whiskerRight (hatAdj G).counit (N'.Lambda ⋙ delta H)

/-- The pasting (41), as a natural transformation
`Λ_{M'} ∘ M ⇒ Δ_H ∘ Λ_{N'} ∘ N ∘ F̃ᵒᵖ`: `θ`, then the middle triangle `pasteMid φ`. -/
noncomputable def pasteCell {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} (θ : DataCell F G M N) (φ : DataCell G H M' N') :
    (M ≫ M').M ⟶ F.collage.op ⋙ (N ≫ N').M ⋙ delta H :=
  Functor.whiskerRight (θ.φ : M.M ⟶ F.collage.op ⋙ N.M ⋙ delta G) M'.Lambda ≫
    Functor.whiskerLeft (F.collage.op ⋙ N.M) (pasteMid φ)

/-- `Λ` of the counit of `Ǧ ⊙ Ĝ ⇒ U` is the counit of `Σ_G ⊣ Δ_G` (up to the canonical isos). -/
theorem lambdaMap_hcounit_nat (G : SchemaMapping S S') :
    Bimodule.lambdaMap (hcounit G) =
      (Bimodule.lambdaCompIso G.conjoint G.companion).hom ≫
      Functor.whiskerRight (conjLambdaIso G).hom G.companion.Lambda ≫ (hatAdj G).counit ≫
      (Bimodule.lambdaUnitIso S').inv := by
  apply Bimodule.lambda_hom_ext
  ext X : 2
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [Bimodule.lambdaUnit_lambdaMap_app]
  have h1 : (Bimodule.unit S').lambdaUnit.app X = (Bimodule.lambdaUnitIso S').inv.app
      ((yInst S').obj X) :=
    (Iso.comp_hom_eq_id ((Bimodule.lambdaUnitIso S').app ((yInst S').obj X))).1
      (Bimodule.lambdaUnit_lambdaUnitIso_hom_app S' X)
  have h2 := (conjLambdaIso G).inv_hom_id_app ((yInst S').obj X)
  erw [conjLambdaIso_inv_app] at h2
  have := Bimodule.lambdaUnit_lambdaCompIso_hom_app G.conjoint G.companion X
  erw [h1]
  erw [reassoc_of% this, ← G.companion.Lambda.map_comp_assoc, h2, G.companion.Lambda.map_id,
    Category.id_comp]
  rfl

section hcompAux
open Opposite

section aux
variable {A B C D : Schema 𝒯}
theorem h_comp_app {M N P : of A ⟶ of B} (f : M ⟶ N) (g : N ⟶ P) (X : A.Collageᵒᵖ) :
    (f ≫ g).φ.app X = f.φ.app X ≫ g.φ.app X := rfl
theorem h_wR_app {M M' : of A ⟶ of B} (η : M ⟶ M') (N : of B ⟶ of C) (X : A.Collageᵒᵖ) :
    (η ▷ N).φ.app X = N.Lambda.map (η.φ.app X) := rfl
theorem h_wL_app (M : of A ⟶ of B) {N N' : of B ⟶ of C} (η : N ⟶ N') (X : A.Collageᵒᵖ) :
    (M ◁ η).φ.app X = (Bimodule.lambdaMap η).app (M.M.obj X) := rfl
theorem h_assoc_hom_app (M : of A ⟶ of B) (N : of B ⟶ of C) (P : of C ⟶ of D) (X : A.Collageᵒᵖ) :
    (α_ M N P).hom.φ.app X = (Bimodule.lambdaCompIso N P).inv.app (M.M.obj X) := Category.id_comp _
theorem h_assoc_inv_app (M : of A ⟶ of B) (N : of B ⟶ of C) (P : of C ⟶ of D) (X : A.Collageᵒᵖ) :
    (α_ M N P).inv.φ.app X = (Bimodule.lambdaCompIso N P).hom.app (M.M.obj X) := Category.comp_id _
theorem h_ru_hom_app (M : of A ⟶ of B) (X : A.Collageᵒᵖ) :
    (ρ_ M).hom.φ.app X = (Bimodule.lambdaUnitIso B).hom.app (M.M.obj X) := Category.comp_id _
end aux


theorem dqE_app_step1 {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {M : of R ⟶ of S} {N : of R' ⟶ of S'} (θ : DataCell F G M N) (x : R.Collageᵒᵖ) :
    (dqE θ).φ.app x =
      G.companion.Lambda.map ((θ.φ.app x ≫ (rIso F G N).hom.φ.app x) ≫
        (α_ (hat F) N (check G)).inv.φ.app x) ≫
      (α_ (hat F ≫ N) (check G) (hat G)).hom.φ.app x ≫
      (Bimodule.lambdaMap (hcounit G)).app ((hat F ≫ N).M.obj x) ≫
      (ρ_ (hat F ≫ N)).hom.φ.app x := by
  rw [dqE_apply]; rfl

theorem rIso_hom_app' {F : SchemaMapping R R'} {G : SchemaMapping S S'} (N : of R' ⟶ of S')
    (x : R.Collageᵒᵖ) : (rIso F G N).hom.φ.app x = (conjLambdaIso G).inv.app (N.M.obj (F.collage.op.obj x)) ≫
      (N.comp G.conjoint).lambdaUnit.app (F.collage.op.obj x) := by
  change 𝟙 _ ≫ (conjLambdaIso G).inv.app _ ≫ _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  erw [Category.id_comp, Category.comp_id]

/-- inverse of the unit component. -/
noncomputable def luInv {A B : Schema 𝒯} (N : Bimodule A B) (X : A.Collageᵒᵖ) :
    N.Lambda.obj ((yInst A).obj X) ⟶ N.M.obj X :=
  (@asIso _ _ _ _ N.lambdaUnit N.isIso_lambdaUnit).inv.app X

theorem lu_luInv {A B : Schema 𝒯} (N : Bimodule A B) (X : A.Collageᵒᵖ) :
    N.lambdaUnit.app X ≫ luInv N X = 𝟙 _ :=
  (@asIso _ _ _ _ N.lambdaUnit N.isIso_lambdaUnit).hom_inv_id_app X

theorem luInv_lu {A B : Schema 𝒯} (N : Bimodule A B) (X : A.Collageᵒᵖ) :
    luInv N X ≫ N.lambdaUnit.app X = 𝟙 _ :=
  (@asIso _ _ _ _ N.lambdaUnit N.isIso_lambdaUnit).inv_hom_id_app X

theorem dqE_app_step2 {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {M : of R ⟶ of S} {N : of R' ⟶ of S'} (θ : DataCell F G M N) (x : R.Collageᵒᵖ) :
    (dqE θ).φ.app x =
      G.companion.Lambda.map ((θ.φ.app x ≫ ((conjLambdaIso G).inv.app (N.M.obj (F.collage.op.obj x)) ≫
        (N.comp G.conjoint).lambdaUnit.app (F.collage.op.obj x))) ≫
        (Bimodule.lambdaCompIso N G.conjoint).hom.app ((yInst R').obj (F.collage.op.obj x))) ≫
      (Bimodule.lambdaCompIso G.conjoint G.companion).inv.app (N.Lambda.obj ((yInst R').obj (F.collage.op.obj x))) ≫
      (Bimodule.lambdaMap (hcounit G)).app (N.Lambda.obj ((yInst R').obj (F.collage.op.obj x))) ≫
      (Bimodule.lambdaUnitIso S').hom.app (N.Lambda.obj ((yInst R').obj (F.collage.op.obj x))) := by
  rw [dqE_app_step1, rIso_hom_app', h_assoc_inv_app, h_assoc_hom_app, h_ru_hom_app]
  rfl

theorem lambdaMap_hcounit_app (G : SchemaMapping S S') (Z : Instance S') :
    (Bimodule.lambdaMap (hcounit G)).app Z =
      (Bimodule.lambdaCompIso G.conjoint G.companion).hom.app Z ≫
      G.companion.Lambda.map ((conjLambdaIso G).hom.app Z) ≫ (hatAdj G).counit.app Z ≫
      (Bimodule.lambdaUnitIso S').inv.app Z := by
  rw [lambdaMap_hcounit_nat]; rfl

theorem transpose_core (G : SchemaMapping S S') (N : Bimodule R' S') (X : R'.Collageᵒᵖ)
    (J : Instance S) (f : J ⟶ (delta G).obj (N.M.obj X)) :
    G.companion.Lambda.map ((f ≫ ((conjLambdaIso G).inv.app (N.M.obj X) ≫
        (N.comp G.conjoint).lambdaUnit.app X)) ≫
        (Bimodule.lambdaCompIso N G.conjoint).hom.app ((yInst R').obj X)) ≫
      (Bimodule.lambdaCompIso G.conjoint G.companion).inv.app (N.Lambda.obj ((yInst R').obj X)) ≫
      (Bimodule.lambdaMap (hcounit G)).app (N.Lambda.obj ((yInst R').obj X)) ≫
      (Bimodule.lambdaUnitIso S').hom.app (N.Lambda.obj ((yInst R').obj X)) ≫ luInv N X =
    ((hatAdj G).homEquiv _ _).symm f := by
  rw [Adjunction.homEquiv_counit, lambdaMap_hcounit_app]
  have hr : (conjLambdaIso G).inv.app (N.M.obj X) ≫
      (N.comp G.conjoint).lambdaUnit.app X ≫
      (Bimodule.lambdaCompIso N G.conjoint).hom.app ((yInst R').obj X) ≫
      (conjLambdaIso G).hom.app (N.Lambda.obj ((yInst R').obj X)) =
      (delta G).map (N.lambdaUnit.app X) := by
    have h1 := Bimodule.lambdaUnit_lambdaCompIso_hom_app N G.conjoint X
    erw [reassoc_of% h1]
    erw [(conjLambdaIso G).hom.naturality (N.lambdaUnit.app X)]
    erw [(conjLambdaIso G).inv_hom_id_app_assoc]
  have hε := (hatAdj G).counit.naturality (N.lambdaUnit.app X)
  have e1 : G.companion.Lambda.map ((f ≫ (conjLambdaIso G).inv.app (N.M.obj X) ≫
        (N.comp G.conjoint).lambdaUnit.app X) ≫
        (Bimodule.lambdaCompIso N G.conjoint).hom.app ((yInst R').obj X)) ≫
      G.companion.Lambda.map ((conjLambdaIso G).hom.app (N.Lambda.obj ((yInst R').obj X))) =
      G.companion.Lambda.map f ≫ G.companion.Lambda.map ((delta G).map (N.lambdaUnit.app X)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    erw [Category.assoc, Category.assoc, Category.assoc, hr]
  have e2 : (Bimodule.lambdaCompIso G.conjoint G.companion).inv.app (N.Lambda.obj ((yInst R').obj X)) ≫
      ((Bimodule.lambdaCompIso G.conjoint G.companion).hom.app (N.Lambda.obj ((yInst R').obj X)) ≫
            G.companion.Lambda.map ((conjLambdaIso G).hom.app (N.Lambda.obj ((yInst R').obj X))) ≫
              (hatAdj G).counit.app (N.Lambda.obj ((yInst R').obj X)) ≫
                (Bimodule.lambdaUnitIso S').inv.app (N.Lambda.obj ((yInst R').obj X))) ≫
          (Bimodule.lambdaUnitIso S').hom.app (N.Lambda.obj ((yInst R').obj X)) ≫ luInv N X =
      G.companion.Lambda.map ((conjLambdaIso G).hom.app (N.Lambda.obj ((yInst R').obj X))) ≫
              (hatAdj G).counit.app (N.Lambda.obj ((yInst R').obj X)) ≫ luInv N X := by
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [e2, reassoc_of% e1, reassoc_of% hε, lu_luInv, Category.comp_id]

theorem dqE_app_transpose {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {M : of R ⟶ of S} {N : of R' ⟶ of S'} (θ : DataCell F G M N) (x : R.Collageᵒᵖ) :
    (dqE θ).φ.app x ≫ luInv N (F.collage.op.obj x) =
        ((hatAdj G).homEquiv _ _).symm (θ.φ.app x) := by
  rw [dqE_app_step2]
  exact transpose_core G N (F.collage.op.obj x) _ (θ.φ.app x)

/-- The natural transformation `Λ_{M'} ⋙ Σ_H ⟶ Σ_G ⋙ Λ_{N'}` underlying `dqE φ`. -/
noncomputable def Kφ {G : SchemaMapping S S'} {H : SchemaMapping T T'}
    {M' : of S ⟶ of T} {N' : of S' ⟶ of T'} (φ : DataCell G H M' N') :
    M'.Lambda ⋙ H.companion.Lambda ⟶ G.companion.Lambda ⋙ N'.Lambda :=
  (Bimodule.lambdaCompIso M' H.companion).inv ≫ Bimodule.lambdaMap (dqE φ) ≫
    (Bimodule.lambdaCompIso G.companion N').hom

theorem lambdaPhi_unit {G : SchemaMapping S S'} {H : SchemaMapping T T'}
    {M' : of S ⟶ of T} {N' : of S' ⟶ of T'} (φ : DataCell G H M' N') (X : S.Collageᵒᵖ) :
    M'.lambdaUnit.app X ≫ (lambdaPhi φ).app ((yInst S).obj X) =
      φ.φ.app X ≫ (delta H).map (N'.lambdaUnit.app (G.collage.op.obj X) ≫
        N'.Lambda.map (G.companion.lambdaUnit.app X)) := by
  haveI := M'.lambda_isLeftKanExtension
  have := Functor.descOfIsLeftKanExtension_fac_app M'.Lambda M'.lambdaUnit
    (G.companion.Lambda ⋙ N'.Lambda ⋙ delta H)
    ((φ.φ : M'.M ⟶ G.collage.op ⋙ N'.M ⋙ delta H) ≫
      Functor.whiskerLeft G.collage.op (Functor.whiskerRight N'.lambdaUnit (delta H)) ≫
      Functor.whiskerRight (Functor.whiskerRight G.companion.lambdaUnit N'.Lambda) (delta H)) X
  erw [this]
  simp only [Functor.map_comp]
  rfl

theorem Kφ_unit {G : SchemaMapping S S'} {H : SchemaMapping T T'}
    {M' : of S ⟶ of T} {N' : of S' ⟶ of T'} (φ : DataCell G H M' N') (X : S.Collageᵒᵖ) :
    H.companion.Lambda.map (M'.lambdaUnit.app X) ≫ (Kφ φ).app ((yInst S).obj X) =
      (dqE φ).φ.app X ≫ N'.Lambda.map (G.companion.lambdaUnit.app X) := by
  have h1 := Bimodule.lambdaUnit_lambdaCompIso_hom_app M' H.companion X
  have h2 := Bimodule.lambdaUnit_lambdaMap_app (dqE φ) X
  have h3 := Bimodule.lambdaUnit_lambdaCompIso_hom_app G.companion N' X
  unfold Kφ
  erw [NatTrans.comp_app, NatTrans.comp_app]
  erw [← h1]
  erw [Category.assoc, Iso.hom_inv_id_app_assoc, reassoc_of% h2, h3]
  rfl

theorem unit_symm_comp {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {A : C} {B B' : D} (g : A ⟶ R.obj B) (Z : B ⟶ B') :
    adj.unit.app A ≫ R.map ((adj.homEquiv A B).symm g ≫ Z) = g ≫ R.map Z := by
  have hh := (adj.homEquiv A B).apply_symm_apply g
  rw [Adjunction.homEquiv_unit] at hh
  rw [R.map_comp, ← Category.assoc, hh]

theorem lambdaPhi_eq {G : SchemaMapping S S'} {H : SchemaMapping T T'}
    {M' : of S ⟶ of T} {N' : of S' ⟶ of T'} (φ : DataCell G H M' N') (J : Instance S) :
    (lambdaPhi φ).app J = (hatAdj H).unit.app (M'.Lambda.obj J) ≫
      (delta H).map ((Kφ φ).app J) := by
  have hext : lambdaPhi φ = (show M'.Lambda ⟶ G.companion.Lambda ⋙ N'.Lambda ⋙ delta H from
      Functor.whiskerLeft M'.Lambda (hatAdj H).unit ≫ Functor.whiskerRight (Kφ φ) (delta H)) := by
    apply Bimodule.lambda_hom_ext
    ext X : 2
    have hT := dqE_app_transpose φ X
    have e3 : (dqE φ).φ.app X = ((hatAdj H).homEquiv _ _).symm (φ.φ.app X) ≫
        N'.lambdaUnit.app (G.collage.op.obj X) := by
      erw [← hT, Category.assoc, luInv_lu, Category.comp_id]
    have hu := (hatAdj H).unit.naturality (M'.lambdaUnit.app X)
    have hh := ((hatAdj H).homEquiv _ _).apply_symm_apply (φ.φ.app X)
    erw [Adjunction.homEquiv_unit] at hh
    show M'.lambdaUnit.app X ≫ (lambdaPhi φ).app ((yInst S).obj X) =
      M'.lambdaUnit.app X ≫ ((hatAdj H).unit.app (M'.Lambda.obj ((yInst S).obj X)) ≫
        (delta H).map ((Kφ φ).app ((yInst S).obj X)))
    erw [lambdaPhi_unit]
    erw [reassoc_of% hu, Functor.comp_map, ← Functor.map_comp]
    erw [Kφ_unit φ X]
    erw [e3]
    erw [Category.assoc]
    exact (unit_symm_comp (hatAdj H) _ _).symm
  exact congrArg (fun t => t.app J) hext

theorem lambdaPhi_symm {G : SchemaMapping S S'} {H : SchemaMapping T T'}
    {M' : of S ⟶ of T} {N' : of S' ⟶ of T'} (φ : DataCell G H M' N') (J : Instance S) :
    ((hatAdj H).homEquiv _ _).symm ((lambdaPhi φ).app J) = (Kφ φ).app J := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  erw [Adjunction.homEquiv_unit]
  exact lambdaPhi_eq φ J

theorem map_luInv {A B C : Schema 𝒯} (N : Bimodule A B) (N' : Bimodule B C) (X : A.Collageᵒᵖ) :
    N'.Lambda.map (luInv N X) = (Bimodule.lambdaCompIso N N').inv.app ((yInst A).obj X) ≫
      luInv (N.comp N') X := by
  haveI := N.isIso_lambdaUnit
  haveI := (N.comp N').isIso_lambdaUnit
  have e1 : luInv N X = inv (N.lambdaUnit.app X) := IsIso.eq_inv_of_hom_inv_id (lu_luInv N X)
  have e2 : luInv (N.comp N') X = inv ((N.comp N').lambdaUnit.app X) :=
    IsIso.eq_inv_of_hom_inv_id (lu_luInv (N.comp N') X)
  rw [e1, e2, Functor.map_inv]
  exact Bimodule.inv_lambdaCompIso_app N N' X

theorem dqE_hcomp_app {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} (θ : DataCell F G M N) (φ : DataCell G H M' N') (x : R.Collageᵒᵖ) :
    (dqE (hcomp θ φ)).φ.app x = (Kφ φ).app (M.M.obj x) ≫
      N'.Lambda.map ((dqE θ).φ.app x) ≫
      (Bimodule.lambdaCompIso N N').inv.app ((yInst R').obj (F.collage.op.obj x)) := by
  rw [dq_hcomp, h_comp_app, h_comp_app, h_comp_app, h_comp_app, h_assoc_hom_app, h_wL_app,
    h_assoc_inv_app, h_wR_app, h_assoc_hom_app]
  unfold Kφ
  rfl


end hcompAux

/-- `hcomp` is the pasting (41) computed with the left adjoint `Λ_Ĝ ⊣ Δ_G` (`hatAdj G`);
helper for `hcomp_eq_paste41`.
Paper (`ref/paper.txt` l.4521-4540): "The horizontal composition of 2-cells (41) is defined by the
composition  M̃^op → S-Inst → T-Inst  over  R̃'^op → S'-Inst → T'-Inst, with cells ⇓θ,
⇓Λφ and the middle triangle ⇓ ... where the middle triangle is the counit of the Σ_G ⊣ Δ_G
adjunction."
Reading: `θ ⊙ φ : Λ_{M'} ∘ M ⇒ Δ_H ∘ Λ_{N'} ∘ N ∘ F̃^op` is
`Λ_{M'} M ⇒(θ) Λ_{M'} Δ_G N F̃ ⇒(Λφ) Δ_H Λ_{N'} Σ_G Δ_G N F̃ ⇒(counit) Δ_H Λ_{N'} N F̃`.

Mapping: `θ` ↔ `θ.φ`; `Λ_{M'}` ↔ `M'.Lambda`; `Λφ` ↔ `lambdaPhi φ`; `Σ_G` ↔ `G.companion.Lambda`
(`≅ sigmaFun G`, `lambda_companion`); `Δ_G` ↔ `delta G`; counit of `Σ_G ⊣ Δ_G` ↔
`(hatAdj G).counit`; `Λ_{M'} ∘ M` ↔ `(M ≫ M').M`; `Δ_H ∘ Λ_{N'} ∘ N ∘ F̃^op` ↔
`(restrict (N ≫ N') F H).M`. -/
theorem hcomp_eq_pasteHat {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} (θ : DataCell F G M N) (φ : DataCell G H M' N') :
    (hcomp θ φ).φ = pasteCell θ φ := by
  open Opposite in
  ext x : 2
  apply ((hatAdj H).homEquiv _ _).symm.injective
  have hL : ((hatAdj H).homEquiv _ _).symm ((hcomp θ φ).φ.app x) =
      (Kφ φ).app (M.M.obj x) ≫ N'.Lambda.map (((hatAdj G).homEquiv _ _).symm (θ.φ.app x)) := by
    have h1 := dqE_app_transpose (hcomp θ φ) x
    have h2 := dqE_hcomp_app θ φ x
    have h3 := map_luInv N N' (F.collage.op.obj x)
    have h4 := dqE_app_transpose θ x
    have key : N'.Lambda.map ((dqE θ).φ.app x) ≫
        ((Bimodule.lambdaCompIso N N').inv.app ((yInst R').obj (F.collage.op.obj x)) ≫
          luInv (N ≫ N') (F.collage.op.obj x)) =
        N'.Lambda.map (((hatAdj G).homEquiv _ _).symm (θ.φ.app x)) := by
      erw [← h3, ← Functor.map_comp, h4]
      rfl
    refine h1.symm.trans ?_
    exact (congrArg (fun t => t ≫ luInv (N ≫ N') (F.collage.op.obj x)) h2).trans
      ((Category.assoc _ _ _).trans (congrArg (fun t => (Kφ φ).app (M.M.obj x) ≫ t)
        ((Category.assoc _ _ _).trans key)))
  have hR : ((hatAdj H).homEquiv _ _).symm ((pasteCell θ φ).app x) =
      (Kφ φ).app (M.M.obj x) ≫ N'.Lambda.map (((hatAdj G).homEquiv _ _).symm (θ.φ.app x)) := by
    have e : (pasteCell θ φ).app x = M'.Lambda.map (θ.φ.app x) ≫
        (lambdaPhi φ).app ((delta G).obj (N.M.obj (F.collage.op.obj x))) ≫
        (delta H).map (N'.Lambda.map ((hatAdj G).counit.app (N.M.obj (F.collage.op.obj x)))) :=
      rfl
    rw [e]
    erw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
      lambdaPhi_symm, ← Category.assoc]
    have hn := (Kφ φ).naturality (θ.φ.app x)
    erw [hn, Category.assoc]
    congr 1
    exact (N'.Lambda.map_comp _ _).symm
  exact hL.trans hR.symm

/-- The middle of (41) for an arbitrary left adjoint `adj : L ⊣ Δ_G` (the paper's `Σ_G ⊣ Δ_G`;
a left adjoint is unique up to the unique iso `leftAdjointUniq` compatible with the counits):
`Λ_φ` is transported along that iso, then the counit of `adj`. -/
noncomputable def pasteMidAdj {G : SchemaMapping S S'} {H : SchemaMapping T T'}
    {M' : of S ⟶ of T} {N' : of S' ⟶ of T'} {L : Instance S ⥤ Instance S'} (adj : L ⊣ delta G)
    (φ : DataCell G H M' N') : delta G ⋙ M'.Lambda ⟶ N'.Lambda ⋙ delta H :=
  Functor.whiskerLeft (delta G) (lambdaPhi φ ≫
      Functor.whiskerRight ((hatAdj G).leftAdjointUniq adj).hom (N'.Lambda ⋙ delta H)) ≫
    Functor.whiskerRight adj.counit (N'.Lambda ⋙ delta H)

/-- The pasting (41) for an arbitrary left adjoint `adj : L ⊣ Δ_G`. -/
noncomputable def pasteCellAdj {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} {L : Instance S ⥤ Instance S'} (adj : L ⊣ delta G)
    (θ : DataCell F G M N) (φ : DataCell G H M' N') :
    (M ≫ M').M ⟶ F.collage.op ⋙ (N ≫ N').M ⋙ delta H :=
  Functor.whiskerRight (θ.φ : M.M ⟶ F.collage.op ⋙ N.M ⋙ delta G) M'.Lambda ≫
    Functor.whiskerLeft (F.collage.op ⋙ N.M) (pasteMidAdj adj φ)

/-- **Paper D8.13, (41): `hcomp` is the paper's pasting.**
Paper (`ref/paper.txt` l.4521-4540): the horizontal composite of `θ` (over `F, G`) and `φ` (over
`G, H`) is the pasting of `θ`, `Λ_φ` and "the middle triangle [which] is the counit of the
`Σ_G ⊣ Δ_G` adjunction". The statement holds for EVERY left adjoint `adj : L ⊣ Δ_G`, hence for
the paper's `Σ_G` (`sigmaAdj G`, P7.4; see `hcomp_eq_paste41_sigma`), independently of how
`Σ_G` is constructed.
Mapping: `θ` ↔ `θ.φ`; `Λ_{M'}` ↔ `M'.Lambda`; `Λ_φ` ↔ `lambdaPhi φ` (transported to `L`);
`Δ_G` ↔ `delta G`; `Σ_G ⊣ Δ_G` ↔ `adj`; `Λ_{M'} ∘ M` ↔ `(M ≫ M').M`;
`Δ_H ∘ Λ_{N'} ∘ N ∘ F̃^op` ↔ `F.collage.op ⋙ (N ≫ N').M ⋙ delta H`. -/
theorem hcomp_eq_paste41 {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} {L : Instance S ⥤ Instance S'} (adj : L ⊣ delta G)
    (θ : DataCell F G M N) (φ : DataCell G H M' N') :
    (hcomp θ φ).φ = pasteCellAdj adj θ φ := by
  rw [hcomp_eq_pasteHat θ φ]
  unfold pasteCell pasteCellAdj
  congr 2
  have key : Functor.whiskerLeft (delta G) (Functor.whiskerRight
      ((hatAdj G).leftAdjointUniq adj).hom (N'.Lambda ⋙ delta H)) ≫
      Functor.whiskerRight adj.counit (N'.Lambda ⋙ delta H) =
      Functor.whiskerRight (hatAdj G).counit (N'.Lambda ⋙ delta H) := by
    ext Z
    have := Adjunction.leftAdjointUniq_hom_app_counit (hatAdj G) adj Z
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_map]
    rw [← Functor.map_comp, this]
  unfold pasteMid pasteMidAdj
  erw [Functor.whiskerLeft_comp, Category.assoc, key]
  rfl

/-- (41) with the paper's own `Σ_G` (P7.4). -/
theorem hcomp_eq_paste41_sigma {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T} {N : of R' ⟶ of S'}
    {N' : of S' ⟶ of T'} (θ : DataCell F G M N) (φ : DataCell G H M' N') :
    (hcomp θ φ).φ = pasteCellAdj (sigmaAdj G) θ φ :=
  hcomp_eq_paste41 (sigmaAdj G) θ φ

end HData

end AlgDB
