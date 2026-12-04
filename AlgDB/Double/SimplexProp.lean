import AlgDB.Double.SimplexRes
import AlgDB.Double.LocalColimits
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Proposition 2.23: when `u_M : 1_M → M Res M (U_M̃)` is an isomorphism

Paper `ref/paper.txt` lines 1027-1143 (2.23), unit simplex 1_M at lines ~1000-1014.

Encoding (phase A):
* "local initial objects" is `HasLocalColimitsOfShape V H (Discrete PEmpty)` (D2.13 with the
  empty shape: initial objects of each `H(𝔻)(A,B)` preserved by `L ⊙ -`, `- ⊙ N`).  The initial
  object `0` is `colimit (Functor.empty _)`, extracted from the hypothesis `hz`.
* "collages" is the chosen `ChosenCollage M` (no choice on existence).
* The proposition is stated for the collage of one `M : A ⇸ B`, simplices `M Simp M`
  (so `A₀ = B₀ = A`, `A₁ = B₁ = B`).  It is for all `M`, so it specialises; the paper's
  "𝔻 has collages" is the family of such `cM`.
* The morphism `u_M` is given by its four components, the four 2-cells (16) transported
  across `cellEquiv₁` (the paper builds it by factorisation through the cartesian cells;
  the components are the same 2-cells, so this is the same morphism).  The comparison is
  proved in phase B.
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat Limits

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- Local initial objects (D2.13 for the empty shape). -/
abbrev HasLocalInitial (V : Type u₁) [Category.{v₁} V] (H : Type u₂) [Bicategory.{w₂, v₂} H]
    [PseudoDoubleCat.{w} V H] : Prop :=
  HasLocalColimitsOfShape.{w} V H (Discrete PEmpty.{w₂ + 1})

/-- The chosen initial object `0 : A ⇸ B` of `H(𝔻)(A, B)`. -/
noncomputable def E2_23_zero (hz : HasLocalInitial.{w} V H) (A B : V) : ob A ⟶ ob B :=
  haveI := hz.1 A B
  colimit (Functor.empty.{w₂} (ob A ⟶ ob B))

/-- The unique map `0 ⟶ Y`. -/
noncomputable def E2_23_bang (hz : HasLocalInitial.{w} V H) {A B : V} (Y : ob A ⟶ ob B) :
    E2_23_zero hz A B ⟶ Y :=
  haveI := hz.1 A B
  colimit.desc _ ⟨Y, { app := fun j => PEmpty.elim j.as, naturality := fun j => PEmpty.elim j.as }⟩

/-- A functor preserving the empty colimit sends `0` to something with a map to every `Z`. -/
noncomputable def E2_23_initTo (hz : HasLocalInitial.{w} V H) {A B C D : V}
    (F : (ob A ⟶ ob B) ⥤ (ob C ⟶ ob D))
    [PreservesColimitsOfShape (Discrete PEmpty.{w₂ + 1}) F] (Z : ob C ⟶ ob D) :
    F.obj (E2_23_zero hz A B) ⟶ Z :=
  haveI := hz.1 A B
  (isColimitOfPreserves F (colimit.isColimit (Functor.empty.{w₂} (ob A ⟶ ob B)))).desc
    ⟨Z, { app := fun j => PEmpty.elim j.as, naturality := fun j => PEmpty.elim j.as }⟩

/-- Any two maps out of the image of `0` under an empty-colimit-preserving functor agree. -/
theorem E2_23_initExt (hz : HasLocalInitial.{w} V H) {A B C D : V}
    (F : (ob A ⟶ ob B) ⥤ (ob C ⟶ ob D))
    [PreservesColimitsOfShape (Discrete PEmpty.{w₂ + 1}) F] {Z : ob C ⟶ ob D}
    (f g : F.obj (E2_23_zero hz A B) ⟶ Z) : f = g :=
  haveI := hz.1 A B
  (isColimitOfPreserves F (colimit.isColimit (Functor.empty.{w₂} (ob A ⟶ ob B)))).hom_ext
    (fun j => PEmpty.elim j.as)

/-- **The unit simplex `1_M ∈ M Simp M`** (paper (14), lines ~1000-1014): proarrows
`X₀,₀ = U_{A₀}`, `X₀,₁ = M`, `X₁,₀ = 0`, `X₁,₁ = U_{A₁}`; the cells are unitors and the maps
out of the initial objects `M ⊙ 0` and `0 ⊙ M` (initial since `⊙` preserves them). -/
noncomputable def unitSimplex (hz : HasLocalInitial.{w} V H) {A B : V} (M : ob A ⟶ ob B) :
    Simplex M M where
  X00 := 𝟙 (ob A)
  X01 := M
  X10 := E2_23_zero hz B A
  X11 := 𝟙 (ob B)
  cellS0 :=
    haveI := hz.2.1 A B A M
    globular.symm (E2_23_initTo hz (Bicategory.precomp (ob A) M) (𝟙 (ob A)))
  cellS1 := globular.symm (ρ_ M).hom
  cell0S := globular.symm (λ_ M).hom
  cell1S :=
    haveI := hz.2.2 B A B M
    globular.symm (E2_23_initTo hz (Bicategory.postcomp (ob B) M) (𝟙 (ob B)))
  eq := by
    have := hz.2.1 A B A M
    have := hz.2.2 A A B M
    exact E2_23_initExt hz (Bicategory.precomp (ob A) M ⋙ Bicategory.postcomp (ob A) M) _ _

variable {A B : V} {M : ob A ⟶ ob B}

namespace ChosenCollage

/-- `η_{i_A} : U_A ⇒ î_A ⊙ ǐ_A` (first of (16)). -/
noncomputable def E2_23_eta0 (cM : ChosenCollage M) :
    𝟙 (ob A) ⟶ cM.c0.hat ≫ 𝟙 (ob cM.X) ≫ cM.j0.check :=
  cellEquiv₁ cM.c0 cM.j0 (hU cM.i0)

/-- `μ̂ : M ⇒ î_A ⊙ ǐ_B` (second of (16)). -/
noncomputable def E2_23_mu (cM : ChosenCollage M) :
    M ⟶ cM.c0.hat ≫ 𝟙 (ob cM.X) ≫ cM.j1.check :=
  cellEquiv₁ cM.c0 cM.j1 cM.μ

/-- The 2-cell `0 ⇒ U_{M̃}` over `(i_B, i_A)` induced by `! : 0 → î_B ⊙ ǐ_A` (third of (15)). -/
noncomputable def E2_23_zcell (hz : HasLocalInitial.{w} V H) (cM : ChosenCollage M) :
    Cell cM.i1 cM.i0 (E2_23_zero hz B A) (𝟙 (ob cM.X)) :=
  (cellEquiv₁ cM.c1 cM.j0).symm (E2_23_bang hz _)

/-- `! : 0 ⇒ î_B ⊙ ǐ_A` (third of (16)). -/
noncomputable def E2_23_bang' (hz : HasLocalInitial.{w} V H) (cM : ChosenCollage M) :
    E2_23_zero hz B A ⟶ cM.c1.hat ≫ 𝟙 (ob cM.X) ≫ cM.j0.check :=
  E2_23_bang hz _

/-- `η_{i_B} : U_B ⇒ î_B ⊙ ǐ_B` (fourth of (16)). -/
noncomputable def E2_23_eta1 (cM : ChosenCollage M) :
    𝟙 (ob B) ⟶ cM.c1.hat ≫ 𝟙 (ob cM.X) ≫ cM.j1.check :=
  cellEquiv₁ cM.c1 cM.j1 (hU cM.i1)

end ChosenCollage

/-! ### Helpers for `E2_23_u` -/

theorem E2_23_S_eq {A B : V} {f : A ⟶ B} (cf : Companion f) (cj : Conjoint f) :
    HEq (vcomp (globular.symm (𝟙 (ob A) ◁ (λ_ (𝟙 (ob A))).inv) : Cell (𝟙 A) (𝟙 A) _ _)
        (hcomp cf.p₂ (hcomp (hU f) cj.q₁)))
      (vcomp (hcomp cf.p₂ cj.q₁)
        (globular.symm (cf.hat ◁ (λ_ cj.check).inv) : Cell (𝟙 A) (𝟙 A) _ _)) := by
  have L1 := leftUnitor_inv_naturality_heq cj.q₁
  have e := interchange (vid (𝟙 (ob A))) cf.p₂
    (globular.symm (λ_ (𝟙 (ob A))).inv : Cell (𝟙 A) (𝟙 A) _ _) (hcomp (hU f) cj.q₁)
  rw [rpi_hcomp_vid_gsymm] at e
  refine (heq_of_eq e.symm).trans ?_
  refine (rpi_hc ((vid_vcomp_heq cf.p₂).trans (vcomp_vid_heq cf.p₂).symm) L1).trans ?_
  rw [rpi_hcomp_vid_vcomp_gsymm]

theorem E2_23_cellEquiv_hU {A B : V} {f : A ⟶ B} (cf : Companion f) (cj : Conjoint f) :
    cellEquiv₁ cf cj (hU f) = adjUnit cf cj ≫ cf.hat ◁ (λ_ cj.check).inv := by
  unfold cellEquiv₁ adjUnit
  simp only [Equiv.coe_fn_mk, Category.assoc]
  congr 1
  apply globular.symm.injective
  have hc : (ρ_ (𝟙 (ob A) ≫ 𝟙 (ob A))).inv ≫ (α_ (𝟙 (ob A)) (𝟙 (ob A)) (𝟙 (ob A))).hom =
      𝟙 (ob A) ◁ (λ_ (𝟙 (ob A))).inv := by
    rw [show (λ_ (𝟙 (ob A))) = ρ_ (𝟙 (ob A)) from Iso.ext unitors_equal]
    bicategory
  have hP := vcomp_globular_symm_heq (globular (hcomp cf.p₂ cj.q₁)) (cf.hat ◁ (λ_ cj.check).inv)
  rw [Equiv.symm_apply_apply] at hP
  apply eq_of_heq
  refine (gsymm_comp3_heq _ _ _).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc (rpi_hcomp_assoc_heq cf.p₂ (hU f) cj.q₁) HEq.rfl)).trans ?_
  refine (rpi_vc HEq.rfl (vcomp_assoc_heq _ _ _)).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc HEq.rfl (vcomp_globular_symm_heq _ _))).trans ?_
  rw [Iso.inv_hom_id, gsymm_id]
  refine (rpi_vc HEq.rfl (vcomp_vid_heq _)).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  rw [hc]
  exact (E2_23_S_eq cf cj).trans hP

section Mates
variable {C : Type*} [Bicategory C]

theorem E2_23_S1_core {a b x : C} (M : a ⟶ b) (c1 : b ⟶ x) (j1 : x ⟶ b) (adj : c1 ⊣ j1)
    (c0 : a ⟶ x) (mu : M ⟶ c0 ≫ 𝟙 x ≫ j1) (hm : M ≫ c1 ⟶ c0 ≫ 𝟙 x)
    (hk : (ρ_ M).inv ≫ M ◁ adj.unit ≫ (α_ M c1 j1).inv ≫ hm ▷ j1 = mu ≫ (α_ c0 (𝟙 x) j1).inv) :
    M ◁ (adj.unit ≫ c1 ◁ (λ_ j1).inv) ≫ (α_ M c1 (𝟙 x ≫ j1)).inv ≫
      (hm ≫ (ρ_ c0).hom) ▷ (𝟙 x ≫ j1) = (ρ_ M).hom ≫ mu := by
  have h1 : M ◁ c1 ◁ (λ_ j1).inv ≫ (α_ M c1 (𝟙 x ≫ j1)).inv =
      (α_ M c1 j1).inv ≫ (M ≫ c1) ◁ (λ_ j1).inv := by bicategory
  have h2 : (M ≫ c1) ◁ (λ_ j1).inv ≫ hm ▷ (𝟙 x ≫ j1) = hm ▷ j1 ≫ (c0 ≫ 𝟙 x) ◁ (λ_ j1).inv :=
    whisker_exchange _ _
  have hk' : M ◁ adj.unit ≫ (α_ M c1 j1).inv ≫ hm ▷ j1 = (ρ_ M).hom ≫ mu ≫ (α_ c0 (𝟙 x) j1).inv := by
    rw [← hk, Iso.hom_inv_id_assoc]
  calc _ = M ◁ adj.unit ≫ (M ◁ c1 ◁ (λ_ j1).inv ≫ (α_ M c1 (𝟙 x ≫ j1)).inv) ≫
        hm ▷ (𝟙 x ≫ j1) ≫ (ρ_ c0).hom ▷ (𝟙 x ≫ j1) := by
        simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
    _ = (M ◁ adj.unit ≫ (α_ M c1 j1).inv ≫ hm ▷ j1) ≫ (c0 ≫ 𝟙 x) ◁ (λ_ j1).inv ≫
        (ρ_ c0).hom ▷ (𝟙 x ≫ j1) := by
        rw [h1]; simp only [Category.assoc]; rw [reassoc_of% h2]
    _ = _ := by rw [hk']; bicategory
theorem E2_23_0S_core {a b x : C} (M : a ⟶ b) (c0 : a ⟶ x) (j0 : x ⟶ a) (adj : c0 ⊣ j0)
    (j1 : x ⟶ b) (mu : M ⟶ c0 ≫ 𝟙 x ≫ j1) (cm : j0 ≫ M ⟶ 𝟙 x ≫ j1)
    (hk : (λ_ M).inv ≫ adj.unit ▷ M ≫ (α_ c0 j0 M).hom ≫ c0 ◁ cm = mu) :
    (adj.unit ≫ c0 ◁ (λ_ j0).inv) ▷ M ≫ (α_ c0 (𝟙 x ≫ j0) M).hom ≫
      c0 ◁ ((α_ (𝟙 x) j0 M).hom ≫ 𝟙 x ◁ (cm ≫ (λ_ j1).hom)) = (λ_ M).hom ≫ mu := by
  have h1 : (λ_ (j0 ≫ M)).inv ≫ 𝟙 x ◁ cm = cm ≫ (λ_ (𝟙 x ≫ j1)).inv :=
    (leftUnitor_inv_naturality cm).symm
  calc _ = (adj.unit ▷ M ≫ (α_ c0 j0 M).hom) ≫
        c0 ◁ ((λ_ (j0 ≫ M)).inv ≫ 𝟙 x ◁ cm ≫ 𝟙 x ◁ (λ_ j1).hom) := by bicategory
    _ = (adj.unit ▷ M ≫ (α_ c0 j0 M).hom) ≫
        c0 ◁ (cm ≫ ((λ_ (𝟙 x ≫ j1)).inv ≫ 𝟙 x ◁ (λ_ j1).hom)) := by
        rw [← Category.assoc ((λ_ (j0 ≫ M)).inv), h1]; simp only [Category.assoc]
    _ = adj.unit ▷ M ≫ (α_ c0 j0 M).hom ≫ c0 ◁ cm := by bicategory
    _ = _ := by rw [← hk, Iso.hom_inv_id_assoc]
end Mates


/-- `restrictPaste` is cartesian (existence by `wrapF_vcomp_rp`, uniqueness by
`wrapF_vcomp_unique`). -/
theorem E2_23_cart_rp {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} (N : ob C ⟶ ob D)
    (cf : Companion f) (cg : Conjoint g) : IsCartesian (restrictPaste cf N cg) := by
  intro A' B' f' g' K φ
  refine ⟨wrapF cf cg φ, wrapF_vcomp_rp cf cg φ, fun ψ hψ => ?_⟩
  subst hψ
  exact (wrapF_vcomp_unique cf cg ψ).symm

/-- A cell is cartesian iff its image under `cellEquiv₁` is invertible. -/
theorem E2_23_cart_iff {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B}
    {N : ob C ⟶ ob D} (cf : Companion f) (cg : Conjoint g) (θ' : Cell f g M N) :
    IsCartesian θ' ↔ IsIso (cellEquiv₁ cf cg θ') := by
  have h := (cellEquiv₁ cf cg).left_inv θ'
  have h' : HEq (vcomp (globular.symm (cellEquiv₁ cf cg θ') : Cell (𝟙 A) (𝟙 B) _ _)
      (restrictPaste cf N cg)) θ' := by
    refine (heq_reframe (Category.id_comp f) (Category.id_comp g) _).symm.trans ?_
    exact heq_of_eq h
  have hψ : vcomp (globular.symm (cellEquiv₁ cf cg θ') : Cell (𝟙 A) (𝟙 B) _ _)
      (restrictPaste cf N cg) =
      reframe (Category.id_comp f).symm (Category.id_comp g).symm θ' :=
    eq_of_heq (h'.trans (heq_reframe _ _ _).symm)
  have := isCartesian_iff_isIso_globular (E2_23_cart_rp N cf cg) θ' _ hψ
  rwa [Equiv.apply_symm_apply] at this

/-- Isomorphisms in `M Simp N` are the componentwise isomorphisms. -/
theorem E2_23_simplex_isIso_iff {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁}
    {X Y : Simplex M N} (f : X ⟶ Y) :
    IsIso f ↔ IsIso f.α00 ∧ IsIso f.α01 ∧ IsIso f.α10 ∧ IsIso f.α11 := by
  constructor
  · rintro ⟨g, hfg, hgf⟩
    exact ⟨⟨⟨g.α00, congrArg SimplexHom.α00 hfg, congrArg SimplexHom.α00 hgf⟩⟩,
      ⟨⟨g.α01, congrArg SimplexHom.α01 hfg, congrArg SimplexHom.α01 hgf⟩⟩,
      ⟨⟨g.α10, congrArg SimplexHom.α10 hfg, congrArg SimplexHom.α10 hgf⟩⟩,
      ⟨⟨g.α11, congrArg SimplexHom.α11 hfg, congrArg SimplexHom.α11 hgf⟩⟩⟩
  · rintro ⟨h00, h01, h10, h11⟩
    let g : Y ⟶ X :=
      { α00 := inv f.α00
        α01 := inv f.α01
        α10 := inv f.α10
        α11 := inv f.α11
        comm_S0 := by
          have h := f.comm_S0
          calc (M ◁ inv f.α10) ≫ globular X.cellS0
              = (M ◁ inv f.α10) ≫ (globular X.cellS0 ≫ f.α00) ≫ inv f.α00 := by simp
            _ = _ := by
              rw [← h]; simp only [Category.assoc]
              rw [← Bicategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id, Bicategory.whiskerLeft_id,
                Category.id_comp]
        comm_S1 := by
          have h := f.comm_S1
          calc (M ◁ inv f.α11) ≫ globular X.cellS1
              = (M ◁ inv f.α11) ≫ (globular X.cellS1 ≫ f.α01) ≫ inv f.α01 := by simp
            _ = _ := by
              rw [← h]; simp only [Category.assoc]
              rw [← Bicategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id, Bicategory.whiskerLeft_id,
                Category.id_comp]
        comm_0S := by
          have h := f.comm_0S
          calc (inv f.α00 ▷ N) ≫ globular X.cell0S
              = (inv f.α00 ▷ N) ≫ (globular X.cell0S ≫ f.α01) ≫ inv f.α01 := by simp
            _ = _ := by
              rw [← h]; simp only [Category.assoc]
              rw [← Bicategory.comp_whiskerRight_assoc, IsIso.inv_hom_id, Bicategory.id_whiskerRight,
                Category.id_comp]
        comm_1S := by
          have h := f.comm_1S
          calc (inv f.α10 ▷ N) ≫ globular X.cell1S
              = (inv f.α10 ▷ N) ≫ (globular X.cell1S ≫ f.α11) ≫ inv f.α11 := by simp
            _ = _ := by
              rw [← h]; simp only [Category.assoc]
              rw [← Bicategory.comp_whiskerRight_assoc, IsIso.inv_hom_id, Bicategory.id_whiskerRight,
                Category.id_comp] }
    refine ⟨⟨g, ?_, ?_⟩⟩
    · apply SimplexHom.ext <;> simp [g, CategoryStruct.comp, SimplexHom.comp, CategoryStruct.id,
        SimplexHom.id]
    · apply SimplexHom.ext <;> simp [g, CategoryStruct.comp, SimplexHom.comp, CategoryStruct.id,
        SimplexHom.id]


/-- The morphism `u_M : 1_M ⟶ M Res M (U_M̃)` in `M Simp M` (paper 2.23); components (16). -/
noncomputable def E2_23_u (hz : HasLocalInitial.{w} V H) (cM : ChosenCollage M) :
    unitSimplex hz M ⟶ (simplexRes cM cM).obj (𝟙 (ob cM.X)) where
  α00 := cM.E2_23_eta0
  α01 := cM.E2_23_mu
  α10 := cM.E2_23_bang' hz
  α11 := cM.E2_23_eta1
  comm_S0 := by
    have := hz.2.1 A B A M
    exact E2_23_initExt hz (Bicategory.precomp (ob A) M) _ _
  comm_S1 := by
    have hk : (ρ_ M).inv ≫ M ◁ adjUnit cM.c1 cM.j1 ≫ (α_ M cM.c1.hat cM.j1.check).inv ≫
        (cellHat cM.c0 cM.c1 cM.j1 cM.μ) ▷ cM.j1.check =
        cM.E2_23_mu ≫ (α_ cM.c0.hat (𝟙 (ob cM.X)) cM.j1.check).inv := by
      have := (companionAdjConjoint cM.c1 cM.j1).homEquiv₂.right_inv
        (cM.E2_23_mu ≫ (α_ cM.c0.hat (𝟙 (ob cM.X)) cM.j1.check).inv)
      simpa [cellHat, cellEquiv₂, ChosenCollage.E2_23_mu, cellEquiv₁, Adjunction.homEquiv₂_apply,
        Adjunction.homEquiv₂_symm_apply, companionAdjConjoint] using this
    have h := E2_23_S1_core M cM.c1.hat cM.j1.check (companionAdjConjoint cM.c1 cM.j1)
      cM.c0.hat cM.E2_23_mu (cellHat cM.c0 cM.c1 cM.j1 cM.μ) hk
    show _ ≫ globular (globular.symm _) = globular (globular.symm _) ≫ _
    erw [globular.apply_symm_apply, globular.apply_symm_apply]
    rw [ChosenCollage.E2_23_eta1, E2_23_cellEquiv_hU]
    exact h
  comm_0S := by
    have hk : (λ_ M).inv ≫ (adjUnit cM.c0 cM.j0) ▷ M ≫ (α_ cM.c0.hat cM.j0.check M).hom ≫
        cM.c0.hat ◁ (cellCheck cM.c0 cM.j0 cM.j1 cM.μ) = cM.E2_23_mu := by
      have := (companionAdjConjoint cM.c0 cM.j0).homEquiv₁.left_inv cM.E2_23_mu
      simpa [cellCheck, cellEquiv₃, ChosenCollage.E2_23_mu, cellEquiv₁, Adjunction.homEquiv₁_apply,
        Adjunction.homEquiv₁_symm_apply, companionAdjConjoint] using this
    have h := E2_23_0S_core M cM.c0.hat cM.j0.check (companionAdjConjoint cM.c0 cM.j0)
      cM.j1.check cM.E2_23_mu (cellCheck cM.c0 cM.j0 cM.j1 cM.μ) hk
    show _ ≫ globular (globular.symm _) = globular (globular.symm _) ≫ _
    erw [globular.apply_symm_apply, globular.apply_symm_apply]
    rw [ChosenCollage.E2_23_eta0, E2_23_cellEquiv_hU]
    exact h
  comm_1S := by
    have := hz.2.2 B A B M
    exact E2_23_initExt hz (Bicategory.postcomp (ob B) M) _ _

/-- **Proposition 2.23** (lines 1027-1143).  With local initial objects and the collage `cM`
of `M`, the following are equivalent:
1. `u_M` is an isomorphism in `M Simp M`;
2. the four cells (15) `U_{i_A}`, `μ`, `0 ⇒ U` (over `(i_B,i_A)`), `U_{i_B}` are cartesian;
3. the four 2-cells (16) are isomorphisms in the horizontal bicategory. -/
theorem E2_23_tfae (hz : HasLocalInitial.{w} V H) (cM : ChosenCollage M) :
    List.TFAE
      [ IsIso (E2_23_u hz cM),
        IsCartesian (hU cM.i0) ∧ IsCartesian cM.μ ∧ IsCartesian (cM.E2_23_zcell hz) ∧
          IsCartesian (hU cM.i1),
        IsIso cM.E2_23_eta0 ∧ IsIso cM.E2_23_mu ∧ IsIso (cM.E2_23_bang' hz) ∧
          IsIso cM.E2_23_eta1 ] := by
  have h1 : IsIso (E2_23_u hz cM) ↔ IsIso cM.E2_23_eta0 ∧ IsIso cM.E2_23_mu ∧
      IsIso (cM.E2_23_bang' hz) ∧ IsIso cM.E2_23_eta1 :=
    E2_23_simplex_isIso_iff (E2_23_u hz cM)
  have h2 : (IsCartesian (hU cM.i0) ∧ IsCartesian cM.μ ∧ IsCartesian (cM.E2_23_zcell hz) ∧
      IsCartesian (hU cM.i1)) ↔ IsIso cM.E2_23_eta0 ∧ IsIso cM.E2_23_mu ∧
      IsIso (cM.E2_23_bang' hz) ∧ IsIso cM.E2_23_eta1 := by
    have hz' : IsCartesian (cM.E2_23_zcell hz) ↔ IsIso (cM.E2_23_bang' hz) := by
      refine (E2_23_cart_iff cM.c1 cM.j0 _).trans ?_
      rw [ChosenCollage.E2_23_zcell, Equiv.apply_symm_apply]
      exact Iff.rfl
    exact and_congr (E2_23_cart_iff cM.c0 cM.j0 _) (and_congr (E2_23_cart_iff cM.c0 cM.j1 _)
      (and_congr hz' (E2_23_cart_iff cM.c1 cM.j1 _)))
  tfae_have 1 ↔ 3 := h1
  tfae_have 2 ↔ 3 := h2
  tfae_finish

end AlgDB.Double
