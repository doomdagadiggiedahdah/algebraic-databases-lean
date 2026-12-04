import AlgDB.Paper.P2_30_paper

/-!
# Remark 2.32: the universal property of the collage `M̃` unpacked

Remark 2.32. For convenience, the universal property of M̃ as a lax limit of M is broken into parts. Assume 𝔻 has extensive collages. Given P_A : X ⇸ A, P_B : X ⇸ B and a 2-cell π : P_A ⊙ M → P_B, there is a proarrow P : X ⇸ M̃, unique up to isomorphism by the 2-dimensional part of the universal property of Proposition 2.30, such that π ≅ P ⊙ μ̌. Cartesian 2-cells exist, since P_A ≅ P ⊙ ǐ_A and P_B ≅ P ⊙ ǐ_B, and they satisfy an equation (where μ is also cartesian), (20): [cart_A ; μ = π ; cart_B, as pasting diagrams over X, A, B, M̃]. The 2-dimensional part says that, given α_A : p_A → q_A and α_B : p_B → q_B with α_B ∘ p = q ∘ α_A, there is a unique α : P → Q making the evident diagrams commute. The universal property for the lax colimit is dual.

(`ref/paper.txt` lines 1675-1751.)

## Encoding (symbols)
* 𝔻 = `(V, H)` with `hE : HasExtensiveCollages V H`; `M : A₀ ⇸ A₁`, `cM : ChosenCollage M`
  (as in `P2_30`); `M̃ = cM.X`, `i_A = cM.i0`, `i_B = cM.i1`, `ǐ_A = cM.j0.check`,
  `ǐ_B = cM.j1.check`, `μ = cM.μ`, `μ̌ = cM.resR : ǐ_A ⊙ M ⇒ ǐ_B`.
* Composition is diagrammatic: `P_A ⊙ M` is `PA ≫ M`; `P ⊙ ǐ_A` is `P ≫ cM.j0.check`.
* `P_A, P_B, π` are a lax cone `(PA, PB, π)` over `M` with vertex `X` in `H(𝔻)`
  (`AlgDB.LaxCone (ob X) M`).
* The isomorphism π ≅ P ⊙ μ̌ (via P_A ≅ P ⊙ ǐ_A, P_B ≅ P ⊙ ǐ_B) is `R2_32_IsRep`.
* (20) = `R2_32_Eq20`: cartesian cells `cart_A : P_A ⇒ P` over `(1_X, i_A)`, `cart_B` over
  `(1_X, i_B)`; `cart_A ⊙ μ = π ; cart_B` (up to the unitor `ρ_P` and frame reassociation).
* The compatibility equation for α_A and α_B (written α_B ∘ p = q ∘ α_A) is the lax-cone morphism square (`AlgDB.LaxCone.Hom.comm`).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- The equation π ≅ P ⊙ μ̌ is witnessed by the isomorphisms `φA : P_A ≅ P ⊙ ǐ_A`, `φB : P_B ≅ P ⊙ ǐ_B` that intertwine
`π` with `P ⊙ μ̌` (a lax-cone isomorphism `(PA, PB, π) ≅ (P ⊙ ǐ_A, P ⊙ ǐ_B, P ⊙ μ̌)`). Paper l.1678-1680. -/
def R2_32_IsRep {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) {X : V}
    (C : AlgDB.LaxCone (ob X) M) (P : ob X ⟶ ob cM.X)
    (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check) : Prop :=
  (φA.hom ▷ M) ≫ (α_ P cM.j0.check M).hom ≫ P ◁ cM.resR = C.π ≫ φB.hom

/-- Equation (20) (paper l.1682-1692): for cartesian `cart_A` over `(1_X, i_A)` and `cart_B` over
`(1_X, i_B)`, the pasting `cart_A ⊙ μ` (post-composed with `ρ_P`) equals `π ; cart_B`. -/
def R2_32_Eq20 {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) {X : V}
    (C : AlgDB.LaxCone (ob X) M) (P : ob X ⟶ ob cM.X)
    (cartA : Cell (𝟙 X) cM.i0 C.PA P) (cartB : Cell (𝟙 X) cM.i1 C.PB P) : Prop :=
  reframe (Category.id_comp (𝟙 X)) (Category.comp_id cM.i1)
      (vcomp (hcomp cartA cM.μ) (globular.symm (ρ_ P).hom)) =
    reframe (Category.id_comp (𝟙 X)) (Category.id_comp cM.i1)
      (vcomp (globular.symm C.π) cartB)

/-! ### Prop 2.30 (lax-limit half) from extensive collages alone -/

/-- (helper, pure category theory) a functor which is a retract (up to natural isomorphism) of an
equivalence is an equivalence. -/
theorem R2_32_retract_equiv {A A' B B' : Type*} [Category A] [Category A'] [Category B]
    [Category B'] (F : A ⥤ B) (G : A' ⥤ B') [G.IsEquivalence] (i : A ⥤ A') (p : A' ⥤ A)
    (j : B ⥤ B') (q : B' ⥤ B) (e1 : i ⋙ p ≅ 𝟭 A) (e2 : j ⋙ q ≅ 𝟭 B) (e3 : i ⋙ G ≅ F ⋙ j)
    (e4 : p ⋙ F ≅ G ⋙ q) : F.IsEquivalence := by
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro a b f g h
    have hi : i.map f = i.map g := by
      apply G.map_injective
      have h1 := (NatIso.naturality_2 e3 f).symm
      have h2 := (NatIso.naturality_2 e3 g).symm
      simp only [Functor.comp_map] at h1 h2
      rw [h1, h2, h]
    have h1 := (NatIso.naturality_1 e1 f).symm
    have h2 := (NatIso.naturality_1 e1 g).symm
    simp only [Functor.comp_map, Functor.id_map] at h1 h2
    rw [h1, h2, hi]
  · intro a b
    let θ : ∀ a, F.obj a ≅ F.obj a := fun a =>
      F.mapIso (e1.app a).symm ≪≫ e4.app (i.obj a) ≪≫ q.mapIso (e3.app a) ≪≫ e2.app (F.obj a)
    have key : ∀ f : F.obj a ⟶ F.obj b, ∃ k, F.map k = (θ a).hom ≫ f ≫ (θ b).inv := by
      intro f
      let g := e3.hom.app a ≫ j.map f ≫ e3.inv.app b
      refine ⟨e1.inv.app a ≫ p.map (G.preimage g) ≫ e1.hom.app b, ?_⟩
      have h4 := (NatIso.naturality_2 e4 (G.preimage g)).symm
      simp only [Functor.comp_map, Functor.map_preimage] at h4
      have h2 := (NatIso.naturality_2 e2 f).symm
      simp only [Functor.comp_map, Functor.id_map] at h2
      simp only [Functor.map_comp, h4, g, h2, θ]
      simp
    intro f
    obtain ⟨k, hk⟩ := key ((θ a).inv ≫ f ≫ (θ b).hom)
    exact ⟨k, by rw [hk]; simp⟩
  · intro b
    exact ⟨p.obj (G.objPreimage (j.obj b)),
      ⟨e4.app _ ≪≫ q.mapIso (G.objObjPreimageIso (j.obj b)) ≪≫ e2.app b⟩⟩

section cones
variable {B : Type*} [Bicategory B] {a b x : B} {M : a ⟶ b}

@[simp] theorem R2_32_cone_comp_αA {C D E : AlgDB.LaxCone x M} (f : C ⟶ D) (g : D ⟶ E) :
    (f ≫ g).αA = f.αA ≫ g.αA := rfl
@[simp] theorem R2_32_cone_comp_αB {C D E : AlgDB.LaxCone x M} (f : C ⟶ D) (g : D ⟶ E) :
    (f ≫ g).αB = f.αB ≫ g.αB := rfl
@[simp] theorem R2_32_cone_id_αA (C : AlgDB.LaxCone x M) : (𝟙 C : C ⟶ C).αA = 𝟙 _ := rfl
@[simp] theorem R2_32_cone_id_αB (C : AlgDB.LaxCone x M) : (𝟙 C : C ⟶ C).αB = 𝟙 _ := rfl

/-- (helper) a lax-cone isomorphism from component isomorphisms. -/
@[simps]
def R2_32_coneIso {C D : AlgDB.LaxCone x M} (eA : C.PA ≅ D.PA) (eB : C.PB ≅ D.PB)
    (h : C.π ≫ eB.hom = eA.hom ▷ M ≫ D.π) : C ≅ D where
  hom := ⟨eA.hom, eB.hom, h⟩
  inv := ⟨eA.inv, eB.inv, by
    have : D.π = eA.inv ▷ M ≫ C.π ≫ eB.hom := by
      rw [h, ← Category.assoc, ← comp_whiskerRight]; simp
    rw [this]; simp⟩
  hom_inv_id := AlgDB.LaxCone.Hom.ext eA.hom_inv_id eB.hom_inv_id
  inv_hom_id := AlgDB.LaxCone.Hom.ext eA.inv_hom_id eB.inv_hom_id

/-- (helper) `K.whisker (g ≫ P) ≅ (K.whisker P).whisker g`. -/
def R2_32_whiskerComp {y z : B} (K : AlgDB.LaxCone x M) (g : z ⟶ y) (P : y ⟶ x) :
    K.whisker (g ≫ P) ≅ (K.whisker P).whisker g :=
  R2_32_coneIso (α_ g P K.PA) (α_ g P K.PB) (by
    simp only [AlgDB.LaxCone.whisker]
    bicategory)

/-- (helper) precomposing lax cones with `g : z ⟶ y`. -/
@[simps]
def R2_32_W {y z : B} (g : z ⟶ y) : AlgDB.LaxCone y M ⥤ AlgDB.LaxCone z M where
  obj C := C.whisker g
  map f := ⟨g ◁ f.αA, g ◁ f.αB, by
    simp only [AlgDB.LaxCone.whisker, Category.assoc, ← whiskerLeft_comp, f.comm]
    simp⟩
  map_id _ := AlgDB.LaxCone.Hom.ext (whiskerLeft_id _ _) (whiskerLeft_id _ _)
  map_comp _ _ := AlgDB.LaxCone.Hom.ext (whiskerLeft_comp _ _ _) (whiskerLeft_comp _ _ _)

end cones


section concrete
variable {A₀ A₁ Y₀ Y₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob Y₀ ⟶ ob Y₁}

@[simp] theorem R2_32_simp_comp_α00 {X Y Z : Simplex N M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).α00 = f.α00 ≫ g.α00 := rfl
@[simp] theorem R2_32_simp_comp_α01 {X Y Z : Simplex N M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).α01 = f.α01 ≫ g.α01 := rfl

/-- (helper) the simplex `î_{Y_j} ⊙ C_k` attached to a lax cone `C` from `Ñ` to `M`
(so that `N Res M = whiskerFunctor ⋙ R2_32_T`). -/
noncomputable def R2_32_T (cN : ChosenCollage N) :
    AlgDB.LaxCone (ob cN.X) M ⥤ Simplex N M where
  obj C :=
    { X00 := cN.c0.hat ≫ C.PA
      X01 := cN.c0.hat ≫ C.PB
      X10 := cN.c1.hat ≫ C.PA
      X11 := cN.c1.hat ≫ C.PB
      cellS0 := globular.symm ((α_ N cN.c1.hat _).inv ≫ (cN.resL ▷ C.PA))
      cellS1 := globular.symm ((α_ N cN.c1.hat _).inv ≫ (cN.resL ▷ C.PB))
      cell0S := globular.symm ((α_ cN.c0.hat _ M).hom ≫ cN.c0.hat ◁ C.π)
      cell1S := globular.symm ((α_ cN.c1.hat _ M).hom ≫ cN.c1.hat ◁ C.π)
      eq := by
        have := E2_22_eq_aux N cN.c1.hat cN.c0.hat cN.resL C.PA M C.PB C.π
        simp only [Equiv.apply_symm_apply]
        exact this }
  map {C D} f :=
    { α00 := cN.c0.hat ◁ f.αA
      α01 := cN.c0.hat ◁ f.αB
      α10 := cN.c1.hat ◁ f.αA
      α11 := cN.c1.hat ◁ f.αB
      comm_S0 := by
        dsimp only
        simp only [Equiv.apply_symm_apply]
        exact E2_22_resL_nat N cN.c1.hat cN.c0.hat cN.resL f.αA
      comm_S1 := by
        dsimp only
        simp only [Equiv.apply_symm_apply]
        exact E2_22_resL_nat N cN.c1.hat cN.c0.hat cN.resL f.αB
      comm_0S := by
        dsimp only
        simp only [Equiv.apply_symm_apply]
        rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, ← f.comm,
          whiskerLeft_comp, Category.assoc]
      comm_1S := by
        dsimp only
        simp only [Equiv.apply_symm_apply]
        rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, ← f.comm,
          whiskerLeft_comp, Category.assoc] }
  map_id _ := by apply SimplexHom.ext <;> exact whiskerLeft_id _ _
  map_comp _ _ := by apply SimplexHom.ext <;> exact whiskerLeft_comp _ _ _

/-- (helper) row `0` of a simplex is a lax cone from `Y₀` to `M`. -/
@[simps]
def R2_32_R0 : Simplex N M ⥤ AlgDB.LaxCone (ob Y₀) M where
  obj S := ⟨S.X00, S.X01, globular S.cell0S⟩
  map f := ⟨f.α00, f.α01, f.comm_0S.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl




section gen
variable {B : Type*} [Bicategory B]

theorem R2_32_eta_nat {y n x : B} (c : y ⟶ n) (j : n ⟶ y) (e : c ≫ j ⟶ 𝟙 y) {P Q : y ⟶ x}
    (g : P ⟶ Q) :
    c ◁ j ◁ g ≫ (α_ c j Q).inv ≫ e ▷ Q ≫ (λ_ Q).hom =
      ((α_ c j P).inv ≫ e ▷ P ≫ (λ_ P).hom) ≫ g := by
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

theorem R2_32_eta_comm {y n a b : B} {M : a ⟶ b} (c : y ⟶ n) (j : n ⟶ y) (e : c ≫ j ⟶ 𝟙 y)
    (PA : y ⟶ a) (PB : y ⟶ b) (π : PA ≫ M ⟶ PB) :
    ((α_ c (j ≫ PA) M).hom ≫ c ◁ ((α_ j PA M).hom ≫ j ◁ π)) ≫
        ((α_ c j PB).inv ≫ e ▷ PB ≫ (λ_ PB).hom) =
      ((α_ c j PA).inv ≫ e ▷ PA ≫ (λ_ PA).hom) ▷ M ≫ π := by
  have h1 := R2_32_eta_nat c j e π
  calc _ = ((α_ c (j ≫ PA) M).hom ≫ c ◁ (α_ j PA M).hom) ≫
        (c ◁ j ◁ π ≫ (α_ c j PB).inv ≫ e ▷ PB ≫ (λ_ PB).hom) := by
          simp only [whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [h1]
      simp only [comp_whiskerRight, Category.assoc]
      bicategory

end gen

theorem R2_32_RT_π (cN : ChosenCollage N) (C : AlgDB.LaxCone (ob cN.X) M) :
    (R2_32_R0.obj ((R2_32_T cN).obj C)).π = (α_ cN.c0.hat C.PA M).hom ≫ cN.c0.hat ◁ C.π := by
  simp [R2_32_R0, R2_32_T]

/-- (helper) `e2`: row `0` of `T (C.whisker ǐ₀)` is `î₀ ⊙ ǐ₀ ⊙ C ≅ C` (unit `η` invertible). -/
noncomputable def R2_32_e2 (cN : ChosenCollage N) [IsIso (adjUnit cN.c0 cN.j0)] :
    (R2_32_W (M := M) cN.j0.check ⋙ R2_32_T cN) ⋙ R2_32_R0 ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun C => R2_32_coneIso
      ((α_ cN.c0.hat cN.j0.check C.PA).symm ≪≫
        whiskerRightIso (asIso (adjUnit cN.c0 cN.j0)).symm C.PA ≪≫ λ_ C.PA)
      ((α_ cN.c0.hat cN.j0.check C.PB).symm ≪≫
        whiskerRightIso (asIso (adjUnit cN.c0 cN.j0)).symm C.PB ≪≫ λ_ C.PB)
      ((congrArg (· ≫ _) (R2_32_RT_π cN _)).trans
        (R2_32_eta_comm cN.c0.hat cN.j0.check _ C.PA C.PB C.π)))
    (fun f => AlgDB.LaxCone.Hom.ext
      (R2_32_eta_nat cN.c0.hat cN.j0.check _ f.αA)
      (R2_32_eta_nat cN.c0.hat cN.j0.check _ f.αB))

/-- (helper) `e1`: `î₀ ⊙ ǐ₀ ⊙ P ≅ P`. -/
noncomputable def R2_32_e1 (cN : ChosenCollage N) [IsIso (adjUnit cN.c0 cN.j0)] (Z : H) :
    Bicategory.precomp Z cN.j0.check ⋙ Bicategory.precomp Z cN.c0.hat ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun P => (α_ cN.c0.hat cN.j0.check P).symm ≪≫
        whiskerRightIso (asIso (adjUnit cN.c0 cN.j0)).symm P ≪≫ λ_ P)
    (fun f => R2_32_eta_nat cN.c0.hat cN.j0.check _ f)

/-- (helper) `e3'`: `K.whisker (ǐ₀ ⊙ P) ≅ (K.whisker P).whisker ǐ₀`, naturally. -/
noncomputable def R2_32_e3' {x : H} (K : AlgDB.LaxCone x M) {y n : H} (g : n ⟶ y) :
    Bicategory.precomp x g ⋙ K.whiskerFunctor n ≅ K.whiskerFunctor y ⋙ R2_32_W g :=
  NatIso.ofComponents (fun P => R2_32_whiskerComp K g P)
    (fun _ => AlgDB.LaxCone.Hom.ext
      (associator_naturality_middle _ _ _) (associator_naturality_middle _ _ _))


/-- (helper) `W_{î₀} ≅ T ⋙ R0` (identity components). -/
noncomputable def R2_32_WR (cN : ChosenCollage N) :
    R2_32_W (M := M) cN.c0.hat ≅ R2_32_T cN ⋙ R2_32_R0 :=
  NatIso.ofComponents
    (fun C => R2_32_coneIso (Iso.refl _) (Iso.refl _) (by
      exact (Category.comp_id _).trans (((R2_32_RT_π cN C).symm.trans
        (Category.id_comp _).symm).trans (congrArg (· ≫ _) (id_whiskerRight _ _).symm))))
    (fun f => AlgDB.LaxCone.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

end concrete

/-- **Prop 2.30 (right half) without local finite colimits**: under extensive collages alone,
`(ǐ_A, ǐ_B, μ̌)` exhibits `M̃` as a lax limit of `M` at every object `Y` of `𝔻`.  Proof: `Y` is a
retract of the collage `Ỹ` of `U_Y` (via `î₀ ⊙ ǐ₀ ≅ U_Y`, condition 2), and the functor is a retract
of the equivalence `U_Y Res M` (condition 3). -/
theorem R2_32_right_equiv (hE : HasExtensiveCollages V H) {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}
    (cM : ChosenCollage M) (Y : V) :
    ((P2_30_cone cM).whiskerFunctor (ob Y)).IsEquivalence := by
  obtain ⟨X', i0, i1, μ, hμ⟩ := hE.hasCollages (𝟙 (ob Y))
  obtain ⟨c0⟩ := companion_of_equipment hE.isEquipment i0
  obtain ⟨c1⟩ := companion_of_equipment hE.isEquipment i1
  obtain ⟨j0⟩ := conjoint_of_equipment hE.isEquipment i0
  obtain ⟨j1⟩ := conjoint_of_equipment hE.isEquipment i1
  let cN : ChosenCollage (𝟙 (ob Y)) := ⟨X', i0, i1, μ, hμ, c0, c1, j0, j1⟩
  have : ((P2_30_cone cM).whiskerFunctor (ob cN.X) ⋙ R2_32_T cN).IsEquivalence :=
    hE.res_equiv _ M cN cM
  have : IsIso (adjUnit cN.c0 cN.j0) :=
    (E2_25_units hE.hasLocalInitial cN (hE.cond223 _ cN)).1
  exact R2_32_retract_equiv _ ((P2_30_cone cM).whiskerFunctor (ob cN.X) ⋙ R2_32_T cN)
    (Bicategory.precomp _ cN.j0.check) (Bicategory.precomp _ cN.c0.hat)
    (R2_32_W cN.j0.check ⋙ R2_32_T cN) R2_32_R0 (R2_32_e1 cN _) (R2_32_e2 cN)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (R2_32_e3' _ _) _ ≪≫
      Functor.associator _ _ _)
    (R2_32_e3' _ _ ≪≫ Functor.isoWhiskerLeft _ (R2_32_WR cN) ≪≫ (Functor.associator _ _ _).symm)


/-- **Remark 2.32, cartesianness of μ** (paper l.1685): under extensive collages the
universal cell `μ` of a (chosen) collage is cartesian. -/
theorem R2_32_mu_cartesian (hE : HasExtensiveCollages V H) {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}
    (cM : ChosenCollage M) : IsCartesian cM.μ := by
  have h := (E2_23_tfae hE.hasLocalInitial cM).out 1 2
  intro A' B' f' g' K φ
  exact (h.1 (hE.cond223 M cM)).2.1 f' g' K φ


theorem R2_32_aux {B : Type*} [Bicategory B] {a b x : B} {M : a ⟶ b} {PA PA' : x ⟶ a}
    {PB PB' : x ⟶ b} (πC : PA ≫ M ⟶ PB) (W : PA' ≫ M ⟶ PB') (φA : PA ≅ PA') (φB : PB ≅ PB')
    (h : πC ≫ φB.hom = φA.hom ▷ M ≫ W) : W ≫ φB.inv = φA.inv ▷ M ≫ πC := by
  have : W = φA.inv ▷ M ≫ πC ≫ φB.hom := by
    rw [h, ← Category.assoc, ← comp_whiskerRight]; simp
  rw [this]; simp

/-- (helper) a represented cone is isomorphic to the whiskering of the universal cone by `P`. -/
noncomputable def R2_32_repIso {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) {X : V}
    (C : AlgDB.LaxCone (ob X) M) (P : ob X ⟶ ob cM.X)
    (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check)
    (h : R2_32_IsRep cM C P φA φB) :
    C ≅ ((P2_30_cone cM).whiskerFunctor (ob X)).obj P where
  hom := ⟨φA.hom, φB.hom, h.symm⟩
  inv := ⟨φA.inv, φB.inv, by
    have h' : C.π ≫ φB.hom = φA.hom ▷ M ≫ ((P2_30_cone cM).whisker P).π := h.symm
    change ((P2_30_cone cM).whisker P).π ≫ φB.inv = φA.inv ▷ M ≫ C.π
    exact R2_32_aux _ _ φA φB h'⟩
  hom_inv_id := AlgDB.LaxCone.Hom.ext φA.hom_inv_id φB.hom_inv_id
  inv_hom_id := AlgDB.LaxCone.Hom.ext φA.inv_hom_id φB.inv_hom_id

/-- **R2.32, 2-dimensional part, conditional on local finite colimits `hF`**, the presupposition
(paper l.1678-1679: the 2-dimensional part of the universal property of Proposition 2.30 gives this). Same statement as `R2_32_two_dim` plus `hF` after `hE`. -/
theorem R2_32_two_dim_of_hF (hE : HasExtensiveCollages V H) (hF : HasLocalFiniteColimits.{w} V H)
    {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}
    (cM : ChosenCollage M) {X : V} (C D : AlgDB.LaxCone (ob X) M)
    (P Q : ob X ⟶ ob cM.X)
    (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check)
    (ψA : D.PA ≅ Q ≫ cM.j0.check) (ψB : D.PB ≅ Q ≫ cM.j1.check)
    (hP : R2_32_IsRep cM C P φA φB) (hQ : R2_32_IsRep cM D Q ψA ψB)
    (α : C ⟶ D) :
    ∃! a : P ⟶ Q, φA.hom ≫ a ▷ cM.j0.check = α.αA ≫ ψA.hom ∧
      φB.hom ≫ a ▷ cM.j1.check = α.αB ≫ ψB.hom := by
  haveI := P2_30_right_equiv hE hF cM X
  set F := (P2_30_cone cM).whiskerFunctor (ob X)
  let eC := R2_32_repIso cM C P φA φB hP
  let eD := R2_32_repIso cM D Q ψA ψB hQ
  have key : ∀ a : P ⟶ Q, (φA.hom ≫ a ▷ cM.j0.check = α.αA ≫ ψA.hom ∧
      φB.hom ≫ a ▷ cM.j1.check = α.αB ≫ ψB.hom) ↔ F.map a = eC.inv ≫ α ≫ eD.hom := by
    intro a
    rw [@eq_comm _ (F.map a), Iso.inv_comp_eq, AlgDB.LaxCone.Hom.ext_iff]
    exact and_congr eq_comm eq_comm
  refine ⟨F.preimage (eC.inv ≫ α ≫ eD.hom), (key _).2 (F.map_preimage _), ?_⟩
  intro a ha
  exact F.map_injective (((key a).1 ha).trans (F.map_preimage _).symm)

/-- **R2.32, uniqueness, conditional on local finite colimits `hF`**, the presupposition
(paper l.1678-1679: the 2-dimensional part of the universal property of Proposition 2.30 gives this). Same statement as `R2_32_unique` plus `hF` after `hE`. -/
theorem R2_32_unique_of_hF (hE : HasExtensiveCollages V H) (hF : HasLocalFiniteColimits.{w} V H)
    {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}
    (cM : ChosenCollage M) {X : V} (C : AlgDB.LaxCone (ob X) M)
    (P P' : ob X ⟶ ob cM.X)
    (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check)
    (φA' : C.PA ≅ P' ≫ cM.j0.check) (φB' : C.PB ≅ P' ≫ cM.j1.check)
    (h : R2_32_IsRep cM C P φA φB) (h' : R2_32_IsRep cM C P' φA' φB') :
    ∃ ψ : P ≅ P', φA.hom ≫ ψ.hom ▷ cM.j0.check = φA'.hom ∧
      φB.hom ≫ ψ.hom ▷ cM.j1.check = φB'.hom := by
  haveI := P2_30_right_equiv hE hF cM X
  set F := (P2_30_cone cM).whiskerFunctor (ob X)
  let e := R2_32_repIso cM C P φA φB h
  let e' := R2_32_repIso cM C P' φA' φB' h'
  refine ⟨F.preimageIso (e.symm ≪≫ e'), ?_, ?_⟩
  · have := congrArg AlgDB.LaxCone.Hom.αA (show e.hom ≫ F.map (F.preimageIso (e.symm ≪≫ e')).hom
      = e'.hom by simp)
    exact this
  · have := congrArg AlgDB.LaxCone.Hom.αB (show e.hom ≫ F.map (F.preimageIso (e.symm ≪≫ e')).hom
      = e'.hom by simp)
    exact this

/-- **Remark 2.32, uniqueness up to isomorphism** (paper l.1678-1679, "by the 2-dimensional part
of the universal property"): any two `P, P'` representing the same cone are isomorphic by an
isomorphism compatible with the identifications `φA, φB` and `φA', φB'`. -/
theorem R2_32_unique (hE : HasExtensiveCollages V H) {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}
    (cM : ChosenCollage M) {X : V} (C : AlgDB.LaxCone (ob X) M)
    (P P' : ob X ⟶ ob cM.X)
    (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check)
    (φA' : C.PA ≅ P' ≫ cM.j0.check) (φB' : C.PB ≅ P' ≫ cM.j1.check)
    (h : R2_32_IsRep cM C P φA φB) (h' : R2_32_IsRep cM C P' φA' φB') :
    ∃ ψ : P ≅ P', φA.hom ≫ ψ.hom ▷ cM.j0.check = φA'.hom ∧
      φB.hom ≫ ψ.hom ▷ cM.j1.check = φB'.hom := by
  haveI := R2_32_right_equiv hE cM X
  set F := (P2_30_cone cM).whiskerFunctor (ob X)
  let e := R2_32_repIso cM C P φA φB h
  let e' := R2_32_repIso cM C P' φA' φB' h'
  refine ⟨F.preimageIso (e.symm ≪≫ e'), ?_, ?_⟩
  · have := congrArg AlgDB.LaxCone.Hom.αA (show e.hom ≫ F.map (F.preimageIso (e.symm ≪≫ e')).hom
      = e'.hom by simp)
    exact this
  · have := congrArg AlgDB.LaxCone.Hom.αB (show e.hom ≫ F.map (F.preimageIso (e.symm ≪≫ e')).hom
      = e'.hom by simp)
    exact this

/-- **Remark 2.32, 2-dimensional part** (paper l.1693-1696): given represented cones
`C ≅ P ⊙ μ̌`, `D ≅ Q ⊙ μ̌` and `α_A : p_A → q_A`, `α_B : p_B → q_B` with `α_B ∘ p = q ∘ α_A`
(a morphism of lax cones), there is a unique `α : P → Q` making the evident diagrams commute. -/
theorem R2_32_two_dim (hE : HasExtensiveCollages V H) {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}
    (cM : ChosenCollage M) {X : V} (C D : AlgDB.LaxCone (ob X) M)
    (P Q : ob X ⟶ ob cM.X)
    (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check)
    (ψA : D.PA ≅ Q ≫ cM.j0.check) (ψB : D.PB ≅ Q ≫ cM.j1.check)
    (hP : R2_32_IsRep cM C P φA φB) (hQ : R2_32_IsRep cM D Q ψA ψB)
    (α : C ⟶ D) :
    ∃! a : P ⟶ Q, φA.hom ≫ a ▷ cM.j0.check = α.αA ≫ ψA.hom ∧
      φB.hom ≫ a ▷ cM.j1.check = α.αB ≫ ψB.hom := by
  haveI := R2_32_right_equiv hE cM X
  set F := (P2_30_cone cM).whiskerFunctor (ob X)
  let eC := R2_32_repIso cM C P φA φB hP
  let eD := R2_32_repIso cM D Q ψA ψB hQ
  have key : ∀ a : P ⟶ Q, (φA.hom ≫ a ▷ cM.j0.check = α.αA ≫ ψA.hom ∧
      φB.hom ≫ a ▷ cM.j1.check = α.αB ≫ ψB.hom) ↔ F.map a = eC.inv ≫ α ≫ eD.hom := by
    intro a
    rw [@eq_comm _ (F.map a), Iso.inv_comp_eq, AlgDB.LaxCone.Hom.ext_iff]
    exact and_congr eq_comm eq_comm
  refine ⟨F.preimage (eC.inv ≫ α ≫ eD.hom), (key _).2 (F.map_preimage _), ?_⟩
  intro a ha
  exact F.map_injective (((key a).1 ha).trans (F.map_preimage _).symm)

/-- trivial companion of an identity -/
noncomputable def R2_32_triv (X : V) : Companion (𝟙 X) where
  hat := 𝟙 (ob X)
  p₁ := vid (𝟙 (ob X))
  p₂ := vid (𝟙 (ob X))
  vert := by
    rw [hU_id_eq_vid, vid_vcomp']
  horiz := by
    have h : (λ_ (𝟙 (ob X))).hom ≫ (ρ_ (𝟙 (ob X))).inv = 𝟙 _ := by
      rw [unitors_equal]; simp
    rw [h, gsymm_id]
    exact hcomp_vid _ _

theorem R2_32_cart {X Y A : V} {i : A ⟶ Y} (j : Conjoint i) {P : ob X ⟶ ob Y} {K : ob X ⟶ ob A}
    (φ : K ≅ P ≫ j.check) :
    ∃ cart : Cell (𝟙 X) i K P, IsCartesian cart ∧
      cellEquiv₁ (R2_32_triv X) j cart = φ.hom ≫ (λ_ (P ≫ j.check)).inv := by
  refine ⟨(cellEquiv₁ (R2_32_triv X) j).symm (φ.hom ≫ (λ_ (P ≫ j.check)).inv), ?_, ?_⟩
  · rw [E2_23_cart_iff (R2_32_triv X) j, Equiv.apply_symm_apply]
    exact (inferInstance : IsIso (φ.hom ≫ (λ_ (P ≫ j.check)).inv))
  · exact Equiv.apply_symm_apply _ _

/-- the existence of `P`, `φA`, `φB` and `IsRep` (from the equivalence). -/
theorem R2_32_rep_exists (hE : HasExtensiveCollages V H) (hF : HasLocalFiniteColimits.{w} V H)
    {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) {X : V}
    (C : AlgDB.LaxCone (ob X) M) :
    ∃ (P : ob X ⟶ ob cM.X) (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check),
      R2_32_IsRep cM C P φA φB := by
  haveI := P2_30_right_equiv hE hF cM X
  set F := (P2_30_cone cM).whiskerFunctor (ob X)
  let e : F.obj (F.objPreimage C) ≅ C := F.objObjPreimageIso C
  refine ⟨F.objPreimage C, ⟨e.inv.αA, e.hom.αA, ?_, ?_⟩, ⟨e.inv.αB, e.hom.αB, ?_, ?_⟩, ?_⟩
  · exact congrArg AlgDB.LaxCone.Hom.αA e.inv_hom_id
  · exact congrArg AlgDB.LaxCone.Hom.αA e.hom_inv_id
  · exact congrArg AlgDB.LaxCone.Hom.αB e.inv_hom_id
  · exact congrArg AlgDB.LaxCone.Hom.αB e.hom_inv_id
  · exact e.inv.comm.symm


/-- the sandwich normal form -/
noncomputable def R2_32_NF {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {K M : ob A ⟶ ob B} {N N0 : ob C ⟶ ob D}
    (a : K ⟶ M) (θ : Cell f g M N) (b : N ⟶ N0) : Cell (𝟙 A ≫ f ≫ 𝟙 C) (𝟙 B ≫ g ≫ 𝟙 D) K N0 :=
  vcomp (globular.symm a : Cell (𝟙 A) (𝟙 B) K M) (vcomp θ (globular.symm b : Cell (𝟙 C) (𝟙 D) N N0))

theorem R2_32_NF_id {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {M : ob A ⟶ ob B} {N : ob C ⟶ ob D}
    (θ : Cell f g M N) : HEq (R2_32_NF (𝟙 M) θ (𝟙 N)) θ := by
  unfold R2_32_NF
  rw [gsymm_id, gsymm_id]
  exact (rpi_vc HEq.rfl (vcomp_vid_heq θ)).trans (vid_vcomp_heq θ)

theorem R2_32_NF_hcomp {A B E C D F : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {K M : ob A ⟶ ob B} {N N0 : ob C ⟶ ob D} {K' M' : ob B ⟶ ob E} {N' N0' : ob D ⟶ ob F}
    (a : K ⟶ M) (θ : Cell f g M N) (b : N ⟶ N0)
    (a' : K' ⟶ M') (φ : Cell g h M' N') (b' : N' ⟶ N0') :
    HEq (hcomp (R2_32_NF a θ b) (R2_32_NF a' φ b'))
      (R2_32_NF (a ▷ K' ≫ M ◁ a') (hcomp θ φ) (b ▷ N' ≫ N0 ◁ b')) := by
  unfold R2_32_NF
  rw [interchange, interchange]
  have h1 : hcomp (globular.symm a : Cell (𝟙 A) (𝟙 B) K M) (globular.symm a' : Cell (𝟙 B) (𝟙 E) K' M') =
      globular.symm (a ▷ K' ≫ M ◁ a') := by
    apply (globular (V := V) (H := H)).injective
    rw [globular_hcomp]; simp
  have h2 : hcomp (globular.symm b : Cell (𝟙 C) (𝟙 D) N N0) (globular.symm b' : Cell (𝟙 D) (𝟙 F) N' N0') =
      globular.symm (b ▷ N' ≫ N0 ◁ b') := by
    apply (globular (V := V) (H := H)).injective
    rw [globular_hcomp]; simp
  rw [h1, h2]
  

theorem R2_32_NF_congr {A B C D : V} {f f' : A ⟶ C} {g g' : B ⟶ D} {K M : ob A ⟶ ob B} {N N0 : ob C ⟶ ob D}
    (a : K ⟶ M) {θ : Cell f g M N} {θ' : Cell f' g' M N} (b : N ⟶ N0) (h : HEq θ θ')
    (hf : f = f' := by simp) (hg : g = g' := by simp) : HEq (R2_32_NF a θ b) (R2_32_NF a θ' b) := by
  subst hf hg
  rw [eq_of_heq h]

theorem R2_32_NFA {A B E G C D F K : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {k : G ⟶ K} {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {M'' : ob E ⟶ ob G}
    {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F} {N'' : ob F ⟶ ob K}
    (θ : Cell f g M N) (φ : Cell g h M' N') (ψ : Cell h k M'' N'') :
    HEq (hcomp (hcomp θ φ) ψ)
      (R2_32_NF (α_ M M' M'').hom (hcomp θ (hcomp φ ψ)) (α_ N N' N'').inv) := by
  refine (rpi_hcomp_assoc_heq θ φ ψ).trans ?_
  unfold R2_32_NF
  exact vcomp_assoc_heq _ _ _

theorem R2_32_NFA' {A B E G C D F K : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {k : G ⟶ K} {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {M'' : ob E ⟶ ob G}
    {N : ob C ⟶ ob D} {N' : ob D ⟶ ob F} {N'' : ob F ⟶ ob K}
    (θ : Cell f g M N) (φ : Cell g h M' N') (ψ : Cell h k M'' N'') :
    HEq (hcomp θ (hcomp φ ψ))
      (R2_32_NF (α_ M M' M'').inv (hcomp (hcomp θ φ) ψ) (α_ N N' N'').hom) := by
  refine (rpi_hcomp_assoc_inv_heq θ φ ψ).trans ?_
  unfold R2_32_NF
  exact vcomp_assoc_heq _ _ _


theorem R2_32_NF_G {A B : V} {K M N N0 : ob A ⟶ ob B} (a : K ⟶ M) (w : M ⟶ N) (b : N ⟶ N0) :
    HEq (R2_32_NF a (globular.symm w : Cell (𝟙 A) (𝟙 B) M N) b)
      (globular.symm (a ≫ w ≫ b) : Cell (𝟙 A) (𝟙 B) K N0) := by
  unfold R2_32_NF
  exact (rpi_vc HEq.rfl (vcomp_globular_symm_heq w b)).trans (vcomp_globular_symm_heq a (w ≫ b))

theorem R2_32_NF_NF {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {K0 K M : ob A ⟶ ob B}
    {N N0 N1 : ob C ⟶ ob D}
    (a : K0 ⟶ K) (a' : K ⟶ M) (θ : Cell f g M N) (b' : N ⟶ N0) (b : N0 ⟶ N1) :
    HEq (R2_32_NF a (R2_32_NF a' θ b') b) (R2_32_NF (a ≫ a') θ (b' ≫ b)) := by
  unfold R2_32_NF
  refine (rpi_vc HEq.rfl ((vcomp_assoc_heq _ _ _).trans (rpi_vc HEq.rfl
    ((vcomp_assoc_heq _ _ _).trans (rpi_vc HEq.rfl (vcomp_globular_symm_heq b' b)))))).trans ?_
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  exact rpi_vc (vcomp_globular_symm_heq a a') HEq.rfl

theorem R2_32_NF_vG {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {K M : ob A ⟶ ob B}
    {N N0 N1 : ob C ⟶ ob D} (a : K ⟶ M) (θ : Cell f g M N) (b : N ⟶ N0) (c : N0 ⟶ N1) :
    HEq (vcomp (R2_32_NF a θ b) (globular.symm c : Cell (𝟙 C) (𝟙 D) N0 N1)) (R2_32_NF a θ (b ≫ c)) := by
  unfold R2_32_NF
  exact (vcomp_assoc_heq _ _ _).trans (rpi_vc HEq.rfl ((vcomp_assoc_heq _ _ _).trans
    (rpi_vc HEq.rfl (vcomp_globular_symm_heq b c))))

theorem R2_32_NF_Gv {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {K0 K M : ob A ⟶ ob B}
    {N N0 : ob C ⟶ ob D} (c : K0 ⟶ K) (a : K ⟶ M) (θ : Cell f g M N) (b : N ⟶ N0) :
    HEq (vcomp (globular.symm c : Cell (𝟙 A) (𝟙 B) K0 K) (R2_32_NF a θ b)) (R2_32_NF (c ≫ a) θ b) := by
  unfold R2_32_NF
  exact (vcomp_assoc_heq _ _ _).symm.trans (rpi_vc (vcomp_globular_symm_heq c a) HEq.rfl)

theorem R2_32_NF_eq {A B C D : V} {f : A ⟶ C} {g : B ⟶ D} {K M : ob A ⟶ ob B} {N N0 : ob C ⟶ ob D}
    {a a' : K ⟶ M} (θ : Cell f g M N) {b b' : N ⟶ N0} (ha : a = a') (hb : b = b') :
    R2_32_NF a θ b = R2_32_NF a' θ b' := by
  subst ha hb; rfl

theorem R2_32_NF_Gq {A B E F : V} {h : E ⟶ F} {L M L' : ob A ⟶ ob B} {K : ob B ⟶ ob E}
    {N : ob B ⟶ ob F} (s : L ⟶ M) (r : M ⟶ L') (q : Cell (𝟙 B) h K N) :
    HEq (hcomp (globular.symm (s ≫ r) : Cell (𝟙 A) (𝟙 B) L L') q)
      (R2_32_NF (s ▷ K) (hcomp (vid M) q) (r ▷ N)) := by
  unfold R2_32_NF
  rw [← rpi_hcomp_gsymm_vid s K, ← rpi_hcomp_gsymm_vid r N, ← interchange, ← interchange]
  refine rpi_hc ?_ ?_
  · exact ((rpi_vc HEq.rfl (vid_vcomp_heq _)).trans (vcomp_globular_symm_heq s r)).symm
  · exact ((vid_vcomp_heq _).trans (vcomp_vid_heq q)).symm

theorem R2_32_NF_Gq' {A B E F : V} {h : E ⟶ F} {L M L' : ob A ⟶ ob B} {K : ob B ⟶ ob E}
    {N : ob B ⟶ ob F} (w : L ⟶ L') (u : L' ≅ M) (q : Cell (𝟙 B) h K N) :
    HEq (hcomp (globular.symm w : Cell (𝟙 A) (𝟙 B) L L') q)
      (R2_32_NF ((w ≫ u.hom) ▷ K) (hcomp (vid M) q) (u.inv ▷ N)) := by
  have := R2_32_NF_Gq (w ≫ u.hom) u.inv q
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
  exact this

theorem R2_32_qp {Y A : V} {i0 : A ⟶ Y} (c0 : Companion i0) (j0 : Conjoint i0) :
    hcomp j0.q₂ c0.p₁ = globular.symm (adjCounit c0 j0 ≫ (λ_ (𝟙 (ob Y))).inv) := by
  apply globular.injective
  simp [adjCounit]

theorem R2_32_S0d {X Y A : V} {i0 : A ⟶ Y} (c0 : Companion i0) (j0 : Conjoint i0)
    (P : ob X ⟶ ob Y) :
    hcomp (hcomp (vid (𝟙 (ob X))) (hcomp (vid P) j0.q₂)) c0.p₁ =
      globular.symm ((α_ (𝟙 (ob X)) (P ≫ j0.check) c0.hat).hom ≫
        𝟙 (ob X) ◁ ((α_ P j0.check c0.hat).hom ≫
          P ◁ (adjCounit c0 j0 ≫ (λ_ (𝟙 (ob Y))).inv) ≫ (α_ P (𝟙 (ob Y)) (𝟙 (ob Y))).inv) ≫
        (α_ (𝟙 (ob X)) (P ≫ 𝟙 (ob Y)) (𝟙 (ob Y))).inv) := by
  apply eq_of_heq
  refine (R2_32_NFA _ _ _).trans ?_
  have h1 : hcomp (hcomp (vid P) j0.q₂) c0.p₁ = globular.symm ((α_ P j0.check c0.hat).hom ≫
          P ◁ (adjCounit c0 j0 ≫ (λ_ (𝟙 (ob Y))).inv) ≫ (α_ P (𝟙 (ob Y)) (𝟙 (ob Y))).inv) := by
    apply eq_of_heq
    refine (R2_32_NFA _ _ _).trans ?_
    rw [R2_32_qp, rpi_hcomp_vid_gsymm]
    exact R2_32_NF_G _ _ _
  rw [h1, rpi_hcomp_vid_gsymm]
  exact R2_32_NF_G _ _ _


theorem R2_32_hGG {A B E : V} {M N : ob A ⟶ ob B} {M' N' : ob B ⟶ ob E} (a : M ⟶ N) (b : M' ⟶ N') :
    hcomp (globular.symm a : Cell (𝟙 A) (𝟙 B) M N) (globular.symm b : Cell (𝟙 B) (𝟙 E) M' N') =
      globular.symm (a ▷ M' ≫ N ◁ b) := by
  apply (globular (V := V) (H := H)).injective
  rw [globular_hcomp]; simp

theorem R2_32_hcomp_rf {A B E C D F : V} {f f' : A ⟶ C} {g g' : B ⟶ D} {h h' : E ⟶ F}
    {M : ob A ⟶ ob B} {M' : ob B ⟶ ob E} {N N0 : ob C ⟶ ob D} {N' N0' : ob D ⟶ ob F}
    (θ : Cell f g M N) (a : N ⟶ N0) (φ : Cell g h M' N') (b : N' ⟶ N0')
    (e1 : f ≫ 𝟙 C = f') (e2 : g ≫ 𝟙 D = g') (e3 : h ≫ 𝟙 F = h') :
    HEq (hcomp (reframe e1 e2 (vcomp θ (globular.symm a : Cell (𝟙 C) (𝟙 D) N N0)))
          (reframe e2 e3 (vcomp φ (globular.symm b : Cell (𝟙 D) (𝟙 F) N' N0'))))
      (vcomp (hcomp θ φ) (globular.symm (a ▷ N' ≫ N0 ◁ b) : Cell (𝟙 C) (𝟙 F) _ _)) := by
  subst e1 e2 e3
  simp only [reframe_rfl]
  rw [interchange, R2_32_hGG]

theorem R2_32_S0S1 {X Y A B : V} {i0 : A ⟶ Y} {i1 : B ⟶ Y} (j1 : Conjoint i1)
    {T0 : ob X ⟶ ob A} {B0 : ob X ⟶ ob Y} {T1 : ob A ⟶ ob Y} {M : ob X ⟶ ob Y}
    (S0 : Cell (𝟙 X) i0 T0 B0) (p : Cell i0 (𝟙 Y) T1 (𝟙 (ob Y)))
    (Z : T0 ≫ T1 ⟶ B0 ≫ 𝟙 (ob Y))
    (hZ : hcomp S0 p = (globular.symm Z : Cell (𝟙 X) (𝟙 Y) _ _))
    (U : (B0 ≫ 𝟙 (ob Y)) ≫ 𝟙 (ob Y) ≅ M) :
    HEq (hcomp S0 (hcomp p (hcomp (vid (𝟙 (ob Y))) j1.q₂)))
      (R2_32_NF ((α_ T0 T1 (𝟙 (ob Y) ≫ j1.check)).inv ≫ (α_ (T0 ≫ T1) (𝟙 (ob Y)) j1.check).inv ≫
          ((Z ▷ 𝟙 (ob Y)) ≫ U.hom) ▷ j1.check)
        (hcomp (vid M) j1.q₂)
        ((U.inv ▷ 𝟙 (ob Y) ≫ (α_ (B0 ≫ 𝟙 (ob Y)) (𝟙 (ob Y)) (𝟙 (ob Y))).hom) ≫
          (α_ B0 (𝟙 (ob Y)) (𝟙 (ob Y) ≫ 𝟙 (ob Y))).hom)) := by
  refine (R2_32_NFA' _ _ _).trans ?_
  rw [hZ]
  have hin : HEq (hcomp (globular.symm Z : Cell (𝟙 X) (𝟙 Y) _ _) (hcomp (vid (𝟙 (ob Y))) j1.q₂))
      (R2_32_NF ((α_ (T0 ≫ T1) (𝟙 (ob Y)) j1.check).inv ≫ ((Z ▷ 𝟙 (ob Y)) ≫ U.hom) ▷ j1.check)
        (hcomp (vid M) j1.q₂)
        (U.inv ▷ 𝟙 (ob Y) ≫ (α_ (B0 ≫ 𝟙 (ob Y)) (𝟙 (ob Y)) (𝟙 (ob Y))).hom)) := by
    refine (R2_32_NFA' _ _ _).trans ?_
    rw [rpi_hcomp_gsymm_vid]
    refine (R2_32_NF_congr _ _ (R2_32_NF_Gq' _ U _)).trans ?_
    exact R2_32_NF_NF _ _ _ _ _
  refine (R2_32_NF_congr _ _ hin).trans ?_
  exact R2_32_NF_NF _ _ _ _ _

theorem R2_32_S2 {X Y B : V} {i1 : B ⟶ Y} (j1 : Conjoint i1) (P : ob X ⟶ ob Y) :
    HEq (hcomp (vid (𝟙 (ob X))) (hcomp (vid P) j1.q₂))
      (R2_32_NF (α_ (𝟙 (ob X)) P j1.check).inv (hcomp (vid (𝟙 (ob X) ≫ P)) j1.q₂)
        (α_ (𝟙 (ob X)) P (𝟙 (ob Y))).hom) := by
  refine (R2_32_NFA' _ _ _).trans ?_
  rw [hcomp_vid]

noncomputable def R2_32_E_Z {X Y A B : V} {i0 : A ⟶ Y} {i1 : B ⟶ Y} (c0 : Companion i0) (j0 : Conjoint i0)
    (j1 : Conjoint i1) (P : ob X ⟶ ob Y) :
    ((R2_32_triv X).hat ≫ P ≫ j0.check) ≫ (c0.hat ≫ 𝟙 (ob Y) ≫ j1.check) ⟶ (R2_32_triv X).hat ≫ P ≫ j1.check :=
  (𝟙 _ ⊗≫ (𝟙 (ob X) ≫ P) ◁ (adjCounit c0 j0 ▷ (𝟙 (ob Y) ≫ j1.check)) ⊗≫ 𝟙 _ : ((𝟙 (ob X) ≫ P ≫ j0.check) ≫ (c0.hat ≫ 𝟙 (ob Y) ≫ j1.check)) ⟶ 𝟙 (ob X) ≫ P ≫ j1.check)

theorem R2_32_E_core2 {X Y A B : V} {i0 : A ⟶ Y} {i1 : B ⟶ Y} (c0 : Companion i0) (j0 : Conjoint i0)
    (j1 : Conjoint i1) (P : ob X ⟶ ob Y) :
    HEq (vcomp (hcomp (restrictPaste (R2_32_triv X) P j0) (restrictPaste c0 (𝟙 (ob Y)) j1))
      (globular.symm (ρ_ P).hom))
      (vcomp (globular.symm (R2_32_E_Z c0 j0 j1 P)) (restrictPaste (R2_32_triv X) P j1)) := by
  unfold restrictPaste
  refine (rpi_vc (R2_32_hcomp_rf _ _ _ _ _ _ _) HEq.rfl).trans ?_
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine (rpi_vc (R2_32_S0S1 j1 _ c0.p₁ _ (R2_32_S0d c0 j0 P)
    ((ρ_ _) ≪≫ (ρ_ _) ≪≫ whiskerLeftIso (𝟙 (ob X)) (ρ_ P)))
    (vcomp_globular_symm_heq _ _)).trans ?_
  refine (R2_32_NF_vG _ _ _ _).trans ?_
  refine HEq.symm ?_
  refine (rpi_vc HEq.rfl (heq_reframe _ _ _)).trans ?_
  refine (rpi_vc HEq.rfl (rpi_vc (R2_32_S2 j1 P) HEq.rfl)).trans ?_
  refine (rpi_vc HEq.rfl (R2_32_NF_vG _ _ _ _)).trans ?_
  refine (R2_32_NF_Gv _ _ _ _).trans ?_
  apply heq_of_eq
  apply R2_32_NF_eq
  · simp only [R2_32_E_Z, R2_32_triv, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory
  · simp only [Iso.trans_inv, whiskerLeftIso_inv]
    bicategory

theorem R2_32_E_core {X Y A B : V} {i0 : A ⟶ Y} {i1 : B ⟶ Y} (c0 : Companion i0) (j0 : Conjoint i0)
    (j1 : Conjoint i1) (P : ob X ⟶ ob Y) {K : ob X ⟶ ob A} {M : ob A ⟶ ob B}
    (a : K ⟶ (R2_32_triv X).hat ≫ P ≫ j0.check) (b : M ⟶ c0.hat ≫ 𝟙 (ob Y) ≫ j1.check) :
    HEq (vcomp (hcomp (vcomp (globular.symm a) (restrictPaste (R2_32_triv X) P j0))
        (vcomp (globular.symm b) (restrictPaste c0 (𝟙 (ob Y)) j1))) (globular.symm (ρ_ P).hom))
      (vcomp (globular.symm ((a ▷ M ≫ ((R2_32_triv X).hat ≫ P ≫ j0.check) ◁ b) ≫ R2_32_E_Z c0 j0 j1 P))
        (restrictPaste (R2_32_triv X) P j1)) := by
  rw [interchange]
  have h1 : hcomp (globular.symm a : Cell (𝟙 X) (𝟙 A) K ((R2_32_triv X).hat ≫ P ≫ j0.check)) (globular.symm b : Cell (𝟙 A) (𝟙 B) M (c0.hat ≫ 𝟙 (ob Y) ≫ j1.check)) =
      globular.symm (a ▷ M ≫ ((R2_32_triv X).hat ≫ P ≫ j0.check) ◁ b) := by
    apply (globular (V := V) (H := H)).injective
    rw [globular_hcomp]; simp
  rw [h1]
  refine (vcomp_assoc_heq _ _ _).trans ?_
  refine HEq.trans (rpi_vc HEq.rfl (R2_32_E_core2 c0 j0 j1 P)) ?_
  refine HEq.trans (vcomp_assoc_heq _ _ _).symm ?_
  refine rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl


theorem R2_32_eq20_core' {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) {X : V}
    (C : AlgDB.LaxCone (ob X) M) (P : ob X ⟶ ob cM.X)
    (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check)
    (h : (φA.hom ▷ M) ≫ (α_ P cM.j0.check M).hom ≫ P ◁ cM.resR = C.π ≫ φB.hom)
    (cartA : Cell (𝟙 X) cM.i0 C.PA P) (cartB : Cell (𝟙 X) cM.i1 C.PB P)
    (hA : cellEquiv₁ (R2_32_triv X) cM.j0 cartA = φA.hom ≫ (λ_ (P ≫ cM.j0.check)).inv)
    (hB : cellEquiv₁ (R2_32_triv X) cM.j1 cartB = φB.hom ≫ (λ_ (P ≫ cM.j1.check)).inv) :
    reframe (Category.id_comp (𝟙 X)) (Category.comp_id cM.i1)
      (vcomp (hcomp cartA cM.μ) (globular.symm (ρ_ P).hom)) =
    reframe (Category.id_comp (𝟙 X)) (Category.id_comp cM.i1)
      (vcomp (globular.symm C.π) cartB) := by
  have eA : cartA = (cellEquiv₁ (R2_32_triv X) cM.j0).symm (φA.hom ≫ (λ_ (P ≫ cM.j0.check)).inv) :=
    ((Equiv.symm_apply_eq _).mpr hA.symm).symm
  have eB : cartB = (cellEquiv₁ (R2_32_triv X) cM.j1).symm (φB.hom ≫ (λ_ (P ≫ cM.j1.check)).inv) :=
    ((Equiv.symm_apply_eq _).mpr hB.symm).symm
  have eμ : cM.μ = (cellEquiv₁ cM.c0 cM.j1).symm cM.E2_23_mu :=
    (Equiv.symm_apply_apply _ _).symm
  rw [eA, eB, eμ]
  simp only [cellEquiv₁, Equiv.coe_fn_symm_mk]
  apply eq_of_heq
  refine (heq_reframe _ _ _).trans (HEq.trans ?_ (heq_reframe _ _ _).symm)
  refine (rpi_vc (rpi_hc (heq_reframe _ _ _) (heq_reframe _ _ _)) HEq.rfl).trans ?_
  refine (R2_32_E_core cM.c0 cM.j0 cM.j1 P _ _).trans ?_
  refine HEq.symm ((rpi_vc HEq.rfl (heq_reframe _ _ _)).trans ?_)
  refine (vcomp_assoc_heq _ _ _).symm.trans ?_
  refine (rpi_vc (vcomp_globular_symm_heq _ _) HEq.rfl).trans ?_
  apply heq_of_eq
  congr 2
  symm
  calc _ = ((φA.hom ▷ M) ≫ (α_ P cM.j0.check M).hom ≫ P ◁ cM.resR) ≫
        (λ_ (P ≫ cM.j1.check)).inv := ?_
    _ = _ := by rw [h, Category.assoc]; rfl
  rw [E2_25_resR_eq]
  simp only [R2_32_E_Z, R2_32_triv, Bicategory.Adjunction.homEquiv₁, Equiv.coe_fn_mk, companionAdjConjoint]
  bicategory

/-- (helper) the equation (20) for the canonical cartesian cells attached to `φA`, `φB`;
the only remaining gap of `R2_32_exists_of_hF`.  Plan: both sides are cells `PA ⊙ M ⇒ P` over
`(1, i₁)`; apply injectivity of `cellEquiv₁ (R2_32_triv X) cM.j1`; the right side maps to
`π ≫ φB.hom ≫ λ⁻¹` (`vcomp` of a `globular.symm` with `invFun`), the left side to
`φA.hom ▷ M ≫ α ≫ P ◁ resR ≫ λ⁻¹` by interchange and the identity
`hcomp q₂ᴬ μ = vcomp (globular.symm resR) (hcomp (vid) q₂ᴮ)` (unfold `resR` as `cellCheck`
of `μ`, `μ = vcomp (symm E2_23_mu) (restrictPaste c0 _ j1)`, and `adjCounit = globular (q₂ ⊙ p₁)`). -/
theorem R2_32_eq20_core {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) {X : V}
    (C : AlgDB.LaxCone (ob X) M) (P : ob X ⟶ ob cM.X)
    (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check)
    (h : R2_32_IsRep cM C P φA φB)
    (cartA : Cell (𝟙 X) cM.i0 C.PA P) (cartB : Cell (𝟙 X) cM.i1 C.PB P)
    (hA : cellEquiv₁ (R2_32_triv X) cM.j0 cartA = φA.hom ≫ (λ_ (P ≫ cM.j0.check)).inv)
    (hB : cellEquiv₁ (R2_32_triv X) cM.j1 cartB = φB.hom ≫ (λ_ (P ≫ cM.j1.check)).inv) :
    R2_32_Eq20 cM C P cartA cartB :=
  R2_32_eq20_core' cM C P φA φB h cartA cartB hA hB

/-- **R2.32, existence, conditional on local finite colimits** (the paper's presupposition,
l.1678-1679: the 2-dimensional part of the universal property of Proposition 2.30 gives this). -/
theorem R2_32_exists_of_hF (hE : HasExtensiveCollages V H) (hF : HasLocalFiniteColimits.{w} V H)
    {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}
    (cM : ChosenCollage M) {X : V} (C : AlgDB.LaxCone (ob X) M) :
    ∃ (P : ob X ⟶ ob cM.X) (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check),
      R2_32_IsRep cM C P φA φB ∧
      ∃ (cartA : Cell (𝟙 X) cM.i0 C.PA P) (cartB : Cell (𝟙 X) cM.i1 C.PB P),
        IsCartesian cartA ∧ IsCartesian cartB ∧ R2_32_Eq20 cM C P cartA cartB := by
  obtain ⟨P, φA, φB, h⟩ := R2_32_rep_exists hE hF cM C
  obtain ⟨cA, hcA, hA⟩ := R2_32_cart cM.j0 φA
  obtain ⟨cB, hcB, hB⟩ := R2_32_cart cM.j1 φB
  exact ⟨P, φA, φB, h, cA, cB, hcA, hcB, R2_32_eq20_core cM C P φA φB h cA cB hA hB⟩

/-- (helper) the existence of `P`, `φA`, `φB` and `IsRep`, from extensive collages alone. -/
theorem R2_32_rep_exists' (hE : HasExtensiveCollages V H)
    {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) {X : V}
    (C : AlgDB.LaxCone (ob X) M) :
    ∃ (P : ob X ⟶ ob cM.X) (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check),
      R2_32_IsRep cM C P φA φB := by
  haveI := R2_32_right_equiv hE cM X
  set F := (P2_30_cone cM).whiskerFunctor (ob X)
  let e : F.obj (F.objPreimage C) ≅ C := F.objObjPreimageIso C
  refine ⟨F.objPreimage C, ⟨e.inv.αA, e.hom.αA, ?_, ?_⟩, ⟨e.inv.αB, e.hom.αB, ?_, ?_⟩, ?_⟩
  · exact congrArg AlgDB.LaxCone.Hom.αA e.inv_hom_id
  · exact congrArg AlgDB.LaxCone.Hom.αA e.hom_inv_id
  · exact congrArg AlgDB.LaxCone.Hom.αB e.inv_hom_id
  · exact congrArg AlgDB.LaxCone.Hom.αB e.hom_inv_id
  · exact e.inv.comm.symm

/-- **Remark 2.32, existence** (paper l.1675-1692): given any lax cone `(P_A, P_B, π)` from `X`
to `M`, there is a proarrow `P : X ⇸ M̃` with `P_A ≅ P ⊙ ǐ_A`, `P_B ≅ P ⊙ ǐ_B`, `π ≅ P ⊙ μ̌`,
and cartesian 2-cells `cart_A`, `cart_B` satisfying (20). -/
theorem R2_32_exists (hE : HasExtensiveCollages V H) {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁}
    (cM : ChosenCollage M) {X : V} (C : AlgDB.LaxCone (ob X) M) :
    ∃ (P : ob X ⟶ ob cM.X) (φA : C.PA ≅ P ≫ cM.j0.check) (φB : C.PB ≅ P ≫ cM.j1.check),
      R2_32_IsRep cM C P φA φB ∧
      ∃ (cartA : Cell (𝟙 X) cM.i0 C.PA P) (cartB : Cell (𝟙 X) cM.i1 C.PB P),
        IsCartesian cartA ∧ IsCartesian cartB ∧ R2_32_Eq20 cM C P cartA cartB := by
  obtain ⟨P, φA, φB, h⟩ := R2_32_rep_exists' hE cM C
  obtain ⟨cA, hcA, hA⟩ := R2_32_cart cM.j0 φA
  obtain ⟨cB, hcB, hB⟩ := R2_32_cart cM.j1 φB
  exact ⟨P, φA, φB, h, cA, cB, hcA, hcB, R2_32_eq20_core cM C P φA φB h cA cB hA hB⟩

end AlgDB.Double
