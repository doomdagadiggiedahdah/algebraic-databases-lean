import AlgDB.Paper.P2_30_paper

/-!
# Remark 2.31: the converse of Proposition 2.30

Remark 2.31: the converse of Prop 2.30 also holds. If 𝔻 has local finite colimits and Prop 2.30's conclusion holds for every proarrow M : A ⇸ B, then 𝔻 has extensive collages. It is not needed here and not proved; the argument is routine (a simplex as a lax cocone of lax cones, or the reverse).

(`ref/paper.txt` lines 1668-1674.)

## Encoding
* The conclusion of Prop 2.30 for M is mirrored from `P2_30`: for every proarrow `M` and every
  `ChosenCollage M`, `IsLaxColimit (P2_30_cocone cM) ∧ IsLaxLimit (P2_30_cone cM)`.
* Extra hypotheses `IsEquipment` and `HasCollages`: the paper's 𝔻 is an equipment throughout
  Section 2 and the conclusion of 2.30 speaks of the collage of every `M`, so it presupposes
  collages (and `ChosenCollage` needs the companions/conjoints of an equipment). `HasExtensiveCollages`
  contains both, so this is the minimal reading of "𝔻" in the remark; flagged for the lead.
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]



theorem E2_31_iso_of_bij {C : Type*} [Category C] {X Y : C} (s : X ⟶ Y)
    (h : ∀ W : C, Function.Bijective (fun g : Y ⟶ W => s ≫ g)) : IsIso s := by
  obtain ⟨g, hg⟩ := (h X).2 (𝟙 X)
  refine ⟨g, hg, ?_⟩
  apply (h Y).1
  show s ≫ (g ≫ s) = s ≫ 𝟙 Y
  have hg' : s ≫ g = 𝟙 X := hg
  rw [← Category.assoc, hg', Category.id_comp, Category.comp_id]

theorem E2_31_postcomp_bij {C : Type*} [Category C] {X Y Z : C} (e : Y ≅ Z) :
    Function.Bijective (fun g : X ⟶ Y => g ≫ e.hom) :=
  ⟨fun a b h => by simpa using h, fun y => ⟨y ≫ e.inv, by simp⟩⟩

theorem E2_31_iso_of_equiv {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.IsEquivalence] {j : C} {X : D} (s : X ⟶ F.obj j)
    (h : ∀ P : C, Function.Bijective (fun f : j ⟶ P => s ≫ F.map f)) : IsIso s := by
  apply E2_31_iso_of_bij
  intro W
  let e : F.obj (F.objPreimage W) ≅ W := F.objObjPreimageIso W
  have hF : Function.Bijective (F.map : (j ⟶ F.objPreimage W) → _) :=
    ⟨F.map_injective, F.map_surjective⟩
  have hb : Function.Bijective (fun f : j ⟶ F.objPreimage W => F.map f ≫ e.hom) :=
    (E2_31_postcomp_bij e).comp hF
  have h3 : Function.Bijective ((fun g : F.obj j ⟶ W => s ≫ g) ∘
      (fun f : j ⟶ F.objPreimage W => F.map f ≫ e.hom)) := by
    have : ((fun g : F.obj j ⟶ W => s ≫ g) ∘ (fun f : j ⟶ F.objPreimage W => F.map f ≫ e.hom)) =
        (fun x : X ⟶ F.obj (F.objPreimage W) => x ≫ e.hom) ∘ (fun f => s ≫ F.map f) := by
      funext f; simp
    rw [this]
    exact (E2_31_postcomp_bij e).comp (h _)
  exact (Function.Bijective.of_comp_iff _ hb).1 h3

theorem E2_31_precomp_bij {C : Type*} [Category C] {X Y Z : C} (e : X ≅ Y) :
    Function.Bijective (fun g : Y ⟶ Z => e.hom ≫ g) :=
  ⟨fun a b h => by simpa using h, fun y => ⟨e.inv ≫ y, by simp⟩⟩

section
variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- `f ↦ unit ≫ l ◁ f` is bijective `(r ⟶ P) → (𝟙 a ⟶ l ≫ P)`. -/
theorem E2_31_adj_bij (adj : l ⊣ r) (P : b ⟶ a) :
    Function.Bijective (fun f : r ⟶ P => adj.unit ≫ l ◁ f) := by
  have hb := (Adjunction.homEquiv₁ adj (g := 𝟙 a) (h := P)).symm.bijective
  have hr : Function.Bijective (fun f : r ⟶ P => (ρ_ r).hom ≫ f) := E2_31_precomp_bij (ρ_ r)
  have := hb.comp hr
  convert this using 1
  funext f
  simp only [Function.comp, Adjunction.homEquiv₁_symm_apply]
  have key : (λ_ (𝟙 a)).inv ≫ adj.unit ▷ 𝟙 a ≫ (α_ l r (𝟙 a)).hom ≫ l ◁ (ρ_ r).hom = adj.unit := by
    have e1 : (α_ l r (𝟙 a)).hom ≫ l ◁ (ρ_ r).hom = (ρ_ (l ≫ r)).hom := by simp
    rw [e1, rightUnitor_naturality, ← unitors_equal]
    simp
  calc adj.unit ≫ l ◁ f
      = ((λ_ (𝟙 a)).inv ≫ adj.unit ▷ 𝟙 a ≫ (α_ l r (𝟙 a)).hom ≫ l ◁ (ρ_ r).hom) ≫ l ◁ f := by
        rw [key]
    _ = _ := by simp
end

section PartB
variable {A B : V} {M : ob A ⟶ ob B}

/-- The cocone `D = (U_A, 0, M ⊙ 0 → U_A)` of `M` in `ob A`. -/
noncomputable def E2_31_D0 (hz : HasLocalInitial.{w} V H) (M : ob A ⟶ ob B) :
    AlgDB.LaxCocone M (ob A) :=
  haveI := hz.2.1 A B A M
  { PA := 𝟙 (ob A)
    PB := E2_23_zero hz B A
    π := E2_23_initTo hz (Bicategory.precomp (ob A) M) (𝟙 (ob A)) }

/-- Cocone morphism `D ⟶ F(ǐ_A)`. -/
noncomputable def E2_31_t0 (hz : HasLocalInitial.{w} V H) (cM : ChosenCollage M) :
    E2_31_D0 hz M ⟶ ((P2_30_cocone cM).whiskerFunctor (ob A)).obj cM.j0.check where
  αA := adjUnit cM.c0 cM.j0
  αB := E2_23_bang hz (cM.c1.hat ≫ cM.j0.check)
  comm := by
    have := hz.2.1 A B A M
    exact E2_23_initExt hz (Bicategory.precomp (ob A) M) _ _


theorem E2_31_t0_bij (hz : HasLocalInitial.{w} V H) (cM : ChosenCollage M)
    (P : ob cM.X ⟶ ob A) :
    Function.Bijective (fun f : cM.j0.check ⟶ P =>
      E2_31_t0 hz cM ≫ ((P2_30_cocone cM).whiskerFunctor (ob A)).map f) := by
  let Fn := (P2_30_cocone cM).whiskerFunctor (ob A)
  let ψ : (E2_31_D0 hz M ⟶ Fn.obj P) → (𝟙 (ob A) ⟶ cM.c0.hat ≫ P) := fun s => s.αA
  have hψ : Function.Bijective ψ := by
    constructor
    · intro s s' h
      apply AlgDB.LaxCocone.Hom.ext h
      exact E2_23_initExt hz (𝟭 _) _ _
    · intro γ
      refine ⟨⟨γ, E2_23_bang hz _, ?_⟩, rfl⟩
      have := hz.2.1 A B A M
      exact E2_23_initExt hz (Bicategory.precomp (ob A) M) _ _
  have h2 : Function.Bijective (ψ ∘ fun f : cM.j0.check ⟶ P => E2_31_t0 hz cM ≫ Fn.map f) :=
    E2_31_adj_bij (companionAdjConjoint cM.c0 cM.j0) P
  exact (hψ.of_comp_iff' _).1 h2

theorem E2_31_t0_iso (hz : HasLocalInitial.{w} V H)
    (h230 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
      AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM))
    (cM : ChosenCollage M) : IsIso (E2_31_t0 hz cM) := by
  have := (h230 M cM).1 (ob A)
  exact E2_31_iso_of_equiv _ _ (E2_31_t0_bij hz cM)


theorem E2_31_hom_isIso {C : Type*} [Bicategory C] {A₀ B₀ X : C} {F : A₀ ⟶ B₀} {P Q : AlgDB.LaxCocone F X}
    (t : P ⟶ Q) [IsIso t] : IsIso t.αA ∧ IsIso t.αB := by
  let g : Q ⟶ P := inv t
  have h1 : t ≫ g = 𝟙 P := IsIso.hom_inv_id t
  have h2 : g ≫ t = 𝟙 Q := IsIso.inv_hom_id t
  exact ⟨⟨⟨g.αA, congrArg AlgDB.LaxCocone.Hom.αA h1, congrArg AlgDB.LaxCocone.Hom.αA h2⟩⟩,
    ⟨⟨g.αB, congrArg AlgDB.LaxCocone.Hom.αB h1, congrArg AlgDB.LaxCocone.Hom.αB h2⟩⟩⟩

/-- The cocone `D' = (M, U_B, ρ)` of `M` in `ob B`. -/
@[reducible] def E2_31_D1 (M : ob A ⟶ ob B) : AlgDB.LaxCocone M (ob B) where
  PA := M
  PB := 𝟙 (ob B)
  π := (ρ_ M).hom

/-- Cocone morphism `D' ⟶ F(ǐ_B)`. -/
noncomputable def E2_31_t1 (cM : ChosenCollage M) :
    E2_31_D1 M ⟶ ((P2_30_cocone cM).whiskerFunctor (ob B)).obj cM.j1.check where
  αA := (ρ_ M).inv ≫ M ◁ adjUnit cM.c1 cM.j1 ≫ ((P2_30_cocone cM).whisker cM.j1.check).π
  αB := adjUnit cM.c1 cM.j1
  comm := by
    show (ρ_ M).hom ≫ _ = _
    simp
    rfl

theorem E2_31_t1_bij (cM : ChosenCollage M) (P : ob cM.X ⟶ ob B) :
    Function.Bijective (fun f : cM.j1.check ⟶ P =>
      E2_31_t1 cM ≫ ((P2_30_cocone cM).whiskerFunctor (ob B)).map f) := by
  let Fn := (P2_30_cocone cM).whiskerFunctor (ob B)
  let ψ : (E2_31_D1 M ⟶ Fn.obj P) → (𝟙 (ob B) ⟶ cM.c1.hat ≫ P) := fun s => s.αB
  have hψ : Function.Bijective ψ := by
    constructor
    · intro s s' h
      have hs := s.comm
      have hs' := s'.comm
      apply AlgDB.LaxCocone.Hom.ext _ h
      have e1 : s.αA = (ρ_ M).inv ≫ M ◁ s.αB ≫ (Fn.obj P).π := by
        exact (Iso.eq_inv_comp _).2 hs
      have e2 : s'.αA = (ρ_ M).inv ≫ M ◁ s'.αB ≫ (Fn.obj P).π := by
        exact (Iso.eq_inv_comp _).2 hs'
      rw [e1, e2]
      have : s.αB = s'.αB := h
      rw [this]
    · intro γ
      exact ⟨⟨(ρ_ M).inv ≫ M ◁ γ ≫ (Fn.obj P).π, γ, by show (ρ_ M).hom ≫ _ = _; simp; rfl⟩, rfl⟩
  have h2 : Function.Bijective (ψ ∘ fun f : cM.j1.check ⟶ P => E2_31_t1 cM ≫ Fn.map f) :=
    E2_31_adj_bij (companionAdjConjoint cM.c1 cM.j1) P
  exact (hψ.of_comp_iff' _).1 h2

theorem E2_31_t1_iso
    (h230 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
      AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM))
    (cM : ChosenCollage M) : IsIso (E2_31_t1 cM) := by
  have := (h230 M cM).1 (ob B)
  exact E2_31_iso_of_equiv _ _ (E2_31_t1_bij cM)


theorem E2_31_mu_eq (cM : ChosenCollage M) :
    cM.E2_23_mu ≫ cM.c0.hat ◁ (λ_ cM.j1.check).hom = (E2_31_t1 cM).αA := by
  have hk : (ρ_ M).inv ≫ M ◁ adjUnit cM.c1 cM.j1 ≫ (α_ M cM.c1.hat cM.j1.check).inv ≫
      (cellHat cM.c0 cM.c1 cM.j1 cM.μ) ▷ cM.j1.check =
      cM.E2_23_mu ≫ (α_ cM.c0.hat (𝟙 (ob cM.X)) cM.j1.check).inv := by
    have := (companionAdjConjoint cM.c1 cM.j1).homEquiv₂.right_inv
      (cM.E2_23_mu ≫ (α_ cM.c0.hat (𝟙 (ob cM.X)) cM.j1.check).inv)
    simpa [cellHat, cellEquiv₂, ChosenCollage.E2_23_mu, cellEquiv₁, Adjunction.homEquiv₂_apply,
      Adjunction.homEquiv₂_symm_apply, companionAdjConjoint] using this
  have tri : (α_ cM.c0.hat (𝟙 (ob cM.X)) cM.j1.check).inv ≫ (ρ_ cM.c0.hat).hom ▷ cM.j1.check =
      cM.c0.hat ◁ (λ_ cM.j1.check).hom := by
    rw [Iso.inv_comp_eq]; exact (triangle _ _).symm
  show _ = (ρ_ M).inv ≫ M ◁ adjUnit cM.c1 cM.j1 ≫ (α_ M cM.c1.hat cM.j1.check).inv ≫
    ChosenCollage.resL cM ▷ cM.j1.check
  unfold ChosenCollage.resL
  calc cM.E2_23_mu ≫ cM.c0.hat ◁ (λ_ cM.j1.check).hom
      = cM.E2_23_mu ≫ ((α_ cM.c0.hat (𝟙 (ob cM.X)) cM.j1.check).inv ≫
          (ρ_ cM.c0.hat).hom ▷ cM.j1.check) := by rw [tri]
    _ = ((ρ_ M).inv ≫ M ◁ adjUnit cM.c1 cM.j1 ≫ (α_ M cM.c1.hat cM.j1.check).inv ≫
      (cellHat cM.c0 cM.c1 cM.j1 cM.μ) ▷ cM.j1.check) ≫ (ρ_ cM.c0.hat).hom ▷ cM.j1.check := by
        rw [hk]; simp only [Category.assoc]
    _ = _ := by simp only [Category.assoc, comp_whiskerRight]

theorem E2_31_cond223_aux (hz : HasLocalInitial.{w} V H)
    (h230 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
      AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM))
    (cM : ChosenCollage M) : IsIso (E2_23_u hz cM) := by
  have t0 := E2_31_t0_iso hz h230 cM
  have t1 := E2_31_t1_iso h230 cM
  obtain ⟨a0, b0⟩ := E2_31_hom_isIso (E2_31_t0 hz cM)
  obtain ⟨a1, b1⟩ := E2_31_hom_isIso (E2_31_t1 cM)
  refine ((E2_23_tfae hz cM).out 1 3 rfl rfl).2 ⟨?_, ?_, ?_, ?_⟩
  · have e : cM.E2_23_eta0 = adjUnit cM.c0 cM.j0 ≫ cM.c0.hat ◁ (λ_ cM.j0.check).inv :=
      E2_23_cellEquiv_hU cM.c0 cM.j0
    rw [e]
    have : IsIso (adjUnit cM.c0 cM.j0) := a0
    infer_instance
  · have h : IsIso (cM.E2_23_mu ≫ cM.c0.hat ◁ (λ_ cM.j1.check).hom) := by
      rw [E2_31_mu_eq]; exact a1
    exact IsIso.of_isIso_comp_right _ (cM.c0.hat ◁ (λ_ cM.j1.check).hom)
  · have e : cM.E2_23_bang' hz = E2_23_bang hz (cM.c1.hat ≫ cM.j0.check) ≫
        cM.c1.hat ◁ (λ_ cM.j0.check).inv :=
      E2_23_initExt hz (𝟭 _) _ _
    rw [e]
    have : IsIso (E2_23_bang hz (cM.c1.hat ≫ cM.j0.check)) := b0
    infer_instance
  · have e : cM.E2_23_eta1 = adjUnit cM.c1 cM.j1 ≫ cM.c1.hat ◁ (λ_ cM.j1.check).inv :=
      E2_23_cellEquiv_hU cM.c1 cM.j1
    rw [e]
    have : IsIso (adjUnit cM.c1 cM.j1) := b1
    infer_instance

end PartB

/-- The map `u_M` is an isomorphism, by the lax (co)limit property. -/
theorem R2_31_cond223 (hz : HasLocalInitial.{w} V H) (hF : HasLocalFiniteColimits.{w} V H)
    (h230 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
      AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM))
    {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M) : IsIso (E2_23_u hz cM) := by
  exact E2_31_cond223_aux hz h230 cM

section PartA
variable {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁}

theorem E2_31_whisk_mid {x y z t : H} (c : x ⟶ y) {P P' : y ⟶ z} (a : P ⟶ P') (j : z ⟶ t) :
    (c ◁ a) ▷ j = (α_ c P j).hom ≫ c ◁ (a ▷ j) ≫ (α_ c P' j).inv := by
  rw [← cancel_mono (α_ c P' j).hom]
  simp [associator_naturality_middle]

theorem E2_31_cone_ext {cN : ChosenCollage N} (hN : AlgDB.IsLaxLimit (P2_30_cone cN)) {Y : V}
    {u u' : ob Y ⟶ ob cN.X} (a b : u ⟶ u') (h0 : a ▷ cN.j0.check = b ▷ cN.j0.check)
    (h1 : a ▷ cN.j1.check = b ▷ cN.j1.check) : a = b := by
  have := hN (ob Y)
  apply ((P2_30_cone cN).whiskerFunctor (ob Y)).map_injective
  exact AlgDB.LaxCone.Hom.ext h0 h1

theorem E2_31_res_faithful
    (h230 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
      AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM))
    (cM : ChosenCollage M) (cN : ChosenCollage N) : (simplexRes cM cN).Faithful := by
  have hN := (h230 N cN).2
  have hM := (h230 M cM).1 (ob cN.X)
  refine ⟨fun {P P'} f g h => ?_⟩
  have h00 := congrArg SimplexHom.α00 h
  have h01 := congrArg SimplexHom.α01 h
  have h10 := congrArg SimplexHom.α10 h
  have h11 := congrArg SimplexHom.α11 h
  simp only [simplexRes] at h00 h01 h10 h11
  have k0 : cM.c0.hat ◁ f = cM.c0.hat ◁ g := by
    apply E2_31_cone_ext hN
    · rw [E2_31_whisk_mid, E2_31_whisk_mid, h00]
    · rw [E2_31_whisk_mid, E2_31_whisk_mid, h01]
  have k1 : cM.c1.hat ◁ f = cM.c1.hat ◁ g := by
    apply E2_31_cone_ext hN
    · rw [E2_31_whisk_mid, E2_31_whisk_mid, h10]
    · rw [E2_31_whisk_mid, E2_31_whisk_mid, h11]
  exact ((P2_30_cocone cM).whiskerFunctor (ob cN.X)).map_injective
    (AlgDB.LaxCocone.Hom.ext k0 k1)


/-- The row-cone 2-cell of `c ≫ P` seen through `c ◁ -`. -/
noncomputable def E2_31_rowπ (cN : ChosenCollage N) {x y : H} (c : x ⟶ y) (P : y ⟶ ob cN.X) :
    (c ≫ (P ≫ cN.j0.check)) ≫ N ⟶ c ≫ (P ≫ cN.j1.check) :=
  (α_ c (P ≫ cN.j0.check) N).hom ≫ c ◁ ((α_ P cN.j0.check N).hom ≫ P ◁ cN.resR)


theorem E2_31_row_full (cN : ChosenCollage N) (hN : AlgDB.IsLaxLimit (P2_30_cone cN)) {Y : V}
    {y : H} (c : ob Y ⟶ y) {P P' : y ⟶ ob cN.X}
    (φ0 : c ≫ (P ≫ cN.j0.check) ⟶ c ≫ (P' ≫ cN.j0.check))
    (φ1 : c ≫ (P ≫ cN.j1.check) ⟶ c ≫ (P' ≫ cN.j1.check))
    (hc : φ0 ▷ N ≫ E2_31_rowπ cN c P' = E2_31_rowπ cN c P ≫ φ1) :
    ∃ b : c ≫ P ⟶ c ≫ P', b ▷ cN.j0.check = (α_ c P cN.j0.check).hom ≫ φ0 ≫ (α_ c P' cN.j0.check).inv ∧
      b ▷ cN.j1.check = (α_ c P cN.j1.check).hom ≫ φ1 ≫ (α_ c P' cN.j1.check).inv := by
  have := hN (ob Y)
  let G := (P2_30_cone cN).whiskerFunctor (ob Y)
  let β : G.obj (c ≫ P) ⟶ G.obj (c ≫ P') :=
    { αA := (α_ c P cN.j0.check).hom ≫ φ0 ≫ (α_ c P' cN.j0.check).inv
      αB := (α_ c P cN.j1.check).hom ≫ φ1 ≫ (α_ c P' cN.j1.check).inv
      comm := by
        have s1 : (α_ c P cN.j0.check).hom ▷ N ≫ E2_31_rowπ cN c P =
            ((P2_30_cone cN).whisker (c ≫ P)).π ≫ (α_ c P cN.j1.check).hom := by
          simp only [E2_31_rowπ, AlgDB.LaxCone.whisker, P2_30_cone]
          bicategory
        have s2 : (α_ c P' cN.j0.check).inv ▷ N ≫ ((P2_30_cone cN).whisker (c ≫ P')).π =
            E2_31_rowπ cN c P' ≫ (α_ c P' cN.j1.check).inv := by
          simp only [E2_31_rowπ, AlgDB.LaxCone.whisker, P2_30_cone]
          bicategory
        show ((P2_30_cone cN).whisker (c ≫ P)).π ≫ _ = _ ≫ ((P2_30_cone cN).whisker (c ≫ P')).π
        have e1 := s1.symm
        have e2 := s2.symm
        change ((P2_30_cone cN).whisker (c ≫ P)).π ≫ ((α_ c P cN.j1.check).hom ≫ φ1 ≫ (α_ c P' cN.j1.check).inv) = (((α_ c P cN.j0.check).hom ≫ φ0 ≫ (α_ c P' cN.j0.check).inv) ▷ N) ≫ ((P2_30_cone cN).whisker (c ≫ P')).π
        simp only [comp_whiskerRight, Category.assoc]
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ _) e1).trans ?_
        have key : E2_31_rowπ cN c P ≫ φ1 ≫ (α_ c P' cN.j1.check).inv =
            φ0 ▷ N ≫ (α_ c P' cN.j0.check).inv ▷ N ≫ ((P2_30_cone cN).whisker (c ≫ P')).π := by
          rw [← Category.assoc, ← hc, Category.assoc]
          exact congrArg (φ0 ▷ N ≫ ·) e2
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans ?_)
        symm
        refine (Category.assoc _ _ _).trans ?_
        congr 1
        exact Category.assoc _ _ _ }
  obtain ⟨b, hb⟩ := G.map_surjective β
  exact ⟨b, congrArg AlgDB.LaxCone.Hom.αA hb, congrArg AlgDB.LaxCone.Hom.αB hb⟩


section Generic
variable {C : Type*} [Bicategory C]

theorem E2_31_whisk_mid_gen {x y z t : C} (c : x ⟶ y) {P P' : y ⟶ z} (a : P ⟶ P') (j : z ⟶ t) :
    (c ◁ a) ▷ j = (α_ c P j).hom ≫ c ◁ (a ▷ j) ≫ (α_ c P' j).inv := by
  rw [← cancel_mono (α_ c P' j).hom]
  simp [associator_naturality_middle]

theorem E2_31_cocone_comm_aux {a b z w t : C} (M : a ⟶ b) (c1 : b ⟶ z) (c0 : a ⟶ z)
    (R : M ≫ c1 ⟶ c0) {P P' : z ⟶ w} (j : w ⟶ t) (b0 : c0 ≫ P ⟶ c0 ≫ P')
    (b1 : c1 ≫ P ⟶ c1 ≫ P') (α0 : c0 ≫ (P ≫ j) ⟶ c0 ≫ (P' ≫ j))
    (α1 : c1 ≫ (P ≫ j) ⟶ c1 ≫ (P' ≫ j))
    (hb0 : b0 ▷ j = (α_ c0 P j).hom ≫ α0 ≫ (α_ c0 P' j).inv)
    (hb1 : b1 ▷ j = (α_ c1 P j).hom ≫ α1 ≫ (α_ c1 P' j).inv)
    (hS : M ◁ α1 ≫ (α_ M c1 (P' ≫ j)).inv ≫ R ▷ (P' ≫ j) =
      ((α_ M c1 (P ≫ j)).inv ≫ R ▷ (P ≫ j)) ≫ α0) :
    (((α_ M c1 P).inv ≫ R ▷ P) ≫ b0) ▷ j = (M ◁ b1 ≫ ((α_ M c1 P').inv ≫ R ▷ P')) ▷ j := by
  have e : (M ◁ b1 ≫ ((α_ M c1 P').inv ≫ R ▷ P')) ▷ j =
      (α_ M (c1 ≫ P) j).hom ≫ M ◁ ((α_ c1 P j).hom) ≫
        (M ◁ α1 ≫ (α_ M c1 (P' ≫ j)).inv ≫ R ▷ (P' ≫ j)) ≫ (α_ c0 P' j).inv := by
    rw [comp_whiskerRight, E2_31_whisk_mid_gen M b1 j, hb1]
    bicategory
  rw [e, hS, comp_whiskerRight, comp_whiskerRight, hb0]
  bicategory

theorem E2_31_ess_comm_aux {a0 a1 x b0 b1 : C} (M : a0 ⟶ a1) (P0 : a0 ⟶ x) (P1 : a1 ⟶ x)
    (j0 : x ⟶ b0) (j1 : x ⟶ b1) (N : b0 ⟶ b1) (r : j0 ≫ N ⟶ j1)
    {X00 : a0 ⟶ b0} {X01 : a0 ⟶ b1} {X10 : a1 ⟶ b0} {X11 : a1 ⟶ b1}
    (cS0 : M ≫ X10 ⟶ X00) (cS1 : M ≫ X11 ⟶ X01) (c0S : X00 ≫ N ⟶ X01) (c1S : X10 ≫ N ⟶ X11)
    (heq : (α_ M X10 N).hom ≫ M ◁ c1S ≫ cS1 = cS0 ▷ N ≫ c0S)
    (u0 : X00 ⟶ P0 ≫ j0) (u1 : X01 ⟶ P0 ≫ j1) (v0 : P1 ≫ j0 ⟶ X10) (v1 : P1 ≫ j1 ⟶ X11)
    (hu : c0S ≫ u1 = u0 ▷ N ≫ (α_ P0 j0 N).hom ≫ P0 ◁ r)
    (hv : (α_ P1 j0 N).hom ≫ P1 ◁ r ≫ v1 = v0 ▷ N ≫ c1S) :
    (α_ (M ≫ P1) j0 N).hom ≫ (M ≫ P1) ◁ r ≫ ((α_ M P1 j1).hom ≫ M ◁ v1 ≫ cS1 ≫ u1) =
      (((α_ M P1 j0).hom ≫ M ◁ v0 ≫ cS0 ≫ u0) ▷ N) ≫ (α_ P0 j0 N).hom ≫ P0 ◁ r := by
  have s1 : (α_ (M ≫ P1) j0 N).hom ≫ (M ≫ P1) ◁ r ≫ ((α_ M P1 j1).hom ≫ M ◁ v1 ≫ cS1 ≫ u1) =
      (α_ (M ≫ P1) j0 N).hom ≫ (α_ M P1 (j0 ≫ N)).hom ≫ M ◁ (α_ P1 j0 N).inv ≫
        M ◁ ((α_ P1 j0 N).hom ≫ P1 ◁ r ≫ v1) ≫ cS1 ≫ u1 := by
    bicategory
  have s2 : (α_ (M ≫ P1) j0 N).hom ≫ (α_ M P1 (j0 ≫ N)).hom ≫ M ◁ (α_ P1 j0 N).inv ≫
        M ◁ (v0 ▷ N ≫ c1S) ≫ cS1 ≫ u1 =
      ((α_ (M ≫ P1) j0 N).hom ≫ (α_ M P1 (j0 ≫ N)).hom ≫ M ◁ (α_ P1 j0 N).inv ≫
        M ◁ (v0 ▷ N) ≫ (α_ M X10 N).inv) ≫ ((α_ M X10 N).hom ≫ M ◁ c1S ≫ cS1) ≫ u1 := by
    bicategory
  have s3 : ((α_ (M ≫ P1) j0 N).hom ≫ (α_ M P1 (j0 ≫ N)).hom ≫ M ◁ (α_ P1 j0 N).inv ≫
        M ◁ (v0 ▷ N) ≫ (α_ M X10 N).inv) ≫ (cS0 ▷ N ≫ c0S) ≫ u1 =
      (((α_ M P1 j0).hom ≫ M ◁ v0 ≫ cS0 ≫ u0) ▷ N) ≫ (α_ P0 j0 N).hom ≫ P0 ◁ r := by
    rw [Category.assoc (cS0 ▷ N), hu]
    bicategory
  rw [s1, hv, s2, heq]
  exact s3

theorem E2_31_ess_row_aux {a z x b0 b1 : C} (c : a ⟶ z) (P : z ⟶ x) (P0 : a ⟶ x)
    (ε : c ≫ P ⟶ P0) (j0 : x ⟶ b0) (j1 : x ⟶ b1) (N : b0 ⟶ b1) (r : j0 ≫ N ⟶ j1)
    {X0 : a ⟶ b0} {X1 : a ⟶ b1} (Q : X0 ≫ N ⟶ X1) (w0 : P0 ≫ j0 ⟶ X0) (w1 : P0 ≫ j1 ⟶ X1)
    (hw : (α_ P0 j0 N).hom ≫ P0 ◁ r ≫ w1 = w0 ▷ N ≫ Q) :
    (((α_ c P j0).inv ≫ ε ▷ j0 ≫ w0) ▷ N) ≫ Q =
      ((α_ c (P ≫ j0) N).hom ≫ c ◁ ((α_ P j0 N).hom ≫ P ◁ r)) ≫ ((α_ c P j1).inv ≫ ε ▷ j1 ≫ w1) := by
  have key : (α_ c P j0).inv ▷ N ≫ (ε ▷ j0) ▷ N ≫ (α_ P0 j0 N).hom ≫ P0 ◁ r =
      (α_ c (P ≫ j0) N).hom ≫ c ◁ ((α_ P j0 N).hom ≫ P ◁ r) ≫ (α_ c P j1).inv ≫ ε ▷ j1 := by
    have we := whisker_exchange ε r
    have e1 : (α_ c P j0).inv ▷ N ≫ (ε ▷ j0) ▷ N ≫ (α_ P0 j0 N).hom ≫ P0 ◁ r =
        (α_ c P j0).inv ▷ N ≫ (α_ (c ≫ P) j0 N).hom ≫ (ε ▷ (j0 ≫ N) ≫ P0 ◁ r) := by
      bicategory
    rw [e1, ← we]
    bicategory
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, ← hw]
  simp only [Category.assoc]
  rw [reassoc_of% key]

theorem E2_31_ess_S_aux {a0 a1 z x b : C} (M : a0 ⟶ a1) (c1 : a1 ⟶ z) (c0 : a0 ⟶ z)
    (R : M ≫ c1 ⟶ c0) (P : z ⟶ x) (P0 : a0 ⟶ x) (P1 : a1 ⟶ x) (j : x ⟶ b)
    (ε0 : c0 ≫ P ⟶ P0) (ε1 : c1 ≫ P ⟶ P1) (π' : M ≫ P1 ⟶ P0)
    (hε : (α_ M c1 P).inv ≫ R ▷ P ≫ ε0 = M ◁ ε1 ≫ π')
    {X00 : a0 ⟶ b} {X10 : a1 ⟶ b} (cS0 : M ≫ X10 ⟶ X00) (u : X00 ⟶ P0 ≫ j) (w : P0 ≫ j ⟶ X00)
    (v : P1 ≫ j ⟶ X10) (hinv : u ≫ w = 𝟙 _)
    (hπ : π' ▷ j = (α_ M P1 j).hom ≫ M ◁ v ≫ cS0 ≫ u) :
    M ◁ ((α_ c1 P j).inv ≫ ε1 ▷ j ≫ v) ≫ cS0 =
      ((α_ M c1 (P ≫ j)).inv ≫ R ▷ (P ≫ j)) ≫ ((α_ c0 P j).inv ≫ ε0 ▷ j ≫ w) := by
  have s1 : ((α_ M c1 (P ≫ j)).inv ≫ R ▷ (P ≫ j)) ≫ ((α_ c0 P j).inv ≫ ε0 ▷ j ≫ w) =
      (M ◁ (α_ c1 P j).inv ≫ (α_ M (c1 ≫ P) j).inv) ≫
        (((α_ M c1 P).inv ≫ R ▷ P ≫ ε0) ▷ j) ≫ w := by
    bicategory
  rw [s1, hε, comp_whiskerRight, E2_31_whisk_mid_gen M ε1 j, hπ]
  refine Eq.trans (b := M ◁ ((α_ c1 P j).inv ≫ ε1 ▷ j ≫ v) ≫ cS0 ≫ (u ≫ w)) (by rw [hinv]; simp) ?_
  bicategory

end Generic

theorem E2_31_res_full
    (h230 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
      AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM))
    (cM : ChosenCollage M) (cN : ChosenCollage N) : (simplexRes cM cN).Full := by
  have hN := (h230 N cN).2
  have hM := (h230 M cM).1 (ob cN.X)
  refine ⟨fun {P P'} φ => ?_⟩
  have c0S := φ.comm_0S
  have c1S := φ.comm_1S
  have cS0 := φ.comm_S0
  have cS1 := φ.comm_S1
  simp only [simplexRes, resSimplex] at c0S c1S cS0 cS1
  erw [globular.apply_symm_apply, globular.apply_symm_apply] at c0S c1S cS0 cS1
  obtain ⟨b0, hb00, hb01⟩ := E2_31_row_full cN hN cM.c0.hat φ.α00 φ.α01 c0S
  obtain ⟨b1, hb10, hb11⟩ := E2_31_row_full cN hN cM.c1.hat φ.α10 φ.α11 c1S
  let FM := (P2_30_cocone cM).whiskerFunctor (ob cN.X)
  let β : FM.obj P ⟶ FM.obj P' :=
    { αA := b0
      αB := b1
      comm := by
        apply E2_31_cone_ext hN
        · exact E2_31_cocone_comm_aux M cM.c1.hat cM.c0.hat cM.resL cN.j0.check b0 b1 φ.α00 φ.α10
            hb00 hb10 cS0
        · exact E2_31_cocone_comm_aux M cM.c1.hat cM.c0.hat cM.resL cN.j1.check b0 b1 φ.α01 φ.α11
            hb01 hb11 cS1 }
  obtain ⟨f, hf⟩ := FM.map_surjective β
  have g0 : cM.c0.hat ◁ f = b0 := congrArg AlgDB.LaxCocone.Hom.αA hf
  have g1 : cM.c1.hat ◁ f = b1 := congrArg AlgDB.LaxCocone.Hom.αB hf
  refine ⟨f, ?_⟩
  have red : ∀ {Y : V} {c : ob Y ⟶ ob cM.X} {b : c ≫ P ⟶ c ≫ P'} (hb : c ◁ f = b)
      {B : V} {j : ob cN.X ⟶ ob B}
      (ψ : c ≫ (P ≫ j) ⟶ c ≫ (P' ≫ j))
      (hψ : b ▷ j = (α_ c P j).hom ≫ ψ ≫ (α_ c P' j).inv), c ◁ (f ▷ j) = ψ := by
    intro Y c b hb B j ψ hψ
    rw [← hb, E2_31_whisk_mid] at hψ
    simpa using hψ
  apply SimplexHom.ext
  · exact red g0 _ hb00
  · exact red g0 _ hb01
  · exact red g1 _ hb10
  · exact red g1 _ hb11


section Iso
variable {C : Type*} [Bicategory C]

theorem E2_31_cocone_iso_A {a b x : C} {F : a ⟶ b} {P Q : AlgDB.LaxCocone F x} (e : P ≅ Q) :
    IsIso e.hom.αA :=
  ⟨⟨e.inv.αA, congrArg AlgDB.LaxCocone.Hom.αA e.hom_inv_id,
    congrArg AlgDB.LaxCocone.Hom.αA e.inv_hom_id⟩⟩

theorem E2_31_cocone_iso_B {a b x : C} {F : a ⟶ b} {P Q : AlgDB.LaxCocone F x} (e : P ≅ Q) :
    IsIso e.hom.αB :=
  ⟨⟨e.inv.αB, congrArg AlgDB.LaxCocone.Hom.αB e.hom_inv_id,
    congrArg AlgDB.LaxCocone.Hom.αB e.inv_hom_id⟩⟩

theorem E2_31_cone_iso_A {a b x : C} {F : a ⟶ b} {P Q : AlgDB.LaxCone x F} (e : P ≅ Q) :
    IsIso e.hom.αA :=
  ⟨⟨e.inv.αA, congrArg AlgDB.LaxCone.Hom.αA e.hom_inv_id,
    congrArg AlgDB.LaxCone.Hom.αA e.inv_hom_id⟩⟩

theorem E2_31_cone_iso_B {a b x : C} {F : a ⟶ b} {P Q : AlgDB.LaxCone x F} (e : P ≅ Q) :
    IsIso e.hom.αB :=
  ⟨⟨e.inv.αB, congrArg AlgDB.LaxCone.Hom.αB e.hom_inv_id,
    congrArg AlgDB.LaxCone.Hom.αB e.inv_hom_id⟩⟩

end Iso

theorem E2_31_res_essSurj
    (h230 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
      AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM))
    (cM : ChosenCollage M) (cN : ChosenCollage N) : (simplexRes cM cN).EssSurj := by
  have hN := (h230 N cN).2
  have hM := (h230 M cM).1 (ob cN.X)
  refine ⟨fun X => ?_⟩
  let Q0 : AlgDB.LaxCone (ob A₀) N := ⟨X.X00, X.X01, globular X.cell0S⟩
  let Q1 : AlgDB.LaxCone (ob A₁) N := ⟨X.X10, X.X11, globular X.cell1S⟩
  have i0 := hN (ob A₀)
  have i1 := hN (ob A₁)
  let GN0 := (P2_30_cone cN).whiskerFunctor (ob A₀)
  let GN1 := (P2_30_cone cN).whiskerFunctor (ob A₁)
  let P0 := GN0.objPreimage Q0
  let P1 := GN1.objPreimage Q1
  let e0 : GN0.obj P0 ≅ Q0 := GN0.objObjPreimageIso Q0
  let e1 : GN1.obj P1 ≅ Q1 := GN1.objObjPreimageIso Q1
  let γ : GN0.obj (M ≫ P1) ⟶ GN0.obj P0 :=
    { αA := (α_ M P1 cN.j0.check).hom ≫ M ◁ e1.hom.αA ≫ globular X.cellS0 ≫ e0.inv.αA
      αB := (α_ M P1 cN.j1.check).hom ≫ M ◁ e1.hom.αB ≫ globular X.cellS1 ≫ e0.inv.αB
      comm := (Category.assoc _ _ _).trans <| E2_31_ess_comm_aux M P0 P1 cN.j0.check cN.j1.check N cN.resR
        (globular X.cellS0) (globular X.cellS1) (globular X.cell0S) (globular X.cell1S) X.eq
        e0.inv.αA e0.inv.αB e1.hom.αA e1.hom.αB e0.inv.comm
        ((Category.assoc _ _ _).symm.trans e1.hom.comm) }
  obtain ⟨π', hπ'⟩ := GN0.map_surjective γ
  have hπA : π' ▷ cN.j0.check = γ.αA := congrArg AlgDB.LaxCone.Hom.αA hπ'
  have hπB : π' ▷ cN.j1.check = γ.αB := congrArg AlgDB.LaxCone.Hom.αB hπ'
  let C : AlgDB.LaxCocone M (ob cN.X) := ⟨P0, P1, π'⟩
  let FM := (P2_30_cocone cM).whiskerFunctor (ob cN.X)
  let P := FM.objPreimage C
  let ε : FM.obj P ≅ C := FM.objObjPreimageIso C
  have hε : (α_ M cM.c1.hat P).inv ≫ cM.resL ▷ P ≫ ε.hom.αA = M ◁ ε.hom.αB ≫ π' :=
    (Category.assoc _ _ _).symm.trans ε.hom.comm
  let ψ : (simplexRes cM cN).obj P ⟶ X :=
    { α00 := (α_ cM.c0.hat P cN.j0.check).inv ≫ ε.hom.αA ▷ cN.j0.check ≫ e0.hom.αA
      α01 := (α_ cM.c0.hat P cN.j1.check).inv ≫ ε.hom.αA ▷ cN.j1.check ≫ e0.hom.αB
      α10 := (α_ cM.c1.hat P cN.j0.check).inv ≫ ε.hom.αB ▷ cN.j0.check ≫ e1.hom.αA
      α11 := (α_ cM.c1.hat P cN.j1.check).inv ≫ ε.hom.αB ▷ cN.j1.check ≫ e1.hom.αB
      comm_S0 := by
        show _ ≫ globular X.cellS0 = globular (globular.symm _) ≫ _
        erw [globular.apply_symm_apply]
        exact E2_31_ess_S_aux M cM.c1.hat cM.c0.hat cM.resL P P0 P1 cN.j0.check ε.hom.αA ε.hom.αB π'
          hε (globular X.cellS0) e0.inv.αA e0.hom.αA e1.hom.αA
          (congrArg AlgDB.LaxCone.Hom.αA e0.inv_hom_id) hπA
      comm_S1 := by
        show _ ≫ globular X.cellS1 = globular (globular.symm _) ≫ _
        erw [globular.apply_symm_apply]
        exact E2_31_ess_S_aux M cM.c1.hat cM.c0.hat cM.resL P P0 P1 cN.j1.check ε.hom.αA ε.hom.αB π'
          hε (globular X.cellS1) e0.inv.αB e0.hom.αB e1.hom.αB
          (congrArg AlgDB.LaxCone.Hom.αB e0.inv_hom_id) hπB
      comm_0S := by
        show _ ≫ globular X.cell0S = globular (globular.symm _) ≫ _
        erw [globular.apply_symm_apply]
        exact E2_31_ess_row_aux cM.c0.hat P P0 ε.hom.αA cN.j0.check cN.j1.check N cN.resR
          (globular X.cell0S) e0.hom.αA e0.hom.αB ((Category.assoc _ _ _).symm.trans e0.hom.comm)
      comm_1S := by
        show _ ≫ globular X.cell1S = globular (globular.symm _) ≫ _
        erw [globular.apply_symm_apply]
        exact E2_31_ess_row_aux cM.c1.hat P P1 ε.hom.αB cN.j0.check cN.j1.check N cN.resR
          (globular X.cell1S) e1.hom.αA e1.hom.αB ((Category.assoc _ _ _).symm.trans e1.hom.comm) }

  haveI a0 := E2_31_cocone_iso_A ε
  haveI a1 := E2_31_cocone_iso_B ε
  haveI b0 := E2_31_cone_iso_A e0
  haveI b1 := E2_31_cone_iso_B e0
  haveI d0 := E2_31_cone_iso_A e1
  haveI d1 := E2_31_cone_iso_B e1
  haveI w00 : IsIso (ε.hom.αA ▷ cN.j0.check) := (whiskerRightIso (asIso ε.hom.αA) _).isIso_hom
  haveI w01 : IsIso (ε.hom.αA ▷ cN.j1.check) := (whiskerRightIso (asIso ε.hom.αA) _).isIso_hom
  haveI w10 : IsIso (ε.hom.αB ▷ cN.j0.check) := (whiskerRightIso (asIso ε.hom.αB) _).isIso_hom
  haveI w11 : IsIso (ε.hom.αB ▷ cN.j1.check) := (whiskerRightIso (asIso ε.hom.αB) _).isIso_hom
  haveI : IsIso ψ := (E2_23_simplex_isIso_iff ψ).2
    ⟨@IsIso.comp_isIso _ _ _ _ _ _ _ (α_ cM.c0.hat P cN.j0.check).symm.isIso_hom (@IsIso.comp_isIso _ _ _ _ _ _ _ w00 b0),
     @IsIso.comp_isIso _ _ _ _ _ _ _ (α_ cM.c0.hat P cN.j1.check).symm.isIso_hom (@IsIso.comp_isIso _ _ _ _ _ _ _ w01 b1),
     @IsIso.comp_isIso _ _ _ _ _ _ _ (α_ cM.c1.hat P cN.j0.check).symm.isIso_hom (@IsIso.comp_isIso _ _ _ _ _ _ _ w10 d0),
     @IsIso.comp_isIso _ _ _ _ _ _ _ (α_ cM.c1.hat P cN.j1.check).symm.isIso_hom (@IsIso.comp_isIso _ _ _ _ _ _ _ w11 d1)⟩
  exact ⟨P, ⟨asIso ψ⟩⟩

end PartA

/-- `M Res N` is an equivalence, by the lax (co)limit property. -/
theorem R2_31_res_equiv (hF : HasLocalFiniteColimits.{w} V H)
    (h230 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
      AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM))
    {A₀ A₁ B₀ B₁ : V} (M : ob A₀ ⟶ ob A₁) (N : ob B₀ ⟶ ob B₁)
    (cM : ChosenCollage M) (cN : ChosenCollage N) : (simplexRes cM cN).IsEquivalence :=
  { faithful := E2_31_res_faithful h230 cM cN
    full := E2_31_res_full h230 cM cN
    essSurj := E2_31_res_essSurj h230 cM cN }

/-- **Remark 2.31** (paper l.1668-1674). Symbols: 𝔻 = `(V, H)`; local finite colimits = `HasLocalFiniteColimits`; the Prop 2.30 conclusion for all proarrows M = the conjunction of `P2_30`'s conclusion over all `M` and chosen collages `cM`; extensive collages = `HasExtensiveCollages`. The paper gives no proof. -/
theorem R2_31 (hEq : IsEquipment V H) (hC : HasCollages V H)
    (hF : HasLocalFiniteColimits.{w} V H)
    (h230 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
      AlgDB.IsLaxColimit (P2_30_cocone cM) ∧ AlgDB.IsLaxLimit (P2_30_cone cM)) :
    HasExtensiveCollages V H := by
  have hz : HasLocalInitial.{w} V H := E2_25_hasLocalInitial hF
  exact
    { isEquipment := hEq
      hasCollages := hC
      hasLocalInitial := hz
      cond223 := fun M cM => R2_31_cond223 hz hF h230 M cM
      res_equiv := fun M N cM cN => R2_31_res_equiv hF h230 M N cM cN }

end AlgDB.Double
