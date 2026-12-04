import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import AlgDB.Paper.LanCoyoneda
import AlgDB.Paper.S2_5

/-!
# Helper (w-reflect): the coend ⊙ is Lan along co-Yoneda

`Paper.tensor M M' ≅ M ⋙ Lan_y M'`, natural in `M` and `M'` (used by X3.c and S2.5-paper),
plus `Lan_y G ⋙ H ≅ Lan_y (G ⋙ H)` for cocontinuous `H`, natural in `G` and `H`.
-/

universe u u₁ u₂

namespace AlgDB.LanCoyo

open CategoryTheory Limits Opposite

variable {J : Type u} [SmallCategory J] {E : Type u₁} [Category.{u} E] [HasColimitsOfSize.{u, u} E]

/-- The unit `N ⟶ y ⋙ Lan_y N`, with its type stated through `lan.obj`. -/
noncomputable def unit (N : Jᵒᵖ ⥤ E) :
    N ⟶ (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u) ⋙ (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj N :=
  (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).leftKanExtensionUnit N

theorem unit_natN {N N' : Jᵒᵖ ⥤ E} (b : N ⟶ N') (j : Jᵒᵖ) :
    b.app j ≫ (unit N').app j =
      (unit N).app j ≫ ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.map b).app
        ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).obj j) :=
  congr_app ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lanUnit.naturality b) j

/-- The leg `N(d) ⟶ (Lan_y N) I` indexed by `x ∈ I(d)`. -/
noncomputable def leg (N : Jᵒᵖ ⥤ E) (I : J ⥤ Type u) (d : J) (x : I.obj d) :
    N.obj (op d) ⟶ ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj N).obj I :=
  (unit N).app (op d) ≫ ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj N).map (coyonedaEquiv.symm x)

theorem leg_map (N : Jᵒᵖ ⥤ E) (I : J ⥤ Type u) {d d' : J} (g : d ⟶ d') (x : I.obj d) :
    N.map g.op ≫ leg N I d x = leg N I d' (I.map g x) := by
  unfold leg
  rw [← Category.assoc, (unit N).naturality g.op, coyonedaEquiv_symm_map, Functor.map_comp,
    Category.assoc]
  rfl

theorem leg_natI (N : Jᵒᵖ ⥤ E) {I I' : J ⥤ Type u} (h : I ⟶ I') (d : J) (x : I.obj d) :
    leg N I d x ≫ ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj N).map h = leg N I' d (h.app d x) := by
  have hc : coyonedaEquiv.symm x ≫ h = coyonedaEquiv.symm (h.app d x) :=
    coyonedaEquiv.injective (by rw [coyonedaEquiv_comp]; simp)
  unfold leg
  rw [Category.assoc, ← Functor.map_comp, hc]

theorem leg_natN {N N' : Jᵒᵖ ⥤ E} (b : N ⟶ N') (I : J ⥤ Type u) (d : J) (x : I.obj d) :
    b.app (op d) ≫ leg N' I d x =
      leg N I d x ≫ (((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.map b).app I) := by
  unfold leg
  rw [← Category.assoc, unit_natN, Category.assoc, Category.assoc]
  congr 1
  exact (((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.map b).naturality _).symm

section Compose

variable {B : Type u₂} [Category.{u} B] [HasColimitsOfSize.{u, u} B]

/-- `Lan_y G ⋙ H ≅ Lan_y (G ⋙ H)` for cocontinuous `H`. -/
noncomputable def compIso (G : Jᵒᵖ ⥤ B) (H : B ⥤ E) [PreservesColimitsOfSize.{u, u} H] :
    (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj G ⋙ H ≅
      (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj (G ⋙ H) :=
  Functor.leftKanExtensionCompIsoOfPreserves H G (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u)

theorem compIso_hom_fac (G : Jᵒᵖ ⥤ B) (H : B ⥤ E) [PreservesColimitsOfSize.{u, u} H] (j : Jᵒᵖ) :
    H.map ((unit G).app j) ≫ (compIso G H).hom.app ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).obj j) =
      (unit (G ⋙ H)).app j :=
  Functor.leftKanExtensionCompIsoOfPreserves_hom_fac_app H G _ j

theorem compIso_natG {G₁ G₂ : Jᵒᵖ ⥤ B} (b : G₁ ⟶ G₂) (H : B ⥤ E)
    [PreservesColimitsOfSize.{u, u} H] :
    Functor.whiskerRight ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.map b) H ≫ (compIso G₂ H).hom =
      (compIso G₁ H).hom ≫
        (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.map (Functor.whiskerRight b H) := by
  let K : Jᵒᵖ ⥤ J ⥤ Type u := coyoneda
  have hl : (K.lan.obj G₁ ⋙ H).IsLeftKanExtension
      (Functor.whiskerRight (K.leftKanExtensionUnit G₁) H ≫ (Functor.associator _ _ _).hom) :=
    Functor.PreservesLeftKanExtension.preserves (K.leftKanExtension G₁) (K.leftKanExtensionUnit G₁)
  apply Functor.hom_ext_of_isLeftKanExtension (K.lan.obj G₁ ⋙ H)
    (Functor.whiskerRight (K.leftKanExtensionUnit G₁) H ≫ (Functor.associator _ _ _).hom)
  ext j
  have e1 := congrArg H.map (unit_natN b j)
  have e2 := compIso_hom_fac G₂ H j
  have e3 := compIso_hom_fac G₁ H j
  have e4 := unit_natN (Functor.whiskerRight b H) j
  simp only [Functor.map_comp] at e1
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp, Category.assoc]
  change (H.map ((unit G₁).app j) ≫ 𝟙 _) ≫ H.map ((K.lan.map b).app (K.obj j)) ≫ _ =
    (H.map ((unit G₁).app j) ≫ 𝟙 _) ≫ _ ≫ _
  rw [Category.comp_id, ← reassoc_of% e1, e2, reassoc_of% e3, ← e4]
  rfl

theorem compIso_natH (G : Jᵒᵖ ⥤ B) {H₁ H₂ : B ⥤ E} (η : H₁ ⟶ H₂)
    [PreservesColimitsOfSize.{u, u} H₁] [PreservesColimitsOfSize.{u, u} H₂] :
    Functor.whiskerLeft _ η ≫ (compIso G H₂).hom =
      (compIso G H₁).hom ≫
        (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.map (Functor.whiskerLeft G η) := by
  let K : Jᵒᵖ ⥤ J ⥤ Type u := coyoneda
  have hl : (K.lan.obj G ⋙ H₁).IsLeftKanExtension
      (Functor.whiskerRight (K.leftKanExtensionUnit G) H₁ ≫ (Functor.associator _ _ _).hom) :=
    Functor.PreservesLeftKanExtension.preserves (K.leftKanExtension G) (K.leftKanExtensionUnit G)
  apply Functor.hom_ext_of_isLeftKanExtension (K.lan.obj G ⋙ H₁)
    (Functor.whiskerRight (K.leftKanExtensionUnit G) H₁ ≫ (Functor.associator _ _ _).hom)
  ext j
  have e2 := compIso_hom_fac G H₂ j
  have e3 := compIso_hom_fac G H₁ j
  have e4 := unit_natN (Functor.whiskerLeft G η) j
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp, Category.assoc]
  change (H₁.map ((unit G).app j) ≫ 𝟙 _) ≫ η.app _ ≫ _ = (H₁.map ((unit G).app j) ≫ 𝟙 _) ≫ _ ≫ _
  rw [Category.comp_id, η.naturality_assoc, e2, reassoc_of% e3, ← e4]
  rfl

end Compose

/-! ### The bridge `M ⊙ M′ ≅ M ⋙ Lan_y M′` -/

section Bridge

variable {C D ℰ : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory ℰ]

/-- The comparison `M ⊙ M′ ⟶ M ⋙ Lan_y M′`, `[d, x, y] ↦ leg_x(y)`. -/
noncomputable def bridgeHom (M : Paper.Prof.{u} C D) (M' : Paper.Prof.{u} D ℰ) :
    Paper.tensor M M' ⟶ M ⋙ (coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M' where
  app c :=
    { app e := TypeCat.ofHom (Quot.lift
        (fun p => (leg M' (M.obj c) p.1.unop p.2.1).app e p.2.2)
        (by
          intro a b h
          cases h with
          | mk f x =>
            exact (ConcreteCategory.congr_hom
              (congr_app (leg_map M' (M.obj c) f.unop x.1) e) x.2).symm))
      naturality e e' g := by
        ext x
        induction x using Quot.ind with
        | mk p =>
          obtain ⟨j, x, y⟩ := p
          have hP : ∀ z, ((((Paper.profEquiv C D).functor.obj M).map (𝟙 c)).app (op j)) z = z :=
            fun z => by simp
          change ((leg M' (M.obj c) j.unop
              ((((Paper.profEquiv C D).functor.obj M).map (𝟙 c)).app (op j) x)).app e')
              (((M'.obj j).map g) y) = _
          rw [hP]
          exact ConcreteCategory.congr_hom ((leg M' (M.obj c) j.unop x).naturality g) y }
  naturality c c' f := by
    ext e x
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨j, x, y⟩ := p
      have hQ : ∀ z, ((((Paper.profEquiv D ℰ).functor.obj M').obj j).map
          (𝟙 (unop ((opOpEquivalence ℰ).inverse.obj e))).op) z = z := fun z => by simp
      change ((leg M' (M.obj c') j.unop
          ((((Paper.profEquiv C D).functor.obj M).map f).app (op j) x)).app e)
          (((((Paper.profEquiv D ℰ).functor.obj M').obj j).map
            (𝟙 (unop ((opOpEquivalence ℰ).inverse.obj e))).op) y) = _
      rw [hQ]
      exact (ConcreteCategory.congr_hom
        (congr_app (leg_natI M' (M.map f) j.unop x) e) y).symm

theorem isIso_bridgeHom_app_app (M : Paper.Prof.{u} C D) (M' : Paper.Prof.{u} D ℰ) (c : Cᵒᵖ)
    (e : ℰ) : IsIso (((bridgeHom M M').app c).app e) := by
  let K : Dᵒᵖ ⥤ D ⥤ Type u := coyoneda
  let I := M.obj c
  let L := K.lan.obj M'
  let α : M' ⟶ K ⋙ L := K.leftKanExtensionUnit M'
  let hP := Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit K M' I
  let hX := isColimitOfPreserves ((evaluation ℰ (Type u)).obj e) hP
  let T := ((Paper.tensor M M').obj c).obj e
  let q : ∀ d : D, I.obj d → (M'.obj (op d)).obj e → T := fun d x y =>
    Quot.mk _ ⟨op d, (x, y)⟩
  have hq : ∀ {d d' : D} (g : d ⟶ d') (x : I.obj d) (y : (M'.obj (op d')).obj e),
      q d' (I.map g x) y = q d x ((M'.map g.op).app e y) := by
    intro d d' g x y
    apply Quot.sound
    exact Types.coendRel.mk (F := ((Paper.profEquiv C D).functor.obj M).compDiagram
      ((Paper.profEquiv D ℰ).functor.obj M') c (unop ((opOpEquivalence ℰ).inverse.obj e)))
      g.op (x, y)
  let b := ((bridgeHom M M').app c).app e
  have hb : ∀ d x y, b (q d x y) = (leg M' I d x).app e y := fun _ _ _ => rfl
  let cφ : Cocone ((CostructuredArrow.proj K I ⋙ M') ⋙ (evaluation ℰ (Type u)).obj e) :=
    { pt := T
      ι :=
        { app := fun j => TypeCat.ofHom fun y => q j.left.unop (coyonedaEquiv j.hom) y
          naturality := fun j j' n => by
            ext z
            change q _ (coyonedaEquiv j'.hom) ((M'.map n.left).app e z) =
              q _ (coyonedaEquiv j.hom) z
            rw [← CostructuredArrow.w n]
            change _ = q _ (coyonedaEquiv (coyoneda.map n.left.unop.op ≫ j'.hom)) z
            rw [← coyonedaEquiv_naturality]
            exact (hq n.left.unop _ z).symm } }
  let φ : (L.obj I).obj e ⟶ T := hX.desc cφ
  have hφ : ∀ (j : CostructuredArrow K I) z,
      φ ((α.app j.left ≫ L.map j.hom).app e z) = q j.left.unop (coyonedaEquiv j.hom) z :=
    fun j z => ConcreteCategory.congr_hom (hX.fac cφ j) z
  refine ⟨⟨φ, ?_, ?_⟩⟩
  · ext p
    induction p using Quot.ind with
    | mk p =>
      obtain ⟨j, x, y⟩ := p
      change φ ((leg M' I j.unop x).app e y) = q j.unop x y
      have h := hφ (CostructuredArrow.mk (coyonedaEquiv.symm x)) y
      exact h.trans (congrArg (fun z => q (unop j) z y) (coyonedaEquiv.apply_symm_apply x))
  · refine hX.hom_ext fun j => ?_
    ext z
    change b (φ ((α.app j.left ≫ L.map j.hom).app e z)) = (α.app j.left ≫ L.map j.hom).app e z
    rw [hφ, hb]
    simp [leg, unit]
    rfl

instance (M : Paper.Prof.{u} C D) (M' : Paper.Prof.{u} D ℰ) : IsIso (bridgeHom M M') := by
  have : ∀ c, IsIso ((bridgeHom M M').app c) := fun c => by
    have := fun e => isIso_bridgeHom_app_app M M' c e
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- **The bridge.** `M ⊙ M′ ≅ M ⋙ Lan_y M′`. -/
noncomputable def bridge (M : Paper.Prof.{u} C D) (M' : Paper.Prof.{u} D ℰ) :
    Paper.tensor M M' ≅ M ⋙ (coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M' :=
  asIso (bridgeHom M M')

theorem bridge_natLeft {M₁ M₂ : Paper.Prof.{u} C D} (a : M₁ ⟶ M₂) (M' : Paper.Prof.{u} D ℰ) :
    (Paper.profEquiv C ℰ).inverse.map
        (Profunctor.whiskerRight _ ((Paper.profEquiv C D).functor.map a)) ≫
      (bridge M₂ M').hom =
    (bridge M₁ M').hom ≫ Functor.whiskerRight a ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.obj M') := by
  ext c e x
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨j, x, y⟩ := p
    exact (ConcreteCategory.congr_hom
      (congr_app (leg_natI M' (a.app c) j.unop x) e) y).symm

theorem bridge_natRight (M : Paper.Prof.{u} C D) {M'₁ M'₂ : Paper.Prof.{u} D ℰ} (b : M'₁ ⟶ M'₂) :
    (Paper.profEquiv C ℰ).inverse.map
        (Profunctor.whiskerLeft _ ((Paper.profEquiv D ℰ).functor.map b)) ≫
      (bridge M M'₂).hom =
    (bridge M M'₁).hom ≫ Functor.whiskerLeft M ((coyoneda : Dᵒᵖ ⥤ D ⥤ Type u).lan.map b) := by
  ext c e x
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨j, x, y⟩ := p
    exact ConcreteCategory.congr_hom
      (congr_app (leg_natN b (M.obj c) j.unop x) e) y

end Bridge

end AlgDB.LanCoyo
