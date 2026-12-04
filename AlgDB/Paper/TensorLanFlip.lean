import AlgDB.Paper.TensorLan

/-!
# Helper (w-reflect): the dual bridge `(M ⊙ N)ᵀ ≅ Nᵀ ⋙ Lan_y Mᵀ` (Yoneda version)
-/

universe u u₁

namespace AlgDB.LanCoyo

open CategoryTheory Limits Opposite

variable {J : Type u} [SmallCategory J] {E : Type u₁} [Category.{u} E] [HasColimitsOfSize.{u, u} E]

/-- The unit `N ⟶ y ⋙ Lan_y N` (Yoneda), typed through `lan.obj`. -/
noncomputable def unit' (N : J ⥤ E) :
    N ⟶ (yoneda : J ⥤ Jᵒᵖ ⥤ Type u) ⋙ (yoneda : J ⥤ Jᵒᵖ ⥤ Type u).lan.obj N :=
  (yoneda : J ⥤ Jᵒᵖ ⥤ Type u).leftKanExtensionUnit N

/-- The leg `N(d) ⟶ (Lan_y N) I` indexed by `x ∈ I(d)`. -/
noncomputable def leg' (N : J ⥤ E) (I : Jᵒᵖ ⥤ Type u) (d : J) (x : I.obj (op d)) :
    N.obj d ⟶ ((yoneda : J ⥤ Jᵒᵖ ⥤ Type u).lan.obj N).obj I :=
  (unit' N).app d ≫ ((yoneda : J ⥤ Jᵒᵖ ⥤ Type u).lan.obj N).map (yonedaEquiv.symm x)

theorem leg'_map (N : J ⥤ E) (I : Jᵒᵖ ⥤ Type u) {d d' : J} (g : d ⟶ d') (x : I.obj (op d')) :
    N.map g ≫ leg' N I d' x = leg' N I d (I.map g.op x) := by
  unfold leg'
  rw [← Category.assoc, (unit' N).naturality g, yonedaEquiv_symm_map, Functor.map_comp,
    Category.assoc]
  rfl

theorem leg'_natI (N : J ⥤ E) {I I' : Jᵒᵖ ⥤ Type u} (h : I ⟶ I') (d : J) (x : I.obj (op d)) :
    leg' N I d x ≫ ((yoneda : J ⥤ Jᵒᵖ ⥤ Type u).lan.obj N).map h =
      leg' N I' d (h.app (op d) x) := by
  have hc : yonedaEquiv.symm x ≫ h = yonedaEquiv.symm (h.app (op d) x) :=
    yonedaEquiv.injective (by rw [yonedaEquiv_comp]; simp)
  unfold leg'
  rw [Category.assoc, ← Functor.map_comp, hc]

section Bridge'

variable {C D ℰ : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory ℰ]

/-- The comparison `(M ⊙ N)ᵀ ⟶ Nᵀ ⋙ Lan_y Mᵀ`, `[d, x, y] ↦ leg_y(x)`. -/
noncomputable def bridgeHom' (M : Paper.Prof.{u} C D) (N : Paper.Prof.{u} D ℰ) :
    (Paper.tensor M N).flip ⟶ N.flip ⋙ (yoneda : D ⥤ Dᵒᵖ ⥤ Type u).lan.obj M.flip where
  app e :=
    { app c := TypeCat.ofHom (Quot.lift
        (fun p => (leg' M.flip (N.flip.obj e) p.1.unop p.2.2).app c p.2.1)
        (by
          intro a b h
          cases h with
          | mk f x =>
            exact ConcreteCategory.congr_hom
              (congr_app (leg'_map M.flip (N.flip.obj e) f.unop x.2) c) x.1))
      naturality c c' f := by
        ext x
        induction x using Quot.ind with
        | mk p =>
          obtain ⟨j, x, y⟩ := p
          have hQ : ∀ z, ((((Paper.profEquiv D ℰ).functor.obj N).obj j).map
              (𝟙 (unop ((opOpEquivalence ℰ).inverse.obj e))).op) z = z := fun z => by simp
          change ((leg' M.flip (N.flip.obj e) j.unop
              (((((Paper.profEquiv D ℰ).functor.obj N).obj j).map
                (𝟙 (unop ((opOpEquivalence ℰ).inverse.obj e))).op) y)).app c')
              ((((Paper.profEquiv C D).functor.obj M).map f).app (op j) x) = _
          rw [hQ]
          exact ConcreteCategory.congr_hom ((leg' M.flip (N.flip.obj e) j.unop y).naturality f) x }
  naturality e e' g := by
    ext c x
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨j, x, y⟩ := p
      have hP : ∀ z, ((((Paper.profEquiv C D).functor.obj M).map (𝟙 c)).app (op j)) z = z :=
        fun z => by simp
      change ((leg' M.flip (N.flip.obj e') j.unop (((N.obj j).map g) y)).app c)
          ((((Paper.profEquiv C D).functor.obj M).map (𝟙 c)).app (op j) x) = _
      rw [hP]
      exact (ConcreteCategory.congr_hom
        (congr_app (leg'_natI M.flip (N.flip.map g) j.unop y) c) x).symm

theorem isIso_bridgeHom'_app_app (M : Paper.Prof.{u} C D) (N : Paper.Prof.{u} D ℰ) (e : ℰ)
    (c : Cᵒᵖ) : IsIso (((bridgeHom' M N).app e).app c) := by
  let K : D ⥤ Dᵒᵖ ⥤ Type u := yoneda
  let I := N.flip.obj e
  let L := K.lan.obj M.flip
  let α : M.flip ⟶ K ⋙ L := K.leftKanExtensionUnit M.flip
  let hP := Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit K M.flip I
  let hX := isColimitOfPreserves ((evaluation Cᵒᵖ (Type u)).obj c) hP
  let T := ((Paper.tensor M N).obj c).obj e
  let q : ∀ d : D, I.obj (op d) → (M.obj c).obj d → T := fun d y x =>
    Quot.mk _ ⟨op d, (x, y)⟩
  have hq : ∀ {d d' : D} (g : d ⟶ d') (y : I.obj (op d')) (x : (M.obj c).obj d),
      q d' y ((M.obj c).map g x) = q d (I.map g.op y) x := by
    intro d d' g y x
    apply Quot.sound
    exact Types.coendRel.mk (F := ((Paper.profEquiv C D).functor.obj M).compDiagram
      ((Paper.profEquiv D ℰ).functor.obj N) c (unop ((opOpEquivalence ℰ).inverse.obj e)))
      g.op (x, y)
  let b := ((bridgeHom' M N).app e).app c
  have hb : ∀ d y x, b (q d y x) = (leg' M.flip I d y).app c x := fun _ _ _ => rfl
  let cφ : Cocone ((CostructuredArrow.proj K I ⋙ M.flip) ⋙ (evaluation Cᵒᵖ (Type u)).obj c) :=
    { pt := T
      ι :=
        { app := fun j => TypeCat.ofHom fun x => q j.left (yonedaEquiv j.hom) x
          naturality := fun j j' n => by
            ext z
            change q _ (yonedaEquiv j'.hom) ((M.obj c).map n.left z) =
              q _ (yonedaEquiv j.hom) z
            rw [hq]
            congr 1
            rw [← CostructuredArrow.w n]
            change _ = yonedaEquiv (yoneda.map n.left ≫ j'.hom)
            rw [← yonedaEquiv_naturality] } }
  let φ : (L.obj I).obj c ⟶ T := hX.desc cφ
  have hφ : ∀ (j : CostructuredArrow K I) z,
      φ ((α.app j.left ≫ L.map j.hom).app c z) = q j.left (yonedaEquiv j.hom) z :=
    fun j z => ConcreteCategory.congr_hom (hX.fac cφ j) z
  refine ⟨⟨φ, ?_, ?_⟩⟩
  · ext p
    induction p using Quot.ind with
    | mk p =>
      obtain ⟨j, x, y⟩ := p
      change φ ((leg' M.flip I j.unop y).app c x) = q j.unop y x
      have h := hφ (CostructuredArrow.mk ((@yonedaEquiv D _ (unop j) I).symm y)) x
      exact h.trans (congrArg (fun z => q (unop j) z x) ((@yonedaEquiv D _ (unop j) I).apply_symm_apply y))
  · refine hX.hom_ext fun j => ?_
    ext z
    change b (φ ((α.app j.left ≫ L.map j.hom).app c z)) = (α.app j.left ≫ L.map j.hom).app c z
    rw [hφ, hb]
    simp [leg', unit']
    rfl

instance (M : Paper.Prof.{u} C D) (N : Paper.Prof.{u} D ℰ) : IsIso (bridgeHom' M N) := by
  have : ∀ e, IsIso ((bridgeHom' M N).app e) := fun e => by
    have := fun c => isIso_bridgeHom'_app_app M N e c
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- **The dual bridge.** `(M ⊙ N)ᵀ ≅ Nᵀ ⋙ Lan_y Mᵀ`. -/
noncomputable def bridge' (M : Paper.Prof.{u} C D) (N : Paper.Prof.{u} D ℰ) :
    (Paper.tensor M N).flip ≅ N.flip ⋙ (yoneda : D ⥤ Dᵒᵖ ⥤ Type u).lan.obj M.flip :=
  asIso (bridgeHom' M N)

end Bridge'

end AlgDB.LanCoyo
