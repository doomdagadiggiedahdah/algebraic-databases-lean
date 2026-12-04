import AlgDB.Paper.S2_1
import AlgDB.Paper.LanCoyoneda
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Types.End
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves

/-!
# S2.2: profunctors as matrices

Paper `ref/paper.txt` line 207 ff. (§2.2): "there is an equivalence between
• profunctors `M : 𝒞 ⇸ 𝒟`, • functors `M : 𝒞ᵒᵖ → Set^𝒟`, • functors `M : 𝒟 → Set^{𝒞ᵒᵖ}`,
• colimit-preserving functors `Λ_M : Set^𝒞 → Set^𝒟`, ... the functor `Λ_M` is obtained by
taking the left Kan extension of `M : 𝒞ᵒᵖ → Set^𝒟` along the Yoneda embedding
`y : 𝒞ᵒᵖ → Set^𝒞`. Using the pointwise formula ... `(Λ_M I)(d) = ∫^{c∈𝒞} I(c) × M(c, d)` (1)
... `Λ_M I = ∫^{c∈𝒞} I(c) · M(c)` (2)."

Formalisation: `Prof C D = Cᵒᵖ ⥤ D ⥤ Type u` is already the curried form (the first bullet is
definitional). `Λ_M := Lan_y M` and `Λ′_M := Lan_y M^flip` exactly as in the paper (no deviation:
the paper itself defines `Λ_M` as this Kan extension). The coend formulas (1), (2) are stated
literally with Mathlib coends (`Limits.Types.coend` in `Set`, `Limits.coend` in `Set^𝒟`), and
additionally as colimits over `y ↓ I` (the pointwise Kan extension formula).
All five bullets are stated, including the equivalences of categories.
-/

namespace AlgDB.Paper

open CategoryTheory Limits Opposite

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- `Λ_M : Set^𝒞 → Set^𝒟`, the left Kan extension of `M` along co-Yoneda `𝒞ᵒᵖ → Set^𝒞`. -/
noncomputable def lambdaProf (M : Prof.{u} C D) : (C ⥤ Type u) ⥤ (D ⥤ Type u) :=
  (coyoneda : Cᵒᵖ ⥤ C ⥤ Type u).lan.obj M

/-- The integrand `(c', c) ↦ I(c) · N(c')` (copower of `N(c')` by the set `I(c)`) of the coends
`∫^c I(c) · N(c)` in (2) and §3.8. -/
noncomputable def copowerIntegrand {J : Type u} [SmallCategory J] {E : Type*} [Category E]
    [HasCoproducts.{u} E] (N : Jᵒᵖ ⥤ E) (I : J ⥤ Type u) : Jᵒᵖ ⥤ J ⥤ E :=
  N ⋙ sigmaConst ⋙ (Functor.whiskeringLeft J (Type u) E).obj I

/-- The integrand `(c', c) ↦ I(c) × M(c', d)` of formula (1). -/
noncomputable def prodIntegrand (M : Prof.{u} C D) (I : C ⥤ Type u) (d : D) :
    Cᵒᵖ ⥤ C ⥤ Type u :=
  (M ⋙ (evaluation D (Type u)).obj d) ⋙ (MonoidalCategory.curriedTensor (Type u)).flip ⋙
    (Functor.whiskeringLeft C (Type u) (Type u)).obj I

/-- `Λ′_M : Set^{𝒟ᵒᵖ} → Set^{𝒞ᵒᵖ}`, the left Kan extension of `M : 𝒟 → Set^{𝒞ᵒᵖ}` along Yoneda. -/
noncomputable def lambdaProf' (M : Prof.{u} C D) : (Dᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u) :=
  (yoneda : D ⥤ Dᵒᵖ ⥤ Type u).lan.obj M.flip

/-- Colimit-preserving functors `Set^𝒞 → Set^𝒟`. -/
abbrev CocontFun (A B : Type*) [Category A] [Category B] :=
  ObjectProperty.FullSubcategory (fun L : A ⥤ B => PreservesColimitsOfSize.{u, u} L)

/-- **S2.2 (flip).** Functors `𝒞ᵒᵖ → Set^𝒟` ≃ functors `𝒟 → Set^{𝒞ᵒᵖ}`. -/
theorem S2_2_flip : Nonempty (Prof.{u} C D ≌ (D ⥤ Cᵒᵖ ⥤ Type u)) := by
  exact ⟨Functor.flipping⟩

/-- **S2.2 (Λ_M preserves colimits).** -/
theorem lambdaProf_preservesColimits (M : Prof.{u} C D) :
    PreservesColimitsOfSize.{u, u} (lambdaProf M) := by
  exact LanCoyo.preservesColimits M

/-- **S2.2 (Λ_M extends M).** `Λ_M ∘ y ≅ M`. -/
theorem coyoneda_comp_lambdaProf (M : Prof.{u} C D) :
    Nonempty ((coyoneda : Cᵒᵖ ⥤ C ⥤ Type u) ⋙ lambdaProf M ≅ M) := by
  exact ⟨LanCoyo.unitIso M⟩

/-- **S2.2 (every colimit-preserving functor is a Λ_M).** Together with
`coyoneda_comp_lambdaProf` this is the equivalence profunctors ≃ colimit-preserving functors. -/
theorem lambdaProf_unique (L : (C ⥤ Type u) ⥤ (D ⥤ Type u)) [PreservesColimitsOfSize.{u, u} L] :
    Nonempty (L ≅ lambdaProf ((coyoneda : Cᵒᵖ ⥤ C ⥤ Type u) ⋙ L)) := by
  obtain ⟨h0⟩ := (Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension
    (coyoneda : Cᵒᵖ ⥤ C ⥤ Type u)).mp inferInstance
  let E1 := (Functor.LeftExtension.postcompose₂ (coyoneda : Cᵒᵖ ⥤ C ⥤ Type u) coyoneda L).obj
    (Functor.LeftExtension.mk (𝟭 _) (Functor.rightUnitor (coyoneda : Cᵒᵖ ⥤ C ⥤ Type u)).inv)
  let h1 : E1.IsPointwiseLeftKanExtension := h0.postcompose L
  have := h1.isLeftKanExtension
  exact ⟨(Functor.leftKanExtensionUnique
    ((coyoneda : Cᵒᵖ ⥤ C ⥤ Type u).leftKanExtension (coyoneda ⋙ L))
    ((coyoneda : Cᵒᵖ ⥤ C ⥤ Type u).leftKanExtensionUnit (coyoneda ⋙ L)) E1.right E1.hom).symm⟩

/-- **S2.2, formula (2).** `Λ_M I ≅ ∫^c I(c) · M(c)`, as a colimit in `Set^𝒟` over `y ↓ I`. -/
theorem lambdaProf_obj_iso (M : Prof.{u} C D) (I : C ⥤ Type u) :
    Nonempty ((lambdaProf M).obj I ≅
      colimit (CostructuredArrow.proj (coyoneda : Cᵒᵖ ⥤ C ⥤ Type u) I ⋙ M)) := by
  exact ⟨(Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
    (coyoneda : Cᵒᵖ ⥤ C ⥤ Type u) M I).coconePointUniqueUpToIso (colimit.isColimit _)⟩

/-- **S2.2, formula (1).** `(Λ_M I)(d) ≅ ∫^c I(c) × M(c, d)`, as a colimit of sets over `y ↓ I`. -/
theorem lambdaProf_obj_obj_iso (M : Prof.{u} C D) (I : C ⥤ Type u) (d : D) :
    Nonempty (((lambdaProf M).obj I).obj d ≅
      colimit (CostructuredArrow.proj (coyoneda : Cᵒᵖ ⥤ C ⥤ Type u) I ⋙ M ⋙
        (evaluation D (Type u)).obj d)) := by
  exact ⟨(isColimitOfPreserves ((evaluation D (Type u)).obj d)
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
      (coyoneda : Cᵒᵖ ⥤ C ⥤ Type u) M I)).coconePointUniqueUpToIso (colimit.isColimit _)⟩

/-- **S2.2, formula (1), literally.** `(Λ_M I)(d) ≅ ∫^{c} I(c) × M(c, d)` (coend in `Set`). -/
theorem lambdaProf_obj_obj_iso_coend (M : Prof.{u} C D) (I : C ⥤ Type u) (d : D) :
    Nonempty (((lambdaProf M).obj I).obj d ≅ Types.coend.{u} (prodIntegrand M I d)) := by
  let K : Cᵒᵖ ⥤ C ⥤ Type u := coyoneda
  let L := K.lan.obj M
  let α : M ⟶ K ⋙ L := K.leftKanExtensionUnit M
  let hP := Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit K M I
  let hX := isColimitOfPreserves ((evaluation D (Type u)).obj d) hP
  let G := prodIntegrand M I d
  let leg : ∀ (c : C) (x : I.obj c), M.obj (op c) ⟶ L.obj I := fun c x =>
    α.app (op c) ≫ L.map (coyonedaEquiv.symm x)
  have hleg : ∀ {c c' : C} (g : c ⟶ c') (x : I.obj c),
      M.map g.op ≫ leg c x = leg c' (I.map g x) := by
    intro c c' g x
    simp only [leg]
    rw [coyonedaEquiv_symm_map, L.map_comp, ← Category.assoc (M.map g.op), α.naturality g.op]
    simp only [Category.assoc, Functor.comp_map]
    rfl
  let q : ∀ (c : C), I.obj c → (M.obj (op c)).obj d → Types.coend G := fun c x m =>
    Quot.mk _ ⟨c, ((x, m) : I.obj c × (M.obj (op c)).obj d)⟩
  have hq : ∀ {c c' : C} (g : c ⟶ c') (x : I.obj c) (m : (M.obj (op c')).obj d),
      q c x ((M.map g.op).app d m) = q c' (I.map g x) m := fun g x m =>
    Quot.sound (Types.coendRel.mk (F := G) g ((x, m) : I.obj _ × (M.obj (op _)).obj d))
  let ψ : Types.coend G ⟶ (L.obj I).obj d := TypeCat.ofHom (Quot.lift
    (fun p => (leg p.1 (p.2 : I.obj p.1 × (M.obj (op p.1)).obj d).1).app d
      (p.2 : I.obj p.1 × (M.obj (op p.1)).obj d).2)
    (by
      intro a b h
      cases h with
      | mk g y =>
        obtain ⟨x, m⟩ := (y : I.obj _ × (M.obj (op _)).obj d)
        change (leg _ x).app d ((M.map g.op).app d m) = (leg _ (I.map g x)).app d m
        rw [← hleg]
        rfl))
  have hψ : ∀ c x m, ψ (q c x m) = (leg c x).app d m := fun _ _ _ => rfl
  let cφ : Cocone ((CostructuredArrow.proj K I ⋙ M) ⋙ (evaluation D (Type u)).obj d) :=
    { pt := Types.coend G
      ι :=
        { app := fun j => TypeCat.ofHom fun m => q j.left.unop (coyonedaEquiv j.hom) m
          naturality := fun j j' n => by
            ext z
            change q _ (coyonedaEquiv j'.hom) ((M.map n.left).app d z) =
              q _ (coyonedaEquiv j.hom) z
            rw [← CostructuredArrow.w n]
            change _ = q _ (coyonedaEquiv (coyoneda.map n.left.unop.op ≫ j'.hom)) z
            rw [← coyonedaEquiv_naturality]
            exact hq n.left.unop _ z } }
  let φ : (L.obj I).obj d ⟶ Types.coend G := hX.desc cφ
  have hφ : ∀ (j : CostructuredArrow K I) z,
      φ ((α.app j.left ≫ L.map j.hom).app d z) = q j.left.unop (coyonedaEquiv j.hom) z :=
    fun j z => ConcreteCategory.congr_hom (hX.fac cφ j) z
  refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
  · refine hX.hom_ext fun j => ?_
    ext z
    change ψ (φ ((α.app j.left ≫ L.map j.hom).app d z)) = (α.app j.left ≫ L.map j.hom).app d z
    rw [hφ, hψ]
    simp [leg]
  · ext p
    induction p using Quot.ind with
    | mk p =>
      obtain ⟨c, y⟩ := p
      obtain ⟨x, m⟩ := (y : I.obj c × (M.obj (op c)).obj d)
      change φ ((leg c x).app d m) = q c x m
      have := hφ (CostructuredArrow.mk (coyonedaEquiv.symm x)) m
      simpa [leg] using this

/-- **S2.2, formula (2), literally.** `Λ_M I ≅ ∫^{c} I(c) · M(c)` (coend in `Set^𝒟`). -/
theorem lambdaProf_obj_iso_coend (M : Prof.{u} C D) (I : C ⥤ Type u) :
    Nonempty ((lambdaProf M).obj I ≅ coend (copowerIntegrand M I)) := by
  exact ⟨LanCoyo.coendIso M I⟩

/-- **S2.2 (equivalence, fourth bullet).** Profunctors `𝒞 ⇸ 𝒟` ≃ colimit-preserving functors
`Set^𝒞 → Set^𝒟`, via `M ↦ Λ_M`. -/
theorem S2_2_lambda :
    ∃ e : Prof.{u} C D ≌ CocontFun.{u} (C ⥤ Type u) (D ⥤ Type u),
      ∀ M, Nonempty ((e.functor.obj M).obj ≅ lambdaProf M) := by
  let K : Cᵒᵖ ⥤ C ⥤ Type u := coyoneda
  let G : Prof.{u} C D ⥤ CocontFun.{u} (C ⥤ Type u) (D ⥤ Type u) :=
    ObjectProperty.lift _ K.lan (fun M => lambdaProf_preservesColimits M)
  have hff : (K.lan (H := D ⥤ Type u)).FullyFaithful :=
    (K.lanAdjunction (D ⥤ Type u)).fullyFaithfulLOfIsIsoUnit
  have hG : G.FullyFaithful := Functor.FullyFaithful.ofCompFaithful (G := ObjectProperty.ι _) hff
  have := hG.full
  have := hG.faithful
  have : G.EssSurj := ⟨fun X => by
    have := X.property
    exact ⟨K ⋙ X.obj, ⟨ObjectProperty.isoMk _ (lambdaProf_unique X.obj).some.symm⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence, fun M => ⟨Iso.refl _⟩⟩

/-- **S2.2 (Λ′_M preserves colimits).** -/
theorem lambdaProf'_preservesColimits (M : Prof.{u} C D) :
    PreservesColimitsOfSize.{u, u} (lambdaProf' M) := by
  exact LanCoyo.preservesColimits' M.flip

/-- **S2.2 (Λ′_M extends M).** `Λ′_M ∘ y ≅ M : 𝒟 → Set^{𝒞ᵒᵖ}`. -/
theorem yoneda_comp_lambdaProf' (M : Prof.{u} C D) :
    Nonempty ((yoneda : D ⥤ Dᵒᵖ ⥤ Type u) ⋙ lambdaProf' M ≅ M.flip) := by
  exact ⟨(asIso ((yoneda : D ⥤ Dᵒᵖ ⥤ Type u).lanUnit.app M.flip)).symm⟩

/-- **S2.2 (every colimit-preserving `Set^{𝒟ᵒᵖ} → Set^{𝒞ᵒᵖ}` is a Λ′_M).** -/
theorem lambdaProf'_unique (L : (Dᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u))
    [PreservesColimitsOfSize.{u, u} L] :
    Nonempty (L ≅ lambdaProf' ((yoneda : D ⥤ Dᵒᵖ ⥤ Type u) ⋙ L).flip) := by
  obtain ⟨h0⟩ := (Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension
    (yoneda : D ⥤ Dᵒᵖ ⥤ Type u)).mp inferInstance
  let E1 := (Functor.LeftExtension.postcompose₂ (yoneda : D ⥤ Dᵒᵖ ⥤ Type u) yoneda L).obj
    (Functor.LeftExtension.mk (𝟭 _) (Functor.rightUnitor (yoneda : D ⥤ Dᵒᵖ ⥤ Type u)).inv)
  let h1 : E1.IsPointwiseLeftKanExtension := h0.postcompose L
  have := h1.isLeftKanExtension
  exact ⟨(Functor.leftKanExtensionUnique
    ((yoneda : D ⥤ Dᵒᵖ ⥤ Type u).leftKanExtension (yoneda ⋙ L))
    ((yoneda : D ⥤ Dᵒᵖ ⥤ Type u).leftKanExtensionUnit (yoneda ⋙ L)) E1.right E1.hom).symm⟩

/-- **S2.2 (equivalence, fifth bullet).** Profunctors `𝒞 ⇸ 𝒟` ≃ colimit-preserving functors
`Set^{𝒟ᵒᵖ} → Set^{𝒞ᵒᵖ}`, via `M ↦ Λ′_M`. -/
theorem S2_2_lambda' :
    ∃ e : Prof.{u} C D ≌ CocontFun.{u} (Dᵒᵖ ⥤ Type u) (Cᵒᵖ ⥤ Type u),
      ∀ M, Nonempty ((e.functor.obj M).obj ≅ lambdaProf' M) := by
  let K : D ⥤ Dᵒᵖ ⥤ Type u := yoneda
  let G : Prof.{u} C D ⥤ CocontFun.{u} (Dᵒᵖ ⥤ Type u) (Cᵒᵖ ⥤ Type u) :=
    ObjectProperty.lift _ (Functor.flipping.functor ⋙ K.lan)
      (fun M => lambdaProf'_preservesColimits M)
  have hff : (K.lan (H := Cᵒᵖ ⥤ Type u)).FullyFaithful :=
    (K.lanAdjunction (Cᵒᵖ ⥤ Type u)).fullyFaithfulLOfIsIsoUnit
  have hG : G.FullyFaithful := Functor.FullyFaithful.ofCompFaithful (G := ObjectProperty.ι _)
    (Functor.flipping.fullyFaithfulFunctor.comp hff)
  have := hG.full
  have := hG.faithful
  have : G.EssSurj := ⟨fun X => by
    have := X.property
    exact ⟨(K ⋙ X.obj).flip, ⟨ObjectProperty.isoMk _ (lambdaProf'_unique X.obj).some.symm⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence, fun M => ⟨Iso.refl _⟩⟩

end AlgDB.Paper
