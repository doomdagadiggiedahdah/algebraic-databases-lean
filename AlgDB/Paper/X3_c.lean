import AlgDB.Paper.X3_b
import AlgDB.Paper.D3_11
import AlgDB.Paper.S2_5
import AlgDB.Paper.LanCoyoneda
import AlgDB.Paper.TensorLan

/-!
# X3.c: `⊗` is a left action of `ℙrof` on `Prof×`

Paper `ref/paper.txt` line 1904 (after Def 3.11), summary: the left tensor extends to a functor ⊗
(21), and one checks it is a left action of ℙrof on Prof× (⊗ respects ℙrof's units and
composition).

Encoding: `M : 𝒞 ⇸ 𝒟` is `𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u` (`Paper.Prof`), `N : 𝒟 ⇸ 𝒯` algebraic is
`𝒟ᵒᵖ ⥤ 𝒯-Alg`; `⊙` is `Paper.tensor` (S2.5, transported from Mathlib's `Profunctor.comp`),
`Hom_𝒟` is `Paper.homProf 𝒟 = coyoneda`, `⊗` is `leftTensor` (D3.11).
"Extended to a functor": `leftTensorMap` (action on 2-cells in both arguments), with functor laws.
"Left action": unitor `Hom ⊗ N ≅ N` natural in `N`, associator `(M ⊙ M′) ⊗ N ≅ M ⊗ (M′ ⊗ N)`
natural in `M`, `M′` and `N`.
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯] {𝒞 : Type u} [SmallCategory 𝒞]
  {𝒟 : Type u} [SmallCategory 𝒟] {ℰ : Type u} [SmallCategory ℰ]

attribute [local instance] alg_hasColimits

/-- `⊗` on morphisms: `a ⊗ n : M₁ ⊗ N₁ ⟶ M₂ ⊗ N₂`. -/
noncomputable def leftTensorMap {M₁ M₂ : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u} {N₁ N₂ : 𝒟ᵒᵖ ⥤ Alg 𝒯}
    (a : M₁ ⟶ M₂) (n : N₁ ⟶ N₂) : leftTensor M₁ N₁ ⟶ leftTensor M₂ N₂ :=
  Functor.whiskerRight a (lambdaTimes N₁) ≫
    Functor.whiskerLeft M₂ ((coyoneda : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u).lan.map n)

/-- **X3.c (⊗ is a functor: identities).** -/
theorem leftTensorMap_id (M : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u) (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) :
    leftTensorMap (𝟙 M) (𝟙 N) = 𝟙 (leftTensor M N) := by
  dsimp only [leftTensorMap, leftTensor]
  ext c : 2
  simp
  rfl

/-- **X3.c (⊗ is a functor: composition).** -/
theorem leftTensorMap_comp {M₁ M₂ M₃ : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u} {N₁ N₂ N₃ : 𝒟ᵒᵖ ⥤ Alg 𝒯}
    (a : M₁ ⟶ M₂) (a' : M₂ ⟶ M₃) (n : N₁ ⟶ N₂) (n' : N₂ ⟶ N₃) :
    leftTensorMap (a ≫ a') (n ≫ n') = leftTensorMap a n ≫ leftTensorMap a' n' := by
  let K : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u := coyoneda
  ext c : 2
  change (K.lan.obj N₁).map (a.app c ≫ a'.app c) ≫ (K.lan.map (n ≫ n')).app (M₃.obj c) =
    ((K.lan.obj N₁).map (a.app c) ≫ (K.lan.map n).app (M₂.obj c)) ≫
      ((K.lan.obj N₂).map (a'.app c) ≫ (K.lan.map n').app (M₃.obj c))
  have hn := (K.lan.map n).naturality (a'.app c)
  rw [Functor.map_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
    reassoc_of% hn]

/-- `⊙` on morphisms in the left argument. -/
noncomputable def tensorMapLeft {M₁ M₂ : Paper.Prof.{u} 𝒞 𝒟} (a : M₁ ⟶ M₂)
    (M' : Paper.Prof.{u} 𝒟 ℰ) : Paper.tensor M₁ M' ⟶ Paper.tensor M₂ M' :=
  (Paper.profEquiv 𝒞 ℰ).inverse.map
    (Profunctor.whiskerRight _ ((Paper.profEquiv 𝒞 𝒟).functor.map a))

/-- `⊙` on morphisms in the right argument. -/
noncomputable def tensorMapRight (M : Paper.Prof.{u} 𝒞 𝒟) {M'₁ M'₂ : Paper.Prof.{u} 𝒟 ℰ}
    (b : M'₁ ⟶ M'₂) : Paper.tensor M M'₁ ⟶ Paper.tensor M M'₂ :=
  (Paper.profEquiv 𝒞 ℰ).inverse.map
    (Profunctor.whiskerLeft _ ((Paper.profEquiv 𝒟 ℰ).functor.map b))

/-- **X3.c (unit).** `Hom_𝒟 ⊗ N ≅ N`. -/
theorem leftTensor_homProf (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) :
    Nonempty (leftTensor (Paper.homProf 𝒟) N ≅ N) :=
  ⟨LanCoyo.unitIso N⟩

/-- **X3.c (unit, natural in `N`).** -/
theorem leftTensor_homProf_natural :
    ∃ lu : ∀ N : 𝒟ᵒᵖ ⥤ Alg 𝒯, leftTensor (Paper.homProf 𝒟) N ≅ N,
      ∀ {N₁ N₂ : 𝒟ᵒᵖ ⥤ Alg 𝒯} (n : N₁ ⟶ N₂),
        leftTensorMap (𝟙 _) n ≫ (lu N₂).hom = (lu N₁).hom ≫ n := by
  refine ⟨fun N => LanCoyo.unitIso N, fun {N₁ N₂} n => ?_⟩
  let K : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u := coyoneda
  change (Functor.whiskerRight (𝟙 K) (K.lan.obj N₁) ≫ Functor.whiskerLeft K (K.lan.map n)) ≫
      inv (K.lanUnit.app N₂) = inv (K.lanUnit.app N₁) ≫ n
  rw [Functor.whiskerRight_id', Category.id_comp, IsIso.comp_inv_eq, Category.assoc,
    IsIso.eq_inv_comp]
  exact (K.lanUnit.naturality n).symm

theorem leftTensorMap_id_app {M₁ M₂ : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u} (x : M₁ ⟶ M₂) (N : 𝒟ᵒᵖ ⥤ Alg 𝒯)
    (c : 𝒞ᵒᵖ) :
    (leftTensorMap x (𝟙 N)).app c = ((coyoneda : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u).lan.obj N).map (x.app c) := by
  let K : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u := coyoneda
  change (K.lan.obj N).map (x.app c) ≫ (K.lan.map (𝟙 N)).app (M₂.obj c) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

theorem leftTensorMap_id_left_app (M : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u) {N₁ N₂ : 𝒟ᵒᵖ ⥤ Alg 𝒯} (n : N₁ ⟶ N₂)
    (c : 𝒞ᵒᵖ) :
    (leftTensorMap (𝟙 M) n).app c = ((coyoneda : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u).lan.map n).app (M.obj c) := by
  let K : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u := coyoneda
  change (K.lan.obj N₁).map (𝟙 (M.obj c)) ≫ (K.lan.map n).app (M.obj c) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

theorem leftTensorMap_id_eq {M₁ M₂ : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u} (x : M₁ ⟶ M₂) (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) :
    leftTensorMap x (𝟙 N) =
      Functor.whiskerRight x ((coyoneda : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u).lan.obj N) := by
  ext c : 2
  rw [leftTensorMap_id_app]
  rfl

theorem leftTensorMap_id_left_eq (M : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u) {N₁ N₂ : 𝒟ᵒᵖ ⥤ Alg 𝒯} (n : N₁ ⟶ N₂) :
    leftTensorMap (𝟙 M) n =
      Functor.whiskerLeft M ((coyoneda : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u).lan.map n) := by
  ext c : 2
  rw [leftTensorMap_id_left_app]
  rfl

/-- The associator `(M ⊙ M′) ⊗ N ≅ M ⊗ (M′ ⊗ N)`: the bridge `M ⊙ M′ ≅ M ⋙ Λ_{M′}` followed by
`Λ_{M′} ⋙ Λ×_N ≅ Λ×_{M′ ⊗ N}` (`Λ×_N` is cocontinuous). -/
noncomputable def tensorAssoc (M : Paper.Prof.{u} 𝒞 𝒟) (M' : Paper.Prof.{u} 𝒟 ℰ)
    (N : ℰᵒᵖ ⥤ Alg 𝒯) : leftTensor (Paper.tensor M M') N ≅ leftTensor M (leftTensor M' N) :=
  Functor.isoWhiskerRight (LanCoyo.bridge M M') ((coyoneda : ℰᵒᵖ ⥤ ℰ ⥤ Type u).lan.obj N) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft M (LanCoyo.compIso M' ((coyoneda : ℰᵒᵖ ⥤ ℰ ⥤ Type u).lan.obj N))

theorem tensorAssoc_hom_app (M : Paper.Prof.{u} 𝒞 𝒟) (M' : Paper.Prof.{u} 𝒟 ℰ)
    (N : ℰᵒᵖ ⥤ Alg 𝒯) (c : 𝒞ᵒᵖ) :
    (tensorAssoc M M' N).hom.app c =
      ((coyoneda : ℰᵒᵖ ⥤ ℰ ⥤ Type u).lan.obj N).map ((LanCoyo.bridge M M').hom.app c) ≫
        (LanCoyo.compIso M' ((coyoneda : ℰᵒᵖ ⥤ ℰ ⥤ Type u).lan.obj N)).hom.app (M.obj c) := by
  change _ ≫ 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

/-- **X3.c (associativity).** `(M ⊙ M′) ⊗ N ≅ M ⊗ (M′ ⊗ N)`. -/
theorem leftTensor_tensor (M : Paper.Prof.{u} 𝒞 𝒟) (M' : Paper.Prof.{u} 𝒟 ℰ)
    (N : ℰᵒᵖ ⥤ Alg 𝒯) :
    Nonempty (leftTensor (Paper.tensor M M') N ≅ leftTensor M (leftTensor M' N)) :=
  ⟨tensorAssoc M M' N⟩

/-- **X3.c (associativity, natural in `M`, `M′` and `N`).** -/
theorem leftTensor_tensor_natural :
    ∃ α : ∀ (M : Paper.Prof.{u} 𝒞 𝒟) (M' : Paper.Prof.{u} 𝒟 ℰ) (N : ℰᵒᵖ ⥤ Alg 𝒯),
        leftTensor (Paper.tensor M M') N ≅ leftTensor M (leftTensor M' N),
      (∀ {M₁ M₂ : Paper.Prof.{u} 𝒞 𝒟} (a : M₁ ⟶ M₂) M' N,
        leftTensorMap (tensorMapLeft a M') (𝟙 N) ≫ (α M₂ M' N).hom =
          (α M₁ M' N).hom ≫ leftTensorMap a (𝟙 _)) ∧
      (∀ M {M'₁ M'₂ : Paper.Prof.{u} 𝒟 ℰ} (b : M'₁ ⟶ M'₂) N,
        leftTensorMap (tensorMapRight M b) (𝟙 N) ≫ (α M M'₂ N).hom =
          (α M M'₁ N).hom ≫ leftTensorMap (𝟙 M) (leftTensorMap b (𝟙 N))) ∧
      (∀ M M' {N₁ N₂ : ℰᵒᵖ ⥤ Alg 𝒯} (n : N₁ ⟶ N₂),
        leftTensorMap (𝟙 _) n ≫ (α M M' N₂).hom =
          (α M M' N₁).hom ≫ leftTensorMap (𝟙 M) (leftTensorMap (𝟙 M') n)) := by
  let K : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u := coyoneda
  let Kℰ : ℰᵒᵖ ⥤ ℰ ⥤ Type u := coyoneda
  refine ⟨tensorAssoc, ?_, ?_, ?_⟩
  · intro M₁ M₂ a M' N
    ext c : 2
    have hb := congr_app (show tensorMapLeft a M' ≫ (LanCoyo.bridge M₂ M').hom = _ from
      LanCoyo.bridge_natLeft a M') c
    rw [NatTrans.comp_app, NatTrans.comp_app] at hb
    rw [NatTrans.comp_app, NatTrans.comp_app, leftTensorMap_id_app, leftTensorMap_id_app,
      tensorAssoc_hom_app, tensorAssoc_hom_app]
    dsimp only [leftTensor, lambdaTimes, Functor.comp_obj]
    rw [← Category.assoc, ← Functor.map_comp, hb,
      Functor.map_comp, Category.assoc, Category.assoc]
    congr 1
    exact (LanCoyo.compIso M' (Kℰ.lan.obj N)).hom.naturality (a.app c)
  · intro M M'₁ M'₂ b N
    ext c : 2
    have hb := congr_app (show tensorMapRight M b ≫ (LanCoyo.bridge M M'₂).hom = _ from
      LanCoyo.bridge_natRight M b) c
    rw [NatTrans.comp_app, NatTrans.comp_app] at hb
    have hc := congr_app (LanCoyo.compIso_natG b (Kℰ.lan.obj N)) (M.obj c)
    rw [NatTrans.comp_app, NatTrans.comp_app] at hc
    rw [NatTrans.comp_app, NatTrans.comp_app, leftTensorMap_id_app, leftTensorMap_id_left_app,
      tensorAssoc_hom_app, tensorAssoc_hom_app]
    dsimp only [leftTensor, lambdaTimes, Functor.comp_obj]
    rw [← Category.assoc, ← Functor.map_comp, hb,
      Functor.map_comp, Category.assoc, Category.assoc, leftTensorMap_id_eq]
    congr 1
  · intro M M' N₁ N₂ n
    ext c : 2
    have hc := congr_app (LanCoyo.compIso_natH M' (Kℰ.lan.map n)) (M.obj c)
    rw [NatTrans.comp_app, NatTrans.comp_app] at hc
    rw [NatTrans.comp_app, NatTrans.comp_app, leftTensorMap_id_left_app, leftTensorMap_id_left_app,
      tensorAssoc_hom_app, tensorAssoc_hom_app]
    dsimp only [leftTensor, lambdaTimes, Functor.comp_obj]
    rw [← Category.assoc,
      ← (Kℰ.lan.map n).naturality, Category.assoc, leftTensorMap_id_left_eq]
    exact (congrArg (fun t => _ ≫ t) hc).trans (Category.assoc _ _ _).symm

end AlgDB
