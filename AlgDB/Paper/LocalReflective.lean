import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Limits.Types.PreservesLimit

/-!
# Functors sending a small family of cones to limits form a reflective subcategory

Shared infrastructure for X3.a and X6.a (proof-plan (b), route 1).

* `isRightAdjoint_ι_isLocal_of_isLocallyPresentable`: in a locally presentable category, the
  `W`-local objects for a small `W` form a reflective subcategory (orthogonal reflection).
* `isLocal_eq_sendsToLimits`: for a small family of cones `c i` in a small category `D`, the
  functors `G : D ⥤ Type u` with `G.mapCone (c i)` a limit for all `i` are exactly the
  `W`-local objects for a small `W` (via `Presheaf.nonempty_isLimit_mapCone_iff`, transported
  along `D ≌ Dᵒᵖᵒᵖ`).
* `isRightAdjoint_ι_sendsToLimits`: hence that full subcategory is reflective.
-/

universe w v u

namespace AlgDB

open CategoryTheory Limits Opposite

/-- Orthogonal reflection: in a locally `w`-presentable category, the full subcategory of
`W`-local objects, for a `w`-small `W`, is reflective. -/
theorem isRightAdjoint_ι_isLocal_of_isLocallyPresentable {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] [LocallySmall.{w} C] (W : MorphismProperty C)
    [MorphismProperty.IsSmall.{w} W] : W.isLocal.ι.IsRightAdjoint := by
  let obj : W.toSet ⊕ W.toSet → C := Sum.elim (fun a => a.1.left) (fun a => a.1.right)
  choose κ hκ' hκ using fun a => Functor.IsAccessible.exists_cardinal.{w} (coyoneda.obj (op (obj a)))
  obtain ⟨κ', h₃, h₄⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    (fun a => (κ a).ord.ToType)
  have : Fact κ'.IsRegular := ⟨h₃⟩
  have key : ∀ a, IsCardinalPresentable (obj a) κ' := by
    intro a
    have h := h₄ a
    simp only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] at h
    have := hκ' a
    have : IsCardinalPresentable (obj a) (κ a) := hκ a
    exact isCardinalPresentable_of_le _ h.le
  exact MorphismProperty.isRightAdjoint_ι_isLocal W κ'
    (fun X Y f hf => ⟨key (.inl ⟨Arrow.mk f, hf⟩), key (.inr ⟨Arrow.mk f, hf⟩)⟩)

/-- Precomposition with `f` is bijective iff precomposition with `Φ.map f` is, for fully
faithful `Φ`. -/
lemma bijective_precomp_map_iff {C D : Type*} [Category C] [Category D] {Φ : C ⥤ D}
    (hΦ : Φ.FullyFaithful) {X Y : C} (f : X ⟶ Y) (Z : C) :
    Function.Bijective (fun g : Y ⟶ Z => f ≫ g) ↔
      Function.Bijective (fun g : Φ.obj Y ⟶ Φ.obj Z => Φ.map f ≫ g) := by
  have h : (fun g : Φ.obj Y ⟶ Φ.obj Z => Φ.map f ≫ g) ∘ hΦ.homEquiv =
      hΦ.homEquiv ∘ (fun g : Y ⟶ Z => f ≫ g) := by
    funext g; simp
  rw [← Function.Bijective.of_comp_iff _ hΦ.homEquiv.bijective, h,
    Function.Bijective.of_comp_iff' hΦ.homEquiv.bijective]

variable {D : Type u} [SmallCategory D] {ι : Type u} {J : ι → Type} [∀ i, SmallCategory (J i)]
  {K : ∀ i, J i ⥤ D} (c : ∀ i, Cone (K i))

/-- The functors `D ⥤ Type u` sending every cone `c i` to a limit cone. -/
def SendsToLimits : ObjectProperty (D ⥤ Type u) :=
  fun G => ∀ i, Nonempty (IsLimit (G.mapCone (c i)))

/-- The precomposition equivalence `(Dᵒᵖᵒᵖ ⥤ Type u) ≌ (D ⥤ Type u)`. -/
noncomputable abbrev opOpPrecomp (D : Type u) [SmallCategory D] :
    (Dᵒᵖᵒᵖ ⥤ Type u) ≌ (D ⥤ Type u) :=
  (opOpEquivalence D).congrLeft

/-- The test map for the cone `c i`, as a map in `D ⥤ Type u`. -/
noncomputable def sendsToLimitsHom (i : ι) :=
  (opOpPrecomp D).functor.map
    (Presheaf.coconePtToShrinkYoneda.{u} ((opOp D).mapCone (c i)) (colimit.isColimit _))

/-- `SendsToLimits c` is the class of `W`-local objects for the small family `W` of test maps. -/
theorem sendsToLimits_eq_isLocal :
    SendsToLimits c = (MorphismProperty.ofHoms (sendsToLimitsHom c)).isLocal := by
  ext G
  have hi : ∀ i, Nonempty (IsLimit (G.mapCone (c i))) ↔
      Function.Bijective (fun g => sendsToLimitsHom c i ≫ g :
        ((opOpPrecomp D).functor.obj _ ⟶ G) → _) := by
    intro i
    have := Presheaf.nonempty_isLimit_mapCone_iff.{u} ((opOp D).mapCone (c i))
      (colimit.isColimit _) (unopUnop D ⋙ G)
    rw [MorphismProperty.isLocal_single_iff_bijective,
      bijective_precomp_map_iff (opOpPrecomp D).fullyFaithfulFunctor] at this
    exact this
  constructor
  · rintro h _ _ _ ⟨i⟩
    exact (hi i).1 (h i)
  · intro h i
    exact (hi i).2 (h _ (MorphismProperty.ofHoms.mk i))

/-- **Generic reflectivity lemma.** For a small category `D` and a `u`-small family of cones
`c i` (with small index categories), the full subcategory of `D ⥤ Type u` on functors sending
every `c i` to a limit cone is reflective. -/
theorem isRightAdjoint_ι_sendsToLimits : (SendsToLimits c).ι.IsRightAdjoint := by
  rw [sendsToLimits_eq_isLocal]
  exact isRightAdjoint_ι_isLocal_of_isLocallyPresentable.{u} _

/-- Index of the finite product diagrams `Discrete (Fin n) ⥤ E` that have a limit. -/
def FPIndex (E : Type u) [SmallCategory E] : Type u :=
  Σ n : ℕ, {F : Discrete (Fin n) ⥤ E // HasLimit F}

/-- The chosen limit cone of a finite product diagram, pushed along `A`. -/
noncomputable def fpCone {E : Type u} [SmallCategory E] (A : E ⥤ D) (i : FPIndex E) :
    Cone (i.2.1 ⋙ A) :=
  haveI := i.2.2
  A.mapCone (limit.cone i.2.1)

/-- `A ⋙ G` preserves finite products iff `G` sends the image under `A` of every chosen finite
product cone in `E` to a limit cone. -/
theorem preservesFiniteProducts_comp_iff {E : Type u} [SmallCategory E] (A : E ⥤ D)
    (G : D ⥤ Type u) :
    PreservesFiniteProducts (A ⋙ G) ↔ SendsToLimits (fpCone A) G := by
  constructor
  · rintro h ⟨n, K, hK⟩
    have := h.preserves n
    exact ⟨isLimitOfPreserves (A ⋙ G) (limit.isLimit K)⟩
  · intro h
    refine ⟨fun n => ⟨fun {K} => ?_⟩⟩
    by_cases hK : HasLimit K
    · obtain ⟨l⟩ := h ⟨n, K, hK⟩
      exact preservesLimit_of_preserves_limit_cone (limit.isLimit K) l
    · exact ⟨fun {c} hc => (hK ⟨⟨c, hc⟩⟩).elim⟩

end AlgDB
