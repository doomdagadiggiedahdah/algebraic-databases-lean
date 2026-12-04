import AlgDB.Defs.Instance
import AlgDB.Defs.Errata
import AlgDB.Warmup.YonedaDense
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Helpers for Prop 7.3 (`Δ_F ⊣ Π_F`), Thm 3.5(i) and Errata B.2 (agent p73)

Prop 7.3: in `StructuredArrow (ty t) F̃` the identity arrow is initial (the collage has no
arrows `ty → ent`, and `F̃` is the identity on the type side), so the pointwise Ran counit is an
iso on the type side, `(Ran_F̃ I) ∘ i_T ≅ I ∘ i_T`. Product preservation transfers along it.
The adjunction is `ranAdjunction` restricted to instances.
-/

universe u

namespace AlgDB.P7_3

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯} (F : SchemaMapping S T)

/-- Factorisation of a structured arrow out of a type-side object through the identity arrow. -/
def descTy (t : 𝒯) : ∀ Y : StructuredArrow (F.collage.obj (S.ιT.obj t)) F.collage,
    StructuredArrow.mk (𝟙 (F.collage.obj (S.ιT.obj t))) ⟶ Y
  | ⟨⟨⟨⟩⟩, .ent _, f⟩ => PEmpty.elim f
  | ⟨⟨⟨⟩⟩, .ty s, f⟩ =>
      StructuredArrow.homMk (f : (Schema.Collage.ty t : S.Collage) ⟶ Schema.Collage.ty s)
        (Category.id_comp (obj := 𝒯) f)

theorem descTy_uniq (t : 𝒯) : ∀ (Y : StructuredArrow (F.collage.obj (S.ιT.obj t)) F.collage)
    (m : StructuredArrow.mk (𝟙 (F.collage.obj (S.ιT.obj t))) ⟶ Y), m = descTy F t Y
  | ⟨⟨⟨⟩⟩, .ent _, f⟩, _ => PEmpty.elim f
  | ⟨⟨⟨⟩⟩, .ty _, _⟩, m => StructuredArrow.ext _ _
      ((Category.id_comp (obj := 𝒯) m.right).symm.trans (StructuredArrow.w m) : _)

/-- `StructuredArrow.mk (𝟙 (ty t))` is initial in `StructuredArrow (ty t) F̃`. -/
def isInitialTy (t : 𝒯) :
    IsInitial (StructuredArrow.mk (𝟙 (F.collage.obj (S.ιT.obj t)))) where
  desc c := descTy F t c.pt
  uniq c m _ := descTy_uniq F t c.pt m

/-- The Ran counit is an iso at every type-side object. -/
theorem isIso_ranCounit_ty (I : S.Collage ⥤ Type u) (t : 𝒯) :
    IsIso ((F.collage.ranCounit.app I).app (S.ιT.obj t)) := by
  have h := F.collage.isPointwiseRightKanExtensionRanCounit I (F.collage.obj (S.ιT.obj t))
  simpa using h.isIso_π_app_of_isInitial _ (isInitialTy F t)

/-- **Prop 7.3 (key step).** `Ran_F̃` takes `S`-instances to `T`-instances. -/
theorem ran_isInstance (I : S.Collage ⥤ Type u) (hI : IsInstance S I) :
    IsInstance T (F.collage.ran.obj I) := by
  let α : S.ιT ⋙ F.collage ⋙ F.collage.ran.obj I ⟶ S.ιT ⋙ I :=
    Functor.whiskerLeft S.ιT (F.collage.ranCounit.app I)
  have : ∀ t, IsIso (α.app t) := fun t => isIso_ranCounit_ty F I t
  have : IsIso α := NatIso.isIso_of_isIso_app _
  have : PreservesFiniteProducts (S.ιT ⋙ I) := hI
  exact preservesFiniteProducts_of_iso (asIso α).symm

/-- `Π_F`: `Ran_F̃` restricted to instances. -/
noncomputable def piF : Instance S ⥤ Instance T :=
  (IsInstance T).lift ((IsInstance S).ι ⋙ F.collage.ran)
    (fun I => ran_isInstance F I.obj I.property)

/-- `Δ_F ⊣ Π_F`, restricted from `ranAdjunction`. -/
noncomputable def adjPi : delta F ⊣ piF F :=
  (F.collage.ranAdjunction (Type u)).restrictFullyFaithful
    (IsInstance T).fullyFaithfulι (IsInstance S).fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- **Prop 7.3.** -/
theorem delta_isLeftAdjoint : (delta F).IsLeftAdjoint := (adjPi F).isLeftAdjoint

/-- **Thm 3.5(i)** for the project's `yAlg` (finite products not needed). -/
theorem yAlg_isDense : (yAlg 𝒯).IsDense :=
  haveI : (yAlg 𝒯 ⋙ (IsAlg 𝒯).ι).IsDense := (inferInstance : (coyoneda (C := 𝒯)).IsDense)
  Warmup.YonedaDense.isDense_of_comp_fullyFaithful (yAlg 𝒯) (IsAlg 𝒯).ι

/-- **Errata B.2** (FreeMonoid fragment). -/
theorem errata_B2' : Errata.F ≠ Errata.G ∧ Errata.cxt Errata.F = Errata.cxt Errata.G := by
  refine ⟨FreeMonoid.of_ne_one (), ?_⟩
  have h : Errata.relQ.mk' Errata.F = Errata.relQ.mk' Errata.G :=
    (Con.eq Errata.relQ).2 (ConGen.Rel.of _ _ ⟨rfl, rfl⟩)
  unfold Errata.cxt
  rw [h]

end AlgDB.P7_3
