import AlgDB.FunctorialSemantics.Interpretation
import AlgDB.FunctorialSemantics.Restriction

/-!
# Functorial semantics: the equivalence `Mod(T, C) ≌ FP(Syn T, C)`

For a multisorted equational theory `T = (S, E)` and a category `C` with chosen finite products,
the functor `Signature.Model.functor : Mod(T, C) ⥤ FP(Syn T, C)` (`Interpretation.lean`) and the
restriction `restrictFunctor : FP(Syn T, C) ⥤ Mod(T, C)` (`Restriction.lean`) are inverse
equivalences (Awodey–Bauer, *Introduction to Categorical Logic*, §1.1):

* `modelEquivalence : Signature.Model C E ≌ FPFunctor (CxtE E) C`.
* the unit has components `M.sort s ≅ M.sort s ⊗ 𝟙_ C` (the right unitor);
* the counit has components `Restriction.ctxIso F Γ`.

Consumers whose category only has `HasFiniteProducts` use
`letI := CartesianMonoidalCategory.ofHasFiniteProducts`.
-/

universe u v w

noncomputable section

namespace AlgDB.FunctorialSemantics

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgDB.Syntax

variable {S : Signature.{u}} {E : Set (Equation S)} {C : Type v} [Category.{w} C]
  [CartesianMonoidalCategory C]

/-- A family of isomorphisms `M.sort s ≅ N.sort s` commuting with the operations is an
isomorphism of `S`-structures. -/
def structureIsoMk {M N : S.Structure C} (e : ∀ s, M.sort s ≅ N.sort s)
    (comm : ∀ f, M.op f ≫ (e (S.cod f)).hom = ctxMap (fun s => (e s).hom) (S.dom f) ≫ N.op f) :
    M ≅ N where
  hom := ⟨fun s => (e s).hom, comm⟩
  inv := ⟨fun s => (e s).inv, fun f => by
    have h := congrArg (fun k => ctxMap (fun s => (e s).inv) (S.dom f) ≫ k ≫ (e (S.cod f)).inv)
      (comm f)
    have h1 : ctxMap (fun s => (e s).inv) (S.dom f) ≫ ctxMap (fun s => (e s).hom) (S.dom f) =
        𝟙 _ := by
      rw [← ctxMap_comp]; simp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    rw [← Category.assoc (ctxMap _ _) (ctxMap _ _), h1, Category.id_comp] at h
    exact h.symm⟩
  hom_inv_id := Signature.Structure.hom_ext fun s => (e s).hom_inv_id
  inv_hom_id := Signature.Structure.hom_ext fun s => (e s).inv_hom_id

/-- The unit iso `X ≅ X ⊗ 𝟙_ C` used for the sorts in the unit of the equivalence. -/
def tensorUnitIso (X : C) : X ≅ X ⊗ 𝟙_ C where
  hom := lift (𝟙 X) (toUnit X)
  inv := fst _ _
  hom_inv_id := by simp
  inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (toUnit_unique _ _)

section Unit

variable (M : Signature.Model C E)

/-- The interpretation of a one-term context morphism `[t]` is `⟨⟦t⟧, !⟩`. -/
theorem E_FS3_interp_singleCxt (N : S.Structure C) {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    CtxHom.interp N (singleCxt t) = lift (t.interp N) (toUnit _) :=
  CartesianMonoidalCategory.hom_ext _ _
    ((CtxHom.interp_proj N (singleCxt t) (Var.zero : Var [s] s)).trans (lift_fst _ _).symm)
    (toUnit_unique _ _)

/-- The unit components `M.sort s ≅ ⟦[s]⟧` for the structure of the functor of a model. -/
def E_FS3_unitSortIso (s : S.Srt) :
    M.obj.sort s ≅ Restriction.sortObj (Signature.Model.toFunctor M) s :=
  tensorUnitIso (M.obj.sort s)

/-- The comparison `ctxHom` of the functor of a model is the map induced by the unit isos. -/
theorem E_FS3_ctxMap_unitSortIso_eq_ctxHom (Γ : Ctx S) :
    ctxMap (A := M.obj.sort) (B := Restriction.sortObj (Signature.Model.toFunctor M))
      (fun s => (E_FS3_unitSortIso M s).hom) Γ =
      Restriction.ctxHom (Signature.Model.toFunctor M) Γ :=
  ctxObj_hom_ext _ _ _ fun s x => by
    refine (ctxMap_proj _ x).trans ((?_ : _ = CtxHom.interp M.obj (singleCxt (Term.var x))).trans
      (Restriction.ctxHom_proj (Signature.Model.toFunctor M) Γ x).symm)
    rw [E_FS3_interp_singleCxt]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [E_FS3_unitSortIso, tensorUnitIso])
      (toUnit_unique _ _)

/-- The unit of the equivalence at a model `M`: `M ≅ restrict (toFunctor M)` as structures. -/
def E_FS3_unitStructureIso :
    M.obj ≅ (FPFunctor.toModel ((Signature.Model.functor C E).obj M)).obj :=
  haveI := Signature.Model.preservesFiniteProducts_toFunctor M
  structureIsoMk (N := Restriction.structureOf (Signature.Model.toFunctor M))
    (E_FS3_unitSortIso M) fun f => by
    show M.obj.op f ≫ (E_FS3_unitSortIso M _).hom = _ ≫ ((Restriction.ctxIso
      (Signature.Model.toFunctor M) _).hom ≫ CtxHom.interp M.obj _)
    erw [E_FS3_ctxMap_unitSortIso_eq_ctxHom, Restriction.ctxHom_ctxIso_hom_assoc,
      E_FS3_interp_singleCxt, Term.interp_app]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (toUnit_unique _ _)
    simp [E_FS3_unitSortIso, tensorUnitIso]

end Unit

/-- The map `A s ⟶ ctxObj A [s]`, `x ↦ ⟨x, ⟩`; the hom of `tensorUnitIso`. -/
def E_FS3_unitHom (A : S.Srt → C) (s : S.Srt) : A s ⟶ ctxObj A [s] :=
  lift (𝟙 (A s)) (toUnit (A s))

/-- The unit isos are natural: `⟨𝟙, !⟩ ≫ ctxMap g [s] = g_s ≫ ⟨𝟙, !⟩`. -/
theorem E_FS3_unitHom_ctxMap {A B : S.Srt → C} (g : ∀ s, A s ⟶ B s) (s : S.Srt) :
    E_FS3_unitHom A s ≫ ctxMap g [s] = g s ≫ E_FS3_unitHom B s :=
  ctxObj_hom_ext _ _ _ fun s' x => by
    cases x with
    | zero =>
      rw [Category.assoc, ctxMap_proj, ← Category.assoc, Category.assoc]
      simp [E_FS3_unitHom]
    | succ y => cases y

/-- The unit `𝟭 ≅ functor ⋙ restrictFunctor` of the equivalence, with components
`M.sort s ≅ M.sort s ⊗ 𝟙_ C`. -/
def modelUnitIso : 𝟭 (Signature.Model C E) ≅ Signature.Model.functor C E ⋙ restrictFunctor :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (E_FS3_unitStructureIso M))
    fun {M N} h => by
      refine ObjectProperty.hom_ext _ (Signature.Structure.hom_ext fun s => ?_)
      exact (E_FS3_unitHom_ctxMap h.hom.app s).symm

theorem E_FS3_exists_map (X Y : Cxt S) (m : (Restriction.Q E).obj X ⟶ (Restriction.Q E).obj Y) :
    ∃ m₀ : X ⟶ Y, (Restriction.Q E).map m₀ = m :=
  ⟨Quot.out m, Quot.out_eq m⟩

/-- Naturality of `ctxIso` against the interpretation of a context morphism. -/
theorem E_FS3_interp_comp_ctxIso {Γ Θ : Ctx S} (F : CxtE E ⥤ C) [PreservesFiniteProducts F]
    (σ : CtxHom Γ Θ) :
    CtxHom.interp (Restriction.structureOf F) σ ≫ (Restriction.ctxIso F Θ).hom =
      (Restriction.ctxIso F Γ).hom ≫ F.map ((Restriction.Q E).map (σ : (⟨Γ⟩ : Cxt S) ⟶ ⟨Θ⟩)) := by
  have key : CtxHom.interp (Restriction.structureOf F) σ =
      (Restriction.ctxIso F Γ).hom ≫ F.map ((Restriction.Q E).map (σ : (⟨Γ⟩ : Cxt S) ⟶ ⟨Θ⟩)) ≫
        Restriction.ctxHom F Θ := by
    refine ctxObj_hom_ext (Restriction.sortObj F) _ _ fun s' x => ?_
    refine (CtxHom.interp_proj (Restriction.structureOf F) σ x).trans ?_
    show (σ x).interp (Restriction.structureOf F) = ((Restriction.ctxIso F Γ).hom ≫
      F.map ((Restriction.Q E).map (σ : (⟨Γ⟩ : Cxt S) ⟶ ⟨Θ⟩)) ≫ Restriction.ctxHom F Θ) ≫
        ctxProj (Restriction.sortObj F) x
    rw [Restriction.interp_structureOf, Category.assoc, Category.assoc, Restriction.ctxHom_proj,
      ← F.map_comp, ← (Restriction.Q E).map_comp, comp_singleCxt]
    rfl
  refine (congrArg (· ≫ (Restriction.ctxIso F Θ).hom) key).trans ?_
  show ((Restriction.ctxIso F Γ).hom ≫
      F.map ((Restriction.Q E).map (σ : (⟨Γ⟩ : Cxt S) ⟶ ⟨Θ⟩)) ≫ Restriction.ctxHom F Θ) ≫
        (Restriction.ctxIso F Θ).hom = _
  rw [Category.assoc, Category.assoc, Restriction.ctxHom_ctxIso_hom, Category.comp_id]

section Counit

variable (F : FPFunctor (CxtE E) C)

/-- The counit components `⟦Γ⟧ ≅ F ⟦Γ⟧` as a natural isomorphism
`toFunctor (restrict F) ≅ F`. -/
def E_FS3_counitNatIso : Signature.Model.toFunctor F.toModel ≅ F.obj :=
  haveI := F.property
  NatIso.ofComponents (fun X => Restriction.ctxIso F.obj X.as.ctx) fun {X Y} f => by
    obtain ⟨σ, rfl⟩ := E_FS3_exists_map X.as Y.as f
    exact E_FS3_interp_comp_ctxIso F.obj σ

end Counit

/-- The counit `restrictFunctor ⋙ functor ≅ 𝟭` of the equivalence, with components
`Restriction.ctxIso F Γ`. -/
def modelCounitIso :
    restrictFunctor ⋙ Signature.Model.functor C E ≅ 𝟭 (FPFunctor (CxtE E) C) :=
  NatIso.ofComponents (fun F => ObjectProperty.isoMk _ (E_FS3_counitNatIso F))
    fun {F G} α => by
      haveI := F.property
      haveI := G.property
      refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ?_))
      exact (Restriction.ctxIso_hom_comp_app α.hom X.as.ctx).symm

/-- **Functorial semantics** (Awodey–Bauer §1.1): the category `Mod(T, C)` of models of the
equational theory `T = (S, E)` in a category `C` with chosen finite products is equivalent to the
category `FP(Syn T, C)` of finite-product-preserving functors out of the syntactic category. -/
def modelEquivalence : Signature.Model C E ≌ FPFunctor (CxtE E) C where
  functor := Signature.Model.functor C E
  inverse := restrictFunctor
  unitIso := modelUnitIso
  counitIso := modelCounitIso
  functor_unitIso_comp M := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ?_))
    haveI := Signature.Model.preservesFiniteProducts_toFunctor M
    change ctxMap (A := M.obj.sort) (B := Restriction.sortObj (Signature.Model.toFunctor M))
      (fun s => (E_FS3_unitSortIso M s).hom) X.as.ctx ≫
        (Restriction.ctxIso (Signature.Model.toFunctor M) X.as.ctx).hom = 𝟙 _
    rw [E_FS3_ctxMap_unitSortIso_eq_ctxHom]
    exact Restriction.ctxHom_ctxIso_hom (Signature.Model.toFunctor M) X.as.ctx

/-- The equivalence applies to a category with `HasFiniteProducts` via
`CartesianMonoidalCategory.ofHasFiniteProducts`. -/
example {D : Type v} [Category.{w} D] [HasFiniteProducts D] :
    letI := CartesianMonoidalCategory.ofHasFiniteProducts (C := D)
    Nonempty (Signature.Model D E ≌ FPFunctor (CxtE E) D) :=
  letI := CartesianMonoidalCategory.ofHasFiniteProducts (C := D)
  ⟨modelEquivalence⟩

end AlgDB.FunctorialSemantics

end
