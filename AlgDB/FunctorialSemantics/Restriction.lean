import AlgDB.FunctorialSemantics.Basic

/-!
# Functorial semantics: restricting a finite-product functor on `Syn(T)` to a model

Let `T = (S, E)` be a multisorted equational theory, `Syn(T) = CxtE E` its syntactic category
(the quotient `Cxt_S/E`), and `C` a category with chosen finite products.  This file gives the
direction `FP(Syn T, C) ⥤ Mod(T, C)` of the equivalence of Awodey–Bauer, *Introduction to
Categorical Logic*, §1.1: a finite-product-preserving functor `F : CxtE E ⥤ C` is restricted
to an `S`-structure.

* `singleCxt t` : the one-term context morphism `[t] : Γ → [s]` of a term `Γ ⊢ t : s`.
* `Restriction.sortObj F s := F ⟦[s]⟧`, and `Restriction.ctxIso F Γ : ⟦Γ⟧ ≅ F ⟦Γ⟧` comparing the
  product `ctxObj (sortObj F) Γ` of the sort objects with the image of the context `Γ`.
* `Restriction.structureOf F` : the `S`-structure of `F`, with `op f` the image of `[f(x⃗)]`.
* `Restriction.interp_structureOf` : `⟦t⟧ = ctxIso ≫ F ⟦t⟧` for all terms `t`.
* `Restriction.isModel_structureOf` : the structure of `F` is a model of `E`.
* `FPFunctor.toModel` : the object part of the restriction functor.
-/

universe u v w

noncomputable section

namespace AlgDB.FunctorialSemantics

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgDB.Syntax

variable {S : Signature.{u}} {E : Set (Equation S)}

/-- The one-term context morphism `[t] : Γ → [s]` of a term `Γ ⊢ t : s`. -/
def singleCxt {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ :=
  fun _ x => match x with | .zero => t

/-- Precomposing a singleton context morphism with a context morphism substitutes into the
term. -/
theorem comp_singleCxt {W Γ : Ctx S} {s : S.Srt} (σ : (⟨W⟩ : Cxt S) ⟶ ⟨Γ⟩) (t : Term S Γ s) :
    σ ≫ singleCxt t = singleCxt (t.subst σ) := by
  funext s' y
  cases y with
  | zero => rfl
  | succ y => cases y

/-- The first projection of `[s], Γ` is the singleton morphism of the first variable. -/
theorem fst_single_eq (s : S.Srt) (Γ : Ctx S) :
    Cxt.fst (⟨[s]⟩ : Cxt S) ⟨Γ⟩ = singleCxt (.var .zero) := by
  funext s' y
  cases y with
  | zero => rfl
  | succ y => cases y

namespace Restriction

/-- The quotient functor `Cxt_S ⥤ Cxt_S/E`. -/
abbrev Q (E : Set (Equation S)) : Cxt S ⥤ CxtE E := Quotient.functor (homRel E)

/-- `Q` of the concatenation fan is a binary product in `Cxt_S/E`. -/
def concatIsLimitE (Γ Δ : Cxt S) :
    IsLimit (BinaryFan.mk (P := (Q E).obj ⟨Γ.ctx ++ Δ.ctx⟩) ((Q E).map (Cxt.fst Γ Δ))
      ((Q E).map (Cxt.snd Γ Δ))) := by
  have hQ : ∀ {X Y : Cxt S} (f f' : X ⟶ Y), (Q E).map f = (Q E).map f' ↔ homRel E f f' :=
    fun f f' => Quotient.functor_map_eq_iff _ f f'
  refine BinaryFan.IsLimit.mk _
      (fun f g => (Q E).map (Cxt.lift (Quot.out f) (Quot.out g))) ?_ ?_ ?_
  · intro W f g
    show (Q E).map _ ≫ (Q E).map _ = f
    rw [← (Q E).map_comp, Cxt.lift_fst]; exact Quot.out_eq f
  · intro W f g
    show (Q E).map _ ≫ (Q E).map _ = g
    rw [← (Q E).map_comp, Cxt.lift_snd]; exact Quot.out_eq g
  · intro W f g m h₁ h₂
    obtain ⟨m, rfl⟩ : ∃ m₀, (Q E).map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
    have k₁ : (Q E).map (m ≫ Cxt.fst Γ Δ) = (Q E).map (Cxt.lift (Quot.out f) (Quot.out g) ≫
        Cxt.fst Γ Δ) := by
      erw [Cxt.lift_fst (Quot.out f) (Quot.out g), (Q E).map_comp]
      exact h₁.trans (Quot.out_eq f).symm
    have k₂ : (Q E).map (m ≫ Cxt.snd Γ Δ) = (Q E).map (Cxt.lift (Quot.out f) (Quot.out g) ≫
        Cxt.snd Γ Δ) := by
      erw [Cxt.lift_snd (Quot.out f) (Quot.out g), (Q E).map_comp]
      exact h₂.trans (Quot.out_eq g).symm
    exact (hQ _ _).2 (Cxt.ext_append _ _ _ ((hQ _ _).1 k₁) ((hQ _ _).1 k₂))

/-- The empty context is terminal in `Cxt_S/E`. -/
def nilIsTerminalE : IsTerminal ((Q E).obj (⟨[]⟩ : Cxt S)) :=
  IsTerminal.ofUniqueHom (fun W => (Q E).map (Cxt.toNil W.as)) fun W m => by
    obtain ⟨m, rfl⟩ : ∃ m₀, (Q E).map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
    rw [Cxt.toNil_unique m (Cxt.toNil W.as)]

variable {C : Type v} [Category.{w} C] [CartesianMonoidalCategory C] (F : CxtE E ⥤ C)

/-- The object `F ⟦[s]⟧` interpreting the sort `s`. -/
abbrev sortObj (s : S.Srt) : C := F.obj ((Q E).obj ⟨[s]⟩)

/-- The comparison `F ⟦Γ⟧ ⟶ ⟦Γ⟧` from the image of a context to the product of the sort
objects, given by the images of the variable projections. -/
def ctxHom (Γ : Ctx S) : F.obj ((Q E).obj ⟨Γ⟩) ⟶ ctxObj (sortObj F) Γ :=
  ctxLift (sortObj F) Γ fun _ x => F.map ((Q E).map (singleCxt (.var x)))

/-- `ctxHom` followed by a projection is the image of the variable projection. -/
@[reassoc (attr := simp)]
theorem ctxHom_proj (Γ : Ctx S) {s : S.Srt} (x : Var Γ s) :
    ctxHom F Γ ≫ ctxProj (sortObj F) x = F.map ((Q E).map (singleCxt (.var x))) :=
  ctxLift_proj _ _ _

variable [PreservesFiniteProducts F]

/-- The comparison `ctxHom F Γ` is an isomorphism when `F` preserves finite products. -/
theorem isIso_ctxHom : ∀ Γ : Ctx S, IsIso (ctxHom F Γ)
  | [] => by
    have hT : IsTerminal (F.obj ((Q E).obj (⟨[]⟩ : Cxt S))) :=
      IsTerminal.isTerminalObj F _ nilIsTerminalE
    have : ctxHom F [] = (hT.uniqueUpToIso isTerminalTensorUnit).hom := toUnit_unique _ _
    rw [this]; exact Iso.isIso_hom _
  | s :: Γ => by
    have hΓ := isIso_ctxHom Γ
    let L := mapIsLimitOfPreservesOfIsLimit F ((Q E).map (Cxt.fst ⟨[s]⟩ ⟨Γ⟩))
      ((Q E).map (Cxt.snd ⟨[s]⟩ ⟨Γ⟩)) (concatIsLimitE ⟨[s]⟩ ⟨Γ⟩)
    let e := L.conePointUniqueUpToIso
      (tensorProductIsBinaryProduct (sortObj F s) (F.obj ((Q E).obj ⟨Γ⟩)))
    have h1 : e.hom ≫ fst _ _ = F.map ((Q E).map (Cxt.fst ⟨[s]⟩ ⟨Γ⟩)) :=
      L.conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.left⟩
    have h2 : e.hom ≫ snd _ _ = F.map ((Q E).map (Cxt.snd ⟨[s]⟩ ⟨Γ⟩)) :=
      L.conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.right⟩
    have key : ctxHom F (s :: Γ) = e.hom ≫ (sortObj F s ◁ ctxHom F Γ) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · have := ctxHom_proj F (s :: Γ) (Var.zero)
        have r1 : (e.hom ≫ sortObj F s ◁ ctxHom F Γ) ≫ fst (sortObj F s) (ctxObj (sortObj F) Γ)
            = F.map ((Q E).map (singleCxt (.var .zero))) := by
          rw [Category.assoc, whiskerLeft_fst, h1, fst_single_eq]
        exact this.trans r1.symm
      · refine ctxObj_hom_ext _ _ _ fun s' x => ?_
        have := ctxHom_proj F (s :: Γ) (Var.succ x)
        have r2 : ((e.hom ≫ sortObj F s ◁ ctxHom F Γ) ≫ snd (sortObj F s) (ctxObj (sortObj F) Γ))
            ≫ ctxProj (sortObj F) x = F.map ((Q E).map (singleCxt (.var x.succ))) := by
          rw [Category.assoc, Category.assoc, whiskerLeft_snd_assoc, ← Category.assoc e.hom, h2,
            ctxHom_proj, ← F.map_comp, ← (Q E).map_comp]
          exact congrArg (fun m => F.map ((Q E).map m)) (comp_singleCxt _ _)
        exact ((Category.assoc _ _ _).trans this).trans r2.symm
    rw [key]
    have h3 : IsIso e.hom := Iso.isIso_hom e
    have h4 : IsIso (sortObj F s ◁ ctxHom F Γ) :=
      (whiskerLeftIso (sortObj F s) (asIso (ctxHom F Γ))).isIso_hom
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h3 h4

/-- The comparison isomorphism `⟦Γ⟧ ≅ F ⟦Γ⟧` between the product `ctxObj (sortObj F) Γ` of the
images of the sorts and the image of the context `Γ` (`F` preserves finite products). -/
def ctxIso (Γ : Ctx S) : ctxObj (sortObj F) Γ ≅ F.obj ((Q E).obj ⟨Γ⟩) :=
  have := isIso_ctxHom F Γ
  (asIso (ctxHom F Γ)).symm

/-- `ctxIso` is a right inverse of `ctxHom`. -/
@[reassoc (attr := simp)]
theorem ctxHom_ctxIso_hom (Γ : Ctx S) : ctxHom F Γ ≫ (ctxIso F Γ).hom = 𝟙 _ := by
  have := isIso_ctxHom F Γ
  exact IsIso.hom_inv_id _

/-- `ctxIso` is a left inverse of `ctxHom`. -/
@[reassoc (attr := simp)]
theorem ctxIso_hom_ctxHom (Γ : Ctx S) : (ctxIso F Γ).hom ≫ ctxHom F Γ = 𝟙 _ := by
  have := isIso_ctxHom F Γ
  exact IsIso.inv_hom_id _

/-- The projection `⟦Γ⟧ ⟶ ⟦s⟧` onto a variable, transported along `ctxIso`: it is the image of
the variable projection of `Cxt_S/E`. -/
@[reassoc (attr := simp)]
theorem ctxIso_hom_proj (Γ : Ctx S) {s : S.Srt} (x : Var Γ s) :
    (ctxIso F Γ).hom ≫ F.map ((Q E).map (singleCxt (.var x))) = ctxProj (sortObj F) x := by
  rw [← ctxHom_proj F Γ x, ctxIso_hom_ctxHom_assoc]

/-- The `S`-structure on the images of the sorts: the operation `f` is the image of the
singleton context morphism `[f(x₁, …, xₙ)]`. -/
def structureOf : S.Structure C where
  sort := sortObj F
  op f := (ctxIso F (S.dom f)).hom ≫
    F.map ((Q E).map (singleCxt (Term.app f fun _ x => .var x)))

/-- The interpretation of a term in `structureOf F` is the image of its singleton context
morphism (up to `ctxIso`). -/
theorem interp_structureOf {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    t.interp (structureOf F) = (ctxIso F Γ).hom ≫ F.map ((Q E).map (singleCxt t)) := by
  induction t with
  | var x => exact (ctxIso_hom_proj F Γ x).symm
  | app f a ih =>
    rw [Term.interp_app]
    let σ : (⟨_⟩ : Cxt S) ⟶ ⟨S.dom f⟩ := a
    have hl : ctxLift (sortObj F) (S.dom f) (fun _ x => (a x).interp (structureOf F)) =
        ((ctxIso F _).hom ≫ F.map ((Q E).map σ)) ≫ ctxHom F (S.dom f) := by
      refine (ctxLift_eq_iff _ _ _).2 fun s' x => ?_
      have e1 : (((ctxIso F Γ).hom ≫ F.map ((Q E).map σ)) ≫ ctxHom F (S.dom f)) ≫
          ctxProj (sortObj F) x = (ctxIso F Γ).hom ≫ F.map ((Q E).map (singleCxt (a x))) := by
        rw [Category.assoc, Category.assoc, ctxHom_proj, ← F.map_comp, ← (Q E).map_comp,
          comp_singleCxt]
        rfl
      exact e1.trans (ih x).symm
    have hr : singleCxt (Term.app f a) = σ ≫ singleCxt (Term.app f fun _ x => .var x) :=
      by rw [comp_singleCxt]; rfl
    show ctxLift (sortObj F) (S.dom f) _ ≫ ((ctxIso F (S.dom f)).hom ≫ _) = _
    rw [hl, hr, (Q E).map_comp, F.map_comp]
    have fin : (((ctxIso F Γ).hom ≫ F.map ((Q E).map σ)) ≫ ctxHom F (S.dom f)) ≫
        (ctxIso F (S.dom f)).hom ≫
          F.map ((Q E).map (singleCxt (Term.app f fun _ x => .var x))) =
        (ctxIso F Γ).hom ≫ F.map ((Q E).map σ) ≫
          F.map ((Q E).map (singleCxt (Term.app f fun _ x => .var x))) := by
      simp only [Category.assoc, ctxHom_ctxIso_hom_assoc]
    exact fin

/-- The structure `structureOf F` is a model of `E`. -/
theorem isModel_structureOf : Signature.Structure.IsModel E (structureOf F) := by
  intro e he
  rw [interp_structureOf, interp_structureOf]
  congr 2
  refine (Quotient.functor_map_eq_iff _ _ _).2 fun s' x => ?_
  cases x with
  | zero => exact Provable.ax e he
  | succ y => cases y

variable {F}

omit [PreservesFiniteProducts F] in
/-- Naturality of `ctxHom` for a natural transformation `α : F ⟶ G`. -/
theorem ctxHom_comp_ctxMap {G : CxtE E ⥤ C} (α : F ⟶ G) (Γ : Ctx S) :
    ctxHom F Γ ≫ ctxMap (A := sortObj F) (B := sortObj G)
      (fun s => α.app ((Q E).obj ⟨[s]⟩)) Γ = α.app ((Q E).obj ⟨Γ⟩) ≫ ctxHom G Γ := by
  refine ctxObj_hom_ext _ _ _ fun s x => ?_
  rw [Category.assoc, ctxMap_proj, ← Category.assoc, ctxHom_proj, Category.assoc, ctxHom_proj]
  exact α.naturality _

/-- Naturality of `ctxIso` for a natural transformation `α : F ⟶ G`. -/
theorem ctxIso_hom_comp_app {G : CxtE E ⥤ C} [PreservesFiniteProducts G] (α : F ⟶ G)
    (Γ : Ctx S) : (ctxIso F Γ).hom ≫ α.app ((Q E).obj ⟨Γ⟩) =
      ctxMap (A := sortObj F) (B := sortObj G) (fun s => α.app ((Q E).obj ⟨[s]⟩)) Γ ≫
        (ctxIso G Γ).hom := by
  have h := congrArg (fun k => (ctxIso F Γ).hom ≫ k ≫ (ctxIso G Γ).hom)
    (ctxHom_comp_ctxMap α Γ)
  exact (by simpa using h : _ = _).symm

/-- A natural transformation of finite-product-preserving functors gives a homomorphism of
the associated structures, with components `α ⟦[s]⟧`. -/
def homOf {G : CxtE E ⥤ C} [PreservesFiniteProducts G] (α : F ⟶ G) :
    structureOf F ⟶ structureOf G :=
  (⟨fun s => α.app ((Q E).obj ⟨[s]⟩), fun f => by
    show ((ctxIso F (S.dom f)).hom ≫ _) ≫ _ = _ ≫ ((ctxIso G (S.dom f)).hom ≫ _)
    erw [Category.assoc, α.naturality, ← Category.assoc, ctxIso_hom_comp_app,
      Category.assoc]
    rfl⟩ :
    Signature.Structure.Hom (structureOf F) (structureOf G))

end Restriction

variable {C : Type v} [Category.{w} C] [CartesianMonoidalCategory C]

/-- A finite-product-preserving functor `Syn(T) ⥤ C` restricts to a model of `T` in `C`
(Awodey–Bauer §1.1): the object part of `restrictFunctor`. -/
def FPFunctor.toModel (F : FPFunctor (CxtE E) C) : Signature.Model C E :=
  have := F.property
  ⟨Restriction.structureOf F.obj, Restriction.isModel_structureOf F.obj⟩

/-- Restriction `FP(Syn T, C) ⥤ Mod(T, C)`: a finite-product-preserving functor is sent to its
model, a natural transformation to the homomorphism with components `α ⟦[s]⟧`. -/
def restrictFunctor : FPFunctor (CxtE E) C ⥤ Signature.Model C E where
  obj F := F.toModel
  map {F G} α :=
    have := F.property
    have := G.property
    ObjectProperty.homMk (Restriction.homOf α.hom)
  map_id _ := ObjectProperty.hom_ext _ (Signature.Structure.hom_ext fun _ => rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Signature.Structure.hom_ext fun _ => rfl)

end AlgDB.FunctorialSemantics

end
