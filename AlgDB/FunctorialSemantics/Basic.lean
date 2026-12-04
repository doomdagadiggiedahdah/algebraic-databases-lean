import AlgDB.Syntax.Equation
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Functorial semantics: structures for a multisorted signature

This file starts the functorial semantics of multisorted equational theories
(Lawvere; see Awodey–Bauer, *Introduction to Categorical Logic*, §1.1).

Let `C` be a category with chosen finite products (`CartesianMonoidalCategory C`) and `S` a
multisorted signature (`AlgDB.Syntax.Signature`).

* `ctxObj A Γ` : for an assignment `A` of objects to sorts, the product
  `A s₁ ⊗ (A s₂ ⊗ (⋯ ⊗ 𝟙_ C))` interpreting the context `Γ = [s₁, …, sₙ]`.
* `ctxProj A x` : the projection `ctxObj A Γ ⟶ A s` onto the variable `x : Var Γ s`.
* `ctxLift A Γ f` : the tuple `X ⟶ ctxObj A Γ` of a family `f x : X ⟶ A s`.
* `ctxMap h Γ` : the map `ctxObj A Γ ⟶ ctxObj B Γ` induced by maps `h s : A s ⟶ B s`.
* `Signature.Structure S C` : an `S`-structure in `C`: an object for each sort and a morphism
  `⟦dom f⟧ ⟶ ⟦cod f⟧` for each function symbol.
* `Term.interp M t` : the interpretation `⟦t⟧ : ⟦Γ⟧ ⟶ ⟦s⟧` of a term `Γ ⊢ t : s` in `M`.
* `CtxHom.interp M σ` : the interpretation `⟦σ⟧ : ⟦Γ⟧ ⟶ ⟦Θ⟧` of a context morphism `σ : Γ → Θ`.
* `Signature.Structure.Hom` : homomorphisms of `S`-structures (one map per sort, commuting with
  the operations); they make `S.Structure C` a category.
* `Signature.Structure.IsModel E` : the structure satisfies every equation of `E`;
  `Signature.Model E C` is the full subcategory of models, the category `Mod(T, C)`.
* `FPFunctor D C` : the full subcategory of `D ⥤ C` on the finite-product-preserving functors.

The quotient `Syn(T) = Cxt_S/E` of the syntactic category by the equations is `AlgDB.Syntax.CxtE`.
The substitution lemma, models of equational theories and the equivalence
`Mod(T, C) ≌ FP(Syn T, C)` are in the other files of `AlgDB/FunctorialSemantics/`.
-/

universe u v w

namespace AlgDB.FunctorialSemantics

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgDB.Syntax

variable {C : Type v} [Category.{w} C] [CartesianMonoidalCategory C]

section Context

variable {α : Type u} (A : α → C)

/-- The product `A s₁ ⊗ (A s₂ ⊗ (⋯ ⊗ 𝟙_ C))` of the objects assigned to a list of sorts. -/
def ctxObj : List α → C
  | [] => 𝟙_ C
  | s :: Γ => A s ⊗ ctxObj Γ

@[simp] theorem ctxObj_nil : ctxObj A [] = 𝟙_ C := rfl

@[simp] theorem ctxObj_cons (s : α) (Γ : List α) : ctxObj A (s :: Γ) = A s ⊗ ctxObj A Γ := rfl

/-- The projection `ctxObj A Γ ⟶ A s` onto a variable `x` of `Γ`. -/
def ctxProj : {Γ : List α} → {s : α} → Var Γ s → (ctxObj A Γ ⟶ A s)
  | _ :: _, _, .zero => fst _ _
  | _ :: _, _, .succ x => snd _ _ ≫ ctxProj x

@[simp] theorem ctxProj_zero (s : α) (Γ : List α) :
    ctxProj A (Var.zero : Var (s :: Γ) s) = fst _ _ := rfl

@[simp] theorem ctxProj_succ {s t : α} {Γ : List α} (x : Var Γ s) :
    ctxProj A (Var.succ x : Var (t :: Γ) s) = snd _ _ ≫ ctxProj A x := rfl

/-- The tuple `X ⟶ ctxObj A Γ` of a family of maps `X ⟶ A s`, one per variable of `Γ`. -/
def ctxLift {X : C} : (Γ : List α) → (∀ ⦃s : α⦄, Var Γ s → (X ⟶ A s)) → (X ⟶ ctxObj A Γ)
  | [], _ => toUnit X
  | _ :: Γ, f => lift (f .zero) (ctxLift Γ fun _ x => f x.succ)

@[reassoc (attr := simp)]
theorem ctxLift_proj {X : C} {Γ : List α} (f : ∀ ⦃s : α⦄, Var Γ s → (X ⟶ A s)) {s : α}
    (x : Var Γ s) : ctxLift A Γ f ≫ ctxProj A x = f x := by
  induction x with
  | zero => simp [ctxLift]
  | succ x ih => simp [ctxLift, ih]

/-- Maps into `ctxObj A Γ` are determined by their projections. -/
theorem ctxObj_hom_ext {X : C} : {Γ : List α} → (g h : X ⟶ ctxObj A Γ) →
    (∀ ⦃s : α⦄ (x : Var Γ s), g ≫ ctxProj A x = h ≫ ctxProj A x) → g = h
  | [], g, h, _ => toUnit_unique g h
  | _ :: _, _, _, H =>
    CartesianMonoidalCategory.hom_ext _ _ (H .zero)
      (ctxObj_hom_ext _ _ fun _ x =>
        (Category.assoc _ _ _).trans ((H x.succ).trans (Category.assoc _ _ _).symm))

theorem ctxLift_eq_iff {X : C} {Γ : List α} (f : ∀ ⦃s : α⦄, Var Γ s → (X ⟶ A s))
    (g : X ⟶ ctxObj A Γ) : ctxLift A Γ f = g ↔ ∀ ⦃s : α⦄ (x : Var Γ s), g ≫ ctxProj A x = f x :=
  ⟨fun h _ x => by rw [← h, ctxLift_proj], fun h => ctxObj_hom_ext A _ _ fun _ x => by simp [h]⟩

@[reassoc (attr := simp)]
theorem comp_ctxLift {W X : C} (k : W ⟶ X) {Γ : List α} (f : ∀ ⦃s : α⦄, Var Γ s → (X ⟶ A s)) :
    k ≫ ctxLift A Γ f = ctxLift A Γ fun _ x => k ≫ f x :=
  ctxObj_hom_ext A _ _ fun _ x => by simp

@[simp]
theorem ctxLift_proj_self (Γ : List α) : ctxLift A Γ (fun _ x => ctxProj A x) = 𝟙 _ :=
  ctxObj_hom_ext A _ _ fun _ x => by simp

variable {A} {B D : α → C}

/-- The map `ctxObj A Γ ⟶ ctxObj B Γ` induced by maps `h s : A s ⟶ B s`. -/
def ctxMap (h : ∀ s, A s ⟶ B s) (Γ : List α) : ctxObj A Γ ⟶ ctxObj B Γ :=
  ctxLift B Γ fun s x => ctxProj A x ≫ h s

@[reassoc (attr := simp)]
theorem ctxMap_proj (h : ∀ s, A s ⟶ B s) {Γ : List α} {s : α} (x : Var Γ s) :
    ctxMap h Γ ≫ ctxProj B x = ctxProj A x ≫ h s := by
  simp [ctxMap]

@[simp]
theorem ctxMap_id (Γ : List α) : ctxMap (fun s => 𝟙 (A s)) Γ = 𝟙 _ :=
  ctxObj_hom_ext A _ _ fun _ x => by simp

@[reassoc]
theorem ctxMap_comp (h : ∀ s, A s ⟶ B s) (k : ∀ s, B s ⟶ D s) (Γ : List α) :
    ctxMap (fun s => h s ≫ k s) Γ = ctxMap h Γ ≫ ctxMap k Γ :=
  ctxObj_hom_ext D _ _ fun _ x => by simp

end Context

end AlgDB.FunctorialSemantics

namespace AlgDB.Syntax

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgDB.FunctorialSemantics

variable (S : Signature.{u}) (C : Type v) [Category.{w} C] [CartesianMonoidalCategory C]

/-- An `S`-structure in a category `C` with chosen finite products: an object `sort s` for each
sort `s` and a morphism `op f : sort s₁ ⊗ ⋯ ⊗ sort sₙ ⟶ sort s` for each function symbol
`f : (s₁, …, sₙ) → s`. -/
structure Signature.Structure where
  /-- the object interpreting a sort -/
  sort : S.Srt → C
  /-- the morphism interpreting a function symbol -/
  op (f : S.Sym) : ctxObj sort (S.dom f) ⟶ sort (S.cod f)

variable {S C}

/-- The interpretation `⟦t⟧ : ⟦Γ⟧ ⟶ ⟦s⟧` of a term `Γ ⊢ t : s` in an `S`-structure `M`:
a variable is a projection, and `⟦f(t₁, …, tₙ)⟧ = ⟨⟦t₁⟧, …, ⟦tₙ⟧⟩ ≫ op f`. -/
def Term.interp (M : S.Structure C) {Γ : Ctx S} : {s : S.Srt} → Term S Γ s →
    (ctxObj M.sort Γ ⟶ M.sort s)
  | _, .var x => ctxProj M.sort x
  | _, .app f a => ctxLift M.sort (S.dom f) (fun _ x => (a x).interp M) ≫ M.op f

@[simp] theorem Term.interp_var (M : S.Structure C) {Γ : Ctx S} {s : S.Srt} (x : Var Γ s) :
    (Term.var x : Term S Γ s).interp M = ctxProj M.sort x := by
  rw [Term.interp]

@[simp] theorem Term.interp_app (M : S.Structure C) {Γ : Ctx S} (f : S.Sym)
    (a : ∀ ⦃s : S.Srt⦄, Var (S.dom f) s → Term S Γ s) :
    (Term.app f a).interp M = ctxLift M.sort (S.dom f) (fun _ x => (a x).interp M) ≫ M.op f := by
  rw [Term.interp]

/-- The interpretation `⟦σ⟧ = ⟨⟦σ x₁⟧, …, ⟦σ xₙ⟧⟩ : ⟦Γ⟧ ⟶ ⟦Θ⟧` of a context morphism
`σ : Γ → Θ` in an `S`-structure `M`. -/
def CtxHom.interp (M : S.Structure C) {Γ Θ : Ctx S} (σ : CtxHom Γ Θ) :
    ctxObj M.sort Γ ⟶ ctxObj M.sort Θ :=
  ctxLift M.sort Θ fun _ x => (σ x).interp M

@[reassoc (attr := simp)]
theorem CtxHom.interp_proj (M : S.Structure C) {Γ Θ : Ctx S} (σ : CtxHom Γ Θ) {s : S.Srt}
    (x : Var Θ s) : σ.interp M ≫ ctxProj M.sort x = (σ x).interp M := by
  simp [CtxHom.interp]

namespace Signature.Structure

/-- A homomorphism of `S`-structures `M ⟶ N`: a map `app s : M.sort s ⟶ N.sort s` for each sort,
commuting with the interpretations of the function symbols. -/
@[ext]
structure Hom (M N : S.Structure C) where
  /-- the component at a sort -/
  app (s : S.Srt) : M.sort s ⟶ N.sort s
  /-- `op f ≫ h = (h × ⋯ × h) ≫ op f` -/
  comm (f : S.Sym) : M.op f ≫ app (S.cod f) = ctxMap app (S.dom f) ≫ N.op f

instance category : Category (S.Structure C) where
  Hom := Hom
  id M := ⟨fun s => 𝟙 (M.sort s), fun f => by simp⟩
  comp h k := ⟨fun s => h.app s ≫ k.app s, fun f => by
    rw [ctxMap_comp, ← Category.assoc, h.comm, Category.assoc, k.comm, Category.assoc]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

@[ext]
theorem hom_ext {M N : S.Structure C} {h k : M ⟶ N} (w : ∀ s, h.app s = k.app s) : h = k :=
  Hom.ext (funext w)

@[simp] theorem id_app (M : S.Structure C) (s : S.Srt) : Hom.app (𝟙 M) s = 𝟙 (M.sort s) := rfl

@[simp] theorem comp_app {M N P : S.Structure C} (h : M ⟶ N) (k : N ⟶ P) (s : S.Srt) :
    Hom.app (h ≫ k) s = Hom.app h s ≫ Hom.app k s := rfl

/-- `M` is a model of the set of equations `E`: `⟦lhs⟧ = ⟦rhs⟧` for every `Γ ⊢ lhs = rhs`
in `E`. -/
def IsModel (E : Set (Equation S)) : ObjectProperty (S.Structure C) :=
  fun M => ∀ e ∈ E, e.lhs.interp M = e.rhs.interp M

end Signature.Structure

variable (C) in
/-- The category `Mod(T, C)` of models in `C` of the equational theory `T = (S, E)`, with
structure homomorphisms as morphisms. -/
abbrev Signature.Model (E : Set (Equation S)) :=
  (Signature.Structure.IsModel (S := S) (C := C) E).FullSubcategory

end AlgDB.Syntax

namespace AlgDB.FunctorialSemantics

open CategoryTheory Limits

/-- The category of finite-product-preserving functors `D ⥤ C`, a full subcategory of `D ⥤ C`. -/
abbrev FPFunctor (D : Type*) [Category D] (C : Type*) [Category C] :=
  ObjectProperty.FullSubcategory fun F : D ⥤ C => PreservesFiniteProducts F

end AlgDB.FunctorialSemantics
