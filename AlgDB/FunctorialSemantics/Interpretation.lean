import AlgDB.FunctorialSemantics.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Functorial semantics: substitution and soundness

For an `S`-structure `M` in a category `C` with chosen finite products we prove

* the substitution lemma `⟦t[σ]⟧ = ⟦σ⟧ ≫ ⟦t⟧` (`Term.interp_subst`), so that `CtxHom.interp` is
  functorial (`CtxHom.interp_id`, `CtxHom.interp_comp`);
* soundness (`Provable.interp_eq`): a model of `E` identifies provably equal terms;
* the functor `Signature.Structure.toCxtFunctor M : Cxt S ⥤ C` and, for a model of `E`,
  `Signature.Model.toFunctor : CxtE E ⥤ C`.

See Awodey–Bauer, *Introduction to Categorical Logic*, §1.1.
-/

universe u v w

namespace AlgDB.Syntax

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgDB.FunctorialSemantics

variable {S : Signature.{u}} {C : Type v} [Category.{w} C] [CartesianMonoidalCategory C]

/-- **Substitution lemma**: `⟦t[σ]⟧ = ⟦σ⟧ ≫ ⟦t⟧`. -/
theorem Term.interp_subst (M : S.Structure C) {Γ Θ : Ctx S} {s : S.Srt} (t : Term S Θ s)
    (σ : CtxHom Γ Θ) : (t.subst σ).interp M = σ.interp M ≫ t.interp M := by
  induction t with
  | var x => rw [Term.subst_var, Term.interp_var, CtxHom.interp_proj]
  | app f a ih =>
    rw [Term.subst, Term.interp_app, Term.interp_app, ← Category.assoc, comp_ctxLift]
    simp only [ih]

/-- The interpretation of the identity context morphism is the identity. -/
@[simp] theorem CtxHom.interp_id (M : S.Structure C) (Γ : Ctx S) :
    (CtxHom.id Γ).interp M = 𝟙 _ := by
  refine ctxObj_hom_ext M.sort _ _ fun _ x => ?_
  rw [CtxHom.interp_proj, Category.id_comp]
  rfl

/-- The interpretation of a composite context morphism is the composite of interpretations. -/
theorem CtxHom.interp_comp (M : S.Structure C) {Γ Θ Ψ : Ctx S} (σ : CtxHom Γ Θ)
    (τ : CtxHom Θ Ψ) : (σ.comp τ).interp M = σ.interp M ≫ τ.interp M := by
  refine ctxObj_hom_ext M.sort _ _ fun _ x => ?_
  rw [CtxHom.interp_proj, Category.assoc, CtxHom.interp_proj]
  exact Term.interp_subst M (τ x) σ


/-- **Soundness**: a model of `E` identifies `E`-provably equal terms. -/
theorem Provable.interp_eq {E : Set (Equation S)} {M : S.Structure C}
    (hM : Signature.Structure.IsModel E M) {Γ : Ctx S} {s : S.Srt} {t t' : Term S Γ s}
    (h : Provable E t t') : t.interp M = t'.interp M := by
  induction h with
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | ax e he => exact hM e he
  | congr f _ ih =>
    refine (Term.interp_app M f _).trans (Eq.trans ?_ (Term.interp_app M f _).symm)
    congr 2
    funext s x
    exact ih x
  | subst _ σ ih => rw [Term.interp_subst, Term.interp_subst, ih]

/-- A model of `E` identifies `≈_E`-related context morphisms. -/
theorem CtxHom.interp_eq_of_homRel {E : Set (Equation S)} {M : S.Structure C}
    (hM : Signature.Structure.IsModel E M) {Γ Θ : Ctx S} {σ τ : CtxHom Γ Θ}
    (h : ∀ ⦃s : S.Srt⦄ (x : Var Θ s), Provable E (σ x) (τ x)) :
    σ.interp M = τ.interp M :=
  ctxObj_hom_ext M.sort _ _ fun _ x => by
    rw [CtxHom.interp_proj, CtxHom.interp_proj]; exact (h x).interp_eq hM

namespace Signature.Structure

/-- The functor `Cxt_Σ ⥤ C` of an `S`-structure `M`: a context goes to the product of the
interpretations of its sorts, a context morphism to its interpretation. -/
def toCxtFunctor (M : S.Structure C) : Cxt S ⥤ C where
  obj Γ := ctxObj M.sort Γ.ctx
  map σ := CtxHom.interp M σ
  map_id Γ := CtxHom.interp_id M Γ.ctx
  map_comp σ τ := CtxHom.interp_comp M σ τ

@[simp] theorem toCxtFunctor_obj (M : S.Structure C) (Γ : Cxt S) :
    M.toCxtFunctor.obj Γ = ctxObj M.sort Γ.ctx := rfl

@[simp] theorem toCxtFunctor_map (M : S.Structure C) {Γ Θ : Cxt S} (σ : Γ ⟶ Θ) :
    M.toCxtFunctor.map σ = CtxHom.interp M σ := rfl

end Signature.Structure

@[reassoc (attr := simp)]
theorem CtxHom.interp_fst_proj (M : S.Structure C) (Γ Δ : Cxt S) {s : S.Srt} (x : Var Γ.ctx s) :
    CtxHom.interp M (Cxt.fst Γ Δ) ≫ ctxProj M.sort x = ctxProj M.sort (x.inl Δ.ctx) :=
  (CtxHom.interp_proj M (Cxt.fst Γ Δ) x).trans (Term.interp_var M _)

@[reassoc (attr := simp)]
theorem CtxHom.interp_snd_proj (M : S.Structure C) (Γ Δ : Cxt S) {s : S.Srt} (x : Var Δ.ctx s) :
    CtxHom.interp M (Cxt.snd Γ Δ) ≫ ctxProj M.sort x = ctxProj M.sort (x.inr Γ.ctx) :=
  (CtxHom.interp_proj M (Cxt.snd Γ Δ) x).trans (Term.interp_var M _)

/-- The interpretation of the concatenation `Γ, Δ` is a product of the interpretations, with
the interpreted projections. -/
def Signature.Structure.concatIsLimit (M : S.Structure C) (Γ Δ : Cxt S) :
    IsLimit (BinaryFan.mk (P := ctxObj M.sort (Γ.ctx ++ Δ.ctx))
      (CtxHom.interp M (Cxt.fst Γ Δ)) (CtxHom.interp M (Cxt.snd Γ Δ))) :=
  BinaryFan.IsLimit.mk _
    (fun f g => ctxLift M.sort (Γ.ctx ++ Δ.ctx) fun _ x =>
      Sum.elim (fun y => f ≫ ctxProj M.sort y) (fun y => g ≫ ctxProj M.sort y)
        (Var.split Γ.ctx x))
    (fun f g => ctxObj_hom_ext M.sort _ _ fun _ x => by
      change (_ ≫ CtxHom.interp M (Cxt.fst Γ Δ)) ≫ _ = _
      rw [Category.assoc, CtxHom.interp_fst_proj, ctxLift_proj]
      simp [Var.split_inl])
    (fun f g => ctxObj_hom_ext M.sort _ _ fun _ x => by
      change (_ ≫ CtxHom.interp M (Cxt.snd Γ Δ)) ≫ _ = _
      rw [Category.assoc, CtxHom.interp_snd_proj, ctxLift_proj]
      simp [Var.split_inr])
    (fun f g m h₁ h₂ => ctxObj_hom_ext M.sort _ _ fun _ x =>
      Var.append_induction (P := fun x => m ≫ ctxProj M.sort x = _ ≫ ctxProj M.sort x)
        (fun y => by
          rw [ctxLift_proj]
          simp only [Var.split_inl, Sum.elim_inl, ← h₁]
          change _ = (m ≫ CtxHom.interp M (Cxt.fst Γ Δ)) ≫ _
          rw [Category.assoc, CtxHom.interp_fst_proj])
        (fun y => by
          rw [ctxLift_proj]
          simp only [Var.split_inr, Sum.elim_inr, ← h₂]
          change _ = (m ≫ CtxHom.interp M (Cxt.snd Γ Δ)) ≫ _
          rw [Category.assoc, CtxHom.interp_snd_proj]) x)


noncomputable section Quotient

variable (E : Set (Equation S))

private theorem exists_map (X Y : Cxt S) (m : (Quotient.functor (homRel E)).obj X ⟶
    (Quotient.functor (homRel E)).obj Y) : ∃ m₀ : X ⟶ Y, (Quotient.functor (homRel E)).map m₀ = m :=
  ⟨Quot.out m, Quot.out_eq m⟩

/-- The image in `Cxt_Σ/E` of the concatenation fan is a product. -/
def CxtE.concatIsLimit (Γ Δ : Cxt S) :
    IsLimit (BinaryFan.mk (P := (Quotient.functor (homRel E)).obj ⟨Γ.ctx ++ Δ.ctx⟩)
      ((Quotient.functor (homRel E)).map (Cxt.fst Γ Δ))
      ((Quotient.functor (homRel E)).map (Cxt.snd Γ Δ))) :=
  let Q := Quotient.functor (homRel E)
  have hQ : ∀ {X Y : Cxt S} (f f' : X ⟶ Y), Q.map f = Q.map f' ↔ homRel E f f' :=
    fun f f' => Quotient.functor_map_eq_iff _ f f'
  BinaryFan.IsLimit.mk _ (fun f g => Q.map (Cxt.lift (Quot.out f) (Quot.out g)))
    (fun f g => by
      show Q.map _ ≫ Q.map _ = f
      rw [← Q.map_comp, Cxt.lift_fst]; exact Quot.out_eq f)
    (fun f g => by
      show Q.map _ ≫ Q.map _ = g
      rw [← Q.map_comp, Cxt.lift_snd]; exact Quot.out_eq g)
    (fun f g m h₁ h₂ => by
      obtain ⟨m, rfl⟩ := exists_map E _ _ m
      have k₁ : Q.map (m ≫ Cxt.fst Γ Δ) = Q.map (Cxt.lift (Quot.out f) (Quot.out g) ≫
          Cxt.fst Γ Δ) := by
        erw [Cxt.lift_fst, Q.map_comp]; exact h₁.trans (Quot.out_eq f).symm
      have k₂ : Q.map (m ≫ Cxt.snd Γ Δ) = Q.map (Cxt.lift (Quot.out f) (Quot.out g) ≫
          Cxt.snd Γ Δ) := by
        erw [Cxt.lift_snd, Q.map_comp]; exact h₂.trans (Quot.out_eq g).symm
      exact (hQ _ _).2 (Cxt.ext_append _ _ _ ((hQ _ _).1 k₁) ((hQ _ _).1 k₂)))

/-- The image in `Cxt_Σ/E` of the empty context is terminal. -/
def CxtE.nilIsTerminal : IsTerminal ((Quotient.functor (homRel E)).obj (⟨[]⟩ : Cxt S)) :=
  IsTerminal.ofUniqueHom (fun W => (Quotient.functor (homRel E)).map (Cxt.toNil W.as))
    fun W m => by
      obtain ⟨m, rfl⟩ := exists_map E _ _ m
      rw [Cxt.toNil_unique m (Cxt.toNil W.as)]

end Quotient

namespace Signature.Model

noncomputable section

variable {E : Set (Equation S)}

/-- The functor `Syn(T) = Cxt_Σ/E ⥤ C` of a model `M` of `T = (S, E)`. -/
def toFunctor (M : Signature.Model C E) : CxtE E ⥤ C :=
  CategoryTheory.Quotient.lift (homRel E) M.obj.toCxtFunctor fun _ _ _ _ h =>
    CtxHom.interp_eq_of_homRel M.property h

theorem functor_comp_toFunctor (M : Signature.Model C E) :
    Quotient.functor (homRel E) ⋙ toFunctor M = M.obj.toCxtFunctor :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp] theorem toFunctor_obj (M : Signature.Model C E) (Γ : Cxt S) :
    (toFunctor M).obj ((Quotient.functor (homRel E)).obj Γ) = ctxObj M.obj.sort Γ.ctx := rfl

@[simp] theorem toFunctor_map (M : Signature.Model C E) {Γ Θ : Cxt S} (σ : Γ ⟶ Θ) :
    (toFunctor M).map ((Quotient.functor (homRel E)).map σ) = CtxHom.interp M.obj σ := rfl

/-- The functor of a model preserves finite products. -/
theorem preservesFiniteProducts_toFunctor (M : Signature.Model C E) :
    PreservesFiniteProducts (toFunctor M) := by
  have hpair : ∀ X Y : CxtE E, PreservesLimit (pair X Y) (toFunctor M) := fun X Y =>
    preservesLimit_of_preserves_limit_cone (CxtE.concatIsLimit E X.as Y.as)
      ((isLimitMapConeBinaryFanEquiv (toFunctor M) _ _).symm
        (M.obj.concatIsLimit X.as Y.as))
  have : PreservesLimitsOfShape (Discrete WalkingPair) (toFunctor M) :=
    ⟨fun {K} => preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have : PreservesLimit (Functor.empty.{0} (CxtE E)) (toFunctor M) :=
    preservesLimit_of_preserves_limit_cone (CxtE.nilIsTerminal E)
      ((isLimitMapConeEmptyConeEquiv _ _).symm isTerminalTensorUnit)
  have := CxtE.hasFiniteProducts E
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (toFunctor M) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

end

end Signature.Model


/-- Tupling followed by `ctxMap`: `⟨f x⟩ ≫ (h × ⋯ × h) = ⟨f x ≫ h⟩`. -/
theorem ctxLift_comp_ctxMap {α : Type u} {A B : α → C} (h : ∀ s, A s ⟶ B s) {X : C}
    (Θ : List α) (f : ∀ ⦃s : α⦄, Var Θ s → (X ⟶ A s)) :
    ctxLift A Θ f ≫ ctxMap h Θ = ctxLift B Θ fun s x => f x ≫ h s :=
  ctxObj_hom_ext B _ _ fun _ x => by simp

/-- Interpretations are natural in structure homomorphisms:
`⟦t⟧_M ≫ h_s = ⟦Γ⟧_h ≫ ⟦t⟧_N`. -/
theorem Term.interp_hom {M N : S.Structure C} (h : M ⟶ N) {Γ : Ctx S} {s : S.Srt}
    (t : Term S Γ s) : t.interp M ≫ h.app s = ctxMap h.app Γ ≫ t.interp N := by
  induction t with
  | var x => rw [Term.interp_var, Term.interp_var, ctxMap_proj]
  | app f a ih =>
    rw [Term.interp_app, Term.interp_app, Category.assoc, h.comm, ← Category.assoc,
      ctxLift_comp_ctxMap, ← Category.assoc, comp_ctxLift]
    simp only [ih]

/-- The context-morphism version of `Term.interp_hom`. -/
theorem CtxHom.interp_hom {M N : S.Structure C} (h : M ⟶ N) {Γ Θ : Ctx S} (σ : CtxHom Γ Θ) :
    σ.interp M ≫ ctxMap h.app Θ = ctxMap h.app Γ ≫ σ.interp N :=
  ctxObj_hom_ext N.sort _ _ fun _ x => by
    simp only [Category.assoc]
    rw [ctxMap_proj, ← Category.assoc (σ.interp M), CtxHom.interp_proj, CtxHom.interp_proj]
    exact Term.interp_hom h _

namespace Signature.Model

variable {E : Set (Equation S)}

noncomputable section

/-- A homomorphism of models gives a natural transformation of their functors, with components
`ctxMap h.app Γ`. -/
def toNatTrans {M N : Signature.Model C E} (h : M ⟶ N) : toFunctor M ⟶ toFunctor N where
  app X := ctxMap h.hom.app X.as.ctx
  naturality X Y f := by
    obtain ⟨f, rfl⟩ := exists_map E X.as Y.as f
    exact CtxHom.interp_hom h.hom f

variable (C E) in
/-- The functor `Mod(T, C) ⥤ FP(Syn T, C)`: a model goes to its functor on `Cxt_Σ/E`, a
homomorphism to the induced natural transformation. -/
def functor : Signature.Model C E ⥤ FPFunctor (CxtE E) C where
  obj M := ⟨toFunctor M, preservesFiniteProducts_toFunctor M⟩
  map h := ObjectProperty.homMk (toNatTrans h)
  map_id M := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ctxMap_id _))
  map_comp h k := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => ctxMap_comp _ _ _))

end

end Signature.Model

end AlgDB.Syntax
