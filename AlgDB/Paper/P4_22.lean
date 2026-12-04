import AlgDB.Syntax.Equation
import AlgDB.Defs.Instance

/-!
# Proposition 4.22 (interpretations of a presentation = algebras)

Proposition 4.22. Let Σ be an algebraic signature and E a set of equations. Assign to each sort s a set F_s, and to each function symbol f : (s₁, …, sₙ) → s′ in Φ_Σ a function F_f : F_s₁ × ⋯ × F_sₙ → F_s′. This assignment extends uniquely to a Cxt_Σ-algebra F. In particular, each term (x₁ : s₁, …, xₙ : sₙ) ⊢ t : s′ yields a function F_t : F_s₁ × ⋯ × F_sₙ → F_s′. The assignment extends uniquely to a Cxt_Σ/E-algebra exactly when it satisfies E, meaning that for each equation Γ ⊢ t₁ = t₂ in E the functions F_t₁ and F_t₂ are equal.
(`ref/paper.txt`, lines 2126-2132)

The uniqueness is stated as an equivalence of categories (blueprint row):
* `P4_22 : algFunctor.IsEquivalence`, `algFunctor : Interp S ⥤ Alg (Cxt S)`, `M ↦ (Γ ↦ M^Γ)`;
* `sat_iff_descends`: `M` satisfies `E` iff `M.toFunctor` identifies `≈_E`-related morphisms
  (i.e. factors through `Cxt_Σ → Cxt_Σ/E`);
* `P4_22E`: an equivalence `InterpE E ≌ Alg (Cxt_Σ/E)` lying over `algFunctor`.
Tuples `F s₁ × ⋯ × F sₙ` are environments `Env M.car Γ = ∀ s, Var Γ s → M.car s`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits

variable {S : Signature.{u}}

/-- Environments: an element of `F s₁ × ⋯ × F sₙ` for `Γ = (s₁, …, sₙ)`. -/
def Env (car : S.Srt → Type u) (Γ : Ctx S) : Type u := ∀ ⦃s : S.Srt⦄, Var Γ s → car s

variable (S) in
/-- An interpretation of `Σ` in `Set`: a set per sort, a function per symbol (paper P4.22). -/
structure Interp where
  /-- `F s` -/
  car : S.Srt → Type u
  /-- `F f : F s₁ × ⋯ × F sₙ → F s'` -/
  op : ∀ f : S.Sym, Env car (S.dom f) → car (S.cod f)

namespace Interp

/-- Homomorphisms of interpretations. -/
@[ext]
structure Hom (M N : Interp S) where
  /-- the components -/
  app : ∀ s : S.Srt, M.car s → N.car s
  /-- commutation with the operations -/
  comm : ∀ (f : S.Sym) (ρ : Env M.car (S.dom f)),
    app _ (M.op f ρ) = N.op f (fun _ x => app _ (ρ x))

instance category : LargeCategory (Interp S) where
  Hom := Hom
  id M := ⟨fun _ a => a, fun _ _ => rfl⟩
  comp F G := ⟨fun s a => G.app s (F.app s a), fun f ρ =>
    (congrArg (G.app _) (F.comm f ρ)).trans (G.comm f _)⟩

end Interp

/-- The function `F_t : F s₁ × ⋯ × F sₙ → F s'` of a term (paper P4.22). -/
def Term.eval (M : Interp S) {Γ : Ctx S} (ρ : Env M.car Γ) : {s : S.Srt} → Term S Γ s → M.car s
  | _, .var x => ρ x
  | _, .app f a => M.op f (fun _ y => Term.eval M ρ (a y))

/-- Evaluation turns substitution into composition. -/
theorem Term.eval_subst (M : Interp S) {Γ Θ : Ctx S} {s : S.Srt} (t : Term S Θ s)
    (σ : CtxHom Γ Θ) (ρ : Env M.car Γ) :
    (t.subst σ).eval M ρ = t.eval M (fun _ y => (σ y).eval M ρ) := by
  -- hint: `induction t`; `var`: `rw [Term.subst_var]; rfl`; `app`: `rw [Term.subst]`, unfold
  -- `Term.eval`, `congr 1; funext _ y; exact ih y`
  induction t with
  | var x => rw [Term.subst_var]; rfl
  | app f a ih =>
    rw [Term.subst]
    simp only [Term.eval]
    congr 1; funext _ y; exact ih y

/-- Homomorphisms commute with evaluation. -/
theorem Term.eval_hom {M N : Interp S} (F : M ⟶ N) {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s)
    (ρ : Env M.car Γ) : F.app s (t.eval M ρ) = t.eval N (fun _ y => F.app _ (ρ y)) := by
  -- hint: `induction t`; `app` case: unfold `Term.eval`, `rw [F.comm]`, `congr 1; funext _ y`
  induction t with
  | var x => rfl
  | app f a ih =>
    simp only [Term.eval]
    refine (F.comm f (fun _ y => Term.eval M ρ (a y))).trans ?_
    congr 1; funext _ y; exact ih y

/-- Helper: a term as a context morphism into a one-sort context. -/
def CtxHom.single {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : CtxHom Γ [s] := fun s' x =>
  match s', x with
  | _, .zero => t
  | _, .succ y => nomatch y

/-- Helper: an element as an environment on a one-sort context. -/
def Env.single {car : S.Srt → Type u} {s : S.Srt} (a : car s) : Env car [s] := fun s' x =>
  match s', x with
  | _, .zero => a
  | _, .succ y => nomatch y

namespace Interp

/-- The `Cxt_Σ`-algebra of an interpretation: `Γ ↦ F s₁ × ⋯ × F sₙ`, `σ ↦ (F_{σ y})_y`. -/
def toFunctor (M : Interp S) : Cxt S ⥤ Type u where
  obj Γ := Env M.car Γ.ctx
  map σ := TypeCat.ofHom fun ρ _ y => (σ y).eval M ρ
  map_id Γ := by
    ext ρ
    funext s y
    rfl
  map_comp σ τ := by
    ext ρ
    funext s y
    exact Term.eval_subst M (τ y) σ ρ

/-- `M.toFunctor` preserves finite products, so it is a `Cxt_Σ`-algebra. -/
theorem toFunctor_preservesFiniteProducts (M : Interp S) :
    PreservesFiniteProducts M.toFunctor := by
  -- hint: by `Cxt.hasFiniteProducts` it suffices to preserve the terminal `⟨[]⟩` and the binary
  have := Cxt.hasFiniteProducts (S := S)
  have hpair : ∀ X Y : Cxt S, PreservesLimit (pair X Y) M.toFunctor := fun X Y =>
    preservesLimit_of_preserves_limit_cone (Cxt.concatIsLimit X Y)
      ((isLimitMapConeBinaryFanEquiv _ _ _).symm (BinaryFan.IsLimit.mk _
        (fun {T} f g => TypeCat.ofHom fun t =>
          (fun s v => Sum.elim (fun y => f t y) (fun y => g t y) (Var.split X.ctx v) :
            Env M.car (X.ctx ++ Y.ctx)))
        (fun {T} f g => by
          ext t; funext s y
          show Sum.elim _ _ (Var.split X.ctx (y.inl Y.ctx)) = _
          rw [Var.split_inl]; rfl)
        (fun {T} f g => by
          ext t; funext s y
          show Sum.elim _ _ (Var.split X.ctx (y.inr X.ctx)) = _
          rw [Var.split_inr]; rfl)
        (fun {T} f g m h₁ h₂ => by
          ext t; funext s v
          refine Var.append_induction (P := fun v => m t v = _) (fun y => ?_) (fun y => ?_) v
          · have := congrFun (congrFun (congrArg (fun k => k t) (congrArg TypeCat.Hom.hom h₁)) s) y
            refine Eq.trans this ?_
            show _ = Sum.elim _ _ (Var.split X.ctx (Var.inl Y.ctx y))
            rw [Var.split_inl]; rfl
          · have := congrFun (congrFun (congrArg (fun k => k t) (congrArg TypeCat.Hom.hom h₂)) s) y
            refine Eq.trans this ?_
            show _ = Sum.elim _ _ (Var.split X.ctx (Var.inr X.ctx y))
            rw [Var.split_inr]; rfl)))
  have : PreservesLimitsOfShape (Discrete WalkingPair) M.toFunctor :=
    ⟨fun {K} => preservesLimit_of_iso_diagram M.toFunctor (diagramIsoPair K).symm⟩
  have : PreservesLimit (Functor.empty.{0} (Cxt S)) M.toFunctor :=
    preservesLimit_of_preserves_limit_cone (Cxt.nilIsTerminal (S := S))
      ((isLimitMapConeEmptyConeEquiv _ _).symm
        (IsTerminal.ofUniqueHom (X := M.toFunctor.obj ⟨[]⟩)
          (fun T => TypeCat.ofHom fun _ => (fun _ x => nomatch x : Env M.car []))
          (fun T m => by ext t; funext s x; exact nomatch x)))
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) M.toFunctor :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- Satisfaction: for each `Γ ⊢ t₁ = t₂` in `E`, `F_{t₁} = F_{t₂}`. -/
def Sat (M : Interp S) (E : Set (Equation S)) : Prop :=
  ∀ e ∈ E, ∀ ρ : Env M.car e.ctx, e.lhs.eval M ρ = e.rhs.eval M ρ

end Interp

/-- Interpretations as `Cxt_Σ`-algebras (paper P4.22). -/
def algFunctor : Interp S ⥤ Alg (Cxt S) where
  obj M := ⟨M.toFunctor, M.toFunctor_preservesFiniteProducts⟩
  map {M N} F := ObjectProperty.homMk
    { app := fun Γ => TypeCat.ofHom fun ρ _ y => F.app _ (ρ y)
      naturality := fun Γ Θ σ => by
        ext ρ
        funext s y
        exact Term.eval_hom F (σ y) ρ }

/-- Helper: the projection to a single variable. -/
def CtxHom.proj {Γ : Ctx S} {s : S.Srt} (x : Var Γ s) : CtxHom Γ [s] := CtxHom.single (.var x)

/-- Helper: a natural transformation of the functors of interpretations is determined by its
values on one-element environments. -/
theorem alg_hom_apply {M N : Interp S} (α : M.toFunctor ⟶ N.toFunctor) {Γ : Ctx S}
    (ρ : Env M.car Γ) {s : S.Srt} (y : Var Γ s) :
    (α.app ⟨Γ⟩ ρ) y = α.app ⟨[s]⟩ (Env.single (ρ y)) Var.zero := by
  have h := ConcreteCategory.congr_hom (α.naturality (show (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ from
    CtxHom.proj y)) ρ
  have e : M.toFunctor.map (show (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj y) ρ =
      Env.single (ρ y) := by
    funext s' x
    match s', x with
    | _, .zero => rfl
    | _, .succ z => exact nomatch z
  have h' : α.app ⟨[s]⟩ (M.toFunctor.map (show (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj y) ρ) =
      N.toFunctor.map (show (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj y) (α.app ⟨Γ⟩ ρ) := h
  rw [e] at h'
  exact congrFun (congrFun h'.symm s) Var.zero

instance algFunctor_full : (algFunctor (S := S)).Full where
  map_surjective {M N} α := by
    let app : ∀ s, M.car s → N.car s := fun s a => α.hom.app ⟨[s]⟩ (Env.single a) Var.zero
    have key : ∀ (Γ : Ctx S) (ρ : Env M.car Γ) (s : S.Srt) (y : Var Γ s),
        α.hom.app ⟨Γ⟩ ρ y = app s (ρ y) := fun Γ ρ s y => alg_hom_apply α.hom ρ y
    refine ⟨⟨app, fun f ρ => ?_⟩, ?_⟩
    · let σ : (⟨S.dom f⟩ : Cxt S) ⟶ ⟨[S.cod f]⟩ :=
        CtxHom.single (Term.app f (fun _ x => Term.var x))
      have h : α.hom.app ⟨[S.cod f]⟩ (M.toFunctor.map σ ρ) =
          N.toFunctor.map σ (α.hom.app ⟨S.dom f⟩ ρ) :=
        ConcreteCategory.congr_hom (α.hom.naturality σ) ρ
      have e : M.toFunctor.map σ ρ = Env.single (M.op f ρ) := by
        funext s' x
        match s', x with
        | _, .zero => rfl
        | _, .succ z => exact nomatch z
      rw [e] at h
      have h2 := congrFun (congrFun h (S.cod f)) Var.zero
      refine h2.trans ?_
      show N.op f (fun _ y => α.hom.app ⟨S.dom f⟩ ρ y) = _
      congr 1; funext _ y; exact key _ ρ _ y
    · apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext Γ
      ext ρ
      funext s y
      exact (key _ ρ _ y).symm

instance algFunctor_faithful : (algFunctor (S := S)).Faithful where
  map_injective {M N} F G h := by
    apply Interp.Hom.ext; funext s a
    exact congrFun (congrFun (congrArg (fun k => k.hom.app ⟨[s]⟩ (Env.single a)) h) s) Var.zero

section EssSurj

variable (A : Alg (Cxt S))

/-- Helper: the comparison `A⟨Γ⟩ → ∏ A⟨[sᵢ]⟩`. -/
def eComp (Γ : Ctx S) : A.obj.obj ⟨Γ⟩ → Env (fun s => A.obj.obj ⟨[s]⟩) Γ :=
  fun a _ x => A.obj.map (show (⟨Γ⟩ : Cxt S) ⟶ ⟨[_]⟩ from CtxHom.proj x) a

theorem proj_zero_eq (s : S.Srt) :
    (CtxHom.proj (Var.zero : Var [s] s)) = CtxHom.id [s] := by
  funext s' x
  match s', x with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

theorem fst_comp_proj (Γ Δ : Ctx S) {s : S.Srt} (y : Var Γ s) :
    Cxt.fst (⟨Γ⟩ : Cxt S) ⟨Δ⟩ ≫ (show (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj y) =
      (CtxHom.proj (y.inl Δ)) := by
  funext s' x
  match s', x with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

theorem snd_comp_proj (Γ Δ : Ctx S) {s : S.Srt} (y : Var Δ s) :
    Cxt.snd (⟨Γ⟩ : Cxt S) ⟨Δ⟩ ≫ (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj y) =
      (CtxHom.proj (y.inr Γ)) := by
  funext s' x
  match s', x with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

theorem pair_bij (Γ Δ : Cxt S) :
    Function.Bijective (fun a : A.obj.obj ⟨Γ.ctx ++ Δ.ctx⟩ =>
      (A.obj.map (Cxt.fst Γ Δ) a, A.obj.map (Cxt.snd Γ Δ) a)) := by
  have : PreservesFiniteProducts A.obj := A.property
  have hl := isLimitOfPreserves A.obj (Cxt.concatIsLimit Γ Δ)
  have hl' := isLimitMapConeBinaryFanEquiv _ _ _ hl
  constructor
  · intro a b hab
    have h1 : A.obj.map (Cxt.fst Γ Δ) a = A.obj.map (Cxt.fst Γ Δ) b := congrArg Prod.fst hab
    have h2 : A.obj.map (Cxt.snd Γ Δ) a = A.obj.map (Cxt.snd Γ Δ) b := congrArg Prod.snd hab
    have := BinaryFan.IsLimit.hom_ext hl' (f := TypeCat.ofHom fun (_ : PUnit.{u+1}) => a)
      (g := TypeCat.ofHom fun (_ : PUnit.{u+1}) => b)
      (by ext; exact h1) (by ext; exact h2)
    exact congrFun (congrArg (fun k => k.hom.toFun) this) PUnit.unit
  · rintro ⟨x, y⟩
    refine ⟨(BinaryFan.IsLimit.lift' hl' (TypeCat.ofHom fun (_ : PUnit.{u+1}) => x)
      (TypeCat.ofHom fun (_ : PUnit.{u+1}) => y)).1 PUnit.unit, ?_⟩
    have h := (BinaryFan.IsLimit.lift' hl' (TypeCat.ofHom fun (_ : PUnit.{u+1}) => x)
      (TypeCat.ofHom fun (_ : PUnit.{u+1}) => y)).2
    exact Prod.ext (congrFun (congrArg (fun k => k.hom.toFun) h.1) PUnit.unit)
      (congrFun (congrArg (fun k => k.hom.toFun) h.2) PUnit.unit)

end EssSurj

section EssSurj2

variable (A : Alg (Cxt S))

theorem map_proj_zero (s : S.Srt) (a : A.obj.obj ⟨[s]⟩) :
    A.obj.map (show (⟨[s]⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj (Var.zero : Var [s] s)) a = a := by
  have h : (show (⟨[s]⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj (Var.zero : Var [s] s)) = 𝟙 _ :=
    proj_zero_eq s
  rw [h]
  exact ConcreteCategory.congr_hom (A.obj.map_id _) a

theorem eComp_bij_single (s : S.Srt) : Function.Bijective (eComp A [s]) := by
  constructor
  · intro a b h
    have := congrFun (congrFun h s) Var.zero
    have ea := map_proj_zero A s a
    have eb := map_proj_zero A s b
    exact ea.symm.trans (this.trans eb)
  · intro ρ
    refine ⟨ρ Var.zero, ?_⟩
    funext s' x
    match s', x with
    | _, .zero => exact map_proj_zero A s _
    | _, .succ z => exact nomatch z

theorem eComp_bij_nil : Function.Bijective (eComp A []) := by
  have : PreservesFiniteProducts A.obj := A.property
  have ht : IsTerminal (A.obj.obj ⟨[]⟩) :=
    IsTerminal.isTerminalObj A.obj _ (Cxt.nilIsTerminal (S := S))
  constructor
  · intro a b _
    have := ht.hom_ext (TypeCat.ofHom fun (_ : PUnit.{u+1}) => a)
      (TypeCat.ofHom fun (_ : PUnit.{u+1}) => b)
    exact congrFun (congrArg (fun k => k.hom.toFun) this) PUnit.unit
  · intro ρ
    refine ⟨(ht.from PUnit.{u+1}) PUnit.unit, ?_⟩
    funext s x
    exact nomatch x

/-- Helper: environments on `Γ ++ Δ` are pairs of environments. -/
def envComb {car : S.Srt → Type u} {Γ Δ : Ctx S} (p : Env car Γ × Env car Δ) : Env car (Γ ++ Δ) :=
  fun _ v => Sum.elim (fun y => p.1 y) (fun y => p.2 y) (Var.split Γ v)

theorem envComb_bij {car : S.Srt → Type u} (Γ Δ : Ctx S) :
    Function.Bijective (envComb (car := car) (Γ := Γ) (Δ := Δ)) := by
  constructor
  · intro p q h
    refine Prod.ext ?_ ?_
    · funext s y
      have := congrFun (congrFun h s) (Var.inl Δ y)
      change Sum.elim _ _ (Var.split Γ (Var.inl Δ y)) = Sum.elim _ _ (Var.split Γ (Var.inl Δ y))
        at this
      rw [Var.split_inl] at this
      exact this
    · funext s y
      have := congrFun (congrFun h s) (Var.inr Γ y)
      change Sum.elim _ _ (Var.split Γ (Var.inr Γ y)) = Sum.elim _ _ (Var.split Γ (Var.inr Γ y))
        at this
      rw [Var.split_inr] at this
      exact this
  · intro ρ
    refine ⟨(fun s y => ρ (Var.inl Δ y), fun s y => ρ (Var.inr Γ y)), ?_⟩
    funext s v
    refine Var.append_induction (P := fun v => envComb (car := car)
      ((fun s y => ρ (Var.inl Δ y), fun s y => ρ (Var.inr Γ y)) : Env car Γ × Env car Δ) v = ρ v)
      (fun y => ?_) (fun y => ?_) v
    · show Sum.elim _ _ (Var.split Γ (Var.inl Δ y)) = _
      rw [Var.split_inl]; rfl
    · show Sum.elim _ _ (Var.split Γ (Var.inr Γ y)) = _
      rw [Var.split_inr]; rfl

theorem eComp_bij_append (Γ Δ : Ctx S) (hΓ : Function.Bijective (eComp A Γ))
    (hΔ : Function.Bijective (eComp A Δ)) : Function.Bijective (eComp A (Γ ++ Δ)) := by
  have heq : eComp A (Γ ++ Δ) = envComb ∘ (Prod.map (eComp A Γ) (eComp A Δ)) ∘
      (fun a : A.obj.obj ⟨Γ ++ Δ⟩ => (A.obj.map (Cxt.fst (⟨Γ⟩ : Cxt S) ⟨Δ⟩) a,
        A.obj.map (Cxt.snd (⟨Γ⟩ : Cxt S) ⟨Δ⟩) a)) := by
    funext a s v
    refine Var.append_induction (P := fun v => eComp A (Γ ++ Δ) a v =
      (envComb ∘ (Prod.map (eComp A Γ) (eComp A Δ)) ∘
      (fun a : A.obj.obj ⟨Γ ++ Δ⟩ => (A.obj.map (Cxt.fst (⟨Γ⟩ : Cxt S) ⟨Δ⟩) a,
        A.obj.map (Cxt.snd (⟨Γ⟩ : Cxt S) ⟨Δ⟩) a))) a v) (fun y => ?_) (fun y => ?_) v
    · show _ = Sum.elim _ _ (Var.split Γ (Var.inl Δ y))
      rw [Var.split_inl]
      have := ConcreteCategory.congr_hom (A.obj.map_comp (Cxt.fst (⟨Γ⟩ : Cxt S) ⟨Δ⟩)
        (show (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj y)) a
      rw [fst_comp_proj] at this
      exact this
    · show _ = Sum.elim _ _ (Var.split Γ (Var.inr Γ y))
      rw [Var.split_inr]
      have := ConcreteCategory.congr_hom (A.obj.map_comp (Cxt.snd (⟨Γ⟩ : Cxt S) ⟨Δ⟩)
        (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj y)) a
      rw [snd_comp_proj] at this
      exact this
  rw [heq]
  exact (envComb_bij Γ Δ).comp ((hΓ.prodMap hΔ).comp (pair_bij A ⟨Γ⟩ ⟨Δ⟩))

theorem eComp_bij : ∀ Γ : Ctx S, Function.Bijective (eComp A Γ)
  | [] => eComp_bij_nil A
  | s :: Γ => eComp_bij_append A [s] Γ (eComp_bij_single A s) (eComp_bij Γ)

end EssSurj2

section EssSurj3

variable (A : Alg (Cxt S))

/-- Helper: a term as a morphism of `Cxt_Σ`. -/
abbrev hS {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ := CtxHom.single t

/-- Helper: a context morphism as a morphism of `Cxt_Σ`. -/
abbrev hM {Γ Θ : Ctx S} (σ : CtxHom Γ Θ) : (⟨Γ⟩ : Cxt S) ⟶ ⟨Θ⟩ := σ

theorem comp_single {Γ Θ : Ctx S} (σ : CtxHom Γ Θ) {s : S.Srt} (t : Term S Θ s) :
    hM σ ≫ hS t = hS (t.subst σ) := by
  funext s' x
  match s', x with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

/-- Helper: the interpretation attached to an algebra. -/
noncomputable def interpOfAlg : Interp S where
  car s := A.obj.obj ⟨[s]⟩
  op f ρ := A.obj.map (hS (Term.app f (fun _ x => Term.var x)))
    ((Equiv.ofBijective _ (eComp_bij A (S.dom f))).symm ρ)

theorem interpOfAlg_eval {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) (a : A.obj.obj ⟨Γ⟩) :
    A.obj.map (hS t) a = t.eval (interpOfAlg A) (eComp A Γ a) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    have hc : hS (Term.app f args) = hM (fun _ y => args y) ≫
        hS (Term.app f (fun _ x => Term.var x)) := by
      refine Eq.trans ?_ (comp_single _ _).symm; rfl
    simp only [Term.eval]
    refine Eq.trans (congrArg (fun k => A.obj.map k a) hc) ?_
    refine (ConcreteCategory.congr_hom (A.obj.map_comp _ _) a).trans ?_
    refine congrArg (fun x => A.obj.map (hS (Term.app f (fun _ x => Term.var x))) x) ?_
    refine ((Equiv.ofBijective _ (eComp_bij A (S.dom f))).eq_symm_apply).2 ?_
    funext s' y
    have h2 := (congrArg (fun k => A.obj.map k a)
      (comp_single (fun _ y => args y) (Term.var y)).symm).trans
      (ConcreteCategory.congr_hom
        (A.obj.map_comp (hM (fun _ y => args y)) (hS (Term.var y))) a)
    exact h2.symm.trans (ih y)

/-- Helper: the comparison isomorphism `A ≅ toFunctor (interpOfAlg A)`. -/
noncomputable def interpOfAlgIso : A.obj ≅ (interpOfAlg A).toFunctor :=
  NatIso.ofComponents (fun Γ => (Equiv.ofBijective _ (eComp_bij A Γ.ctx)).toIso)
    (fun {Γ Θ} σ => by
      ext a
      funext s y
      have h2 := (congrArg (fun k => A.obj.map k a) (comp_single σ (Term.var y)).symm).trans
        (ConcreteCategory.congr_hom (A.obj.map_comp (hM σ) (hS (Term.var y))) a)
      exact h2.symm.trans (interpOfAlg_eval A (σ y) a))

instance algFunctor_essSurj : (algFunctor (S := S)).EssSurj where
  mem_essImage A := ⟨interpOfAlg A, ⟨ObjectProperty.isoMk _ (interpOfAlgIso A).symm⟩⟩

end EssSurj3

/-- Paper P4.22, first part: an interpretation of `Σ` extends uniquely (up to unique iso) to a
`Cxt_Σ`-algebra, i.e. `algFunctor` is an equivalence `Interp S ≌ Cxt_Σ-Alg`. -/
theorem P4_22 : (algFunctor (S := S)).IsEquivalence := by
  -- hint: faithful: compare components at singleton contexts `⟨[s]⟩`; full: a natural `α`
  -- gives `F.app s := α.app ⟨[s]⟩` on one-element environments, `comm` from naturality at
  -- `σ := fun _ _ => .app f (fun _ x => .var x) : ⟨dom f⟩ ⟶ ⟨[cod f]⟩`; ess. surjective: for `A`,
  -- `car s := A.obj ⟨[s]⟩`, `op f` via the product iso `A.obj ⟨Γ⟩ ≅ ∏ A.obj ⟨[sᵢ]⟩`
  -- (finite-product preservation + `Cxt.concatIsLimit`), then build `algFunctor.obj M ≅ A`
  exact { }

/-- Helper: soundness of `≈_E` for satisfying interpretations. -/
theorem Interp.eval_eq_of_provable {M : Interp S} {E : Set (Equation S)} (hM : M.Sat E)
    {Γ : Ctx S} {s : S.Srt} {t t' : Term S Γ s} (h : Provable E t t') (ρ : Env M.car Γ) :
    t.eval M ρ = t'.eval M ρ := by
  induction h with
  | refl t => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih ih' => exact (ih ρ).trans (ih' ρ)
  | ax e he => exact hM e he ρ
  | congr f h ih =>
    simp only [Term.eval]
    congr 1; funext _ y; exact ih y ρ
  | subst h σ ih =>
    rw [Term.eval_subst, Term.eval_subst]; exact ih _

/-- Paper P4.22, second part: `M` satisfies `E` iff `M.toFunctor` identifies `≈_E`-related
context morphisms, i.e. iff it descends to `Cxt_Σ/E`. -/
theorem Interp.sat_iff_descends (M : Interp S) (E : Set (Equation S)) :
    M.Sat E ↔ ∀ ⦃Γ Θ : Cxt S⦄ (σ τ : Γ ⟶ Θ), homRel E σ τ →
      M.toFunctor.map σ = M.toFunctor.map τ := by
  -- hint: (→) soundness
  constructor
  · intro hM Γ Θ σ τ h
    ext ρ; funext s y
    exact Interp.eval_eq_of_provable hM (h y) ρ
  · intro H e he ρ
    have h := H (Γ := ⟨e.ctx⟩) (Θ := ⟨[e.srt]⟩) (CtxHom.single e.lhs) (CtxHom.single e.rhs)
      (fun s' x => by
        match s', x with
        | _, .zero => exact Provable.ax e he
        | _, .succ y => exact nomatch y)
    exact congrFun (congrFun (congrArg (fun k => k.hom.toFun ρ) h) e.srt) Var.zero

/-- Interpretations satisfying `E`, as a full subcategory. -/
abbrev InterpE (E : Set (Equation S)) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := Interp S) fun M => M.Sat E

section Descend

variable (E : Set (Equation S))

/-- Helper: the fan `Q(Γ ++ Δ)` is a product in `Cxt_Σ/E`. -/
noncomputable def QfanIsLimit (Γ Δ : Cxt S) :
    IsLimit (BinaryFan.mk (P := (Quotient.functor (homRel E)).obj ⟨Γ.ctx ++ Δ.ctx⟩)
      ((Quotient.functor (homRel E)).map (Cxt.fst Γ Δ))
      ((Quotient.functor (homRel E)).map (Cxt.snd Γ Δ))) := by
  let Q := Quotient.functor (homRel E)
  have hQ : ∀ {X Y : Cxt S} (f f' : X ⟶ Y), Q.map f = Q.map f' ↔ homRel E f f' :=
    fun f f' => Quotient.functor_map_eq_iff _ f f'
  refine BinaryFan.IsLimit.mk _
    (fun f g => Q.map (Cxt.lift (Quot.out f) (Quot.out g))) ?_ ?_ ?_
  · intro W f g
    show Q.map _ ≫ Q.map _ = f
    rw [← Q.map_comp, Cxt.lift_fst]; exact Quot.out_eq f
  · intro W f g
    show Q.map _ ≫ Q.map _ = g
    rw [← Q.map_comp, Cxt.lift_snd]; exact Quot.out_eq g
  · intro W f g m h₁ h₂
    obtain ⟨m, rfl⟩ : ∃ m₀, Q.map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
    have k₁ : Q.map (m ≫ Cxt.fst Γ Δ) = Q.map (Cxt.lift (Quot.out f) (Quot.out g) ≫
        Cxt.fst Γ Δ) :=
      (Q.map_comp _ _).trans (h₁.trans ((Quot.out_eq f).symm.trans
        (congrArg Q.map (Cxt.lift_fst (Quot.out f) (Quot.out g))).symm))
    have k₂ : Q.map (m ≫ Cxt.snd Γ Δ) = Q.map (Cxt.lift (Quot.out f) (Quot.out g) ≫
        Cxt.snd Γ Δ) :=
      (Q.map_comp _ _).trans (h₂.trans ((Quot.out_eq g).symm.trans
        (congrArg Q.map (Cxt.lift_snd (Quot.out f) (Quot.out g))).symm))
    exact (hQ _ _).2 (Cxt.ext_append _ _ _ ((hQ _ _).1 k₁) ((hQ _ _).1 k₂))

/-- Helper: `Q ⟨[]⟩` is terminal in `Cxt_Σ/E`. -/
noncomputable def QnilIsTerminal : IsTerminal ((Quotient.functor (homRel E)).obj ⟨[]⟩ : CxtE E) :=
  IsTerminal.ofUniqueHom (fun W => (Quotient.functor (homRel E)).map (Cxt.toNil W.as))
    fun W m => by
      obtain ⟨m, rfl⟩ : ∃ m₀, (Quotient.functor (homRel E)).map m₀ = m :=
        ⟨Quot.out m, Quot.out_eq m⟩
      rw [Cxt.toNil_unique m (Cxt.toNil W.as)]

/-- Helper: `Q` preserves finite products. -/
theorem Q_preservesFiniteProducts : PreservesFiniteProducts (Quotient.functor (homRel E)) := by
  have := Cxt.hasFiniteProducts (S := S)
  have hpair : ∀ X Y : Cxt S, PreservesLimit (pair X Y) (Quotient.functor (homRel E)) :=
    fun X Y => preservesLimit_of_preserves_limit_cone (Cxt.concatIsLimit X Y)
      ((isLimitMapConeBinaryFanEquiv _ _ _).symm (QfanIsLimit E X Y))
  have : PreservesLimitsOfShape (Discrete WalkingPair) (Quotient.functor (homRel E)) :=
    ⟨fun {K} => preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have : PreservesLimit (Functor.empty.{0} (Cxt S)) (Quotient.functor (homRel E)) :=
    preservesLimit_of_preserves_limit_cone (Cxt.nilIsTerminal (S := S))
      ((isLimitMapConeEmptyConeEquiv _ _).symm (QnilIsTerminal E))
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (Quotient.functor (homRel E)) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- Helper: a functor on `Cxt_Σ/E` preserves finite products if its restriction to `Cxt_Σ` does. -/
theorem descend_preservesFiniteProducts (G : CxtE E ⥤ Type u)
    (h : PreservesFiniteProducts (Quotient.functor (homRel E) ⋙ G)) :
    PreservesFiniteProducts G := by
  have := CxtE.hasFiniteProducts E
  have hpair : ∀ X Y : CxtE E, PreservesLimit (pair X Y) G := fun X Y =>
    preservesLimit_of_preserves_limit_cone (QfanIsLimit E X.as Y.as)
      ((isLimitMapConeBinaryFanEquiv _ _ _).symm
        (mapIsLimitOfPreservesOfIsLimit (Quotient.functor (homRel E) ⋙ G)
          (X.as.fst Y.as) (X.as.snd Y.as) (Cxt.concatIsLimit X.as Y.as)))
  have : PreservesLimitsOfShape (Discrete WalkingPair) G :=
    ⟨fun {K} => preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have : PreservesLimit (Functor.empty.{0} (CxtE E)) G :=
    preservesLimit_of_preserves_limit_cone (QnilIsTerminal E)
      ((isLimitMapConeEmptyConeEquiv _ _).symm
        (IsTerminal.isTerminalObj (Quotient.functor (homRel E) ⋙ G) _ (Cxt.nilIsTerminal)))
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) G :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

end Descend

section Main

variable (E : Set (Equation S))

/-- Helper: restriction of a `Cxt_Σ/E`-algebra to a functor on `Cxt_Σ`. -/
def PhiE : Alg (CxtE E) ⥤ (Cxt S ⥤ Type u) :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj (Quotient.functor (homRel E))

/-- Helper: the target of the comparison, interpretations viewed as functors on `Cxt_Σ`. -/
def GE : InterpE E ⥤ (Cxt S ⥤ Type u) :=
  ObjectProperty.ι _ ⋙ algFunctor ⋙ ObjectProperty.ι _

/-- Helper: the descended functor of a model. -/
noncomputable def liftFun (M : InterpE E) : CxtE E ⥤ Type u :=
  CategoryTheory.Quotient.lift (homRel E) M.obj.toFunctor
    (fun _ _ σ τ h => (Interp.sat_iff_descends M.obj E).1 M.property σ τ h)

/-- Helper: the descended algebra of a model. -/
noncomputable def AobjE (M : InterpE E) : Alg (CxtE E) :=
  ⟨liftFun E M, descend_preservesFiniteProducts E _
    (by
      have := M.obj.toFunctor_preservesFiniteProducts
      exact preservesFiniteProducts_of_iso (Quotient.lift.isLift (homRel E) M.obj.toFunctor
        (fun _ _ σ τ h => (Interp.sat_iff_descends M.obj E).1 M.property σ τ h)).symm)⟩

/-- Helper: `Φ (AobjE M) ≅ G M`. -/
noncomputable def isoObjE (M : InterpE E) : (PhiE E).obj (AobjE E M) ≅ (GE E).obj M :=
  Quotient.lift.isLift (homRel E) M.obj.toFunctor
    (fun _ _ σ τ h => (Interp.sat_iff_descends M.obj E).1 M.property σ τ h)

instance PhiE_full : (PhiE E).Full := by unfold PhiE; infer_instance
instance PhiE_faithful : (PhiE E).Faithful := by unfold PhiE; infer_instance
instance GE_full : (GE E).Full := by unfold GE; infer_instance
instance GE_faithful : (GE E).Faithful := by unfold GE; infer_instance

/-- Helper: the action on morphisms. -/
noncomputable def FEmap {M N : InterpE E} (f : M ⟶ N) : AobjE E M ⟶ AobjE E N :=
  (PhiE E).preimage ((isoObjE E M).hom ≫ (GE E).map f ≫ (isoObjE E N).inv)

theorem Phi_map_FEmap {M N : InterpE E} (f : M ⟶ N) :
    (PhiE E).map (FEmap E f) = (isoObjE E M).hom ≫ (GE E).map f ≫ (isoObjE E N).inv :=
  Functor.map_preimage _ _

/-- Helper: the functor `InterpE E ⥤ Alg (CxtE E)`. -/
noncomputable def FE : InterpE E ⥤ Alg (CxtE E) where
  obj := AobjE E
  map f := FEmap E f
  map_id M := by
    apply (PhiE E).map_injective
    rw [Phi_map_FEmap, CategoryTheory.Functor.map_id]
    simp
  map_comp f g := by
    apply (PhiE E).map_injective
    rw [CategoryTheory.Functor.map_comp, Phi_map_FEmap, Phi_map_FEmap, Phi_map_FEmap,
      CategoryTheory.Functor.map_comp]
    simp

/-- Helper: `F ⋙ Φ ≅ G`. -/
noncomputable def FE_iso : FE E ⋙ PhiE E ≅ GE E :=
  NatIso.ofComponents (isoObjE E) (fun {M N} f => by
    show (PhiE E).map (FEmap E f) ≫ _ = _
    rw [Phi_map_FEmap]
    simp
    rfl)

instance FE_faithful : (FE E).Faithful :=
  Functor.Faithful.of_comp_iso (FE_iso E)

instance FE_full : (FE E).Full :=
  have : (FE E ⋙ PhiE E).Full := Functor.Full.of_iso (FE_iso E).symm
  Functor.Full.of_comp_faithful (FE E) (PhiE E)

instance FE_essSurj : (FE E).EssSurj where
  mem_essImage B := by
    have hQ := Q_preservesFiniteProducts E
    have hB : PreservesFiniteProducts B.obj := B.property
    let A : Alg (Cxt S) := ⟨Quotient.functor (homRel E) ⋙ B.obj,
      (inferInstance : PreservesFiniteProducts (Quotient.functor (homRel E) ⋙ B.obj))⟩
    let e : algFunctor.obj (algFunctor.objPreimage A) ≅ A := algFunctor.objObjPreimageIso A
    let M := algFunctor.objPreimage A
    let e' : M.toFunctor ≅ Quotient.functor (homRel E) ⋙ B.obj :=
      (ObjectProperty.ι _).mapIso e
    have key : ∀ ⦃Γ Θ : Cxt S⦄ (σ τ : Γ ⟶ Θ), homRel E σ τ →
        M.toFunctor.map σ = M.toFunctor.map τ := by
      intro Γ Θ σ τ h
      have hq : (Quotient.functor (homRel E)).map σ = (Quotient.functor (homRel E)).map τ :=
        CategoryTheory.Quotient.sound _ h
      have n1 := e'.hom.naturality σ
      have n2 := e'.hom.naturality τ
      have h2 : (Quotient.functor (homRel E) ⋙ B.obj).map σ =
          (Quotient.functor (homRel E) ⋙ B.obj).map τ := by
        simp only [Functor.comp_map, hq]
      rw [h2] at n1
      exact (cancel_mono (e'.hom.app Θ)).1 (n1.trans n2.symm)
    have hsat : M.Sat E := (Interp.sat_iff_descends M E).2 key
    refine ⟨⟨M, hsat⟩, ⟨(PhiE E).preimageIso ?_⟩⟩
    exact (isoObjE E ⟨M, hsat⟩) ≪≫ (ObjectProperty.ι _).mapIso e
end Main

/-- Paper P4.22 for `Cxt_Σ/E`: there is an equivalence `InterpE E ≌ (Cxt_Σ/E)-Alg` which, after
restricting algebras along `Cxt_Σ → Cxt_Σ/E`, is `algFunctor` (naturally in the
interpretation). -/
theorem P4_22E (E : Set (Equation S)) :
    ∃ F : InterpE E ⥤ Alg (CxtE E), F.IsEquivalence ∧
      Nonempty (F ⋙ ObjectProperty.ι _ ⋙
          (Functor.whiskeringLeft _ _ (Type u)).obj (Quotient.functor (homRel E)) ≅
        ObjectProperty.ι _ ⋙ algFunctor ⋙ ObjectProperty.ι _) := by
  -- hint: `F.obj M := ⟨Quotient.lift _ M.obj.toFunctor (sat_iff_descends …), _⟩`, maps via
  -- `Quotient.natTransLift`; finite products of `CxtE E` come from `Cxt` (`CxtE.hasFiniteProducts`
  -- is proved via `Quotient.functor`); equivalence from `P4_22` and fullness of `Quotient.functor`
  exact ⟨FE E, { }, ⟨FE_iso E⟩⟩

end AlgDB.Syntax
