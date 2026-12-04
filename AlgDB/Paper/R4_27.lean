import AlgDB.Paper.D4_26

/-!
# Remark 4.27 (term algebras; the adjunction `κ[–] ⊣ U`)

Paper, Remark 4.27, l.2244-2252 (paraphrased; `ref/paper.txt`). The elements of κ[Γ] of sort s are the
≈E-classes of terms Γ ⊢ t : s. A function symbol f : (s1, …, sn) → s' induces the operation sending
terms ti : si to the term f(t1, …, tn) : s'. This gives the adjunction
κ[–] : Set^{SΣ} ⇆ (CxtΣ/E)-Alg : U (22).

The first sentence is `freeAlg_sort_equiv` (D4.26). Project deviation: contexts are finite, so
the adjunction is stated as its natural hom-bijection on finite `S_Σ`-sets (contexts):
`(κ[Γ] → A) ≅ Set^{S_Σ}(Γ, U A)`, where `U A` at sort `s` is `A((x : s))` (`envAt`). Naturality
in `A` is `freeAlgEval_comp`, naturality in `Γ` (along renamings) is `freeAlgEval_rename`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Opposite

variable {S : Signature.{u}} (E : Set (Equation S))

/-- `Set^{S_Σ}(Γ, U A)`: an element of `A(x : s)` for each variable `x : s` of `Γ`. -/
def envAt (A : Alg (CxtE E)) (Γ : Ctx S) : Type u :=
  ∀ ⦃s : S.Srt⦄, Var Γ s → A.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)

/-- The projection `[y ≔ x] : Γ → (y : s)` picking out the variable `x : s` of `Γ`. -/
def Cxt.proj {Γ : Ctx S} {s : S.Srt} (x : Var Γ s) : (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ :=
  fun _ y =>
    match y with
    | .zero => .var x
    | .succ z => nomatch z

/-- `α ↦ (x ↦ α(x))`: an algebra map out of `κ[Γ]` restricted to the generators. -/
def freeAlgEval {Γ : Ctx S} {A : Alg (CxtE E)} (α : freeAlg E Γ ⟶ A) : envAt E A Γ :=
  fun _ x => α.hom.app _ ((Quotient.functor (homRel E)).map (Cxt.proj x))

namespace R427

open CategoryTheory.Limits

/-- Helper: the fan `Q(Γ ++ Δ)` is a product in `Cxt_Σ/E` (local copy of `QfanIsLimit`). -/
noncomputable def fanIsLimit (Γ Δ : Cxt S) :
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
noncomputable def nilIsTerminal :
    IsTerminal ((Quotient.functor (homRel E)).obj ⟨[]⟩ : CxtE E) :=
  IsTerminal.ofUniqueHom (fun W => (Quotient.functor (homRel E)).map (Cxt.toNil W.as))
    fun W m => by
      obtain ⟨m, rfl⟩ : ∃ m₀, (Quotient.functor (homRel E)).map m₀ = m :=
        ⟨Quot.out m, Quot.out_eq m⟩
      rw [Cxt.toNil_unique m (Cxt.toNil W.as)]

/-- Helper: the comparison `A(Γ) → Π_{x : s ∈ Γ} A([s])`. -/
def envOf (A : Alg (CxtE E)) (Γ : Ctx S) (a : A.obj.obj ((Quotient.functor (homRel E)).obj ⟨Γ⟩)) :
    envAt E A Γ :=
  fun _ x => A.obj.map ((Quotient.functor (homRel E)).map (Cxt.proj x)) a

theorem proj_zero_eq (s : S.Srt) :
    (Cxt.proj (Var.zero : Var [s] s) : (⟨[s]⟩ : Cxt S) ⟶ ⟨[s]⟩) = 𝟙 _ := by
  funext s' x
  match s', x with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

theorem fst_comp_proj (Γ Δ : Ctx S) {s : S.Srt} (y : Var Γ s) :
    Cxt.fst (⟨Γ⟩ : Cxt S) ⟨Δ⟩ ≫ Cxt.proj y = Cxt.proj (y.inl Δ) := by
  funext s' x
  match s', x with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

theorem snd_comp_proj (Γ Δ : Ctx S) {s : S.Srt} (y : Var Δ s) :
    Cxt.snd (⟨Γ⟩ : Cxt S) ⟨Δ⟩ ≫ Cxt.proj y = Cxt.proj (y.inr Γ) := by
  funext s' x
  match s', x with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

theorem pair_bij (A : Alg (CxtE E)) (Γ Δ : Cxt S) :
    Function.Bijective (fun a : A.obj.obj ((Quotient.functor (homRel E)).obj ⟨Γ.ctx ++ Δ.ctx⟩) =>
      (A.obj.map ((Quotient.functor (homRel E)).map (Cxt.fst Γ Δ)) a,
        A.obj.map ((Quotient.functor (homRel E)).map (Cxt.snd Γ Δ)) a)) := by
  have : PreservesFiniteProducts A.obj := A.property
  have hl := isLimitOfPreserves A.obj (fanIsLimit E Γ Δ)
  have hl' := isLimitMapConeBinaryFanEquiv _ _ _ hl
  constructor
  · intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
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

theorem map_proj_zero (A : Alg (CxtE E)) (s : S.Srt)
    (a : A.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)) :
    A.obj.map ((Quotient.functor (homRel E)).map (Cxt.proj (Var.zero : Var [s] s))) a = a := by
  rw [proj_zero_eq, (Quotient.functor (homRel E)).map_id]
  exact ConcreteCategory.congr_hom (A.obj.map_id _) a

theorem envOf_bij_single (A : Alg (CxtE E)) (s : S.Srt) : Function.Bijective (envOf E A [s]) := by
  constructor
  · intro a b h
    have := congrFun (congrFun h s) Var.zero
    exact (map_proj_zero E A s a).symm.trans (this.trans (map_proj_zero E A s b))
  · intro ρ
    refine ⟨ρ Var.zero, ?_⟩
    funext s' x
    match s', x with
    | _, .zero => exact map_proj_zero E A s _
    | _, .succ z => exact nomatch z

theorem envOf_bij_nil (A : Alg (CxtE E)) : Function.Bijective (envOf E A []) := by
  have : PreservesFiniteProducts A.obj := A.property
  have ht := IsTerminal.isTerminalObj A.obj _ (nilIsTerminal E)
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
def envComb {car : S.Srt → Type u} {Γ Δ : Ctx S}
    (p : (∀ ⦃s⦄, Var Γ s → car s) × (∀ ⦃s⦄, Var Δ s → car s)) :
    ∀ ⦃s⦄, Var (Γ ++ Δ) s → car s :=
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
      (((fun s y => ρ (Var.inl Δ y)), (fun s y => ρ (Var.inr Γ y))) :
        (∀ ⦃s⦄, Var Γ s → car s) × (∀ ⦃s⦄, Var Δ s → car s)) v = ρ v)
      (fun y => ?_) (fun y => ?_) v
    · show Sum.elim _ _ (Var.split Γ (Var.inl Δ y)) = _
      rw [Var.split_inl]; rfl
    · show Sum.elim _ _ (Var.split Γ (Var.inr Γ y)) = _
      rw [Var.split_inr]; rfl

theorem envOf_bij_append (A : Alg (CxtE E)) (Γ Δ : Ctx S)
    (hΓ : Function.Bijective (envOf E A Γ)) (hΔ : Function.Bijective (envOf E A Δ)) :
    Function.Bijective (envOf E A (Γ ++ Δ)) := by
  let Q := Quotient.functor (homRel E)
  have heq : envOf E A (Γ ++ Δ) = envComb ∘ (Prod.map (envOf E A Γ) (envOf E A Δ)) ∘
      (fun a : A.obj.obj (Q.obj ⟨Γ ++ Δ⟩) => (A.obj.map (Q.map (Cxt.fst (⟨Γ⟩ : Cxt S) ⟨Δ⟩)) a,
        A.obj.map (Q.map (Cxt.snd (⟨Γ⟩ : Cxt S) ⟨Δ⟩)) a)) := by
    funext a s v
    refine Var.append_induction (P := fun v => envOf E A (Γ ++ Δ) a v =
      (envComb ∘ (Prod.map (envOf E A Γ) (envOf E A Δ)) ∘
      (fun a : A.obj.obj (Q.obj ⟨Γ ++ Δ⟩) => (A.obj.map (Q.map (Cxt.fst (⟨Γ⟩ : Cxt S) ⟨Δ⟩)) a,
        A.obj.map (Q.map (Cxt.snd (⟨Γ⟩ : Cxt S) ⟨Δ⟩)) a))) a v) (fun y => ?_) (fun y => ?_) v
    · show _ = Sum.elim _ _ (Var.split Γ (Var.inl Δ y))
      rw [Var.split_inl]
      have := ConcreteCategory.congr_hom (A.obj.map_comp (Q.map (Cxt.fst (⟨Γ⟩ : Cxt S) ⟨Δ⟩))
        (Q.map (Cxt.proj y))) a
      rw [← Q.map_comp, fst_comp_proj] at this
      exact this
    · show _ = Sum.elim _ _ (Var.split Γ (Var.inr Γ y))
      rw [Var.split_inr]
      have := ConcreteCategory.congr_hom (A.obj.map_comp (Q.map (Cxt.snd (⟨Γ⟩ : Cxt S) ⟨Δ⟩))
        (Q.map (Cxt.proj y))) a
      rw [← Q.map_comp, snd_comp_proj] at this
      exact this
  rw [heq]
  exact (envComb_bij Γ Δ).comp ((hΓ.prodMap hΔ).comp (pair_bij E A ⟨Γ⟩ ⟨Δ⟩))

theorem envOf_bij (A : Alg (CxtE E)) : ∀ Γ : Ctx S, Function.Bijective (envOf E A Γ)
  | [] => envOf_bij_nil E A
  | s :: Γ => envOf_bij_append E A [s] Γ (envOf_bij_single E A s) (envOf_bij A Γ)

/-- Helper: Yoneda for `yAlg`, `α ↦ α(id)` is a bijection `(κ[Γ] ⟶ A) → A(Γ)`. -/
theorem yoneda_bij (Γ : Ctx S) (A : Alg (CxtE E)) :
    Function.Bijective (fun α : freeAlg E Γ ⟶ A => α.hom.app _ (𝟙 _)) := by
  have h1 := ((IsAlg (CxtE E)).fullyFaithfulι.homEquiv (X := freeAlg E Γ) (Y := A)).bijective
  have h2 := (coyonedaEquiv (X := (Quotient.functor (homRel E)).obj ⟨Γ⟩) (F := A.obj)).bijective
  exact h2.comp h1

theorem eval_eq (Γ : Ctx S) (A : Alg (CxtE E)) (α : freeAlg E Γ ⟶ A) :
    freeAlgEval E α = envOf E A Γ (α.hom.app _ (𝟙 _)) := by
  funext s x
  have h := ConcreteCategory.congr_hom
    (α.hom.naturality ((Quotient.functor (homRel E)).map (Cxt.proj x)))
    (show (freeAlg E Γ).obj.obj ((Quotient.functor (homRel E)).obj ⟨Γ⟩) from
      𝟙 ((Quotient.functor (homRel E)).obj ⟨Γ⟩))
  refine Eq.trans ?_ h
  show _ = α.hom.app _ (𝟙 _ ≫ _)
  rw [Category.id_comp]; rfl

end R427

/-- The adjunction bijection `(κ[Γ] → A) ≅ Set^{S_Σ}(Γ, U A)` (paper (22)). -/
theorem freeAlgEval_bijective (Γ : Ctx S) (A : Alg (CxtE E)) :
    Function.Bijective (freeAlgEval E (Γ := Γ) (A := A)) := by
  -- hint: `coyonedaEquiv` gives `(κ[Γ] ⟶ A) ≃ A(Γ)`; `A` preserves finite products and `⟨Γ⟩` is
  -- the product of the `⟨[s]⟩` with projections `Cxt.proj` (`CxtE.hasFiniteProducts`), so
  -- `A(Γ) ≃ Π_{x : s ∈ Γ} A([s])`
  have h : freeAlgEval E (Γ := Γ) (A := A) =
      R427.envOf E A Γ ∘ (fun α : freeAlg E Γ ⟶ A => α.hom.app _ (𝟙 _)) :=
    funext fun α => R427.eval_eq E Γ A α
  rw [h]
  exact (R427.envOf_bij E A Γ).comp (R427.yoneda_bij E Γ A)

/-- Naturality in the algebra `A`. -/
theorem freeAlgEval_comp {Γ : Ctx S} {A B : Alg (CxtE E)} (α : freeAlg E Γ ⟶ A) (f : A ⟶ B) :
    freeAlgEval E (α ≫ f) = fun _ x => f.hom.app _ (freeAlgEval E α x) := by
  -- hint: `rfl`
  rfl

/-- Naturality in the generating context, along a renaming `ρ : Γ → Δ` of `S_Σ`-sets. -/
theorem freeAlgEval_rename {Γ Δ : Ctx S} (ρ : ∀ ⦃s : S.Srt⦄, Var Γ s → Var Δ s)
    {A : Alg (CxtE E)} (α : freeAlg E Δ ⟶ A) :
    freeAlgEval E ((yAlg (CxtE E)).map
        ((Quotient.functor (homRel E)).map
          (show (⟨Δ⟩ : Cxt S) ⟶ ⟨Γ⟩ from fun _ x => .var (ρ x))).op ≫ α) =
      fun _ x => freeAlgEval E α (ρ x) := by
  funext s x
  have hmor : ((show (⟨Δ⟩ : Cxt S) ⟶ ⟨Γ⟩ from fun _ x => .var (ρ x)) ≫ Cxt.proj x) =
      Cxt.proj (ρ x) := by
    funext t y
    cases y with
    | zero => rfl
    | succ z => nomatch z
  exact congrArg (fun m => α.hom.app _ ((Quotient.functor (homRel E)).map m)) hmor

end AlgDB.Syntax
