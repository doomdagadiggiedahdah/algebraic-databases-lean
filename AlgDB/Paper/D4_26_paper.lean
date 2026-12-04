import AlgDB.Paper.D4_26
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# D4.26 (paper-faithful additions): κ[Γ] for an arbitrary (possibly infinite) context

Paper `ref/paper.txt` lines 2165-2174 (Definition 4.26), summary: take a (possibly infinite)
S_Σ-indexed set Γ as a context and 𝒯 = Cxt_Σ/E. The free 𝒯-algebra κ[Γ] : 𝒯 → Set sends Θ to
the ≈_E-classes of context morphisms Γ → Θ, with functoriality by composing context morphisms.
The locked `freeAlg` only handles finite `Γ : Ctx S`. Here `Γ : S.Srt → Type u` is arbitrary;
terms and `≈_E` over such a `Γ` are defined from scratch (`ITerm`, `IProvable`).
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

variable {S : Signature.{u}}

/-- Terms over an arbitrary sorted set of variables `Γ ∈ Set^{S_Σ}`. -/
inductive ITerm (Γ : S.Srt → Type u) : S.Srt → Type u
  | var {s : S.Srt} (x : Γ s) : ITerm Γ s
  | app (f : S.Sym) (args : ∀ ⦃s : S.Srt⦄, Var (S.dom f) s → ITerm Γ s) : ITerm Γ (S.cod f)

/-- Substitution `t[x⃗ ≔ σ]` of terms over a sorted set `Θ` of variables. -/
def ITerm.subst {Θ Γ : S.Srt → Type u} {s : S.Srt} (t : ITerm Θ s)
    (σ : ∀ ⦃s : S.Srt⦄, Θ s → ITerm Γ s) : ITerm Γ s :=
  match t with
  | .var x => σ x
  | .app f a => .app f (fun _ x => (a x).subst σ)

/-- A finite-context term is a term over the sorted set `Var Θ`. -/
def Term.toI {Θ : Ctx S} {s : S.Srt} : Term S Θ s → ITerm (fun s => Var Θ s) s
  | .var x => .var x
  | .app f a => .app f (fun _ x => (a x).toI)

/-- Context morphisms `Γ → Θ` from an arbitrary context `Γ` to a finite `Θ`:
a term over `Γ` for each variable of `Θ` (paper Def 4.11, generalised). -/
def ICtxHom (Γ : S.Srt → Type u) (Θ : Ctx S) : Type u :=
  ∀ ⦃s : S.Srt⦄, Var Θ s → ITerm Γ s

/-- Composition `Γ → Θ → Θ'` by substitution. -/
def ICtxHom.comp {Γ : S.Srt → Type u} {Θ Θ' : Ctx S} (σ : ICtxHom Γ Θ) (τ : CtxHom Θ Θ') :
    ICtxHom Γ Θ' :=
  fun _ y => (τ y).toI.subst σ

/-- `Γ ⊢ t ≈_E t' : s` for arbitrary `Γ` (paper Def 4.16 and (1)-(3)). -/
inductive IProvable (E : Set (Equation S)) {Γ : S.Srt → Type u} :
    {s : S.Srt} → ITerm Γ s → ITerm Γ s → Prop
  | refl {s : S.Srt} (t : ITerm Γ s) : IProvable E t t
  | symm {s : S.Srt} {t t' : ITerm Γ s} : IProvable E t t' → IProvable E t' t
  | trans {s : S.Srt} {t t' t'' : ITerm Γ s} :
      IProvable E t t' → IProvable E t' t'' → IProvable E t t''
  | congr (f : S.Sym) {a b : ∀ ⦃s : S.Srt⦄, Var (S.dom f) s → ITerm Γ s}
      (h : ∀ ⦃s : S.Srt⦄ (x : Var (S.dom f) s), IProvable E (a x) (b x)) :
      IProvable E (.app f a) (.app f b)
  /-- (1) the equations of `E`, over their own finite context, pushed along a substitution -/
  | ax (e : Equation S) (he : e ∈ E) (σ : ∀ ⦃s : S.Srt⦄, Var e.ctx s → ITerm Γ s) :
      IProvable E (e.lhs.toI.subst σ) (e.rhs.toI.subst σ)

/-- `≈_E` on context morphisms `Γ → Θ`, pointwise. -/
def ICtxHom.setoid (E : Set (Equation S)) (Γ : S.Srt → Type u) (Θ : Ctx S) :
    Setoid (ICtxHom Γ Θ) where
  r a b := ∀ ⦃s : S.Srt⦄ (x : Var Θ s), IProvable E (a x) (b x)
  iseqv := ⟨fun _ _ _ => .refl _, fun h _ x => .symm (h x), fun h h' _ x => .trans (h x) (h' x)⟩

/-- `κ[Γ](Θ)`: the `≈_E`-classes of context morphisms `Γ → Θ`. -/
def ICtxHomE (E : Set (Equation S)) (Γ : S.Srt → Type u) (Θ : Ctx S) : Type u :=
  Quotient (ICtxHom.setoid E Γ Θ)

/-- Back-translation of terms over the sorted set `Var Γ`. -/
def ITerm.toT {Γ : Ctx S} {s : S.Srt} : ITerm (fun s => Var Γ s) s → Term S Γ s
  | .var x => .var x
  | .app f a => .app f (fun _ x => (a x).toT)

theorem toT_toI {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : t.toI.toT = t := by
  induction t with
  | var x => rfl
  | app f a ih => simp only [Term.toI, ITerm.toT]; congr 1; funext s x; exact ih x

theorem toI_toT {Γ : Ctx S} {s : S.Srt} (t : ITerm (fun s => Var Γ s) s) : t.toT.toI = t := by
  induction t with
  | var x => rfl
  | app f a ih => simp only [Term.toI, ITerm.toT]; congr 1; funext s x; exact ih x

theorem ITerm.toT_subst {Θ Γ : Ctx S} {s : S.Srt} (t : ITerm (fun s => Var Θ s) s)
    (σ : ∀ ⦃s : S.Srt⦄, Var Θ s → ITerm (fun s => Var Γ s) s) :
    (t.subst σ).toT = t.toT.subst (fun _ x => (σ x).toT) := by
  induction t with
  | var x => rfl
  | app f a ih =>
    simp only [ITerm.subst, ITerm.toT, Term.subst]; congr 1; funext s x; exact ih x

theorem Term.toI_subst {Θ Γ : Ctx S} {s : S.Srt} (t : Term S Θ s) (σ : CtxHom Γ Θ) :
    (t.subst σ).toI = t.toI.subst (fun _ x => (σ x).toI) := by
  induction t with
  | var x => rfl
  | app f a ih =>
    simp only [ITerm.subst, Term.toI, Term.subst]; congr 1; funext s x; exact ih x

theorem ITerm.subst_subst {A B C : S.Srt → Type u} {s : S.Srt} (t : ITerm A s)
    (σ : ∀ ⦃s : S.Srt⦄, A s → ITerm B s) (τ : ∀ ⦃s : S.Srt⦄, B s → ITerm C s) :
    (t.subst σ).subst τ = t.subst (fun _ x => (σ x).subst τ) := by
  induction t with
  | var x => rfl
  | app f a ih =>
    simp only [ITerm.subst]; congr 1; funext s x; exact ih x

theorem ITerm.subst_var' {A : S.Srt → Type u} {s : S.Srt} (t : ITerm A s) :
    t.subst (fun _ x => .var x) = t := by
  induction t with
  | var x => rfl
  | app f a ih =>
    simp only [ITerm.subst]; congr 1; funext s x; exact ih x

theorem IProvable.subst_closure {E : Set (Equation S)} {A B : S.Srt → Type u} {s : S.Srt}
    {t t' : ITerm A s} (h : IProvable E t t') (σ : ∀ ⦃s : S.Srt⦄, A s → ITerm B s) :
    IProvable E (t.subst σ) (t'.subst σ) := by
  induction h with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | congr f _ ih => exact .congr f fun _ x => ih x
  | ax e he σ0 =>
    rw [ITerm.subst_subst, ITerm.subst_subst]; exact .ax e he _

theorem IProvable.toProvable {E : Set (Equation S)} {Γ : Ctx S} {s : S.Srt}
    {t t' : ITerm (fun s => Var Γ s) s} (h : IProvable E t t') : Provable E t.toT t'.toT := by
  induction h with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | congr f _ ih => exact .congr f fun _ x => ih x
  | ax e he σ0 =>
    rw [ITerm.toT_subst, ITerm.toT_subst]
    rw [show e.lhs.toI.toT = e.lhs from toT_toI _, show e.rhs.toI.toT = e.rhs from toT_toI _]
    exact .subst (.ax e he) _

theorem Provable.toIProvable {E : Set (Equation S)} {Γ : Ctx S} {s : S.Srt}
    {t t' : Term S Γ s} (h : Provable E t t') : IProvable E t.toI t'.toI := by
  induction h with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | ax e he =>
    have := IProvable.ax (Γ := fun s => Var e.ctx s) e he (fun _ x => .var x)
    rwa [ITerm.subst_var', ITerm.subst_var'] at this
  | congr f _ ih => exact .congr f fun _ x => ih x
  | subst _ σ ih =>
    rw [Term.toI_subst, Term.toI_subst]; exact ih.subst_closure _


theorem ITerm.subst_congr {E : Set (Equation S)} {A B : S.Srt → Type u} {s : S.Srt} (t : ITerm A s)
    {σ σ' : ∀ ⦃s : S.Srt⦄, A s → ITerm B s}
    (h : ∀ ⦃s : S.Srt⦄ (x : A s), IProvable E (σ x) (σ' x)) :
    IProvable E (t.subst σ) (t.subst σ') := by
  induction t with
  | var x => exact h x
  | app f a ih => exact .congr f fun _ x => ih x

namespace ICtxHomE

variable {E : Set (Equation S)} {Γ : S.Srt → Type u} {Θ Θ' : Ctx S}

/-- Precomposition with a context morphism `Θ → Θ'`. -/
def map (τ : CtxHom Θ Θ') : ICtxHomE E Γ Θ → ICtxHomE E Γ Θ' :=
  Quotient.map (fun σ => σ.comp τ) (fun a b h _ y => ITerm.subst_congr _ (fun _ x => h x))

theorem map_congr {τ τ' : CtxHom Θ Θ'} (h : homRel E τ τ') (q : ICtxHomE E Γ Θ) :
    map τ q = map τ' q := by
  induction q using Quotient.inductionOn with
  | _ σ => exact Quotient.sound (fun s y => ((h y).toIProvable).subst_closure σ)

theorem map_id (q : ICtxHomE E Γ Θ) : map (CtxHom.id Θ) q = q := by
  induction q using Quotient.inductionOn with
  | _ σ => exact Quotient.sound (fun s y => .refl _)

theorem map_comp {Θ'' : Ctx S} (τ : CtxHom Θ Θ') (ρ : CtxHom Θ' Θ'') (q : ICtxHomE E Γ Θ) :
    map ρ (map τ q) = map (τ.comp ρ) q := by
  induction q using Quotient.inductionOn with
  | _ σ =>
    refine Quotient.sound (fun s z => ?_)
    show IProvable E ((ρ z).toI.subst fun _ y => (τ y).toI.subst σ)
      (((ρ z).subst τ).toI.subst σ)
    rw [Term.toI_subst]
    have := ITerm.subst_subst (ρ z).toI (fun _ x => (τ x).toI) σ
    exact this ▸ .refl _

end ICtxHomE

/-- `κ[Γ] : Cxt_Σ/E → Set` as a plain functor. -/
def kappa (E : Set (Equation S)) (Γ : S.Srt → Type u) : CxtE E ⥤ Type u where
  obj X := ICtxHomE E Γ X.as.ctx
  map {X Y} f := TypeCat.ofHom (Quot.lift (fun τ : CtxHom X.as.ctx Y.as.ctx => ICtxHomE.map τ)
    (fun a b h => funext fun q =>
      ICtxHomE.map_congr ((HomRel.compClosure_iff_self (homRel E) _ _).1 h) q) f)
  map_id X := by
    ext q; exact ICtxHomE.map_id q
  map_comp {X Y Z} f g := by
    ext q
    induction f using Quot.inductionOn with
    | _ τ =>
      induction g using Quot.inductionOn with
      | _ ρ => exact (ICtxHomE.map_comp τ ρ q).symm

/-- For a finite context, `ICtxHomE` agrees with the locked `freeAlg`: `κ[Γ](Θ) = (Cxt_Σ/E)(Γ, Θ)`. -/
theorem ICtxHomE_finite_paper (E : Set (Equation S)) (Γ Θ : Ctx S) :
    Nonempty (ICtxHomE E (fun s => Var Γ s) Θ ≃
      ((freeAlg E Γ).obj.obj ((Quotient.functor (homRel E)).obj ⟨Θ⟩))) := by
  refine ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩
  · exact Quotient.lift (fun σ : ICtxHom (fun s => Var Γ s) Θ =>
      (Quot.mk _ (fun s x => (σ x).toT) :
        (Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ (Quotient.functor (homRel E)).obj ⟨Θ⟩))
      (fun a b h => Quot.sound (HomRel.CompClosure.of (fun s x => (h x).toProvable)))
  · exact Quot.lift (fun σ : CtxHom Γ Θ => (Quotient.mk _ (fun s x => (σ x).toI) :
        ICtxHomE E (fun s => Var Γ s) Θ))
      (fun a b h => by
        have h' : homRel E a b := (HomRel.compClosure_iff_self (homRel E) _ _).1 h
        exact Quotient.sound (fun s x => (h' x).toIProvable))
  · intro q
    induction q using Quotient.inductionOn with
    | _ σ => exact Quotient.sound (fun s x => by rw [toI_toT]; exact .refl _)
  · intro q
    induction q using Quot.inductionOn with
    | _ σ => exact congrArg (Quot.mk _) (by funext s x; exact toT_toI _)

open Limits in
/-- Concatenation is a product in `Cxt_Σ/E` (cf. `CxtE.hasFiniteProducts`). -/
noncomputable def concatIsLimitE (E : Set (Equation S)) (Γ Δ : Cxt S) :
    IsLimit (BinaryFan.mk (P := (Quotient.functor (homRel E)).obj ⟨Γ.ctx ++ Δ.ctx⟩)
      ((Quotient.functor (homRel E)).map (Cxt.fst Γ Δ))
      ((Quotient.functor (homRel E)).map (Cxt.snd Γ Δ))) := by
  let Q := Quotient.functor (homRel E)
  have hQ : ∀ {X Y : Cxt S} (f f' : X ⟶ Y), Q.map f = Q.map f' ↔ homRel E f f' :=
    fun f f' => Quotient.functor_map_eq_iff _ f f'
  refine BinaryFan.IsLimit.mk _
      (fun {W} f g => Q.map (Cxt.lift (Quot.out f : W.as ⟶ Γ) (Quot.out g : W.as ⟶ Δ))) ?_ ?_ ?_
  · intro W f g
    show Q.map _ ≫ Q.map _ = f
    rw [← Q.map_comp, Cxt.lift_fst]; exact Quot.out_eq f
  · intro W f g
    show Q.map _ ≫ Q.map _ = g
    rw [← Q.map_comp, Cxt.lift_snd]; exact Quot.out_eq g
  · intro W f g m h₁ h₂
    obtain ⟨m, rfl⟩ : ∃ m₀, Q.map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
    have k₁ : Q.map (m ≫ Cxt.fst Γ Δ) = Q.map (Cxt.lift (Quot.out f : W.as ⟶ Γ) (Quot.out g : W.as ⟶ Δ) ≫
        Cxt.fst Γ Δ) := by
      rw [Cxt.lift_fst, Q.map_comp]; exact h₁.trans (Quot.out_eq f).symm
    have k₂ : Q.map (m ≫ Cxt.snd Γ Δ) = Q.map (Cxt.lift (Quot.out f : W.as ⟶ Γ) (Quot.out g : W.as ⟶ Δ) ≫
        Cxt.snd Γ Δ) := by
      rw [Cxt.lift_snd, Q.map_comp]; exact h₂.trans (Quot.out_eq g).symm
    exact (hQ _ _).2 (Cxt.ext_append _ _ _ ((hQ _ _).1 k₁) ((hQ _ _).1 k₂))

namespace ICtxHomE

variable {E : Set (Equation S)} {Γ : S.Srt → Type u}

/-- Pairing of two context morphisms `Γ → Θ`, `Γ → Θ'` into `Γ → Θ, Θ'`. -/
def pairRaw {Θ Θ' : Ctx S} (a : ICtxHom Γ Θ) (b : ICtxHom Γ Θ') : ICtxHom Γ (Θ ++ Θ') :=
  fun _ x => Sum.elim (fun y => a y) (fun y => b y) (Var.split Θ x)

/-- Pairing on `≈_E`-classes. -/
def pair {Θ Θ' : Ctx S} : ICtxHomE E Γ Θ → ICtxHomE E Γ Θ' → ICtxHomE E Γ (Θ ++ Θ') :=
  Quotient.map₂ pairRaw (fun a a' ha b b' hb s x => by
    show IProvable E (Sum.elim _ _ (Var.split Θ x)) (Sum.elim _ _ (Var.split Θ x))
    rcases Var.split Θ x with y | y
    · exact ha y
    · exact hb y)

theorem fst_pair {Θ Θ' : Ctx S} (p : ICtxHomE E Γ Θ) (q : ICtxHomE E Γ Θ') :
    map (Cxt.fst (⟨Θ⟩ : Cxt S) ⟨Θ'⟩) (pair p q) = p := by
  induction p using Quotient.inductionOn with
  | _ a =>
    induction q using Quotient.inductionOn with
    | _ b =>
      refine Quotient.sound (fun s x => ?_)
      show IProvable E (Sum.elim _ _ (Var.split Θ (x.inl Θ'))) _
      rw [Var.split_inl]; exact .refl _

theorem snd_pair {Θ Θ' : Ctx S} (p : ICtxHomE E Γ Θ) (q : ICtxHomE E Γ Θ') :
    map (Cxt.snd (⟨Θ⟩ : Cxt S) ⟨Θ'⟩) (pair p q) = q := by
  induction p using Quotient.inductionOn with
  | _ a =>
    induction q using Quotient.inductionOn with
    | _ b =>
      refine Quotient.sound (fun s x => ?_)
      show IProvable E (Sum.elim _ _ (Var.split Θ (x.inr Θ))) _
      rw [Var.split_inr]; exact .refl _

theorem pair_fst_snd {Θ Θ' : Ctx S} (q : ICtxHomE E Γ (Θ ++ Θ')) :
    pair (map (Cxt.fst (⟨Θ⟩ : Cxt S) ⟨Θ'⟩) q) (map (Cxt.snd (⟨Θ⟩ : Cxt S) ⟨Θ'⟩) q) = q := by
  induction q using Quotient.inductionOn with
  | _ σ =>
    refine Quotient.sound (fun s x => ?_)
    refine Var.append_induction (P := fun x => IProvable E _ (σ x)) (fun y => ?_) (fun y => ?_) x
    · show IProvable E (Sum.elim _ _ (Var.split Θ (y.inl Θ'))) _
      rw [Var.split_inl]; exact .refl _
    · show IProvable E (Sum.elim _ _ (Var.split Θ (y.inr Θ))) _
      rw [Var.split_inr]; exact .refl _

end ICtxHomE

open Limits in
theorem kappa_preservesLimit_pair (E : Set (Equation S)) (Γ : S.Srt → Type u) (X Y : CxtE E) :
    PreservesLimit (pair X Y) (kappa E Γ) := by
  refine preservesLimit_of_preserves_limit_cone (concatIsLimitE E X.as Y.as) ?_
  refine (isLimitMapConeBinaryFanEquiv (kappa E Γ) _ _).symm ?_
  refine BinaryFan.IsLimit.mk _
    (fun f g => TypeCat.ofHom (fun t => ICtxHomE.pair (f.hom t) (g.hom t))) ?_ ?_ ?_
  · intro T f g; ext t; exact ICtxHomE.fst_pair _ _
  · intro T f g; ext t; exact ICtxHomE.snd_pair _ _
  · intro T f g m h₁ h₂
    ext t
    have e₁ := congrArg (fun k => k.hom t) h₁
    have e₂ := congrArg (fun k => k.hom t) h₂
    exact (ICtxHomE.pair_fst_snd (m.hom t)).symm.trans (by
      show ICtxHomE.pair _ _ = ICtxHomE.pair _ _
      exact congrArg₂ _ e₁ e₂)

open Limits in
theorem kappa_preservesTerminal (E : Set (Equation S)) (Γ : S.Srt → Type u) :
    PreservesLimit (Functor.empty.{0} (CxtE E)) (kappa E Γ) := by
  haveI : HasFiniteProducts (CxtE E) := CxtE.hasFiniteProducts E
  let Q := Quotient.functor (homRel E)
  have hT : IsTerminal (Q.obj (⟨[]⟩ : Cxt S)) :=
    IsTerminal.ofUniqueHom (fun W => Q.map (Cxt.toNil W.as))
      fun W m => by
        obtain ⟨m, rfl⟩ : ∃ m₀, Q.map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
        rw [Cxt.toNil_unique m (Cxt.toNil W.as)]
  have : Unique ((kappa E Γ).obj (Q.obj (⟨[]⟩ : Cxt S))) :=
    { default := Quotient.mk _ (fun _ x => nomatch x)
      uniq := fun q => by
        induction q using Quotient.inductionOn with
        | _ σ => exact Quotient.sound (fun _ x => nomatch x) }
  have hK : IsTerminal ((kappa E Γ).obj (Q.obj (⟨[]⟩ : Cxt S))) :=
    (CategoryTheory.Limits.Types.isTerminalEquivUnique _).symm this
  exact preservesTerminal_of_iso (kappa E Γ)
    ((kappa E Γ).mapIso (terminalIsTerminal.uniqueUpToIso hT) ≪≫
      hK.uniqueUpToIso terminalIsTerminal)

open Limits in
theorem kappa_preservesFiniteProducts (E : Set (Equation S)) (Γ : S.Srt → Type u) :
    PreservesFiniteProducts (kappa E Γ) := by
  have : HasFiniteProducts (CxtE E) := CxtE.hasFiniteProducts E
  have := kappa_preservesTerminal E Γ
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (kappa E Γ) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  have : PreservesLimitsOfShape (Discrete WalkingPair) (kappa E Γ) :=
    ⟨fun {K} => by
      have := kappa_preservesLimit_pair E Γ (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)
      exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- **Definition 4.26 for arbitrary `Γ`.** There is a `Cxt_Σ/E`-algebra `κ[Γ]` whose value at `Θ`
is `ICtxHomE E Γ Θ`, with functoriality given by composition of context morphisms. -/
theorem freeAlgI_exists_paper (E : Set (Equation S)) (Γ : S.Srt → Type u) :
    ∃ (A : Alg (CxtE E)) (e : ∀ Θ : Ctx S,
        A.obj.obj ((Quotient.functor (homRel E)).obj ⟨Θ⟩) ≃ ICtxHomE E Γ Θ),
      ∀ (Θ Θ' : Ctx S) (τ : CtxHom Θ Θ') (σ : ICtxHom Γ Θ),
        e Θ' (A.obj.map ((Quotient.functor (homRel E)).map (X := ⟨Θ⟩) (Y := ⟨Θ'⟩) τ)
          ((e Θ).symm (Quotient.mk _ σ))) = Quotient.mk _ (σ.comp τ) :=
  ⟨⟨kappa E Γ, kappa_preservesFiniteProducts E Γ⟩, fun _ => Equiv.refl _,
    fun _ _ _ _ => rfl⟩

end AlgDB.Syntax
