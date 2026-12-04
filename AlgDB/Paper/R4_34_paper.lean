import AlgDB.Paper.R4_27_adj
import AlgDB.Paper.EB_3_paper
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Equivalence

/-!
# Remark 4.34 (canonical presentation of an algebra; presentations `≃ 𝒯-Alg`) -- erratum B.1/B.3

Paper, Remark 4.34, l.2288-2294 (paraphrased). Every 𝒯-algebra A ∈ (Cxt_Σ/E)-Alg has a canonical
presentation (Γ, E′): Γ is the underlying S_Σ-indexed set UA, and E′ consists of the equations
Γ ⊢ t = t′ whose two sides become equal under the counit κ[Γ] → A of adjunction (22). Moreover, the
category of such presentations (objects and morphisms as in Definition 4.32) is equivalent to 𝒯-Alg.
(`ref/paper.txt` l.2288-2294.)  Appendix B.1/B.3 (l.6165-6184): the second claim is FALSE, the
functor from presentations to algebras is not faithful.

Contents of this file:
* TRUE part: `R4_34_canonical_isPresented`, `R4_34_canonical_iso`.
* LITERAL claim: `R4_34_literal` (a `Prop`, NOT asserted as a theorem since it is false).
* REFUTATION: `R4_34_not_faithful`, `R4_34_literal_false`.
* REPAIR: `R4_34_toAlg_full`, `R4_34_toAlg_essSurj`, `R4_34_quot_equivalence` (and the key
  `R4_34_induced_eq_iff`: two morphisms induce the same algebra map iff provably equal).

Design: the canonical presentation has `Γ = U A`, in general infinite, so `D4_32.AlgPresentation`
(finite `Ctx`) does not suffice; here `IAlgPres` has an arbitrary sorted set of generators
(`ITerm` machinery of `D4_26_paper`).  The algebra `κ[Γ]/E'` is specified by its universal
property and concrete description (`IPresented`); its existence (`exists_presented`) is proved
separately. It agrees with `D4_32.quotAlg` for finite `Γ`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

variable {S : Signature.{u}}

/-- An equation `Γ ⊢ t = t'` in an arbitrary sorted set of variables. -/
structure IEqn (Γ : S.Srt → Type u) where
  srt : S.Srt
  lhs : ITerm Γ srt
  rhs : ITerm Γ srt

/-- A `𝒯`-algebra presentation `(Γ, E')` over `(Σ, E)` with `Γ ∈ Set^{S_Σ}` arbitrary
(paper Def 4.32); `E` is only a parameter (the theory). -/
structure IAlgPres {S : Signature.{u}} (_E : Set (Equation S)) where
  gens : S.Srt → Type u
  eqns : Set (IEqn gens)

/-- `Γ ⊢ t ≈_{E ∪ E'} t'`: `≈_E` plus the equations `E'` of `Γ` used unsubstituted
(the variables of `Γ` are generators, cf. the formalisation note of `D4_32`). -/
inductive IProvX (E : Set (Equation S)) {Γ : S.Srt → Type u} (E' : Set (IEqn Γ)) :
    {s : S.Srt} → ITerm Γ s → ITerm Γ s → Prop
  | refl {s : S.Srt} (t : ITerm Γ s) : IProvX E E' t t
  | symm {s : S.Srt} {t t' : ITerm Γ s} : IProvX E E' t t' → IProvX E E' t' t
  | trans {s : S.Srt} {t t' t'' : ITerm Γ s} :
      IProvX E E' t t' → IProvX E E' t' t'' → IProvX E E' t t''
  | congr (f : S.Sym) {a b : ∀ ⦃s : S.Srt⦄, Var (S.dom f) s → ITerm Γ s}
      (h : ∀ ⦃s : S.Srt⦄ (x : Var (S.dom f) s), IProvX E E' (a x) (b x)) :
      IProvX E E' (.app f a) (.app f b)
  | ax (e : Equation S) (he : e ∈ E) (σ : ∀ ⦃s : S.Srt⦄, Var e.ctx s → ITerm Γ s) :
      IProvX E E' (e.lhs.toI.subst σ) (e.rhs.toI.subst σ)
  | ax' (e : IEqn Γ) (he : e ∈ E') : IProvX E E' e.lhs e.rhs

/-- Substitution closure of `≈_{E∪E'}`, provided the substitution respects `E'`. -/
theorem IProvX.subst {E : Set (Equation S)} {Γ Δ : S.Srt → Type u} {E' : Set (IEqn Γ)}
    {E'' : Set (IEqn Δ)} (ρ : ∀ ⦃s : S.Srt⦄, Γ s → ITerm Δ s)
    (hρ : ∀ e ∈ E', IProvX E E'' (e.lhs.subst ρ) (e.rhs.subst ρ))
    {s : S.Srt} {t t' : ITerm Γ s} (h : IProvX E E' t t') :
    IProvX E E'' (t.subst ρ) (t'.subst ρ) := by
  induction h with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | congr f _ ih => exact IProvX.congr f fun _ x => ih x
  | ax e he σ =>
    rw [ITerm.subst_subst, ITerm.subst_subst]
    exact IProvX.ax e he _
  | ax' e he => exact hρ e he

/-! ### The category of presentations (Def 4.32, infinite contexts) -/

namespace IAlgPres

/-- A morphism `(Γ', E') → (Γ'', E'')`: a context morphism `Γ'' → Γ'` (terms over `Γ''` for the
variables of `Γ'`; note the direction) sending each relation of `E'` to a consequence of
`E ∪ E''`. -/
def Hom (E : Set (Equation S)) (P P' : IAlgPres E) : Type u :=
  { σ : ∀ ⦃s : S.Srt⦄, P.gens s → ITerm P'.gens s //
    ∀ e ∈ P.eqns, IProvX E P'.eqns (e.lhs.subst σ) (e.rhs.subst σ) }

end IAlgPres

/-! The category of `𝒯`-algebra presentations over `(Σ, E)` (paper Def 4.32). -/

instance IAlgPres.category (E : Set (Equation S)) : Category.{u} (IAlgPres E) where
  Hom P P' := IAlgPres.Hom E P P'
  id P := ⟨fun _ x => ITerm.var x, fun e _ => by
    rw [ITerm.subst_var', ITerm.subst_var']
    exact IProvX.ax' e ‹_›⟩
  comp σ τ := ⟨fun _ x => (σ.1 x).subst τ.1, fun e he => by
    rw [← ITerm.subst_subst, ← ITerm.subst_subst]
    exact IProvX.subst τ.1 (fun e' he' => τ.2 e' he') (σ.2 e he)⟩
  id_comp σ := Subtype.ext (funext fun _ => funext fun x => rfl)
  comp_id σ := Subtype.ext (funext fun _ => funext fun x => ITerm.subst_var' (σ.1 x))
  assoc σ τ υ := Subtype.ext (funext fun _ => funext fun x => (ITerm.subst_subst (σ.1 x) τ.1 υ.1))


/-! ### Existence of `κ[Γ]/E'`: the term algebra modulo `≈_{E∪E'}` -/

section Concrete

/-- `≈_E` implies `≈_{E∪E'}`. -/
theorem IProvable.toX {E : Set (Equation S)} {Γ : S.Srt → Type u} (E' : Set (IEqn Γ))
    {s : S.Srt} {t t' : ITerm Γ s} (h : IProvable E t t') : IProvX E E' t t' := by
  induction h with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | congr f _ ih => exact .congr f fun _ x => ih x
  | ax e he σ => exact .ax e he σ

theorem ITerm.subst_congrX {E : Set (Equation S)} {A B : S.Srt → Type u} {E'' : Set (IEqn B)}
    {s : S.Srt} (t : ITerm A s) {σ σ' : ∀ ⦃s : S.Srt⦄, A s → ITerm B s}
    (h : ∀ ⦃s : S.Srt⦄ (x : A s), IProvX E E'' (σ x) (σ' x)) :
    IProvX E E'' (t.subst σ) (t.subst σ') := by
  induction t with
  | var x => exact h x
  | app f a ih => exact .congr f fun _ x => ih x

/-- `≈_{E∪E'}` on context morphisms `Γ → Θ`, pointwise. -/
def IXsetoid (E : Set (Equation S)) (Γ : S.Srt → Type u) (E' : Set (IEqn Γ)) (Θ : Ctx S) :
    Setoid (ICtxHom Γ Θ) where
  r a b := ∀ ⦃s : S.Srt⦄ (x : Var Θ s), IProvX E E' (a x) (b x)
  iseqv := ⟨fun _ _ _ => .refl _, fun h _ x => .symm (h x), fun h h' _ x => .trans (h x) (h' x)⟩

/-- `κ[Γ]/E' (Θ)`: classes of context morphisms `Γ → Θ` modulo `≈_{E∪E'}`. -/
def IXE (E : Set (Equation S)) (Γ : S.Srt → Type u) (E' : Set (IEqn Γ)) (Θ : Ctx S) : Type u :=
  Quotient (IXsetoid E Γ E' Θ)

namespace IXE

variable {E : Set (Equation S)} {Γ : S.Srt → Type u} {E' : Set (IEqn Γ)} {Θ Θ' : Ctx S}

/-- Precomposition with a context morphism `Θ → Θ'`. -/
def map (τ : CtxHom Θ Θ') : IXE E Γ E' Θ → IXE E Γ E' Θ' :=
  Quotient.map (fun σ => σ.comp τ) (fun a b h _ y => ITerm.subst_congrX _ (fun _ x => h x))

theorem map_congr {τ τ' : CtxHom Θ Θ'} (h : homRel E τ τ') (q : IXE E Γ E' Θ) :
    map τ q = map τ' q := by
  induction q using Quotient.inductionOn with
  | _ σ => exact Quotient.sound (fun s y => (((h y).toIProvable).subst_closure σ).toX E')

theorem map_id (q : IXE E Γ E' Θ) : map (CtxHom.id Θ) q = q := by
  induction q using Quotient.inductionOn with
  | _ σ => exact Quotient.sound (fun s y => .refl _)

theorem map_comp {Θ'' : Ctx S} (τ : CtxHom Θ Θ') (ρ : CtxHom Θ' Θ'') (q : IXE E Γ E' Θ) :
    map ρ (map τ q) = map (τ.comp ρ) q := by
  induction q using Quotient.inductionOn with
  | _ σ =>
    refine Quotient.sound (fun s z => ?_)
    show IProvX E E' ((ρ z).toI.subst fun _ y => (τ y).toI.subst σ)
      (((ρ z).subst τ).toI.subst σ)
    rw [Term.toI_subst]
    have := ITerm.subst_subst (ρ z).toI (fun _ x => (τ x).toI) σ
    exact this ▸ .refl _

end IXE

def ixKappa (E : Set (Equation S)) (Γ : S.Srt → Type u) (E' : Set (IEqn Γ)) : CxtE E ⥤ Type u where
  obj X := IXE E Γ E' X.as.ctx
  map {X Y} f := TypeCat.ofHom (Quot.lift (fun τ : CtxHom X.as.ctx Y.as.ctx => IXE.map τ)
    (fun a b h => funext fun q =>
      IXE.map_congr ((HomRel.compClosure_iff_self (homRel E) _ _).1 h) q) f)
  map_id X := by
    ext q; exact IXE.map_id q
  map_comp {X Y Z} f g := by
    ext q
    induction f using Quot.inductionOn with
    | _ τ =>
      induction g using Quot.inductionOn with
      | _ ρ => exact (IXE.map_comp τ ρ q).symm

namespace IXE

variable {E : Set (Equation S)} {Γ : S.Srt → Type u} {E' : Set (IEqn Γ)}

/-- Pairing of two context morphisms `Γ → Θ`, `Γ → Θ'` into `Γ → Θ, Θ'`. -/
def pairRaw {Θ Θ' : Ctx S} (a : ICtxHom Γ Θ) (b : ICtxHom Γ Θ') : ICtxHom Γ (Θ ++ Θ') :=
  fun _ x => Sum.elim (fun y => a y) (fun y => b y) (Var.split Θ x)

/-- Pairing on `≈_E`-classes. -/
def pair {Θ Θ' : Ctx S} : IXE E Γ E' Θ → IXE E Γ E' Θ' → IXE E Γ E' (Θ ++ Θ') :=
  Quotient.map₂ pairRaw (fun a a' ha b b' hb s x => by
    show IProvX E E' (Sum.elim _ _ (Var.split Θ x)) (Sum.elim _ _ (Var.split Θ x))
    rcases Var.split Θ x with y | y
    · exact ha y
    · exact hb y)

theorem fst_pair {Θ Θ' : Ctx S} (p : IXE E Γ E' Θ) (q : IXE E Γ E' Θ') :
    map (Cxt.fst (⟨Θ⟩ : Cxt S) ⟨Θ'⟩) (pair p q) = p := by
  induction p using Quotient.inductionOn with
  | _ a =>
    induction q using Quotient.inductionOn with
    | _ b =>
      refine Quotient.sound (fun s x => ?_)
      show IProvX E E' (Sum.elim _ _ (Var.split Θ (x.inl Θ'))) _
      rw [Var.split_inl]; exact .refl _

theorem snd_pair {Θ Θ' : Ctx S} (p : IXE E Γ E' Θ) (q : IXE E Γ E' Θ') :
    map (Cxt.snd (⟨Θ⟩ : Cxt S) ⟨Θ'⟩) (pair p q) = q := by
  induction p using Quotient.inductionOn with
  | _ a =>
    induction q using Quotient.inductionOn with
    | _ b =>
      refine Quotient.sound (fun s x => ?_)
      show IProvX E E' (Sum.elim _ _ (Var.split Θ (x.inr Θ))) _
      rw [Var.split_inr]; exact .refl _

theorem pair_fst_snd {Θ Θ' : Ctx S} (q : IXE E Γ E' (Θ ++ Θ')) :
    pair (map (Cxt.fst (⟨Θ⟩ : Cxt S) ⟨Θ'⟩) q) (map (Cxt.snd (⟨Θ⟩ : Cxt S) ⟨Θ'⟩) q) = q := by
  induction q using Quotient.inductionOn with
  | _ σ =>
    refine Quotient.sound (fun s x => ?_)
    refine Var.append_induction (P := fun x => IProvX E E' _ (σ x)) (fun y => ?_) (fun y => ?_) x
    · show IProvX E E' (Sum.elim _ _ (Var.split Θ (y.inl Θ'))) _
      rw [Var.split_inl]; exact .refl _
    · show IProvX E E' (Sum.elim _ _ (Var.split Θ (y.inr Θ))) _
      rw [Var.split_inr]; exact .refl _

end IXE

open Limits in
theorem ixKappa_preservesLimit_pair (E : Set (Equation S)) (Γ : S.Srt → Type u) (E' : Set (IEqn Γ)) (X Y : CxtE E) :
    PreservesLimit (pair X Y) (ixKappa E Γ E') := by
  refine preservesLimit_of_preserves_limit_cone (concatIsLimitE E X.as Y.as) ?_
  refine (isLimitMapConeBinaryFanEquiv (ixKappa E Γ E') _ _).symm ?_
  refine BinaryFan.IsLimit.mk _
    (fun f g => TypeCat.ofHom (fun t => IXE.pair (f.hom t) (g.hom t))) ?_ ?_ ?_
  · intro T f g; ext t; exact IXE.fst_pair _ _
  · intro T f g; ext t; exact IXE.snd_pair _ _
  · intro T f g m h₁ h₂
    ext t
    have e₁ := congrArg (fun k => k.hom t) h₁
    have e₂ := congrArg (fun k => k.hom t) h₂
    exact (IXE.pair_fst_snd (m.hom t)).symm.trans (by
      show IXE.pair _ _ = IXE.pair _ _
      exact congrArg₂ _ e₁ e₂)

open Limits in
theorem ixKappa_preservesTerminal (E : Set (Equation S)) (Γ : S.Srt → Type u) (E' : Set (IEqn Γ)) :
    PreservesLimit (Functor.empty.{0} (CxtE E)) (ixKappa E Γ E') := by
  haveI : HasFiniteProducts (CxtE E) := CxtE.hasFiniteProducts E
  let Q := Quotient.functor (homRel E)
  have hT : IsTerminal (Q.obj (⟨[]⟩ : Cxt S)) :=
    IsTerminal.ofUniqueHom (fun W => Q.map (Cxt.toNil W.as))
      fun W m => by
        obtain ⟨m, rfl⟩ : ∃ m₀, Q.map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
        rw [Cxt.toNil_unique m (Cxt.toNil W.as)]
  have : Unique ((ixKappa E Γ E').obj (Q.obj (⟨[]⟩ : Cxt S))) :=
    { default := Quotient.mk _ (fun _ x => nomatch x)
      uniq := fun q => by
        induction q using Quotient.inductionOn with
        | _ σ => exact Quotient.sound (fun _ x => nomatch x) }
  have hK : IsTerminal ((ixKappa E Γ E').obj (Q.obj (⟨[]⟩ : Cxt S))) :=
    (CategoryTheory.Limits.Types.isTerminalEquivUnique _).symm this
  exact preservesTerminal_of_iso (ixKappa E Γ E')
    ((ixKappa E Γ E').mapIso (terminalIsTerminal.uniqueUpToIso hT) ≪≫
      hK.uniqueUpToIso terminalIsTerminal)

open Limits in
theorem ixKappa_preservesFiniteProducts (E : Set (Equation S)) (Γ : S.Srt → Type u) (E' : Set (IEqn Γ)) :
    PreservesFiniteProducts (ixKappa E Γ E') := by
  have : HasFiniteProducts (CxtE E) := CxtE.hasFiniteProducts E
  have := ixKappa_preservesTerminal E Γ E'
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (ixKappa E Γ E') :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  have : PreservesLimitsOfShape (Discrete WalkingPair) (ixKappa E Γ E') :=
    ⟨fun {K} => by
      have := ixKappa_preservesLimit_pair E Γ E' (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)
      exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

end Concrete

/-! ### The algebra presented by `(Γ, E')` -/

section Present

variable (E : Set (Equation S))

/-- The `Γ`-point `(α(g_x))_x` of `A` obtained by pushing the generators of `B` along `α`. -/
def envMap {Γ : S.Srt → Type u} {B A : Alg (CxtE E)} (α : B ⟶ A) (g : envI E B Γ) : envI E A Γ :=
  fun _ x => α.hom.app _ (g x)

/-- A `Γ`-point `v` of `A` satisfies the equations of `P`. -/
def ISat (P : IAlgPres E) (A : Alg (CxtE E)) (v : envI E A P.gens) : Prop :=
  ∀ e ∈ P.eqns, R427P.eval E A v e.lhs = R427P.eval E A v e.rhs

/-- `(B, g)` is the algebra `κ[Γ]/E'` presented by `P = (Γ, E')`: `g` satisfies `E'`, and is
the universal such point (free algebra on `Γ` modulo `E'`). -/
structure IsPresentedBy (P : IAlgPres E) (B : Alg (CxtE E)) (g : envI E B P.gens) :
    Prop where
  sat : ISat E P B g
  exists_unique : ∀ (A : Alg (CxtE E)) (v : envI E A P.gens), ISat E P A v →
    ∃! α : B ⟶ A, envMap E α g = v

/-- The presented algebra `κ[Γ]/E'`, with the concrete description of Def 4.32: elements of sort
`s` are terms `Γ ⊢ t : s` modulo `≈_{E∪E'}` (`gen_surj`, `eval_complete`). -/
structure IPresented (P : IAlgPres E) where
  alg : Alg (CxtE E)
  gen : envI E alg P.gens
  isPres : IsPresentedBy E P alg gen
  gen_surj : ∀ ⦃s : S.Srt⦄ (b : alg.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)),
    ∃ t : ITerm P.gens s, R427P.eval E alg gen t = b
  eval_complete : ∀ ⦃s : S.Srt⦄ (t t' : ITerm P.gens s),
    R427P.eval E alg gen t = R427P.eval E alg gen t' → IProvX E P.eqns t t'

/-- Naturality of an algebra map, elementwise. -/
theorem R4_34_nat {B A : Alg (CxtE E)} (α : B ⟶ A) {X Y : CxtE E} (f : X ⟶ Y)
    (q : B.obj.obj X) : α.hom.app Y (B.obj.map f q) = A.obj.map f (α.hom.app X q) :=
  ConcreteCategory.congr_hom (α.hom.naturality f) q

/-- Algebra maps commute with `envInv`. -/
theorem R4_34_alpha_envInv {B A : Alg (CxtE E)} (α : B ⟶ A) (Θ : Ctx S) (w : envAt E B Θ) :
    α.hom.app _ (R427P.envInv E B Θ w) = R427P.envInv E A Θ (fun _ y => α.hom.app _ (w y)) := by
  apply (R427.envOf_bij E A Θ).1
  funext s y
  refine Eq.trans ?_ (R427P.envOf_envInv E A Θ _ y).symm
  show A.obj.map ((Quotient.functor (homRel E)).map (Cxt.proj y)) (α.hom.app _ _) = _
  refine (R4_34_nat E α ((Quotient.functor (homRel E)).map (Cxt.proj y)) _).symm.trans ?_
  exact congrArg (fun z => α.hom.app _ z) (R427P.envOf_envInv E B Θ w y)

/-- Algebra maps commute with evaluation of terms at generators. -/
theorem R4_34_eval_map {Γ : S.Srt → Type u} {B A : Alg (CxtE E)} (α : B ⟶ A) (g : envI E B Γ)
    {s : S.Srt} (t : ITerm Γ s) :
    α.hom.app _ (R427P.eval E B g t) = R427P.eval E A (envMap E α g) t := by
  induction t with
  | var x => rfl
  | app f a ih =>
    rw [R427P.eval_app, R427P.eval_app, R4_34_nat]
    have hh := R4_34_alpha_envInv E α (S.dom f) (fun ⦃_⦄ y => R427P.eval E B g (a y))
    rw [hh]
    congr 2
    funext s' y
    exact ih y

/-- Evaluation commutes with substitution. -/
theorem R4_34_eval_subst {Γ Θ : S.Srt → Type u} (A : Alg (CxtE E)) (v : envI E A Γ)
    (ρ : ∀ ⦃s : S.Srt⦄, Θ s → ITerm Γ s) {s : S.Srt} (t : ITerm Θ s) :
    R427P.eval E A v (t.subst ρ) = R427P.eval E A (fun _ x => R427P.eval E A v (ρ x)) t := by
  induction t with
  | var x => rfl
  | app f a ih =>
    have h1 := R427P.eval_app E A v f (fun _ y => (a y).subst ρ)
    have h2 := R427P.eval_app E A (fun _ x => R427P.eval E A v (ρ x)) f a
    have h3 : (fun ⦃s⦄ (y : Var (S.dom f) s) => R427P.eval E A v ((a y).subst ρ)) =
        (fun ⦃s⦄ (y : Var (S.dom f) s) =>
          R427P.eval E A (fun _ x => R427P.eval E A v (ρ x)) (a y)) :=
      funext fun _ => funext fun y => ih y
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (fun w => A.obj.map ((Quotient.functor (homRel E)).map (R427P.tauf f))
      (R427P.envInv E A (S.dom f) (fun _ y => w y))) h3

/-- Soundness: `≈_{E∪E'}` is respected by evaluation at a point satisfying `E'`. -/
theorem R4_34_eval_sound {Γ : S.Srt → Type u} {E' : Set (IEqn Γ)} (A : Alg (CxtE E))
    (v : envI E A Γ) (hv : ∀ e ∈ E', R427P.eval E A v e.lhs = R427P.eval E A v e.rhs)
    {s : S.Srt} {t t' : ITerm Γ s} (h : IProvX E E' t t') :
    R427P.eval E A v t = R427P.eval E A v t' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @congr f a b _ ih =>
    have h3 : (fun ⦃s⦄ (y : Var (S.dom f) s) => R427P.eval E A v (a y)) =
        (fun ⦃s⦄ (y : Var (S.dom f) s) => R427P.eval E A v (b y)) :=
      funext fun _ => funext fun y => ih y
    refine (R427P.eval_app E A v f a).trans (Eq.trans ?_ (R427P.eval_app E A v f b).symm)
    exact congrArg (fun w => A.obj.map ((Quotient.functor (homRel E)).map (R427P.tauf f))
      (R427P.envInv E A (S.dom f) (fun _ y => w y))) h3
  | ax e he σ =>
    exact (R427P.eval_subst E A v e.lhs σ).trans
      ((congrArg (fun m => A.obj.map m (R427P.envInv E A e.ctx (fun _ y => R427P.eval E A v (σ y))))
        (R427P.sgl_ax E e he)).trans (R427P.eval_subst E A v e.rhs σ).symm)
  | ax' e he => exact hv e he

theorem R4_34_envInv_single (A : Alg (CxtE E)) {s : S.Srt}
    (a : A.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)) (w : envAt E A [s])
    (hw : w Var.zero = a) : R427P.envInv E A [s] w = a := by
  apply (R427.envOf_bij E A [s]).1
  funext s' y
  match s', y with
  | _, .zero =>
    exact (R427P.envOf_envInv E A [s] w Var.zero).trans (hw.trans (R427.map_proj_zero E A s a).symm)
  | _, .succ z => exact nomatch z

/-- Existence of `κ[Γ]/E'`: quotient of `κ[Γ]` by `≈_{E∪E'}` (cf. `D4_32.quotAlg`,
which does this for finite `Γ`). -/
theorem IAlgPres.exists_presented (P : IAlgPres E) : Nonempty (IPresented E P) := by
  let Bq : Alg (CxtE E) := ⟨ixKappa E P.gens P.eqns, ixKappa_preservesFiniteProducts E P.gens P.eqns⟩
  let gX : ∀ {s : S.Srt}, ITerm P.gens s → Bq.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩) :=
    fun {s} t => (Quotient.mk _ (fun _ y =>
      match y with
      | .zero => t
      | .succ z => nomatch z) : IXE E P.gens P.eqns [s])
  let g : envI E Bq P.gens := fun _ x => gX (ITerm.var x)
  have xproj : ∀ {Θ : Ctx S} (σ : ICtxHom P.gens Θ) {s : S.Srt} (y : Var Θ s),
      R427.envOf E Bq Θ (Quotient.mk (IXsetoid E P.gens P.eqns Θ) σ : IXE E P.gens P.eqns Θ) y
        = gX (σ y) := by
    intro Θ σ s y
    exact congrArg (Quotient.mk _) (funext fun s' => funext fun z => by
      match s', z with
      | _, .zero => rfl
      | _, .succ w => exact nomatch w)
  have xtauf : ∀ (f : S.Sym) (a : ICtxHom P.gens (S.dom f)),
      Bq.obj.map ((Quotient.functor (homRel E)).map (R427P.tauf f))
        (Quotient.mk (IXsetoid E P.gens P.eqns (S.dom f)) a : IXE E P.gens P.eqns (S.dom f)) =
        gX (ITerm.app f a) := by
    intro f a
    exact congrArg (Quotient.mk _) (funext fun s' => funext fun z => by
      match s', z with
      | _, .zero => rfl
      | _, .succ w => exact nomatch w)
  have hev : ∀ {s : S.Srt} (t : ITerm P.gens s), R427P.eval E Bq g t = gX t := by
    intro s t
    induction t with
    | var x => rfl
    | app f a ih =>
      rw [R427P.eval_app]
      have h1 : R427P.envInv E Bq (S.dom f) (fun ⦃_⦄ y => R427P.eval E Bq g (a y)) =
          (Quotient.mk (IXsetoid E P.gens P.eqns (S.dom f)) a : IXE E P.gens P.eqns (S.dom f)) := by
        apply (R427.envOf_bij E Bq (S.dom f)).1
        funext s' y
        refine (R427P.envOf_envInv E Bq (S.dom f) _ y).trans ?_
        exact (ih y).trans (xproj a y).symm
      rw [h1]
      exact xtauf f a
  have hmk : ∀ {s : S.Srt} (b : Bq.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)),
      ∃ σ : ICtxHom P.gens [s], b = (Quotient.mk (IXsetoid E P.gens P.eqns [s]) σ : IXE E P.gens P.eqns [s]) := by
    intro s b
    obtain ⟨σ⟩ := b
    exact ⟨σ, rfl⟩
  refine ⟨⟨Bq, g, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro e he
    rw [hev, hev]
    exact Quotient.sound (fun s' y => by
      match s', y with
      | _, .zero => exact IProvX.ax' e he
      | _, .succ z => exact nomatch z)
  · intro A v hv
    let α : Bq ⟶ A := ObjectProperty.homMk
      { app := fun X => TypeCat.ofHom (Quotient.lift (s := IXsetoid E P.gens P.eqns X.as.ctx)
          (fun σ => R427P.envInv E A X.as.ctx (fun ⦃_⦄ y => R427P.eval E A v (σ y)))
          (fun a b h => congrArg (R427P.envInv E A X.as.ctx)
            (funext fun _ => funext fun y => R4_34_eval_sound E A v hv (h y))))
        naturality := by
          intro X Y f
          ext q
          induction f using Quot.inductionOn with
          | _ τ =>
            obtain ⟨σ⟩ := q
            exact R427P.nat_core E A v τ σ }
    have hα : envMap E α g = v := by
      funext s x
      refine R4_34_envInv_single E A _ _ ?_
      rfl
    refine ⟨α, hα, ?_⟩
    intro α' hα'
    apply ObjectProperty.hom_ext
    ext X w
    obtain ⟨σ⟩ := w
    apply (R427.envOf_bij E A X.as.ctx).1
    funext s y
    refine Eq.trans ?_ (R427P.envOf_envInv E A X.as.ctx _ y).symm
    refine (R4_34_nat E α' ((Quotient.functor (homRel E)).map (Cxt.proj y)) _).symm.trans ?_
    refine (congrArg (fun z => α'.hom.app _ z) (xproj σ y)).trans ?_
    refine (congrArg (fun z => α'.hom.app _ z) (hev (σ y)).symm).trans ?_
    refine (R4_34_eval_map E α' g (σ y)).trans ?_
    rw [hα']
  · intro s b
    obtain ⟨σ, rfl⟩ := hmk b
    refine ⟨σ (Var.zero), ?_⟩
    refine (hev _).trans ?_
    exact Quotient.sound (fun s' y => by
      match s', y with
      | _, .zero => exact IProvX.refl _
      | _, .succ z => exact nomatch z)
  · intro s t t' h
    rw [hev, hev] at h
    exact Quotient.exact h Var.zero

/-- `κ[Γ]/E'` (a chosen one; unique up to iso by `IsPresentedBy.iso`). -/
noncomputable def IAlgPres.presented (P : IAlgPres E) : IPresented E P :=
  (IAlgPres.exists_presented E P).some

/-- The algebra `κ[Γ]/E'` presented by `(Γ, E')`. -/
noncomputable abbrev IAlgPres.quotAlg (P : IAlgPres E) : Alg (CxtE E) :=
  (IAlgPres.presented E P).alg

namespace IsPresentedBy

variable {E} {P : IAlgPres E} {B : Alg (CxtE E)} {g : envI E B P.gens}

/-- Maps out of a presented algebra are determined by their values on the generators. -/
theorem hom_ext (h : IsPresentedBy E P B g) {A : Alg (CxtE E)} {α β : B ⟶ A}
    (hαβ : envMap E α g = envMap E β g) : α = β := by
  have hsat : ISat E P A (envMap E α g) := by
    intro e he
    rw [← R4_34_eval_map, ← R4_34_eval_map, h.sat e he]
  obtain ⟨γ, _, hγ⟩ := h.exists_unique A _ hsat
  exact (hγ α rfl).trans (hγ β hαβ.symm).symm

/-- Two presentations of the same data are isomorphic: `κ[Γ]/E'` is unique up to iso. -/
theorem iso (h : IsPresentedBy E P B g) {B' : Alg (CxtE E)} {g' : envI E B' P.gens}
    (h' : IsPresentedBy E P B' g') : Nonempty (B ≅ B') := by
  obtain ⟨α, hα, _⟩ := h.exists_unique B' g' h'.sat
  obtain ⟨β, hβ, _⟩ := h'.exists_unique B g h.sat
  refine ⟨⟨α, β, ?_, ?_⟩⟩
  · refine h.hom_ext (A := B) ?_
    funext s x
    show β.hom.app _ (α.hom.app _ (g x)) = g x
    have e1 : α.hom.app _ (g x) = g' x := congrFun (congrFun hα s) x
    have e2 : β.hom.app _ (g' x) = g x := congrFun (congrFun hβ s) x
    rw [e1, e2]
  · refine h'.hom_ext (A := B') ?_
    funext s x
    show α.hom.app _ (β.hom.app _ (g' x)) = g' x
    have e1 : α.hom.app _ (g x) = g' x := congrFun (congrFun hα s) x
    have e2 : β.hom.app _ (g' x) = g x := congrFun (congrFun hβ s) x
    rw [e2, e1]

end IsPresentedBy

/-- The algebra map `κ[Γ']/E' → κ[Γ'']/E''` induced by a morphism of presentations. -/
noncomputable def IAlgPres.pt {P P' : IAlgPres E} (σ : P ⟶ P') :
    envI E (IAlgPres.quotAlg E P') P.gens :=
  fun _ x => R427P.eval E _ (IAlgPres.presented E P').gen (σ.1 x)

theorem IAlgPres.pt_sat {P P' : IAlgPres E} (σ : P ⟶ P') :
    ISat E P (IAlgPres.quotAlg E P') (IAlgPres.pt E σ) := by
  intro e he
  have key : ∀ t : ITerm P.gens e.srt,
      R427P.eval E _ (IAlgPres.pt E σ) t = R427P.eval E _ (IAlgPres.presented E P').gen (t.subst σ.1) :=
    fun t => (R4_34_eval_subst E _ (IAlgPres.presented E P').gen σ.1 t).symm
  rw [key, key]
  exact R4_34_eval_sound E _ _ (fun e' he' => (IAlgPres.presented E P').isPres.sat e' he') (σ.2 e he)

/-- The induced map of algebras (via the universal property). -/
noncomputable def IAlgPres.induced {P P' : IAlgPres E} (σ : P ⟶ P') :
    IAlgPres.quotAlg E P ⟶ IAlgPres.quotAlg E P' :=
  ((IAlgPres.presented E P).isPres.exists_unique _ _ (IAlgPres.pt_sat E σ)).exists.choose

theorem IAlgPres.induced_spec {P P' : IAlgPres E} (σ : P ⟶ P') :
    envMap E (IAlgPres.induced E σ) (IAlgPres.presented E P).gen = IAlgPres.pt E σ :=
  ((IAlgPres.presented E P).isPres.exists_unique _ _ (IAlgPres.pt_sat E σ)).exists.choose_spec

theorem IAlgPres.induced_eq_iff {P P' : IAlgPres E} (σ τ : P ⟶ P') :
    IAlgPres.induced E σ = IAlgPres.induced E τ ↔
      ∀ ⦃s : S.Srt⦄ (x : P.gens s), IProvX E P'.eqns (σ.1 x) (τ.1 x) := by
  constructor
  · intro h s x
    have := congrFun (congrFun (((IAlgPres.induced_spec E σ).symm.trans
      (congrArg (fun α => envMap E α (IAlgPres.presented E P).gen) h)).trans
      (IAlgPres.induced_spec E τ)) s) x
    exact (IAlgPres.presented E P').eval_complete _ _ this
  · intro h
    refine (IAlgPres.presented E P).isPres.hom_ext ?_
    rw [IAlgPres.induced_spec, IAlgPres.induced_spec]
    funext s x
    exact R4_34_eval_sound E _ _ (fun e' he' => (IAlgPres.presented E P').isPres.sat e' he') (h x)

/-- **The presentation-to-algebra functor** `(Γ, E') ↦ κ[Γ]/E'` (Def 4.32). -/
noncomputable def IAlgPres.toAlg : IAlgPres E ⥤ Alg (CxtE E) where
  obj P := IAlgPres.quotAlg E P
  map σ := IAlgPres.induced E σ
  map_id P := by
    refine (IAlgPres.presented E P).isPres.hom_ext ?_
    rw [IAlgPres.induced_spec]
    rfl
  map_comp {P Q R} σ τ := by
    refine (IAlgPres.presented E P).isPres.hom_ext ?_
    funext s x
    have h1 : R427P.eval E _ (IAlgPres.presented E R).gen ((σ.1 x).subst τ.1) =
        R427P.eval E _ (IAlgPres.pt E τ) (σ.1 x) :=
      R4_34_eval_subst E _ (IAlgPres.presented E R).gen τ.1 (σ.1 x)
    have h2 : (IAlgPres.induced E σ).hom.app _ ((IAlgPres.presented E P).gen x) =
        R427P.eval E _ (IAlgPres.presented E Q).gen (σ.1 x) :=
      congrFun (congrFun (IAlgPres.induced_spec E σ) s) x
    refine (congrFun (congrFun (IAlgPres.induced_spec E (σ ≫ τ)) s) x).trans ?_
    show R427P.eval E _ (IAlgPres.presented E R).gen ((σ.1 x).subst τ.1) =
      (IAlgPres.induced E τ).hom.app _ ((IAlgPres.induced E σ).hom.app _ ((IAlgPres.presented E P).gen x))
    rw [h1, h2, R4_34_eval_map, IAlgPres.induced_spec]

end Present

/-! ### True part: the canonical presentation -/

section Canonical

variable (E : Set (Equation S))

/-- The counit `ε_A : κ[U A] → A` of adjunction (22) at sort `s`: `κ[U A](x : s) → A(x : s)`. -/
noncomputable def cnt (A : Alg (CxtE E)) (s : S.Srt) :
    ((kappaAlg E ((Ufunctor E).obj A)).obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)) →
      A.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩) :=
  ((kappaAdj E).counit.app A).hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩)

/-- The canonical presentation `(U A, E')` of an algebra `A`: `E'` are the equations `t = t'`
over `Γ = U A` equated by the counit `κ[U A] → A` of adjunction (22). -/
def canonicalPres (A : Alg (CxtE E)) : IAlgPres E where
  gens := (Ufunctor E).obj A
  eqns := {e | cnt E A e.srt (R427P.gI E e.lhs) = cnt E A e.srt (R427P.gI E e.rhs)}

theorem R4_34_counit_eq (A : Alg (CxtE E)) :
    (kappaAdj E).counit.app A = R427P.algOf E A (fun _ x => x) := by
  apply R427P.inj
  funext s x
  refine Eq.trans ?_ (R427P.gen E A (fun _ x => x) x).symm
  have h1 : (kappaAdj E).homEquiv _ _ ((kappaAdj E).counit.app A) = 𝟙 _ := by
    rw [Adjunction.homEquiv_unit]
    exact (kappaAdj E).right_triangle_components A
  have h2 := kappaAdj_homEquiv_apply E _ A ((kappaAdj E).counit.app A) s x
  exact h2.symm.trans (congrArg (fun m : (Ufunctor E).obj A ⟶ (Ufunctor E).obj A => (m s).hom x) h1)

theorem R4_34_cnt_gI (A : Alg (CxtE E)) {s : S.Srt} (t : ITerm ((Ufunctor E).obj A) s) :
    cnt E A s (R427P.gI E t) = R427P.eval E A (fun _ x => x) t := by
  unfold cnt
  rw [R4_34_counit_eq]
  refine (R427P.algOf_app E A (fun _ x => x) (Θ := [s]) _).trans ?_
  exact R4_34_envInv_single E A _ _ rfl

theorem R4_34_canon_K (A A' : Alg (CxtE E)) (v : envI E A' (canonicalPres E A).gens)
    (hv : ISat E (canonicalPres E A) A' v) {s : S.Srt} (u : ITerm (Ufunctor E |>.obj A) s) :
    v (R427P.eval E A (fun _ x => x) u) = R427P.eval E A' v u := by
  have := hv ⟨s, u, ITerm.var (R427P.eval E A (fun _ x => x) u)⟩ (by
    show cnt E A s (R427P.gI E u) = cnt E A s (R427P.gI E (ITerm.var _))
    rw [R4_34_cnt_gI, R4_34_cnt_gI]; rfl)
  exact this.symm

/-- **R4.34 (true part, 1)**: `A` is presented by its canonical presentation, with the identity
`U A`-point as generators. -/
theorem R4_34_canonical_isPresented (A : Alg (CxtE E)) :
    IsPresentedBy E (canonicalPres E A) A (fun _ x => x) := by
  refine ⟨?_, ?_⟩
  · intro e he
    have he' : cnt E A e.srt (R427P.gI E e.lhs) = cnt E A e.srt (R427P.gI E e.rhs) := he
    exact (R4_34_cnt_gI E A e.lhs).symm.trans (he'.trans (R4_34_cnt_gI E A e.rhs))
  · intro A' v hv
    have K : ∀ {s : S.Srt} (u : ITerm ((Ufunctor E).obj A) s),
        v (R427P.eval E A (fun _ x => x) u) = R427P.eval E A' v u :=
      fun u => R4_34_canon_K E A A' v hv u
    -- key: `v` commutes with `A.map (sgl t)`
    have key : ∀ {Θ : Ctx S} (w : A.obj.obj ((Quotient.functor (homRel E)).obj ⟨Θ⟩)) {s : S.Srt}
        (t : Term S Θ s),
        v (A.obj.map ((Quotient.functor (homRel E)).map (R427P.sgl t)) w) =
          A'.obj.map ((Quotient.functor (homRel E)).map (R427P.sgl t))
            (R427P.envInv E A' Θ (fun ⦃_⦄ y => v (R427.envOf E A Θ w y))) := by
      intro Θ w s t
      let σ : ICtxHom ((Ufunctor E).obj A) Θ := fun _ y => ITerm.var (R427.envOf E A Θ w y)
      have h1 := R427P.eval_subst E A (fun _ x => x) t σ
      have h2 := R427P.eval_subst E A' v t σ
      have h3 : R427P.envInv E A Θ (fun _ y => R427P.eval E A (fun _ x => x) (σ y)) = w :=
        R427P.envInv_envOf E A Θ w
      rw [h3] at h1
      exact (congrArg (fun z => v z) h1.symm).trans ((K (t.toI.subst σ)).trans h2)
    let α : A ⟶ A' := ObjectProperty.homMk
      { app := fun X => TypeCat.ofHom (fun w =>
          R427P.envInv E A' X.as.ctx (fun ⦃_⦄ y => v (R427.envOf E A X.as.ctx w y)))
        naturality := by
          intro X Y f
          ext w
          induction f using Quot.inductionOn with
          | _ τ =>
            apply (R427.envOf_bij E A' Y.as.ctx).1
            funext s y
            refine (R427P.envOf_envInv E A' Y.as.ctx _ y).trans ?_
            refine Eq.trans ?_ (R427P.envOf_map E A' τ _ y).symm
            refine Eq.trans ?_ (key w (τ y))
            exact congrArg (fun z => v z) (R427P.envOf_map E A τ w y) }
    have hα : envMap E α (fun _ x => x) = v := by
      funext s a
      show R427P.envInv E A' [s] (fun ⦃_⦄ y => v (R427.envOf E A [s] a y)) = v a
      refine R4_34_envInv_single E A' _ _ ?_
      exact congrArg (fun z => v z) (R427.map_proj_zero E A s a)
    refine ⟨α, hα, ?_⟩
    intro α' hα'
    apply ObjectProperty.hom_ext
    ext X w
    show _ = R427P.envInv E A' X.as.ctx _
    apply (R427.envOf_bij E A' X.as.ctx).1
    funext s y
    refine Eq.trans ?_ (R427P.envOf_envInv E A' X.as.ctx _ y).symm
    refine (R4_34_nat E α' ((Quotient.functor (homRel E)).map (Cxt.proj y)) w).symm.trans ?_
    exact (congrFun (congrFun hα' s) _)

/-- **R4.34 (true part, 2)**: `κ[U A]/E' ≅ A` for the canonical presentation. -/
theorem R4_34_canonical_iso (A : Alg (CxtE E)) :
    Nonempty (IAlgPres.quotAlg E (canonicalPres E A) ≅ A) :=
  ((IAlgPres.presented E (canonicalPres E A)).isPres.iso
    (R4_34_canonical_isPresented E A))

end Canonical

/-! ### The literal claim and its refutation -/

/-- **R4.34, literal second claim** (paper wording): the category of `𝒯`-algebra presentations
(Def 4.32) is equivalent to `𝒯-Alg` (via `κ[Γ]/E'`).  FALSE (errata B.1/B.3); stated as a `Prop`
so that it can be refuted, not asserted. -/
def R4_34_literal (E : Set (Equation S)) : Prop :=
  (IAlgPres.toAlg E).IsEquivalence

namespace EB3'

open EB3

/-- `(x : p, ∅)` with a one-point generator set. -/
def Q0 : IAlgPres (∅ : Set (Equation sig)) := (⟨fun _ => PUnit, ∅⟩ : IAlgPres (∅ : Set (Equation sig)))

/-- `f(y)` as a term over the generator set. -/
def fyI : ITerm (S := sig) (fun _ => PUnit.{1}) () :=
  ITerm.app () (fun _ _ => ITerm.var PUnit.unit)

/-- `(y : p, f(y) = y)`. -/
def Q1 : IAlgPres (∅ : Set (Equation sig)) :=
  (⟨fun _ => PUnit, {⟨(), fyI, ITerm.var PUnit.unit⟩}⟩ : IAlgPres (∅ : Set (Equation sig)))

/-- `F = [x := y]`. -/
def F : Q0 ⟶ Q1 := ⟨fun _ _ => ITerm.var PUnit.unit, fun e he => absurd he (Set.notMem_empty _)⟩

/-- `G = [x := f(y)]`. -/
def G : Q0 ⟶ Q1 := ⟨fun _ _ => fyI, fun e he => absurd he (Set.notMem_empty _)⟩

end EB3'

/-- **Refutation of R4.34 (errata B.1/B.3)**: for the theory of one sort and one unary symbol
(no equations), `κ[Γ]/E'` is not faithful. -/
theorem R4_34_not_faithful :
    ¬ (IAlgPres.toAlg (∅ : Set (Equation EB3.sig))).Faithful := by
  intro hf
  have hne : EB3'.F ≠ EB3'.G := by
    intro h
    have := congrArg (fun σ : EB3'.Q0 ⟶ EB3'.Q1 => σ.1 (s := ()) PUnit.unit) h
    exact absurd this (by simp [EB3'.F, EB3'.G, EB3'.fyI])
  refine hne (hf.map_injective ?_)
  show IAlgPres.induced _ EB3'.F = IAlgPres.induced _ EB3'.G
  rw [IAlgPres.induced_eq_iff]
  intro s x
  cases s; cases x
  exact IProvX.symm (IProvX.ax' (E := ∅) (E' := EB3'.Q1.eqns)
    ⟨(), EB3'.fyI, ITerm.var PUnit.unit⟩ rfl)

/-- The literal claim is false (already for `E = ∅` over the theory of one unary symbol). -/
theorem R4_34_literal_false : ¬ R4_34_literal (∅ : Set (Equation EB3.sig)) :=
  fun h => by
    have : (IAlgPres.toAlg (∅ : Set (Equation EB3.sig))).IsEquivalence := h
    exact R4_34_not_faithful inferInstance

/-! ### Minimal repair -/

section Repair

variable (E : Set (Equation S))

/-- The repair: `σ ≈ τ` ("provably equal") iff `Γ'' ⊢ σ x ≈_{E∪E''} τ x` for every variable. -/
def IAlgPres.provEq : HomRel (IAlgPres E) := fun P P' σ τ =>
  ∀ ⦃s : S.Srt⦄ (x : P.gens s), IProvX E P'.eqns (σ.1 x) (τ.1 x)

/-- Presentations up to provable equality of morphisms (paper B.3, first bullet). -/
abbrev IAlgPresQ : Type (u + 1) := CategoryTheory.Quotient (IAlgPres.provEq E)

/-- `κ[Γ]/E'` on the quotient category. -/
noncomputable def IAlgPresQ.toAlg : IAlgPresQ E ⥤ Alg (CxtE E) :=
  CategoryTheory.Quotient.lift (IAlgPres.provEq E) (IAlgPres.toAlg E)
    (fun _ _ σ τ h => (IAlgPres.induced_eq_iff E σ τ).2 h)

/-- **Repair (a)**: `κ[Γ]/E'` is full (on the unquotiented presentation category). -/
theorem R4_34_toAlg_full : (IAlgPres.toAlg E).Full := by
  refine ⟨fun {P P'} f => ?_⟩
  change (IAlgPres.presented E P).alg ⟶ (IAlgPres.presented E P').alg at f
  have hsurj := (IAlgPres.presented E P').gen_surj
  choose t ht using fun (s : S.Srt) (x : P.gens s) =>
    hsurj (f.hom.app _ ((IAlgPres.presented E P).gen x))
  let σ : ∀ ⦃s : S.Srt⦄, P.gens s → ITerm P'.gens s := fun s x => t s x
  have hpt : (fun ⦃s : S.Srt⦄ (x : P.gens s) => R427P.eval E _ (IAlgPres.presented E P').gen (σ x)) =
      envMap E f (IAlgPres.presented E P).gen := by
    funext s x
    exact ht s x
  have hmor : ∀ e ∈ P.eqns, IProvX E P'.eqns (e.lhs.subst σ) (e.rhs.subst σ) := by
    intro e he
    refine (IAlgPres.presented E P').eval_complete _ _ ?_
    rw [R4_34_eval_subst, R4_34_eval_subst]
    show R427P.eval E _ (fun ⦃s : S.Srt⦄ (x : P.gens s) => R427P.eval E _ (IAlgPres.presented E P').gen (σ x)) _ = _
    rw [hpt, ← R4_34_eval_map, ← R4_34_eval_map, (IAlgPres.presented E P).isPres.sat e he]
  refine ⟨⟨σ, hmor⟩, ?_⟩
  refine (IAlgPres.presented E P).isPres.hom_ext ?_
  exact (IAlgPres.induced_spec E (⟨σ, hmor⟩ : P ⟶ P')).trans hpt

/-- **Repair (b)**: `κ[Γ]/E'` is essentially surjective (via the canonical presentation). -/
theorem R4_34_toAlg_essSurj : (IAlgPres.toAlg E).EssSurj :=
  ⟨fun A => ⟨canonicalPres E A, R4_34_canonical_iso E A⟩⟩

/-- **Repair (c)**: after identifying provably equal morphisms, `κ[Γ]/E'` is an equivalence
`APr/≈ ≃ 𝒯-Alg` (paper B.3, first bullet). -/
theorem R4_34_quot_equivalence : (IAlgPresQ.toAlg E).IsEquivalence := by
  have hfull := R4_34_toAlg_full E
  have hess := R4_34_toAlg_essSurj E
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f g h
    induction f using Quot.inductionOn with
    | _ σ =>
      induction g using Quot.inductionOn with
      | _ τ =>
        have h' : (IAlgPres.toAlg E).map σ = (IAlgPres.toAlg E).map τ := h
        exact Quot.sound (HomRel.CompClosure.of ((IAlgPres.induced_eq_iff E σ τ).1 h'))
  · intro X Y f
    obtain ⟨σ, hσ⟩ := hfull.map_surjective (X := X.as) (Y := Y.as) f
    exact ⟨Quot.mk _ σ, hσ⟩
  · intro A
    obtain ⟨P, ⟨i⟩⟩ := hess.mem_essImage A
    exact ⟨⟨P⟩, ⟨i⟩⟩

end Repair

end AlgDB.Syntax
