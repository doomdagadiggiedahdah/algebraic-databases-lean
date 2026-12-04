import AlgDB.Paper.D4_20
import AlgDB.Paper.D4_41
import AlgDB.Paper.D4_45
import AlgDB.Paper.P4_22

/-!
Helpers for `collage_full_paper` (D4.46): purity of `Υ̃`-terms over `Σ`-contexts / `G`-contexts,
and term models showing conservativity.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

theorem ofMap_ext {α : Type u} {T : Signature.{u}} {Δ : Ctx T} (g : α → T.Srt) (l : List α)
    (h h' : ∀ ⦃s : α⦄, Var l s → Term T Δ (g s)) (e : ∀ ⦃s : α⦄ (y : Var l s), h y = h' y)
    ⦃s : T.Srt⦄ (x : Var (l.map g) s) : CtxHom.ofMap g l h x = CtxHom.ofMap g l h' x := by
  have : (fun ⦃s : α⦄ (y : Var l s) => h y) = (fun ⦃s : α⦄ (y : Var l s) => h' y) := by
    funext s y; exact e y
  rw [show h = h' from this]

section Sigma

variable {G : Type u} [Quiver.{u} G] {S : Signature.{u}} (P : ProfSig G S)

/-- Embed a `Σ`-term into `Υ̃` (variables mapped along `inr`). -/
def embS {Γ : Ctx S} : {s : S.Srt} → Term S Γ s → Term P.tilde (Γ.map Sum.inr) (.inr s)
  | _, .var x => .var (Var.map Sum.inr x)
  | _, .app f a =>
    @Term.app P.tilde _ (Sum.inr (Sum.inr f))
      (CtxHom.ofMap (T := P.tilde) Sum.inr (S.dom f) (fun _ y => embS (a y)))

theorem translateV_inclSig {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    t.translateV (Signature.Hom.toKHom P.inclSig) = embS P t := by
  induction t with
  | var x =>
    rw [Term.translateV, Term.translate]; rfl
  | app f a ih =>
    show Term.subst (Term.app _ _) _ = _
    rw [embS]
    show Term.app _ (fun _ x => (Term.var x).subst _) = _
    congr 1
    funext s x
    exact ofMap_ext (T := P.tilde) (Δ := Γ.map Sum.inr) Sum.inr (S.dom f)
      (fun _ y => (a y).translateV (Signature.Hom.toKHom P.inclSig))
      (fun _ y => embS P (a y)) (fun _ y => ih y) x


theorem Var.sort_map {α β : Type u} (g : α → β) (l : List α) {s : β} (x : Var (l.map g) s) :
    ∃ s0, g s0 = s :=
  let ⟨s0, _, h, _⟩ := Var.map_surj g l x
  ⟨s0, h⟩

/-- A term of sort `inl a` over a context of the form `Γ.map inr` cannot exist. -/
theorem noG {Γ : Ctx S} {s' : P.tilde.Srt} (t : Term P.tilde (Γ.map Sum.inr) s') :
    ∀ a : G, s' ≠ Sum.inl a := by
  induction t with
  | var x =>
    intro a h
    obtain ⟨s0, h0⟩ := Var.sort_map Sum.inr Γ x
    rw [h] at h0
    exact Sum.inr_ne_inl h0
  | app f args ih =>
    intro a h
    rcases f with e | att | f
    · exact ih (s := Sum.inl e.1) Var.zero e.1 rfl
    · exact ih (s := Sum.inl (P.src att)) Var.zero (P.src att) rfl
    · exact absurd h (by simp [ProfSig.tilde])

theorem ofMap_eq_of {α : Type u} {T : Signature.{u}} {Δ : Ctx T} (g : α → T.Srt) (l : List α)
    (h : ∀ ⦃s : α⦄, Var l s → Term T Δ (g s)) (k : CtxHom Δ (l.map g))
    (e : ∀ ⦃s : α⦄ (y : Var l s), k (Var.map g y) = h y) :
    CtxHom.ofMap g l h = k := by
  funext s x
  obtain ⟨s0, y, rfl, rfl⟩ := Var.map_surj g l x
  exact (ofMap_map_var g l h y).trans (e y).symm

/-- Purity: a term of sort `inr s` over `Γ.map inr` is (the image of) a `Σ`-term. -/
theorem pure_inr {Γ : Ctx S} {s' : P.tilde.Srt} (t : Term P.tilde (Γ.map Sum.inr) s') :
    ∀ (s : S.Srt) (h : s' = Sum.inr s), ∃ u : Term S Γ s, HEq (embS P u) t := by
  induction t with
  | var x =>
    intro s h
    subst h
    obtain ⟨s0, x0, h0, hx⟩ := Var.map_surj Sum.inr Γ x
    have h1 : s0 = s := Sum.inr.inj h0
    subst h1
    have hx' : Var.map Sum.inr x0 = x := hx
    subst hx'
    exact ⟨.var x0, HEq.rfl⟩
  | app f args ih =>
    intro s h
    rcases f with e | att | f
    · exact absurd h (by simp [ProfSig.tilde])
    · exact (noG P (args Var.zero) _ rfl).elim
    · have h1 : S.cod f = s := Sum.inr.inj h
      subst h1
      refine ⟨.app f (fun s0 y => (ih (s := Sum.inr s0) (Var.map Sum.inr y) s0 rfl).choose), ?_⟩
      refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1
      exact ofMap_eq_of (T := P.tilde) (Δ := Γ.map Sum.inr) Sum.inr (S.dom f) _ _
        (fun _ y => (eq_of_heq (ih (Var.map Sum.inr y) _ rfl).choose_spec).symm)


/-- Environments on a mapped context from a family of values. -/
def Env.ofMap {α : Type u} {T : Signature.{u}} {car : T.Srt → Type u} (g : α → T.Srt) :
    (l : List α) → (∀ ⦃s : α⦄, Var l s → car (g s)) → Env car (l.map g)
  | [], _ => fun _ x => nomatch x
  | _ :: l, h => fun _ x =>
    match x with
    | .zero => h .zero
    | .succ y => Env.ofMap g l (fun _ z => h z.succ) y

theorem Env.ofMap_map {α : Type u} {T : Signature.{u}} {car : T.Srt → Type u} (g : α → T.Srt)
    (l : List α) (h : ∀ ⦃s : α⦄, Var l s → car (g s)) {s : α} (y : Var l s) :
    Env.ofMap g l h (Var.map g y) = h y := by
  induction y with
  | zero => rfl
  | succ y ih => exact ih (fun _ z => h (.succ z))

variable (ES : Set (Equation S)) (Γ : Ctx S)

/-- The `E_Σ`-congruence on `Σ`-terms of a context, as a setoid. -/
def sigSetoid (s : S.Srt) : Setoid (Term S Γ s) :=
  ⟨fun t t' => Provable ES t t', ⟨fun t => .refl t, .symm, .trans⟩⟩

/-- Carriers of the `Σ`-term model: empty on `G`-sorts, terms mod `E_Σ` on `Σ`-sorts. -/
def sigCar : P.tilde.Srt → Type u :=
  Sum.elim (fun _ => PEmpty.{u + 1}) (fun s => Quotient (sigSetoid ES Γ s))

/-- Operations of the `Σ`-term model. -/
noncomputable def sigOp : (f : P.tilde.Sym) → Env (sigCar P ES Γ) (P.tilde.dom f) → sigCar P ES Γ (P.tilde.cod f)
  | .inl e, ρ => PEmpty.elim (ρ (s := .inl e.1) Var.zero : PEmpty.{u + 1})
  | .inr (.inl att), ρ => PEmpty.elim (ρ (s := .inl (P.src att)) Var.zero : PEmpty.{u + 1})
  | .inr (.inr f), ρ =>
    (Quotient.mk (sigSetoid ES Γ (S.cod f))
      (Term.app f (fun s0 y =>
        Quotient.out (s := sigSetoid ES Γ s0) (ρ (s := .inr s0) (Var.map Sum.inr y)))) :
      Quotient (sigSetoid ES Γ (S.cod f)))

/-- The `Σ`-term model (empty on `G`-sorts). -/
noncomputable def sigModel : Interp P.tilde := ⟨sigCar P ES Γ, sigOp P ES Γ⟩

end Sigma

section SigmaEval

variable {G : Type u} [Quiver.{u} G] {S : Signature.{u}} (P : ProfSig G S)
  (ES : Set (Equation S)) (Γ : Ctx S)

/-- The substitution read off an environment. -/
noncomputable def sigSubst {Δ : Ctx S} (ρ : Env (sigModel P ES Γ).car (Δ.map Sum.inr)) :
    CtxHom Γ Δ := fun s0 y =>
  Quotient.out (s := sigSetoid ES Γ s0) (ρ (s := .inr s0) (Var.map Sum.inr y))

theorem sig_eval_embS {Δ : Ctx S} (ρ : Env (sigModel P ES Γ).car (Δ.map Sum.inr)) {s : S.Srt}
    (u : Term S Δ s) :
    (embS P u).eval (sigModel P ES Γ) ρ =
      (Quotient.mk (sigSetoid ES Γ s) (u.subst (sigSubst P ES Γ ρ)) :
        Quotient (sigSetoid ES Γ s)) := by
  induction u with
  | var x =>
    show ρ (Var.map Sum.inr x) = Quotient.mk _ (sigSubst P ES Γ ρ x)
    exact (Quotient.out_eq (s := sigSetoid ES Γ _) (ρ (Var.map Sum.inr x))).symm
  | app f a ih =>
    show Quotient.mk _ (Term.app f (fun s0 y => Quotient.out (s := sigSetoid ES Γ s0)
        (Term.eval (sigModel P ES Γ) ρ
          (CtxHom.ofMap (T := P.tilde) Sum.inr (S.dom f) (fun _ y => embS P (a y))
            (Var.map Sum.inr y))))) =
      Quotient.mk _ (Term.app f (fun _ y => (a y).subst (sigSubst P ES Γ ρ)))
    apply Quotient.sound
    refine Provable.congr f (fun s0 y => ?_)
    have e1 : Term.eval (sigModel P ES Γ) ρ
        (CtxHom.ofMap (T := P.tilde) Sum.inr (S.dom f) (fun _ y => embS P (a y))
          (Var.map Sum.inr y)) =
        (Quotient.mk (sigSetoid ES Γ s0) ((a y).subst (sigSubst P ES Γ ρ)) :
          Quotient (sigSetoid ES Γ s0)) := by
      have h0 : CtxHom.ofMap (T := P.tilde) Sum.inr (S.dom f) (fun _ y => embS P (a y))
          (Var.map Sum.inr y) = embS P (a y) := ofMap_map_var _ _ _ y
      exact (congrArg (fun t => Term.eval (sigModel P ES Γ) ρ t) h0).trans (ih y)
    show Provable ES (Quotient.out (s := sigSetoid ES Γ s0) _) _
    rw [e1]
    exact Quotient.exact (Quotient.out_eq (s := sigSetoid ES Γ s0) _)

end SigmaEval



section SigmaMain

variable {G : Type u} [Quiver.{u} G] {S : Signature.{u}} (P : ProfSig G S)
  (ES : Set (Equation S))

/-- Shape of the equations of `E_Υ̃` as seen by the `Σ`-term model. -/
def SigGood (E' : Set (Equation P.tilde)) : Prop :=
  ∀ e ∈ E', (∃ a, e.srt = Sum.inl a) ∨ (∃ a, e.ctx = [Sum.inl a]) ∨
    ∃ e0 ∈ ES, e = e0.translateK (Signature.Hom.toKHom P.inclSig)

theorem sigModel_sat (E' : Set (Equation P.tilde)) (hE : SigGood P ES E') (Γ : Ctx S) :
    (sigModel P ES Γ).Sat E' := by
  intro e he ρ
  rcases hE e he with ⟨a, h⟩ | ⟨a, h⟩ | ⟨e0, h0, rfl⟩
  · have : IsEmpty ((sigModel P ES Γ).car e.srt) := by
      rw [h]; exact ⟨fun x => PEmpty.elim (x : PEmpty.{u + 1})⟩
    exact (this.false (e.lhs.eval (sigModel P ES Γ) ρ)).elim
  · have x : Var e.ctx (Sum.inl a) := h ▸ Var.zero
    exact PEmpty.elim (ρ x : PEmpty.{u + 1})
  · have l1 := (congrArg (Term.eval (sigModel P ES Γ) ρ) (translateV_inclSig P e0.lhs)).trans
      (sig_eval_embS P ES Γ ρ e0.lhs)
    have r1 := (congrArg (Term.eval (sigModel P ES Γ) ρ) (translateV_inclSig P e0.rhs)).trans
      (sig_eval_embS P ES Γ ρ e0.rhs)
    exact l1.trans ((Quotient.sound (Provable.subst (Provable.ax e0 h0)
      (sigSubst P ES Γ ρ))).trans r1.symm)

theorem sig_reflect (E' : Set (Equation P.tilde)) (hE : SigGood P ES E') {Γ : Ctx S} {s : S.Srt}
    {u u' : Term S Γ s} (h : Provable E' (embS P u) (embS P u')) : Provable ES u u' := by
  let ρ0 : Env (sigModel P ES Γ).car (Γ.map Sum.inr) :=
    Env.ofMap (car := (sigModel P ES Γ).car) Sum.inr Γ
      (fun s x => (Quotient.mk (sigSetoid ES Γ s) (Term.var x) : Quotient (sigSetoid ES Γ s)))
  have h1 := Interp.eval_eq_of_provable (sigModel_sat P ES E' hE Γ) h ρ0
  rw [sig_eval_embS, sig_eval_embS] at h1
  have h2 : Provable ES (u.subst (sigSubst P ES Γ ρ0)) (u'.subst (sigSubst P ES Γ ρ0)) :=
    Quotient.exact h1
  have hσ : ∀ ⦃s0 : S.Srt⦄ (y : Var Γ s0), Provable ES (sigSubst P ES Γ ρ0 y)
      (CtxHom.id Γ y) := by
    intro s0 y
    show Provable ES (Quotient.out (s := sigSetoid ES Γ s0)
      (Env.ofMap (car := (sigModel P ES Γ).car) Sum.inr Γ
        (fun s x => (Quotient.mk (sigSetoid ES Γ s) (Term.var x) :
          Quotient (sigSetoid ES Γ s))) (Var.map Sum.inr y))) (Term.var y)
    have e : (Env.ofMap (car := (sigModel P ES Γ).car) (T := P.tilde) Sum.inr Γ
        (fun s x => (Quotient.mk (sigSetoid ES Γ s) (Term.var x) :
          Quotient (sigSetoid ES Γ s))) (Var.map Sum.inr y) :
          Quotient (sigSetoid ES Γ s0)) =
        Quotient.mk (sigSetoid ES Γ s0) (Term.var y) := Env.ofMap_map _ _ _ y
    exact Quotient.exact ((Quotient.out_eq (s := sigSetoid ES Γ s0) _).trans e)
  have k1 := Provable.subst_right u hσ
  have k2 := Provable.subst_right u' hσ
  rw [Term.subst_id] at k1 k2
  exact k1.symm.trans (h2.trans k2)

end SigmaMain


section SigmaFunctor

variable {G : Type u} [Quiver.{u} G] {S : Signature.{u}} (P : ProfSig G S)
  {ES : Set (Equation S)} {E' : Set (Equation P.tilde)}

theorem mapK_map {S T : Signature.{u}} (F : KHom S T) {E : Set (Equation S)}
    {E' : Set (Equation T)} (hF : F.Resp E E') {X Y : Cxt S} (σ : X ⟶ Y) :
    (CxtE.mapK F hF).map ((Quotient.functor (homRel E)).map σ) =
      (Quotient.functor (homRel E')).map (CtxHom.translate F σ) := rfl

theorem sigMapK_full (hF : (Signature.Hom.toKHom P.inclSig).Resp ES E') :
    (CxtE.mapK (Signature.Hom.toKHom P.inclSig) hF).Full where
  map_surjective {X Y} f := by
    obtain ⟨σ', rfl⟩ : ∃ σ' : (⟨X.as.ctx.map Sum.inr⟩ : Cxt P.tilde) ⟶ ⟨Y.as.ctx.map Sum.inr⟩,
        (Quotient.functor (homRel E')).map σ' = f := ⟨Quot.out f, Quot.out_eq f⟩
    let τ : CtxHom X.as.ctx Y.as.ctx := fun s y =>
      (pure_inr P (σ' (Var.map Sum.inr y)) s rfl).choose
    refine ⟨(Quotient.functor (homRel ES)).map (X := X.as) (Y := Y.as) τ, ?_⟩
    rw [mapK_map]
    refine congrArg _ ?_
    funext s z
    obtain ⟨s0, y, rfl, rfl⟩ := Var.map_surj Sum.inr Y.as.ctx z
    refine (ofMap_map_var _ _ _ y).trans ?_
    refine (translateV_inclSig P (τ y)).trans ?_
    exact eq_of_heq (pure_inr P (σ' (Var.map Sum.inr y)) s0 rfl).choose_spec

theorem sigMapK_faithful (hF : (Signature.Hom.toKHom P.inclSig).Resp ES E')
    (hE : SigGood P ES E') :
    (CxtE.mapK (Signature.Hom.toKHom P.inclSig) hF).Faithful where
  map_injective {X Y} f g hfg := by
    obtain ⟨σ, rfl⟩ : ∃ σ : X.as ⟶ Y.as, (Quotient.functor (homRel ES)).map σ = f :=
      ⟨Quot.out f, Quot.out_eq f⟩
    obtain ⟨τ, rfl⟩ : ∃ τ : X.as ⟶ Y.as, (Quotient.functor (homRel ES)).map τ = g :=
      ⟨Quot.out g, Quot.out_eq g⟩
    rw [mapK_map, mapK_map] at hfg
    have h1 := (Quotient.functor_map_eq_iff (homRel E') _ _).1 hfg
    refine (Quotient.functor_map_eq_iff (homRel ES) _ _).2 (fun s y => ?_)
    have h2 := h1 (Var.map Sum.inr y)
    have e1 : (CtxHom.translate (Signature.Hom.toKHom P.inclSig) σ) (Var.map Sum.inr y) =
        embS P (σ y) :=
      (ofMap_map_var _ _ _ y).trans (translateV_inclSig P (σ y))
    have e2 : (CtxHom.translate (Signature.Hom.toKHom P.inclSig) τ) (Var.map Sum.inr y) =
        embS P (τ y) :=
      (ofMap_map_var _ _ _ y).trans (translateV_inclSig P (τ y))
    rw [e1, e2] at h2
    exact sig_reflect P ES E' hE h2

end SigmaFunctor


/-! ### The graph side -/

section Graph

variable {G : Type u} [Quiver.{u} G] {S : Signature.{u}} (P : ProfSig G S)

local notation "GS" => Signature.ofQuiver G
local notation "inlG" => (Sum.inl : G → G ⊕ S.Srt)

/-- Embed a `G`-term into `Υ̃` (variables mapped along `inl`). -/
def embG {Γ : Ctx GS} : {s : Signature.Srt GS} → Term GS Γ s → Term P.tilde (Γ.map inlG) (.inl s)
  | _, .var x => .var (Var.map inlG x)
  | _, .app f a =>
    @Term.app P.tilde _ (Sum.inl f)
      (CtxHom.ofMap (T := P.tilde) inlG (Signature.dom GS f) (fun _ y => embG (a y)))

theorem translateV_inclGraph {Γ : Ctx GS} {s : Signature.Srt GS} (t : Term GS Γ s) :
    t.translateV (Signature.Hom.toKHom P.inclGraph) = embG P t := by
  induction t with
  | var x =>
    rw [Term.translateV, Term.translate]; rfl
  | app f a ih =>
    show Term.subst (Term.app _ _) _ = _
    rw [embG]
    show Term.app _ (fun _ x => (Term.var x).subst _) = _
    congr 1
    funext s x
    exact ofMap_ext (T := P.tilde) (Δ := Γ.map inlG) inlG (Signature.dom GS f)
      (fun _ y => (a y).translateV (Signature.Hom.toKHom P.inclGraph))
      (fun _ y => embG P (a y)) (fun _ y => ih y) x

/-- Purity: a term of sort `inl s` over `Γ.map inl` is (the image of) a `G`-term. -/
theorem pure_inl {Γ : Ctx GS} {s' : P.tilde.Srt} (t : Term P.tilde (Γ.map inlG) s') :
    ∀ (s : G) (h : s' = inlG s), ∃ u : Term GS Γ s, HEq (embG P u) t := by
  induction t with
  | var x =>
    intro s h
    subst h
    obtain ⟨s0, x0, h0, hx⟩ := Var.map_surj inlG Γ x
    have h1 : s0 = s := Sum.inl.inj h0
    subst h1
    have hx' : Var.map inlG x0 = x := hx
    subst hx'
    exact ⟨.var x0, HEq.rfl⟩
  | app f args ih =>
    intro s h
    rcases f with e | att | f
    · have h1 : e.2.1 = s := Sum.inl.inj h
      subst h1
      refine ⟨@Term.app GS Γ e (fun s0 y => (ih (s := inlG s0) (Var.map inlG y) s0 rfl).choose), ?_⟩
      refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1
      exact ofMap_eq_of (T := P.tilde) (Δ := Γ.map inlG) inlG (Signature.dom GS e) _ _
        (fun _ y => (eq_of_heq (ih (Var.map inlG y) _ rfl).choose_spec).symm)
    · exact absurd h (by simp [ProfSig.tilde])
    · exact absurd h (by simp [ProfSig.tilde])

variable (EG : Set (Equation (Signature.ofQuiver G))) (Γ : Ctx (Signature.ofQuiver G))
include EG Γ

/-- The `E_G`-congruence on `G`-terms of a context, as a setoid. -/
def grSetoid (EG : Set (Equation GS)) (Γ : Ctx GS) (s : G) : Setoid (Term GS Γ s) :=
  ⟨fun t t' => Provable EG t t', ⟨fun t => .refl t, .symm, .trans⟩⟩

/-- Carriers of the `G`-term model: terms mod `E_G` on `G`-sorts, a point on `Σ`-sorts. -/
def grCar (EG : Set (Equation GS)) (Γ : Ctx GS) : P.tilde.Srt → Type u :=
  Sum.elim (fun a => Quotient (grSetoid EG Γ a)) (fun _ => PUnit.{u + 1})

/-- Operations of the `G`-term model. -/
noncomputable def grOp (EG : Set (Equation GS)) (Γ : Ctx GS) : (f : P.tilde.Sym) → Env (grCar P EG Γ) (P.tilde.dom f) →
    grCar P EG Γ (P.tilde.cod f)
  | .inl e, ρ =>
    (Quotient.mk (grSetoid EG Γ e.2.1)
      (@Term.app GS Γ e (fun s0 (y : Var (Signature.dom GS e) s0) =>
        Quotient.out (s := grSetoid EG Γ s0)
          (ρ (s := .inl s0) (Var.map inlG y : Var ((Signature.dom GS e).map inlG) _)))) :
      Quotient (grSetoid EG Γ e.2.1))
  | .inr (.inl _), _ => (PUnit.unit : PUnit.{u + 1})
  | .inr (.inr _), _ => (PUnit.unit : PUnit.{u + 1})

/-- The `G`-term model (a point on `Σ`-sorts). -/
noncomputable def grModel (EG : Set (Equation GS)) (Γ : Ctx GS) : Interp P.tilde := ⟨grCar P EG Γ, grOp P EG Γ⟩

/-- The substitution read off an environment. -/
noncomputable def grSubst (EG : Set (Equation GS)) (Γ : Ctx GS) {Δ : Ctx GS} (ρ : Env (grModel P EG Γ).car (Δ.map inlG)) :
    CtxHom Γ Δ := fun s0 y =>
  Quotient.out (s := grSetoid EG Γ s0) (ρ (s := .inl s0) (Var.map inlG y))

theorem gr_eval_embG {Δ : Ctx GS} (ρ : Env (grModel P EG Γ).car (Δ.map inlG)) {s : Signature.Srt GS}
    (u : Term GS Δ s) :
    (embG P u).eval (grModel P EG Γ) ρ =
      (Quotient.mk (grSetoid EG Γ s) (u.subst (grSubst P EG Γ ρ)) :
        Quotient (grSetoid EG Γ s)) := by
  induction u with
  | var x =>
    show ρ (Var.map inlG x) = Quotient.mk _ (grSubst P EG Γ ρ x)
    exact (Quotient.out_eq (s := grSetoid EG Γ _) (ρ (Var.map inlG x))).symm
  | app f a ih =>
    show Quotient.mk _ (Term.app f (fun s0 y => Quotient.out (s := grSetoid EG Γ s0)
        (Term.eval (grModel P EG Γ) ρ
          (CtxHom.ofMap (T := P.tilde) inlG (Signature.dom GS f) (fun _ y => embG P (a y))
            (Var.map inlG y))))) =
      Quotient.mk _ (Term.app f (fun _ y => (a y).subst (grSubst P EG Γ ρ)))
    apply Quotient.sound
    refine Provable.congr f (fun s0 y => ?_)
    have e1 : Term.eval (grModel P EG Γ) ρ
        (CtxHom.ofMap (T := P.tilde) inlG (Signature.dom GS f) (fun _ y => embG P (a y))
          (Var.map inlG y)) =
        (Quotient.mk (grSetoid EG Γ s0) ((a y).subst (grSubst P EG Γ ρ)) :
          Quotient (grSetoid EG Γ s0)) := by
      have h0 : CtxHom.ofMap (T := P.tilde) inlG (Signature.dom GS f) (fun _ y => embG P (a y))
          (Var.map inlG y) = embG P (a y) := ofMap_map_var _ _ _ y
      exact (congrArg (fun t => Term.eval (grModel P EG Γ) ρ t) h0).trans (ih y)
    show Provable EG (Quotient.out (s := grSetoid EG Γ s0) _) _
    rw [e1]
    exact Quotient.exact (Quotient.out_eq (s := grSetoid EG Γ s0) _)

/-- Shape of the equations of `E_Υ̃` as seen by the `G`-term model. -/
def GrGood (E' : Set (Equation P.tilde)) : Prop :=
  ∀ e ∈ E', (∃ a, e.srt = Sum.inr a) ∨
    ∃ e0 ∈ EG, e = e0.translateK (Signature.Hom.toKHom P.inclGraph)

theorem grModel_sat (E' : Set (Equation P.tilde)) (hE : GrGood P EG E') :
    (grModel P EG Γ).Sat E' := by
  intro e he ρ
  rcases hE e he with ⟨a, h⟩ | ⟨e0, h0, rfl⟩
  · have : Subsingleton ((grModel P EG Γ).car e.srt) := by
      rw [h]; exact ⟨fun x y => rfl⟩
    exact this.elim _ _
  · have l1 := (congrArg (Term.eval (grModel P EG Γ) ρ) (translateV_inclGraph P e0.lhs)).trans
      (gr_eval_embG (Δ := e0.ctx) P EG Γ ρ e0.lhs)
    have r1 := (congrArg (Term.eval (grModel P EG Γ) ρ) (translateV_inclGraph P e0.rhs)).trans
      (gr_eval_embG (Δ := e0.ctx) P EG Γ ρ e0.rhs)
    exact l1.trans ((Quotient.sound (Provable.subst (Provable.ax e0 h0)
      (grSubst P EG Γ ρ))).trans r1.symm)

theorem gr_reflect (E' : Set (Equation P.tilde)) (hE : GrGood P EG E') {s : Signature.Srt GS}
    {u u' : Term GS Γ s} (h : Provable E' (embG P u) (embG P u')) : Provable EG u u' := by
  let ρ0 : Env (grModel P EG Γ).car (Γ.map inlG) :=
    Env.ofMap (car := (grModel P EG Γ).car) inlG Γ
      (fun s x => (Quotient.mk (grSetoid EG Γ s) (Term.var x) : Quotient (grSetoid EG Γ s)))
  have h1 := Interp.eval_eq_of_provable (grModel_sat P EG Γ E' hE) h ρ0
  rw [gr_eval_embG (Δ := Γ), gr_eval_embG (Δ := Γ)] at h1
  have h2 : Provable EG (u.subst (grSubst P EG Γ ρ0)) (u'.subst (grSubst P EG Γ ρ0)) :=
    Quotient.exact h1
  have hσ : ∀ ⦃s0 : Signature.Srt GS⦄ (y : Var Γ s0), Provable EG (grSubst P EG Γ ρ0 y)
      (CtxHom.id Γ y) := by
    intro s0 y
    show Provable EG (Quotient.out (s := grSetoid EG Γ s0)
      (Env.ofMap (car := (grModel P EG Γ).car) inlG Γ
        (fun s x => (Quotient.mk (grSetoid EG Γ s) (Term.var x) :
          Quotient (grSetoid EG Γ s))) (Var.map inlG y))) (Term.var y)
    have e : (Env.ofMap (car := (grModel P EG Γ).car) (T := P.tilde) inlG Γ
        (fun s x => (Quotient.mk (grSetoid EG Γ s) (Term.var x) :
          Quotient (grSetoid EG Γ s))) (Var.map inlG y) :
          Quotient (grSetoid EG Γ s0)) =
        Quotient.mk (grSetoid EG Γ s0) (Term.var y) := Env.ofMap_map _ _ _ y
    exact Quotient.exact ((Quotient.out_eq (s := grSetoid EG Γ s0) _).trans e)
  have k1 := Provable.subst_right u hσ
  have k2 := Provable.subst_right u' hσ
  rw [Term.subst_id] at k1 k2
  exact k1.symm.trans (h2.trans k2)

end Graph

section GraphFunctor

variable {G : Type u} [Quiver.{u} G] {S : Signature.{u}} (P : ProfSig G S)
  {EG : Set (Equation (Signature.ofQuiver G))} {E' : Set (Equation P.tilde)}
local notation "GS" => Signature.ofQuiver G
local notation "inlG" => (Sum.inl : G → G ⊕ S.Srt)

theorem grMapK_full (hF : (Signature.Hom.toKHom P.inclGraph).Resp EG E') :
    (CxtE.mapK (Signature.Hom.toKHom P.inclGraph) hF).Full where
  map_surjective {X Y} f := by
    obtain ⟨σ', rfl⟩ : ∃ σ' : (⟨X.as.ctx.map inlG⟩ : Cxt P.tilde) ⟶ ⟨Y.as.ctx.map inlG⟩,
        (Quotient.functor (homRel E')).map σ' = f := ⟨Quot.out f, Quot.out_eq f⟩
    let τ : CtxHom X.as.ctx Y.as.ctx := fun s y =>
      (pure_inl P (σ' (Var.map inlG y)) s rfl).choose
    refine ⟨(Quotient.functor (homRel EG)).map (X := X.as) (Y := Y.as) τ, ?_⟩
    rw [mapK_map]
    refine congrArg _ ?_
    funext s z
    obtain ⟨s0, y, rfl, rfl⟩ := Var.map_surj inlG Y.as.ctx z
    refine (ofMap_map_var _ _ _ y).trans ?_
    refine (translateV_inclGraph P (τ y)).trans ?_
    exact eq_of_heq (pure_inl P (σ' (Var.map inlG y)) s0 rfl).choose_spec

theorem grMapK_faithful (hF : (Signature.Hom.toKHom P.inclGraph).Resp EG E')
    (hE : GrGood P EG E') :
    (CxtE.mapK (Signature.Hom.toKHom P.inclGraph) hF).Faithful where
  map_injective {X Y} f g hfg := by
    obtain ⟨σ, rfl⟩ : ∃ σ : X.as ⟶ Y.as, (Quotient.functor (homRel EG)).map σ = f :=
      ⟨Quot.out f, Quot.out_eq f⟩
    obtain ⟨τ, rfl⟩ : ∃ τ : X.as ⟶ Y.as, (Quotient.functor (homRel EG)).map τ = g :=
      ⟨Quot.out g, Quot.out_eq g⟩
    rw [mapK_map, mapK_map] at hfg
    have h1 := (Quotient.functor_map_eq_iff (homRel E') _ _).1 hfg
    refine (Quotient.functor_map_eq_iff (homRel EG) _ _).2 (fun s y => ?_)
    have h2 := h1 (Var.map inlG y)
    have e1 : (CtxHom.translate (Signature.Hom.toKHom P.inclGraph) σ) (Var.map inlG y) =
        embG P (σ y) :=
      (ofMap_map_var _ _ _ y).trans (translateV_inclGraph P (σ y))
    have e2 : (CtxHom.translate (Signature.Hom.toKHom P.inclGraph) τ) (Var.map inlG y) =
        embG P (τ y) :=
      (ofMap_map_var _ _ _ y).trans (translateV_inclGraph P (τ y))
    rw [e1, e2] at h2
    exact gr_reflect P EG _ E' hE h2

end GraphFunctor

end AlgDB.Syntax
