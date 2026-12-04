import AlgDB.Syntax.Term

/-!
# Definition 4.15 (the Kleisli category `ASig*`)

Paper, Def 4.15, paraphrased: ASig∗ is the Kleisli category of the monad that the adjunction Cxt ⊣ U of Remark 4.14 induces on ASig. It is defined like ASig in Definition 4.3, except that a morphism F : Σ → Σ′ may send a function symbol f : (s₁, …, sₙ) → s′ to an arbitrary term over Σ′ in variables x₁ : F(s₁), …, xₙ : F(sₙ) of sort F(s′). Composition of such morphisms is given by substitution.
(`ref/paper.txt`, lines 2036-2049)

We use the concrete description (per the blueprint row), not the Kleisli construction.
All data below is cast-free: translating a term along `F` uses a variable-to-term map `ρ`
(`Term.translate`), and the mapped argument lists are handled by `CtxHom.ofMap`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

/-- Rename a variable along a map of sorts: `Var l s → Var (l.map g) (g s)`. -/
def Var.map {α β : Type u} (g : α → β) : {l : List α} → {s : α} → Var l s → Var (l.map g) (g s)
  | _ :: _, _, .zero => .zero
  | _ :: _, _, .succ x => .succ (Var.map g x)

/-- `Var (l.map F) s → Var (l.map (G ∘ F)) (G s)`. -/
def Var.mapComp {α β γ : Type u} (F : α → β) (G : β → γ) :
    (l : List α) → {s : β} → Var (l.map F) s → Var (l.map (G ∘ F)) (G s)
  | [], _, x => nomatch x
  | _ :: _, _, .zero => .zero
  | _ :: l, _, .succ x => .succ (Var.mapComp F G l x)

/-- A context morphism into a mapped list `l.map g`, from one term per variable of `l`. -/
def CtxHom.ofMap {α : Type u} {T : Signature.{u}} {Δ : Ctx T} (g : α → T.Srt) :
    (l : List α) → (∀ ⦃s : α⦄, Var l s → Term T Δ (g s)) → CtxHom Δ (l.map g)
  | [], _ => fun _ x => nomatch x
  | _ :: l, h => fun _ x =>
    match x with
    | .zero => h .zero
    | .succ y => CtxHom.ofMap g l (fun _ z => h z.succ) y

/-- A morphism `Σ → Σ'` of `ASig*`: sorts to sorts, symbols to terms over `Σ'`. -/
structure KHom (S T : Signature.{u}) where
  /-- `F_S : S_Σ → S_Σ'` -/
  onSrt : S.Srt → T.Srt
  /-- `F_Φ f` is a term `x₁ : F_S s₁, …, xₙ : F_S sₙ ⊢ F_Φ f : F_S s'` over `Σ'` -/
  onSym : ∀ f : S.Sym, Term T ((S.dom f).map onSrt) (onSrt (S.cod f))

/-- Translate a term over `Σ` along `F : Σ → Σ'`, sending each variable `x` to the term `ρ x`. -/
def Term.translate {S T : Signature.{u}} (F : KHom S T) {Γ : Ctx S} {Δ : Ctx T}
    (ρ : ∀ ⦃s : S.Srt⦄, Var Γ s → Term T Δ (F.onSrt s)) :
    {s : S.Srt} → Term S Γ s → Term T Δ (F.onSrt s)
  | _, .var x => ρ x
  | _, .app f a =>
    (F.onSym f).subst (CtxHom.ofMap F.onSrt (S.dom f) (fun _ y => Term.translate F ρ (a y)))

/-! Helper lemmas for the laws (no statements above are changed). -/

theorem ofMap_map_var {α : Type u} {T : Signature.{u}} {Δ : Ctx T} (g : α → T.Srt)
    (l : List α) (h : ∀ ⦃s : α⦄, Var l s → Term T Δ (g s)) {s : α} (y : Var l s) :
    CtxHom.ofMap g l h (Var.map g y) = h y := by
  induction y with
  | zero => rfl
  | succ y ih => exact ih (fun _ z => h (.succ z))

theorem mapComp_id_map {α β : Type u} (g : α → β) :
    (l : List α) → {s : α} → (x : Var l s) → Var.mapComp id g l (Var.map id x) = Var.map g x
  | [], _, x => nomatch x
  | _ :: _, _, .zero => rfl
  | _ :: l, _, .succ x => congrArg Var.succ (mapComp_id_map g l x)

theorem mapComp_id_right {α β : Type u} (F : α → β) :
    (l : List α) → {s : β} → (z : Var (l.map F) s) → Var.mapComp F id l z = z
  | [], _, z => nomatch z
  | _ :: _, _, .zero => rfl
  | _ :: l, _, .succ z => congrArg Var.succ (mapComp_id_right F l z)

theorem ofMap_var_eq {α : Type u} {T : Signature.{u}} {Δ : Ctx T} (g : α → T.Srt) :
    (l : List α) → (ι : ∀ ⦃s : α⦄, Var l s → Var Δ (g s)) →
    (ι' : ∀ ⦃s : T.Srt⦄, Var (l.map g) s → Var Δ s) →
    (∀ ⦃s : α⦄ (x : Var l s), ι' (Var.map g x) = ι x) →
    ∀ ⦃s : T.Srt⦄ (z : Var (l.map g) s), CtxHom.ofMap g l (fun _ x => Term.var (ι x)) z = Term.var (ι' z)
  | [], _, _, _ => fun _ z => nomatch z
  | _ :: l, ι, ι', hι => fun _ z => match z with
    | .zero => congrArg Term.var (hι .zero).symm
    | .succ z => ofMap_var_eq g l (fun _ x => ι (.succ x)) (fun _ z' => ι' (.succ z'))
        (fun _ x => hι (.succ x)) z

namespace KHom

/-- The identity of `ASig*`: `f ↦ f(x₁, …, xₙ)`. -/
def id (S : Signature.{u}) : KHom S S where
  onSrt := _root_.id
  onSym f := Term.app f (fun _ x => .var (Var.map _root_.id x))

/-- Translating along the identity morphism is substitution by the given variable map. -/
theorem translate_id_eq_subst {T : Signature.{u}} {Γ Δ : Ctx T} {s : T.Srt} (t : Term T Γ s)
    (ρ : CtxHom Δ Γ) : Term.translate (KHom.id T) (fun _ y => ρ y) t = t.subst ρ := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show Term.subst (Term.app f (fun _ x => Term.var (Var.map _root_.id x)))
        (CtxHom.ofMap _root_.id (T.dom f)
          (fun _ y => Term.translate (KHom.id T) (fun _ z => ρ z) (a y)))
      = Term.app f (fun _ x => (a x).subst ρ)
    show Term.app f (fun _ x => (Term.var (Var.map _root_.id x)).subst _)
      = Term.app f (fun _ x => (a x).subst ρ)
    congr 1
    funext s x
    rw [Term.subst_var]
    exact (ofMap_map_var _ _ _ x).trans (ih x)

/-- Composition in `ASig*`, by substitution. -/
def comp {S T U : Signature.{u}} (F : KHom S T) (G : KHom T U) : KHom S U where
  onSrt := G.onSrt ∘ F.onSrt
  onSym f := (F.onSym f).translate G (fun _ y => .var (Var.mapComp F.onSrt G.onSrt (S.dom f) y))

theorem id_comp {S T : Signature.{u}} (F : KHom S T) : comp (id S) F = F := by
  have hσ : ∀ f : S.Sym, (comp (id S) F).onSym f = F.onSym f := by
    intro f
    have hc : CtxHom.ofMap F.onSrt (S.dom f)
        (fun _ x => Term.var (Var.mapComp _root_.id F.onSrt (S.dom f) (Var.map _root_.id x)))
        = CtxHom.id ((S.dom f).map F.onSrt) := by
      funext _ z
      exact ofMap_var_eq (Δ := (S.dom f).map (F.onSrt ∘ _root_.id)) F.onSrt (S.dom f)
        (fun _ x => Var.mapComp _root_.id F.onSrt (S.dom f) (Var.map _root_.id x))
        (fun _ z' => z') (fun _ x => (mapComp_id_map F.onSrt (S.dom f) x).symm) z
    show Term.subst (F.onSym f)
        (CtxHom.ofMap F.onSrt (S.dom f)
          (fun _ x => Term.var (Var.mapComp _root_.id F.onSrt (S.dom f) (Var.map _root_.id x))))
      = F.onSym f
    exact (congrArg (fun σ => Term.subst (F.onSym f) σ) hc).trans (Term.subst_id _)
  cases F with
  | mk Fs Fy =>
    show KHom.mk (Fs ∘ _root_.id) (fun f => (comp (id S) (KHom.mk Fs Fy)).onSym f)
      = KHom.mk Fs Fy
    congr 1
    exact funext hσ

theorem comp_id {S T : Signature.{u}} (F : KHom S T) : comp F (id T) = F := by
  have hσ : ∀ f : S.Sym, (comp F (id T)).onSym f = F.onSym f := by
    intro f
    have hρ : (fun _ y => Term.var (Var.mapComp F.onSrt _root_.id (S.dom f) y))
        = CtxHom.id ((S.dom f).map F.onSrt) := by
      funext _ y
      exact congrArg Term.var (mapComp_id_right F.onSrt (S.dom f) y)
    show Term.translate (KHom.id T)
        (fun _ y => Term.var (Var.mapComp F.onSrt _root_.id (S.dom f) y)) (F.onSym f)
      = F.onSym f
    exact (translate_id_eq_subst (F.onSym f)
        (fun _ y => Term.var (Var.mapComp F.onSrt _root_.id (S.dom f) y))).trans
      ((congrArg (fun σ => Term.subst (F.onSym f) σ) hρ).trans (Term.subst_id _))
  cases F with
  | mk Fs Fy =>
    show KHom.mk (_root_.id ∘ Fs) (fun f => (comp (KHom.mk Fs Fy) (KHom.id T)).onSym f)
      = KHom.mk Fs Fy
    congr 1
    exact funext hσ

/-- Helper: translating a substituted term. -/
theorem translate_subst {T U : Signature.{u}} (H : KHom T U) {Γ Δ : Ctx T} {Δ' : Ctx U}
    (ρ : ∀ ⦃s : T.Srt⦄, Var Δ s → Term U Δ' (H.onSrt s)) {s : T.Srt} (t : Term T Γ s)
    (σ : CtxHom Δ Γ) :
    (t.subst σ).translate H ρ = t.translate H (fun _ y => (σ y).translate H ρ) := by
  induction t with
  | var x => rfl
  | app f a ih =>
    rw [Term.subst, Term.translate, Term.translate]
    congr 2
    funext s x
    exact ih x

/-- Helper: substituting a `ofMap`. -/
theorem ofMap_subst {α : Type u} {T : Signature.{u}} {Δ Δ' : Ctx T} (g : α → T.Srt)
    (σ : CtxHom Δ' Δ) : (l : List α) → (k : ∀ ⦃s : α⦄, Var l s → Term T Δ (g s)) →
    ∀ ⦃s : T.Srt⦄ (z : Var (l.map g) s),
      (CtxHom.ofMap g l k z).subst σ = CtxHom.ofMap g l (fun _ y => (k y).subst σ) z
  | [], _ => fun _ z => nomatch z
  | _ :: l, k => fun _ z => match z with
    | .zero => rfl
    | .succ z => ofMap_subst g σ l (fun _ y => k y.succ) z

/-- Helper: substituting after translating. -/
theorem subst_translate {T U : Signature.{u}} (H : KHom T U) {Γ : Ctx T} {Δ Δ' : Ctx U}
    (ρ : ∀ ⦃s : T.Srt⦄, Var Γ s → Term U Δ (H.onSrt s)) (σ : CtxHom Δ' Δ) {s : T.Srt}
    (t : Term T Γ s) :
    (t.translate H ρ).subst σ = t.translate H (fun _ y => (ρ y).subst σ) := by
  induction t with
  | var x => rfl
  | app f a ih =>
    rw [Term.translate, Term.translate, Term.subst_subst]
    congr 1
    funext s z
    show (Term.subst (CtxHom.ofMap H.onSrt (T.dom f) _ z) σ) = _
    rw [ofMap_subst]
    congr 1
    funext s' y
    exact ih y

/-- Helper: `ofMap` and translation. -/
theorem ofMap_translate {T U V : Signature.{u}} (G : KHom T U) (H : KHom U V) {Δ : Ctx U}
    {Δ' : Ctx V} (ρ' : ∀ ⦃s : U.Srt⦄, Var Δ s → Term V Δ' (H.onSrt s)) :
    (l : List T.Srt) → (k' : ∀ ⦃s : T.Srt⦄, Var l s → Term U Δ (G.onSrt s)) →
    (k : ∀ ⦃s : T.Srt⦄, Var l s → Term V Δ' (H.onSrt (G.onSrt s))) →
    (∀ ⦃s : T.Srt⦄ (x : Var l s), k x = (k' x).translate H ρ') →
    ∀ ⦃s : U.Srt⦄ (y : Var (l.map G.onSrt) s),
      CtxHom.ofMap (H.onSrt ∘ G.onSrt) l k (Var.mapComp G.onSrt H.onSrt l y) =
        (CtxHom.ofMap G.onSrt l k' y).translate H ρ'
  | [], _, _, _ => fun _ y => nomatch y
  | _ :: l, k', k, hk => fun _ y => match y with
    | .zero => hk .zero
    | .succ y => ofMap_translate G H ρ' l (fun _ x => k' x.succ) (fun _ x => k x.succ)
        (fun _ x => hk x.succ) y

/-- Helper: associativity of `mapComp`. -/
theorem mapComp_assoc {α β γ δ : Type u} (F : α → β) (G : β → γ) (H : γ → δ) :
    (l : List α) → {s : β} → (x : Var (l.map F) s) →
    Var.mapComp (G ∘ F) H l (Var.mapComp F G l x) = Var.mapComp F (H ∘ G) l x
  | [], _, x => nomatch x
  | _ :: _, _, .zero => rfl
  | _ :: l, _, .succ x => congrArg Var.succ (mapComp_assoc F G H l x)

/-- Helper: translation is functorial. -/
theorem translate_translate {T U V : Signature.{u}} (G : KHom T U) (H : KHom U V) {Γ : Ctx T}
    {Δ : Ctx U} {Δ' : Ctx V} (ρ : ∀ ⦃s : T.Srt⦄, Var Γ s → Term U Δ (G.onSrt s))
    (ρ' : ∀ ⦃s : U.Srt⦄, Var Δ s → Term V Δ' (H.onSrt s)) {s : T.Srt} (t : Term T Γ s) :
    (t.translate G ρ).translate H ρ' =
      t.translate (comp G H) (fun _ y => (ρ y).translate H ρ') := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show Term.translate H ρ' ((G.onSym f).subst
        (CtxHom.ofMap G.onSrt (T.dom f) (fun _ y => Term.translate G ρ (a y)))) =
      Term.subst ((G.onSym f).translate H
          (fun _ y => Term.var (Var.mapComp G.onSrt H.onSrt (T.dom f) y)))
        (CtxHom.ofMap (H.onSrt ∘ G.onSrt) (T.dom f)
          (fun _ y => Term.translate (comp G H) (fun _ y => (ρ y).translate H ρ') (a y)))
    rw [translate_subst, subst_translate]
    congr 1
    funext s z
    exact (ofMap_translate G H ρ' (T.dom f) _ _ (fun _ x => (ih x).symm) z).symm

theorem assoc {S T U V : Signature.{u}} (F : KHom S T) (G : KHom T U) (H : KHom U V) :
    comp (comp F G) H = comp F (comp G H) := by
  -- hint: prove `(t.subst σ).translate H ρ = t.translate H (fun _ y => (σ y).translate H ρ)` and
  -- `(t.translate G ρ).translate H ρ' = t.translate (comp G H) (fun _ y => (ρ y).translate H ρ')`
  -- by induction on `t`, plus the matching `CtxHom.ofMap` lemmas
  have hσ : ∀ f : S.Sym, (comp (comp F G) H).onSym f = (comp F (comp G H)).onSym f := by
    intro f
    show Term.translate H (fun _ y => Term.var (Var.mapComp (G.onSrt ∘ F.onSrt) H.onSrt (S.dom f) y))
        (Term.translate G (fun _ y => Term.var (Var.mapComp F.onSrt G.onSrt (S.dom f) y))
          (F.onSym f)) =
      Term.translate (comp G H) (fun _ y => Term.var (Var.mapComp F.onSrt (H.onSrt ∘ G.onSrt)
        (S.dom f) y)) (F.onSym f)
    rw [translate_translate]
    congr 1
    funext s y
    exact congrArg Term.var (mapComp_assoc F.onSrt G.onSrt H.onSrt (S.dom f) y)
  cases F with
  | mk Fs Fy =>
    cases G with
    | mk Gs Gy =>
      cases H with
      | mk Hs Hy =>
        show KHom.mk _ _ = KHom.mk _ _
        congr 1
        exact funext hσ

end KHom

/-- The category `ASig*` (paper Def 4.15); objects are signatures. -/
def ASigStar : Type (u + 1) := Signature.{u}

instance ASigStar.category : LargeCategory ASigStar.{u} where
  Hom := KHom
  id := KHom.id
  comp := KHom.comp
  id_comp := KHom.id_comp
  comp_id := KHom.comp_id
  assoc := KHom.assoc

end AlgDB.Syntax
