import AlgDB.Paper.D4_15
import AlgDB.Syntax.Equation
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Definition 4.20 (the category `APr` of presentations, and `Cxt : APr → ATh`)

Paper, Def 4.20, paraphrased: the category APr of algebraic presentations has objects (Σ, E), with Σ an algebraic signature and E a set of equations over Σ. A morphism F : (Σ, E) → (Σ′, E′) is a morphism F : Σ → Σ′ in ASig∗ such that F(t) ≈_{E′} F(t′) for every equation t = t′ of E. Cxt also denotes the functor APr → ATh sending (Σ, E) to Cxt_Σ/E.
(`ref/paper.txt`, lines 2111-2115)

Auxiliary form: `cxtFunctor : APr ⥤ Cat`, together with `cxtMap_preservesFiniteProducts` and
`cxtMap_obj` (base sorts to base sorts, by `rfl`). The paper's `ATh`-valued functor is
`cxtFunctorATh` in `D4_20_paper` (values are strict theories, `cxtFunctorATh_isStrict`), and its
action on morphisms is `cxtMap`. Plain `ASig` morphisms embed via `Signature.Hom.toKHom`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits

variable {S T U : Signature.{u}}

/-- Translate a term along `F`, keeping its variables: `Γ ⊢ t : s ↦ F_S(Γ) ⊢ F(t) : F_S(s)`. -/
def Term.translateV (F : KHom S T) {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    Term T (Γ.map F.onSrt) (F.onSrt s) :=
  t.translate F (fun _ x => .var (Var.map F.onSrt x))

/-- The image `F(e)` of an equation along `F : Σ → Σ'` in `ASig*`. -/
def Equation.translateK (F : KHom S T) (e : Equation S) : Equation T :=
  ⟨e.ctx.map F.onSrt, F.onSrt e.srt, e.lhs.translateV F, e.rhs.translateV F⟩

/-- `F(t) ≈_{E'} F(t')` for each equation `t = t'` of `E` (the condition of Def 4.20). -/
def KHom.Resp (F : KHom S T) (E : Set (Equation S)) (E' : Set (Equation T)) : Prop :=
  ∀ e ∈ E, Provable E' (e.lhs.translateV F) (e.rhs.translateV F)

/-- An `ASig` morphism, seen as an `ASig*` morphism: `f ↦ F_Φ(f)(x₁, …, xₙ)`. -/
def Signature.Hom.toKHom (F : Signature.Hom S T) : KHom S T where
  onSrt := F.onSrt
  onSym f := cast (congrArg (Term T ((S.dom f).map F.onSrt)) (F.map_cod f))
    (Term.app (F.onSym f) (fun s x => .var (cast (congrArg (fun l => Var l s) (F.map_dom f)) x)))

/-- `F` on context morphisms: `[x⃗ ≔ t⃗] ↦ [x⃗ ≔ F(t⃗)]`. -/
def CtxHom.translate (F : KHom S T) {Γ Θ : Ctx S} (σ : CtxHom Γ Θ) :
    CtxHom (Γ.map F.onSrt) (Θ.map F.onSrt) :=
  CtxHom.ofMap F.onSrt Θ (fun _ y => (σ y).translateV F)

/-! ### Helper lemmas for the laws -/

theorem Term.translate_eq_subst (F : KHom S T) {Γ : Ctx S} {Δ : Ctx T}
    (ρ : ∀ ⦃s : S.Srt⦄, Var Γ s → Term T Δ (F.onSrt s)) {s : S.Srt} (t : Term S Γ s) :
    t.translate F ρ = (t.translateV F).subst (CtxHom.ofMap F.onSrt Γ ρ) := by
  have := KHom.subst_translate F (fun _ x => Term.var (Var.map F.onSrt x))
    (CtxHom.ofMap F.onSrt Γ ρ) t
  refine Eq.trans ?_ this.symm
  refine congrArg (fun r => t.translate F r) ?_
  funext s y
  rw [Term.subst_var]
  exact (ofMap_map_var _ _ _ y).symm

theorem Term.translateV_subst (F : KHom S T) {Γ Θ : Ctx S} {s : S.Srt} (t : Term S Θ s)
    (σ : CtxHom Γ Θ) :
    (t.subst σ).translateV F = (t.translateV F).subst (CtxHom.ofMap F.onSrt Θ
      (fun _ y => (σ y).translateV F)) := by
  unfold Term.translateV
  rw [KHom.translate_subst, KHom.subst_translate]
  refine congrArg (fun r => t.translate F r) ?_
  funext s y
  rw [Term.subst_var]
  exact (ofMap_map_var F.onSrt Θ (fun _ y => (σ y).translateV F) y).symm

theorem ofMap_provable {T : Signature.{u}} {E' : Set (Equation T)} {Δ : Ctx T} {α : Type u}
    (g : α → T.Srt) :
    (l : List α) → (k k' : ∀ ⦃s : α⦄, Var l s → Term T Δ (g s)) →
    (∀ ⦃s : α⦄ (y : Var l s), Provable E' (k y) (k' y)) →
    ∀ ⦃s : T.Srt⦄ (z : Var (l.map g) s),
      Provable E' (CtxHom.ofMap g l k z) (CtxHom.ofMap g l k' z)
  | [], _, _, _ => fun _ z => nomatch z
  | _ :: l, k, k', h => fun _ z => match z with
    | .zero => h .zero
    | .succ z => ofMap_provable g l (fun _ y => k y.succ) (fun _ y => k' y.succ)
        (fun _ y => h y.succ) z

theorem Provable.translateV {F : KHom S T} {E : Set (Equation S)} {E' : Set (Equation T)}
    (hF : F.Resp E E') {Γ : Ctx S} {s : S.Srt} {t t' : Term S Γ s} (h : Provable E t t') :
    Provable E' (t.translateV F) (t'.translateV F) := by
  induction h with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | ax e he => exact hF e he
  | congr f h ih =>
    exact Provable.subst_right (F.onSym f) (fun _ z => ofMap_provable F.onSrt (S.dom f) _ _ ih z)
  | subst h σ ih =>
    rw [Term.translateV_subst, Term.translateV_subst]
    exact .subst ih _

theorem Provable.translate {G : KHom S T} {E : Set (Equation S)} {E' : Set (Equation T)}
    (hG : G.Resp E E') {Γ : Ctx S} {Δ : Ctx T}
    (ρ : ∀ ⦃s : S.Srt⦄, Var Γ s → Term T Δ (G.onSrt s)) {s : S.Srt} {t t' : Term S Γ s}
    (h : Provable E t t') : Provable E' (t.translate G ρ) (t'.translate G ρ) := by
  rw [Term.translate_eq_subst, Term.translate_eq_subst]
  exact .subst (Provable.translateV hG h) _

theorem mapComp_map {α β γ : Type u} (F : α → β) (G : β → γ) :
    (l : List α) → {s : α} → (x : Var l s) →
    Var.mapComp F G l (Var.map F x) = Var.map (G ∘ F) x
  | _ :: _, _, .zero => rfl
  | _ :: l, _, .succ x => congrArg Var.succ (mapComp_map F G l x)

theorem Term.translateV_comp (F : KHom S T) (G : KHom T U) {Γ : Ctx S} {s : S.Srt}
    (t : Term S Γ s) :
    t.translateV (F.comp G) = (t.translateV F).translate G
      (fun _ y => .var (Var.mapComp F.onSrt G.onSrt Γ y)) := by
  unfold Term.translateV
  rw [KHom.translate_translate]
  refine congrArg (fun r => t.translate (F.comp G) r) ?_
  funext s y
  exact congrArg Term.var (mapComp_map F.onSrt G.onSrt Γ y).symm

theorem CtxHom.translate_id (F : KHom S T) (Γ : Ctx S) :
    (CtxHom.id Γ).translate F = CtxHom.id (Γ.map F.onSrt) := by
  funext s y
  exact ofMap_var_eq F.onSrt Γ (fun _ x => Var.map F.onSrt x) (fun _ z => z) (fun _ x => rfl) y

theorem CtxHom.translate_comp (F : KHom S T) {Γ Θ Ψ : Ctx S} (σ : CtxHom Γ Θ)
    (τ : CtxHom Θ Ψ) : (σ.comp τ).translate F = (σ.translate F).comp (τ.translate F) := by
  funext s y
  refine Eq.trans ?_ (KHom.ofMap_subst F.onSrt (σ.translate F) Ψ
    (fun _ z => (τ z).translateV F) y).symm
  exact congrArg (fun k => CtxHom.ofMap F.onSrt Ψ k y)
    (by funext s z; exact Term.translateV_subst F (τ z) σ)

/-! ### Transport lemmas (HEq along list equalities) for the identity and composition laws -/

theorem Var.heq_zero {α : Type u} {a b : α} (ha : a = b) {l1 l2 : List α} (h : l1 = l2) :
    HEq (Var.zero : Var (a :: l1) a) (Var.zero : Var (b :: l2) b) := by
  subst ha; subst h; rfl

theorem Var.heq_succ {α : Type u} {t1 t2 s1 s2 : α} (ht : t1 = t2) (hs : s1 = s2)
    {l1 l2 : List α} (h : l1 = l2) {x1 : Var l1 s1} {x2 : Var l2 s2} (hx : HEq x1 x2) :
    HEq (Var.succ (t := t1) x1) (Var.succ (t := t2) x2) := by
  subst ht; subst hs; subst h; exact heq_of_eq (congrArg _ (eq_of_heq hx))

theorem Var.heq_map_id {α : Type u} : (l : List α) → {s : α} → (y : Var l s) →
    HEq (Var.map _root_.id y) y
  | _ :: l, _, .zero => Var.heq_zero rfl (List.map_id l)
  | _ :: l, _, .succ y => Var.heq_succ rfl rfl (List.map_id l) (Var.heq_map_id l y)

theorem Var.heq_map_map {α β γ : Type u} (F : α → β) (G : β → γ) :
    (l : List α) → {s : α} → (y : Var l s) →
    HEq (Var.map G (Var.map F y)) (Var.map (G ∘ F) y)
  | _ :: l, _, .zero => Var.heq_zero rfl (List.map_map)
  | _ :: l, _, .succ y => Var.heq_succ rfl rfl (List.map_map) (Var.heq_map_map F G l y)

theorem Var.heq_mapComp_map {α β γ : Type u} (F : α → β) (G : β → γ) :
    (l : List α) → {s : β} → (y : Var (l.map F) s) →
    HEq (Var.mapComp F G l y) (Var.map G y)
  | [], _, y => nomatch y
  | _ :: l, _, .zero => Var.heq_zero rfl (List.map_map).symm
  | _ :: l, _, .succ y => Var.heq_succ rfl rfl (List.map_map).symm (Var.heq_mapComp_map F G l y)

theorem Var.map_surj {α β : Type u} (g : α → β) : (l : List α) → {s : β} →
    (y : Var (l.map g) s) → ∃ (s0 : α) (x : Var l s0) (h : g s0 = s),
      (h ▸ Var.map g x : Var (l.map g) s) = y
  | [], _, y => nomatch y
  | a :: l, _, .zero => ⟨a, .zero, rfl, rfl⟩
  | a :: l, _, .succ y => by
    obtain ⟨s0, x, rfl, rfl⟩ := Var.map_surj g l y
    exact ⟨s0, .succ x, rfl, rfl⟩

theorem heq_termVar {Δ1 Δ2 : Ctx S} (h : Δ1 = Δ2) {s : S.Srt} {a : Var Δ1 s} {b : Var Δ2 s}
    (hab : HEq a b) : HEq (Term.var a) (Term.var b) := by
  subst h; exact heq_of_eq (congrArg _ (eq_of_heq hab))

theorem Term.rename_heq {Δ1 Δ2 : Ctx S} (h : Δ2 = Δ1) (r : CtxHom Δ2 Δ1)
    (hr : ∀ ⦃s : S.Srt⦄ (y : Var Δ1 s), HEq (r y) (Term.var y)) {s : S.Srt} (u : Term S Δ1 s) :
    HEq (u.subst r) u := by
  subst h
  have : r = CtxHom.id Δ2 := by funext s y; exact eq_of_heq (hr y)
  subst this
  exact heq_of_eq (Term.subst_id u)

theorem ctxHom_heq {Γ1 Γ2 Θ1 Θ2 : Ctx S} (hΓ : Γ1 = Γ2) (hΘ : Θ1 = Θ2) {A : CtxHom Γ1 Θ1}
    {B : CtxHom Γ2 Θ2}
    (h : ∀ ⦃s : S.Srt⦄ (y1 : Var Θ1 s) (y2 : Var Θ2 s), HEq y1 y2 → HEq (A y1) (B y2)) :
    HEq A B := by
  subst hΓ; subst hΘ
  refine heq_of_eq ?_
  funext s y
  exact eq_of_heq (h y y HEq.rfl)

theorem heq_Qmap (E : Set (Equation S)) {Γ1 Γ2 Θ1 Θ2 : Ctx S} (hΓ : Γ1 = Γ2) (hΘ : Θ1 = Θ2)
    {A : CtxHom Γ1 Θ1} {B : CtxHom Γ2 Θ2} (h : HEq A B) :
    HEq ((Quotient.functor (homRel E)).map (X := (⟨Γ1⟩ : Cxt S)) (Y := ⟨Θ1⟩) A)
      ((Quotient.functor (homRel E)).map (X := (⟨Γ2⟩ : Cxt S)) (Y := ⟨Θ2⟩) B) := by
  subst hΓ; subst hΘ
  exact heq_of_eq (congrArg _ (eq_of_heq h))

theorem CtxHom.translate_id_heq {Γ Θ : Ctx S} (σ : CtxHom Γ Θ) :
    HEq (σ.translate (KHom.id S)) σ := by
  refine ctxHom_heq (List.map_id Γ) (List.map_id Θ) ?_
  intro s y1 y2 hy
  obtain ⟨s0, x, rfl, rfl⟩ := Var.map_surj _root_.id Θ y1
  have : y2 = x := eq_of_heq (hy.symm.trans (Var.heq_map_id Θ x))
  subst this
  have e1 : σ.translate (KHom.id S) (Var.map _root_.id y2) = (σ y2).translateV (KHom.id S) :=
    ofMap_map_var _ _ _ y2
  have e2 := KHom.translate_id_eq_subst (σ y2)
    (fun _ z => Term.var (Var.map _root_.id z) : CtxHom (Γ.map _root_.id) Γ)
  refine HEq.trans (heq_of_eq e1) (HEq.trans (heq_of_eq e2) ?_)
  exact Term.rename_heq (List.map_id Γ) _
    (fun _ z => heq_termVar (List.map_id Γ) (Var.heq_map_id Γ z)) (σ y2)

theorem CtxHom.translate_comp_heq (F : KHom S T) (G : KHom T U) {Γ Θ : Ctx S}
    (σ : CtxHom Γ Θ) :
    HEq ((σ.translate F).translate G) (σ.translate (F.comp G)) := by
  refine ctxHom_heq List.map_map List.map_map ?_
  intro s y1 y2 hy
  obtain ⟨s', y', rfl, rfl⟩ := Var.map_surj G.onSrt _ y1
  obtain ⟨s0, x, rfl, rfl⟩ := Var.map_surj F.onSrt Θ y'
  have : y2 = Var.map (G.onSrt ∘ F.onSrt) x :=
    eq_of_heq (hy.symm.trans (Var.heq_map_map F.onSrt G.onSrt Θ x))
  subst this
  have e0 : σ.translate F (Var.map F.onSrt x) = (σ x).translateV F := ofMap_map_var _ _ _ x
  have e1 : (σ.translate F).translate G (Var.map G.onSrt (Var.map F.onSrt x)) =
      ((σ x).translateV F).translateV G := by
    show CtxHom.ofMap G.onSrt _ (fun _ y => ((σ.translate F) y).translateV G) _ = _
    rw [ofMap_map_var, e0]
  have e2 : σ.translate (F.comp G) (Var.map (G.onSrt ∘ F.onSrt) x) =
      (σ x).translateV (F.comp G) := ofMap_map_var _ _ _ x
  refine HEq.trans (heq_of_eq e1) (HEq.trans ?_ (heq_of_eq e2.symm))
  rw [Term.translateV_comp, Term.translate_eq_subst G]
  refine (Term.rename_heq (List.map_map).symm _ ?_ _).symm
  intro s1 y
  obtain ⟨s2, y2, rfl, rfl⟩ := Var.map_surj G.onSrt _ y
  rw [ofMap_map_var]
  exact heq_termVar List.map_map.symm (Var.heq_mapComp_map F.onSrt G.onSrt Γ y2)

/-- `Cxt(F) : Cxt_Σ ⥤ Cxt_Σ'`, `Γ ↦ F_S(Γ)`. -/
def Cxt.mapK (F : KHom S T) : Cxt S ⥤ Cxt T where
  obj Γ := ⟨Γ.ctx.map F.onSrt⟩
  map σ := CtxHom.translate F σ
  map_id Γ := CtxHom.translate_id F Γ.ctx
  map_comp σ τ := CtxHom.translate_comp F σ τ

theorem Cxt.mapK_quot_eq (F : KHom S T) {E : Set (Equation S)} {E' : Set (Equation T)}
    (hF : F.Resp E E') : ∀ (Γ Θ : Cxt S) (σ τ : Γ ⟶ Θ), homRel E σ τ →
      (Cxt.mapK F ⋙ Quotient.functor (homRel E')).map σ =
        (Cxt.mapK F ⋙ Quotient.functor (homRel E')).map τ := by
  intro Γ Θ σ τ h
  exact (Quotient.functor_map_eq_iff (homRel E') _ _).mpr
    (fun _ z => ofMap_provable F.onSrt _ _ _ (fun _ y => Provable.translateV hF (h y)) z)

/-- `Cxt(F) : Cxt_Σ/E ⥤ Cxt_Σ'/E'` for `F` respecting the equations. -/
def CxtE.mapK (F : KHom S T) {E : Set (Equation S)} {E' : Set (Equation T)}
    (hF : F.Resp E E') : CxtE E ⥤ CxtE E' :=
  CategoryTheory.Quotient.lift (homRel E) (Cxt.mapK F ⋙ Quotient.functor (homRel E'))
    (Cxt.mapK_quot_eq F hF)

/-- An algebraic presentation `(Σ, E)` (objects of `APr`). -/
structure Pres where
  /-- the signature `Σ` -/
  sig : Signature.{u}
  /-- the equations `E` -/
  eqns : Set (Equation sig)

/-- A morphism of presentations: an `ASig*` morphism sending equations to provable equations. -/
@[ext]
structure PresHom (P Q : Pres.{u}) where
  /-- the underlying `ASig*` morphism -/
  toKHom : KHom P.sig Q.sig
  /-- `F(t) ≈_{E'} F(t')` for each `t = t'` in `E` -/
  resp : toKHom.Resp P.eqns Q.eqns

theorem KHom.resp_id (E : Set (Equation S)) : (KHom.id S).Resp E E := by
  intro e he
  have h1 := KHom.translate_id_eq_subst e.lhs (fun _ x => Term.var (Var.map _root_.id x))
  have h2 := KHom.translate_id_eq_subst e.rhs (fun _ x => Term.var (Var.map _root_.id x))
  have := Provable.subst (Provable.ax e he)
    (fun _ x => Term.var (Var.map _root_.id x) : CtxHom (e.ctx.map _root_.id) e.ctx)
  have key : ∀ a b : Term S (e.ctx.map _root_.id) _,
      a = e.lhs.subst (fun _ x => Term.var (Var.map _root_.id x)) →
      b = e.rhs.subst (fun _ x => Term.var (Var.map _root_.id x)) → Provable E a b := by
    rintro a b rfl rfl; exact this
  exact key _ _ h1 h2

theorem KHom.Resp.comp {F : KHom S T} {G : KHom T U} {E : Set (Equation S)}
    {E' : Set (Equation T)} {E'' : Set (Equation U)} (hF : F.Resp E E') (hG : G.Resp E' E'') :
    (F.comp G).Resp E E'' := by
  intro e he
  rw [Term.translateV_comp, Term.translateV_comp]
  exact Provable.translate hG _ (hF e he)

/-- The category `APr` of algebraic presentations (paper Def 4.20). -/
abbrev APr := Pres.{u}

instance Pres.category : LargeCategory Pres.{u} where
  Hom := PresHom
  id P := ⟨KHom.id P.sig, KHom.resp_id P.eqns⟩
  comp F G := ⟨F.toKHom.comp G.toKHom, F.resp.comp G.resp⟩
  id_comp F := PresHom.ext (KHom.id_comp F.toKHom)
  comp_id F := PresHom.ext (KHom.comp_id F.toKHom)
  assoc F G H := PresHom.ext (KHom.assoc F.toKHom G.toKHom H.toKHom)

/-- `Cxt(F) : Cxt_Σ/E ⥤ Cxt_Σ'/E'` for a morphism `F` of `APr`. -/
def cxtMap {P Q : APr.{u}} (F : P ⟶ Q) : CxtE P.eqns ⥤ CxtE Q.eqns :=
  CxtE.mapK F.toKHom F.resp

/-- `Cxt(F)` sends a context `Γ` to `F_S(Γ)` (so base sorts go to base sorts). -/
theorem cxtMap_obj {P Q : APr.{u}} (F : P ⟶ Q) (Γ : Ctx P.sig) :
    (cxtMap F).obj ((Quotient.functor (homRel P.eqns)).obj ⟨Γ⟩) =
      (Quotient.functor (homRel Q.eqns)).obj ⟨Γ.map F.toKHom.onSrt⟩ := by
  -- hint: `rfl`
  rfl

theorem cxtMap_id (P : APr.{u}) : cxtMap (𝟙 P) = 𝟭 _ := by
  refine Functor.hext (fun X => ?_) (fun X Y f => ?_)
  · obtain ⟨⟨Γ⟩⟩ := X
    exact congrArg (fun l => (Quotient.functor (homRel P.eqns)).obj ⟨l⟩) (List.map_id Γ)
  · obtain ⟨σ, rfl⟩ : ∃ σ : X.as ⟶ Y.as, (Quotient.functor (homRel P.eqns)).map σ = f :=
      ⟨Quot.out f, Quot.out_eq f⟩
    exact heq_Qmap P.eqns (List.map_id _) (List.map_id _) (CtxHom.translate_id_heq σ)

theorem cxtMap_comp {P Q R : APr.{u}} (F : P ⟶ Q) (G : Q ⟶ R) :
    cxtMap (F ≫ G) = cxtMap F ⋙ cxtMap G := by
  refine Functor.hext (fun X => ?_) (fun X Y f => ?_)
  · obtain ⟨⟨Γ⟩⟩ := X
    have h : Γ.map (G.toKHom.onSrt ∘ F.toKHom.onSrt) =
        (Γ.map F.toKHom.onSrt).map G.toKHom.onSrt := List.map_map.symm
    exact congrArg (fun l => (Quotient.functor (homRel R.eqns)).obj ⟨l⟩) h
  · obtain ⟨σ, rfl⟩ : ∃ σ : X.as ⟶ Y.as, (Quotient.functor (homRel P.eqns)).map σ = f :=
      ⟨Quot.out f, Quot.out_eq f⟩
    have h1 : X.as.ctx.map (G.toKHom.onSrt ∘ F.toKHom.onSrt) =
        (X.as.ctx.map F.toKHom.onSrt).map G.toKHom.onSrt := List.map_map.symm
    have h2 : Y.as.ctx.map (G.toKHom.onSrt ∘ F.toKHom.onSrt) =
        (Y.as.ctx.map F.toKHom.onSrt).map G.toKHom.onSrt := List.map_map.symm
    exact heq_Qmap R.eqns h1 h2 (CtxHom.translate_comp_heq F.toKHom G.toKHom σ).symm

/-! ### Preservation of finite products -/

theorem Var.heq_map_inl {α β : Type u} (g : α → β) : {Γ : List α} → (Δ : List α) → {s : α} →
    (y : Var Γ s) → HEq (Var.map g (Var.inl Δ y)) (Var.inl (Δ.map g) (Var.map g y))
  | _, Δ, _, .zero => Var.heq_zero rfl List.map_append
  | _, Δ, _, .succ y => Var.heq_succ rfl rfl List.map_append (Var.heq_map_inl g Δ y)

theorem Var.heq_map_inr {α β : Type u} (g : α → β) : (Γ : List α) → {Δ : List α} → {s : α} →
    (y : Var Δ s) → HEq (Var.map g (Var.inr Γ y)) (Var.inr (Γ.map g) (Var.map g y))
  | [], _, _, _ => HEq.rfl
  | _ :: Γ, _, _, y => Var.heq_succ rfl rfl List.map_append (Var.heq_map_inr g Γ y)

theorem CtxHom.translate_fst_heq (F : KHom S T) (Γ Δ : Cxt S) :
    HEq ((Cxt.fst Γ Δ).translate F)
      (Cxt.fst (⟨Γ.ctx.map F.onSrt⟩ : Cxt T) ⟨Δ.ctx.map F.onSrt⟩) := by
  refine ctxHom_heq List.map_append rfl ?_
  intro s y1 y2 hy
  obtain ⟨s0, x, rfl, rfl⟩ := Var.map_surj F.onSrt _ y1
  have : y2 = Var.map F.onSrt x := (eq_of_heq hy).symm
  subst this
  refine HEq.trans (heq_of_eq (ofMap_map_var F.onSrt Γ.ctx _ x)) ?_
  exact heq_termVar List.map_append (Var.heq_map_inl F.onSrt Δ.ctx x)

theorem CtxHom.translate_snd_heq (F : KHom S T) (Γ Δ : Cxt S) :
    HEq ((Cxt.snd Γ Δ).translate F)
      (Cxt.snd (⟨Γ.ctx.map F.onSrt⟩ : Cxt T) ⟨Δ.ctx.map F.onSrt⟩) := by
  refine ctxHom_heq List.map_append rfl ?_
  intro s y1 y2 hy
  obtain ⟨s0, x, rfl, rfl⟩ := Var.map_surj F.onSrt _ y1
  have : y2 = Var.map F.onSrt x := (eq_of_heq hy).symm
  subst this
  refine HEq.trans (heq_of_eq (ofMap_map_var F.onSrt Δ.ctx _ x)) ?_
  exact heq_termVar List.map_append (Var.heq_map_inr F.onSrt Γ.ctx x)

theorem eq_eqToHom_of_heq {C : Type*} [Category C] {X Y Z : C} (h : Y = X) (f : X ⟶ Z)
    (g : Y ⟶ Z) (hfg : HEq f g) : g = eqToHom h ≫ f :=
  (eq_of_heq ((eqToHom_comp_heq f h).trans hfg)).symm

/-- Concatenation is a product in `Cxt_Σ/E`. -/
noncomputable def concatIsLimitQ (E : Set (Equation S)) (Γ Δ : Cxt S) :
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
    have k₁ : Q.map (m ≫ Cxt.fst Γ Δ) = Q.map (Cxt.lift (Quot.out f : W.as ⟶ Γ)
        (Quot.out g : W.as ⟶ Δ) ≫ Cxt.fst Γ Δ) := by
      rw [Cxt.lift_fst, Q.map_comp]; exact h₁.trans (Quot.out_eq f).symm
    have k₂ : Q.map (m ≫ Cxt.snd Γ Δ) = Q.map (Cxt.lift (Quot.out f : W.as ⟶ Γ)
        (Quot.out g : W.as ⟶ Δ) ≫ Cxt.snd Γ Δ) := by
      rw [Cxt.lift_snd, Q.map_comp]; exact h₂.trans (Quot.out_eq g).symm
    exact (hQ _ _).2 (Cxt.ext_append _ _ _ ((hQ _ _).1 k₁) ((hQ _ _).1 k₂))

theorem cxtMap_preservesLimit_pair {P Q : APr.{u}} (F : P ⟶ Q) (X Y : CxtE P.eqns) :
    PreservesLimit (pair X Y) (cxtMap F) := by
  refine preservesLimit_of_preserves_limit_cone (concatIsLimitQ P.eqns X.as Y.as) ?_
  refine (isLimitMapConeBinaryFanEquiv (cxtMap F) _ _).symm ?_
  have h : (Quotient.functor (homRel Q.eqns)).obj
        (⟨X.as.ctx.map F.toKHom.onSrt ++ Y.as.ctx.map F.toKHom.onSrt⟩ : Cxt Q.sig) =
      (Quotient.functor (homRel Q.eqns)).obj
        (⟨(X.as.ctx ++ Y.as.ctx).map F.toKHom.onSrt⟩ : Cxt Q.sig) :=
    congrArg (fun l => (Quotient.functor (homRel Q.eqns)).obj ⟨l⟩) List.map_append.symm
  refine IsLimit.ofIsoLimit
    (concatIsLimitQ Q.eqns ⟨X.as.ctx.map F.toKHom.onSrt⟩ ⟨Y.as.ctx.map F.toKHom.onSrt⟩)
    (BinaryFan.ext (eqToIso h) ?_ ?_)
  · exact eq_eqToHom_of_heq h _ _ (heq_Qmap Q.eqns List.map_append rfl
      (CtxHom.translate_fst_heq F.toKHom X.as Y.as))
  · exact eq_eqToHom_of_heq h _ _ (heq_Qmap Q.eqns List.map_append rfl
      (CtxHom.translate_snd_heq F.toKHom X.as Y.as))

theorem cxtMap_preservesFiniteProducts {P Q : APr.{u}} (F : P ⟶ Q) :
    PreservesFiniteProducts (cxtMap F) := by
  have : HasFiniteProducts (CxtE P.eqns) := CxtE.hasFiniteProducts P.eqns
  have : HasFiniteProducts (CxtE Q.eqns) := CxtE.hasFiniteProducts Q.eqns
  have hT : IsTerminal ((Quotient.functor (homRel P.eqns)).obj (⟨[]⟩ : Cxt P.sig)) :=
    IsTerminal.ofUniqueHom (fun W => (Quotient.functor (homRel P.eqns)).map (Cxt.toNil W.as))
      fun W m => by
        obtain ⟨m, rfl⟩ : ∃ m₀, (Quotient.functor (homRel P.eqns)).map m₀ = m :=
          ⟨Quot.out m, Quot.out_eq m⟩
        rw [Cxt.toNil_unique m (Cxt.toNil W.as)]
  have hT' : IsTerminal ((Quotient.functor (homRel Q.eqns)).obj (⟨[]⟩ : Cxt Q.sig)) :=
    IsTerminal.ofUniqueHom (fun W => (Quotient.functor (homRel Q.eqns)).map (Cxt.toNil W.as))
      fun W m => by
        obtain ⟨m, rfl⟩ : ∃ m₀, (Quotient.functor (homRel Q.eqns)).map m₀ = m :=
          ⟨Quot.out m, Quot.out_eq m⟩
        rw [Cxt.toNil_unique m (Cxt.toNil W.as)]
  have : PreservesLimit (Functor.empty.{0} (CxtE P.eqns)) (cxtMap F) :=
    preservesTerminal_of_iso (cxtMap F)
      ((cxtMap F).mapIso (terminalIsTerminal.uniqueUpToIso hT) ≪≫
        hT'.uniqueUpToIso terminalIsTerminal)
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (cxtMap F) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  have : PreservesLimitsOfShape (Discrete WalkingPair) (cxtMap F) :=
    ⟨fun {K} => by
      have := cxtMap_preservesLimit_pair F (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)
      exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- The functor `Cxt : APr → Cat`, `(Σ, E) ↦ Cxt_Σ/E` (aux; `ATh` form: `cxtFunctorATh`). -/
def cxtFunctor : APr.{u} ⥤ Cat.{u, u} where
  obj P := Cat.of (CxtE P.eqns)
  map F := (cxtMap F).toCatHom
  map_id P := Cat.Hom.ext (cxtMap_id P)
  map_comp F G := Cat.Hom.ext (cxtMap_comp F G)

end AlgDB.Syntax
