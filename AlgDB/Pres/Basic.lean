import AlgDB.Paper.D4_20
import AlgDB.Paper.P4_22

/-!
# [PRES] basics: product preservation along `ASig*` maps

Infrastructure for the thin presentation layer. No numbered
result is stated here. Translation along signature morphisms is D4.20 (`Term.translateV`,
`Equation.translateK`, `KHom.Resp`, `CxtE.mapK`, `Signature.Hom.toKHom`).

* `CxtE.mapK_preservesFiniteProducts` : `CxtE.mapK F hF` preserves finite products.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits

variable {S T : Signature.{u}}


/-! ### Helpers: `Cxt(F)` sends concatenation fans to product fans -/

/-- `Var (l₁.map g ++ l₂.map g) s → Var ((l₁ ++ l₂).map g) s`. -/
def Var.mapAppend {α β : Type u} (g : α → β) :
    (l₁ l₂ : List α) → {s : β} → Var (l₁.map g ++ l₂.map g) s → Var ((l₁ ++ l₂).map g) s
  | [], _, _, x => x
  | _ :: _, _, _, .zero => .zero
  | _ :: l₁, l₂, _, .succ x => .succ (Var.mapAppend g l₁ l₂ x)

/-- Inverse of `Var.mapAppend`. -/
def Var.mapAppendInv {α β : Type u} (g : α → β) :
    (l₁ l₂ : List α) → {s : β} → Var ((l₁ ++ l₂).map g) s → Var (l₁.map g ++ l₂.map g) s
  | [], _, _, x => x
  | _ :: _, _, _, .zero => .zero
  | _ :: l₁, l₂, _, .succ x => .succ (Var.mapAppendInv g l₁ l₂ x)

theorem Var.mapAppend_inv {α β : Type u} (g : α → β) :
    (l₁ l₂ : List α) → {s : β} → (x : Var ((l₁ ++ l₂).map g) s) →
    Var.mapAppend g l₁ l₂ (Var.mapAppendInv g l₁ l₂ x) = x
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: l₁, l₂, _, .succ x => congrArg Var.succ (Var.mapAppend_inv g l₁ l₂ x)

theorem Var.mapAppendInv_app {α β : Type u} (g : α → β) :
    (l₁ l₂ : List α) → {s : β} → (x : Var (l₁.map g ++ l₂.map g) s) →
    Var.mapAppendInv g l₁ l₂ (Var.mapAppend g l₁ l₂ x) = x
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: l₁, l₂, _, .succ x => congrArg Var.succ (Var.mapAppendInv_app g l₁ l₂ x)

theorem Var.mapAppend_inl {α β : Type u} (g : α → β) (l₂ : List α) :
    {l₁ : List α} → {s : α} → (x : Var l₁ s) →
    Var.mapAppend g l₁ l₂ (Var.inl (l₂.map g) (Var.map g x)) = Var.map g (Var.inl l₂ x)
  | _, _, .zero => rfl
  | _, _, .succ x => congrArg Var.succ (Var.mapAppend_inl g l₂ x)

theorem Var.mapAppend_inr {α β : Type u} (g : α → β) (l₁ : List α) {l₂ : List α} {s : α}
    (x : Var l₂ s) :
    Var.mapAppend g l₁ l₂ (Var.inr (l₁.map g) (Var.map g x)) = Var.map g (Var.inr l₁ x) := by
  induction l₁ with
  | nil => rfl
  | cons t l₁ ih => exact congrArg Var.succ ih

section Fan

variable (F : KHom S T) (Γ Δ : Cxt S)

theorem mapK_fst_apply {s : T.Srt} (y : Var (Γ.ctx.map F.onSrt) s) :
    ((Cxt.mapK F).map (Cxt.fst Γ Δ)) y =
      .var (Var.mapAppend F.onSrt Γ.ctx Δ.ctx (Var.inl (Δ.ctx.map F.onSrt) y)) :=
  ofMap_var_eq (Δ := (Γ.ctx ++ Δ.ctx).map F.onSrt) F.onSrt Γ.ctx
    (fun _ x => Var.map F.onSrt (Var.inl Δ.ctx x))
    (fun _ z => Var.mapAppend F.onSrt Γ.ctx Δ.ctx (Var.inl (Δ.ctx.map F.onSrt) z))
    (fun _ x => Var.mapAppend_inl F.onSrt Δ.ctx x) y

theorem mapK_snd_apply {s : T.Srt} (y : Var (Δ.ctx.map F.onSrt) s) :
    ((Cxt.mapK F).map (Cxt.snd Γ Δ)) y =
      .var (Var.mapAppend F.onSrt Γ.ctx Δ.ctx (Var.inr (Γ.ctx.map F.onSrt) y)) :=
  ofMap_var_eq (Δ := (Γ.ctx ++ Δ.ctx).map F.onSrt) F.onSrt Δ.ctx
    (fun _ x => Var.map F.onSrt (Var.inr Γ.ctx x))
    (fun _ z => Var.mapAppend F.onSrt Γ.ctx Δ.ctx (Var.inr (Γ.ctx.map F.onSrt) z))
    (fun _ x => Var.mapAppend_inr F.onSrt Γ.ctx x) y

/-- Cast morphism `F(Γ ++ Δ) → F(Γ) ++ F(Δ)`. -/
def mapAppendHom : CtxHom ((Γ.ctx ++ Δ.ctx).map F.onSrt)
    (Γ.ctx.map F.onSrt ++ Δ.ctx.map F.onSrt) :=
  fun _ x => .var (Var.mapAppend F.onSrt Γ.ctx Δ.ctx x)

/-- Cast morphism `F(Γ) ++ F(Δ) → F(Γ ++ Δ)`. -/
def mapAppendInvHom : CtxHom (Γ.ctx.map F.onSrt ++ Δ.ctx.map F.onSrt)
    ((Γ.ctx ++ Δ.ctx).map F.onSrt) :=
  fun _ x => .var (Var.mapAppendInv F.onSrt Γ.ctx Δ.ctx x)

/-- The cast isomorphism `F(Γ ++ Δ) ≅ F(Γ) ++ F(Δ)` in `Cxt_Σ'`. -/
def mapAppendIso : (⟨(Γ.ctx ++ Δ.ctx).map F.onSrt⟩ : Cxt T) ≅
    ⟨Γ.ctx.map F.onSrt ++ Δ.ctx.map F.onSrt⟩ where
  hom := mapAppendHom F Γ Δ
  inv := mapAppendInvHom F Γ Δ
  hom_inv_id := funext fun _ => funext fun y => by
    refine (Term.subst_var (S := T) _ _).trans ?_
    show Term.var _ = Term.var y
    rw [Var.mapAppend_inv]
  inv_hom_id := funext fun _ => funext fun y => by
    refine (Term.subst_var (S := T) _ _).trans ?_
    show Term.var _ = Term.var y
    rw [Var.mapAppendInv_app]

/-- `Cxt(F)` of a concatenation fan is a product fan. -/
noncomputable def mapFanIsLimit :
    IsLimit (BinaryFan.mk ((Cxt.mapK F).map (Cxt.fst Γ Δ)) ((Cxt.mapK F).map (Cxt.snd Γ Δ))) := by
  refine IsLimit.ofIsoLimit (Cxt.concatIsLimit ((Cxt.mapK F).obj Γ) ((Cxt.mapK F).obj Δ))
    (BinaryFan.ext (mapAppendIso F Γ Δ).symm ?_ ?_)
  · funext s y
    have h : (mapAppendInvHom F Γ Δ ≫ (Cxt.mapK F).map (Cxt.fst Γ Δ) : _ ⟶ _) y =
        Term.var (Var.inl _ y) := by
      refine Eq.trans (congrArg (fun t => Term.subst t (mapAppendInvHom F Γ Δ))
        (mapK_fst_apply F Γ Δ y)) ?_
      refine (Term.subst_var (S := T) _ _).trans ?_
      show Term.var _ = Term.var _
      rw [Var.mapAppendInv_app]
      rfl
    exact h.symm
  · funext s y
    have h : (mapAppendInvHom F Γ Δ ≫ (Cxt.mapK F).map (Cxt.snd Γ Δ) : _ ⟶ _) y =
        Term.var (Var.inr _ y) := by
      refine Eq.trans (congrArg (fun t => Term.subst t (mapAppendInvHom F Γ Δ))
        (mapK_snd_apply F Γ Δ y)) ?_
      refine (Term.subst_var (S := T) _ _).trans ?_
      show Term.var _ = Term.var _
      rw [Var.mapAppendInv_app]
      rfl
    exact h.symm

end Fan

/-- `CxtE.mapK F hF` preserves finite products (it is concatenation-preserving on contexts). -/
theorem CxtE.mapK_preservesFiniteProducts (F : KHom S T) {E : Set (Equation S)}
    {E' : Set (Equation T)} (hF : F.Resp E E') : PreservesFiniteProducts (CxtE.mapK F hF) := by
  have hQ' := Q_preservesFiniteProducts E'
  have := CxtE.hasFiniteProducts E
  have hpair : ∀ X Y : CxtE E, PreservesLimit (pair X Y) (CxtE.mapK F hF) := fun X Y =>
    preservesLimit_of_preserves_limit_cone (QfanIsLimit E X.as Y.as)
      ((isLimitMapConeBinaryFanEquiv _ _ _).symm
        (mapIsLimitOfPreservesOfIsLimit (Quotient.functor (homRel E'))
          ((Cxt.mapK F).map (X.as.fst Y.as)) ((Cxt.mapK F).map (X.as.snd Y.as))
          (mapFanIsLimit F X.as Y.as)))
  have : PreservesLimitsOfShape (Discrete WalkingPair) (CxtE.mapK F hF) :=
    ⟨fun {K} => preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have : PreservesLimit (Functor.empty.{0} (CxtE E)) (CxtE.mapK F hF) :=
    preservesLimit_of_preserves_limit_cone (QnilIsTerminal E)
      ((isLimitMapConeEmptyConeEquiv _ _).symm
        (IsTerminal.isTerminalObj (Quotient.functor (homRel E')) _
          (Cxt.nilIsTerminal (S := T))))
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (CxtE.mapK F hF) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

end AlgDB.Syntax
