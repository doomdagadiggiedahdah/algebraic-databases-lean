import AlgDB.Syntax.ConsPure

/-!
# Reducts of interpretations along a signature hom

`M.reduct H` interprets `U` in an interpretation `M` of `T` along `H : U ⟶ T`; evaluation commutes
with translation (`eval_translateV_hom`), so `M ⊨ H(e)` iff `M.reduct H ⊨ e`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

/-- Reduct of an interpretation along `H : U ⟶ T`. -/
noncomputable def Interp.reduct {U T : Signature.{u}} (H : Signature.Hom U T) (M : Interp T) :
    Interp U where
  car := fun s => M.car (H.onSrt s)
  op := fun f ρ => cast (congrArg M.car (H.map_cod f))
    (M.op (H.onSym f) (fun s x =>
      Env.ofMapC (car := M.car) H.onSrt (U.dom f) (fun _ y => ρ y)
        (cast (congrArg (fun l => Var l s) (H.map_dom f)) x)))

theorem eval_translateV_hom {U T : Signature.{u}} (H : Signature.Hom U T) (M : Interp T)
    {Δ : Ctx U} (ρ : Env M.car (Δ.map H.onSrt)) {s : U.Srt} (u : Term U Δ s) :
    Term.eval M ρ (u.translateV (Signature.Hom.toKHom H)) =
      Term.eval (M.reduct H) (fun _ y => ρ (Var.map H.onSrt y)) u := by
  induction u with
  | var x => rfl
  | app g a ih =>
    show Term.eval M ρ (Term.subst
      (cast (congrArg (Term T ((U.dom g).map H.onSrt)) (H.map_cod g))
        (Term.app (H.onSym g) (fun s x => .var (cast (congrArg (fun l => Var l s) (H.map_dom g)) x))))
      (CtxHom.ofMap H.onSrt (U.dom g) (fun _ y => (a y).translateV (Signature.Hom.toKHom H)))) = _
    erw [Term.eval_subst M]
    erw [eval_castApp M (H.onSym g) (H.map_dom g) (H.map_cod g)]
    show cast _ (M.op (H.onSym g) _) = cast _ (M.op (H.onSym g) _)
    congr 2
    funext s0 x
    obtain ⟨s1, y, rfl, hx⟩ := Var.map_surj H.onSrt (U.dom g)
      (cast (congrArg (fun l => Var l s0) (H.map_dom g)) x)
    have hx' : Var.map H.onSrt y = cast (congrArg (fun l => Var l (H.onSrt s1)) (H.map_dom g)) x := hx
    rw [← hx']
    erw [ofMap_map_var, Env.ofMapC_map]
    exact ih y

theorem Var.map_heq {α β : Type u} (g : α → β) {l1 l2 : List α} (h : l1 = l2) {s : α}
    {y1 : Var l1 s} {y2 : Var l2 s} (hy : HEq y1 y2) : HEq (Var.map g y1) (Var.map g y2) := by
  subst h; exact heq_of_eq (congrArg _ (eq_of_heq hy))

theorem Signature.Hom.ext_of {U T : Signature.{u}} {H H' : Signature.Hom U T}
    (h1 : H.onSrt = H'.onSrt) (h2 : H.onSym = H'.onSym) : H = H' := by
  cases H; cases H'; cases h1; cases h2; rfl

theorem Interp.reduct_comp {U V T : Signature.{u}} (F : Signature.Hom U V) (G : Signature.Hom V T)
    (M : Interp T) : (M.reduct G).reduct F = M.reduct (F ≫ G : U ⟶ T) := by
  show Interp.mk (fun s => M.car (G.onSrt (F.onSrt s))) _ = Interp.mk (fun s => M.car (G.onSrt (F.onSrt s))) _
  refine congrArg _ (funext fun f => funext fun ρ => ?_)
  show cast _ (cast _ (M.op (G.onSym (F.onSym f)) _)) = cast _ (M.op (G.onSym (F.onSym f)) _)
  apply eq_of_heq
  refine (cast_heq _ _).trans ((cast_heq _ _).trans (HEq.symm ((cast_heq _ _).trans ?_)))
  refine heq_of_eq (congrArg (M.op (G.onSym (F.onSym f))) ?_).symm
  funext s x
  obtain ⟨s1, y1, rfl, hx1⟩ := Var.map_surj G.onSrt (V.dom (F.onSym f))
    (cast (congrArg (fun l => Var l s) (G.map_dom (F.onSym f))) x)
  obtain ⟨s2, y2, rfl, hx2⟩ := Var.map_surj F.onSrt (U.dom f)
    (cast (congrArg (fun l => Var l _) (F.map_dom f)) y1)
  have h1 : HEq x (Var.map G.onSrt y1) := (cast_heq _ _).symm.trans (heq_of_eq hx1.symm)
  have h2 : HEq y1 (Var.map F.onSrt y2) := (cast_heq _ _).symm.trans (heq_of_eq hx2.symm)
  have h3 : HEq (Var.map G.onSrt y1) (Var.map G.onSrt (Var.map F.onSrt y2)) :=
    Var.map_heq G.onSrt (F.map_dom f) h2
  have h4 := Var.heq_map_map F.onSrt G.onSrt (U.dom f) y2
  have hc := eq_of_heq ((cast_heq (congrArg (fun l => Var l (G.onSrt (F.onSrt s2)))
    ((F ≫ G : U ⟶ T).map_dom f)) x).trans (h1.trans (h3.trans h4)))
  rw [← hx1]
  erw [Env.ofMapC_map]
  show Env.ofMapC (car := (M.reduct G).car) F.onSrt (U.dom f) _ (cast _ y1) = _
  rw [← hx2]
  erw [Env.ofMapC_map]
  erw [hc]
  erw [Env.ofMapC_map]

/-- `M ⊨ H(e)` iff `M.reduct H ⊨ e`. -/
theorem sat_reduct_iff {U T : Signature.{u}} (H : Signature.Hom U T) (M : Interp T)
    (e : Equation U) :
    (∀ ρ : Env M.car (e.ctx.map H.onSrt),
      Term.eval M ρ (e.translateK (Signature.Hom.toKHom H)).lhs =
        Term.eval M ρ (e.translateK (Signature.Hom.toKHom H)).rhs) ↔
    (∀ ρ' : Env (M.reduct H).car e.ctx,
      Term.eval (M.reduct H) ρ' e.lhs = Term.eval (M.reduct H) ρ' e.rhs) := by
  constructor
  · intro h ρ'
    have h1 := h (Env.ofMapC (car := M.car) H.onSrt e.ctx (fun ⦃s⦄ y => ρ' y))
    have h2 : (fun ⦃s⦄ (y : Var e.ctx s) =>
        (Env.ofMapC (car := M.car) H.onSrt e.ctx (fun ⦃s⦄ y => ρ' y)) (Var.map H.onSrt y)) = ρ' := by
      funext s y
      exact Env.ofMapC_map _ _ _ y
    have h3 := h1
    change Term.eval M _ (e.lhs.translateV (Signature.Hom.toKHom H)) =
      Term.eval M _ (e.rhs.translateV (Signature.Hom.toKHom H)) at h3
    erw [eval_translateV_hom, eval_translateV_hom] at h3
    exact h2 ▸ h3
  · intro h ρ
    change Term.eval M ρ (e.lhs.translateV (Signature.Hom.toKHom H)) =
      Term.eval M ρ (e.rhs.translateV (Signature.Hom.toKHom H))
    erw [eval_translateV_hom, eval_translateV_hom]
    exact h _

theorem ConsData.sat_img {S T : Signature.{u}} {F : Signature.Hom S T} (D : ConsData F)
    (E : Set (Equation S)) (Γ : Ctx S) {e0 : Equation S} (h0 : e0 ∈ E)
    (ρ : Env (D.model E Γ).car (e0.ctx.map F.onSrt)) :
    Term.eval (D.model E Γ) ρ (e0.translateK (Signature.Hom.toKHom F)).lhs =
      Term.eval (D.model E Γ) ρ (e0.translateK (Signature.Hom.toKHom F)).rhs := by
  apply D.toQ_inj E Γ e0.srt
  refine (ConsData.eval_translateV D E Γ ρ e0.lhs).trans ?_
  refine Eq.trans ?_ (ConsData.eval_translateV D E Γ ρ e0.rhs).symm
  exact Quotient.sound (Provable.subst (Provable.ax e0 h0) _)

end AlgDB.Syntax
