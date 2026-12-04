import AlgDB.Paper.D4_20
import AlgDB.Paper.P4_22

/-!
# Conservative extensions of algebraic theories (general form of D4.46 / Bimodule / Schema)

`F : S ⟶ T` an inclusion of signatures whose sorts split as `T.Srt ≃ S.Srt ⊕ N`. If terms of image
sort over image contexts are images of `S`-terms (purity), and every equation of `E'` is vacuous in
the "outside" model or is a translated `E`-equation, then `CxtE.mapK F` is full and faithful.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

/-- Carriers of the term model: `Q` on image sorts, `Z` on the complement `N`. -/
def conservMix {S T : Signature.{u}} {N : Type u} (sp : T.Srt ≃ S.Srt ⊕ N)
    (Q : S.Srt → Type u) (Z : N → Type u) : T.Srt → Type u :=
  fun s => Sum.elim Q Z (sp s)

/-! ### Helpers (not part of the locked statement) -/

/-- Environments on a mapped context from a family of values. -/
def Env.ofMapC {α : Type u} {T : Signature.{u}} {car : T.Srt → Type u} (g : α → T.Srt) :
    (l : List α) → (∀ ⦃s : α⦄, Var l s → car (g s)) → Env car (l.map g)
  | [], _ => fun _ x => nomatch x
  | _ :: l, h => fun _ x =>
    match x with
    | .zero => h .zero
    | .succ y => Env.ofMapC g l (fun _ z => h z.succ) y

theorem Env.ofMapC_map {α : Type u} {T : Signature.{u}} {car : T.Srt → Type u} (g : α → T.Srt)
    (l : List α) (h : ∀ ⦃s : α⦄, Var l s → car (g s)) {s : α} (y : Var l s) :
    Env.ofMapC g l h (Var.map g y) = h y := by
  induction y with
  | zero => rfl
  | succ y ih => exact ih (fun _ z => h (.succ z))

/-- Data of the term model. -/
structure ConsData {S T : Signature.{u}} (F : Signature.Hom S T) where
  N : Type u
  sp : T.Srt ≃ S.Srt ⊕ N
  hsp : ∀ s, sp (F.onSrt s) = Sum.inl s
  hsym : Function.Injective F.onSym
  Z : N → Type u
  zop : ∀ (Q : S.Srt → Type u) (f : T.Sym), (∀ g, F.onSym g ≠ f) →
    Env (conservMix sp Q Z) (T.dom f) → conservMix sp Q Z (T.cod f)

theorem eval_castApp {T : Signature.{u}} (M : Interp T) {L : Ctx T} {X : T.Srt} (f' : T.Sym)
    (e1 : T.dom f' = L) (e2 : T.cod f' = X) (ρ : Env M.car L) :
    Term.eval M ρ (cast (congrArg (Term T L) e2)
        (Term.app f' (fun s x => Term.var (cast (congrArg (fun l => Var l s) e1) x)))) =
      cast (congrArg M.car e2)
        (M.op f' (fun s x => ρ (cast (congrArg (fun l => Var l s) e1) x))) := by
  subst e1 e2
  rfl

theorem castVar_rt {T : Signature.{u}} {A B : Ctx T} (h : A = B) {s : T.Srt} (x : Var B s) :
    cast (congrArg (fun l => Var l s) h) (cast (congrArg (fun l => Var l s) h.symm) x) = x := by
  subst h; rfl

namespace ConsData

variable {S T : Signature.{u}} {F : Signature.Hom S T}

def setoid (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt) : Setoid (Term S Γ s) :=
  ⟨fun t t' => Provable E t t', ⟨fun t => .refl t, .symm, .trans⟩⟩

abbrev Q (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt) : Type u := Quotient (setoid E Γ s)

def car (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) : T.Srt → Type u :=
  conservMix D.sp (Q E Γ) D.Z

theorem mixImg (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt) :
    D.car E Γ (F.onSrt s) = Q E Γ s :=
  congrArg (Sum.elim (Q E Γ) D.Z) (D.hsp s)

def toQ (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt)
    (x : D.car E Γ (F.onSrt s)) : Q E Γ s := cast (D.mixImg E Γ s) x

def ofQ (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt)
    (x : Q E Γ s) : D.car E Γ (F.onSrt s) := cast (D.mixImg E Γ s).symm x

theorem toQ_ofQ (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt) (x : Q E Γ s) :
    D.toQ E Γ s (D.ofQ E Γ s x) = x := by
  simp [toQ, ofQ]

theorem ofQ_toQ (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt)
    (x : D.car E Γ (F.onSrt s)) : D.ofQ E Γ s (D.toQ E Γ s x) = x := by
  simp [toQ, ofQ]

/-- Operation of the model on an image symbol. -/
noncomputable def opImg (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (g : S.Sym)
    (ρ : Env (D.car E Γ) (T.dom (F.onSym g))) : D.car E Γ (T.cod (F.onSym g)) :=
  cast (congrArg (D.car E Γ) (F.map_cod g).symm)
    (D.ofQ E Γ (S.cod g) (Quotient.mk (setoid E Γ (S.cod g))
      (Term.app g (fun s0 y => Quotient.out (s := setoid E Γ s0)
        (D.toQ E Γ s0 (ρ (cast (congrArg (fun l => Var l (F.onSrt s0)) (F.map_dom g).symm)
          (Var.map F.onSrt y))))))))

noncomputable def opAt (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (f : T.Sym) (g : S.Sym)
    (hg : F.onSym g = f) : Env (D.car E Γ) (T.dom f) → D.car E Γ (T.cod f) := by
  subst hg
  exact D.opImg E Γ g

open Classical in
noncomputable def op (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (f : T.Sym)
    (ρ : Env (D.car E Γ) (T.dom f)) : D.car E Γ (T.cod f) :=
  if h : ∃ g, F.onSym g = f then D.opAt E Γ f h.choose h.choose_spec ρ
  else D.zop (Q E Γ) f (fun g hg => h ⟨g, hg⟩) ρ

noncomputable def model (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) : Interp T :=
  ⟨D.car E Γ, D.op E Γ⟩

theorem op_img (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (g : S.Sym)
    (ρ : Env (D.car E Γ) (T.dom (F.onSym g))) :
    D.op E Γ (F.onSym g) ρ = D.opImg E Γ g ρ := by
  have h : ∃ g', F.onSym g' = F.onSym g := ⟨g, rfl⟩
  have key : ∀ g' (hg' : F.onSym g' = F.onSym g) (ρ : Env (D.car E Γ) (T.dom (F.onSym g))),
      D.opAt E Γ (F.onSym g) g' hg' ρ = D.opImg E Γ g ρ := by
    intro g' hg' ρ
    obtain rfl := D.hsym hg'
    rfl
  unfold op
  exact (dif_pos h).trans (key _ _ _)

noncomputable def subst (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) {Δ : Ctx S}
    (ρ : Env (D.model E Γ).car (Δ.map F.onSrt)) : CtxHom Γ Δ :=
  fun s0 y => Quotient.out (s := setoid E Γ s0) (D.toQ E Γ s0 (ρ (Var.map F.onSrt y)))

theorem eval_translateV (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) {Δ : Ctx S}
    (ρ : Env (D.model E Γ).car (Δ.map F.onSrt)) {s : S.Srt} (u : Term S Δ s) :
    D.toQ E Γ s (Term.eval (D.model E Γ) ρ (u.translateV (Signature.Hom.toKHom F))) =
      Quotient.mk (setoid E Γ s) (u.subst (D.subst E Γ ρ)) := by
  induction u with
  | var x =>
    show D.toQ E Γ _ (ρ (Var.map F.onSrt x)) = Quotient.mk _ (D.subst E Γ ρ x)
    exact (Quotient.out_eq _).symm
  | app g a ih =>
    show D.toQ E Γ _ (Term.eval (D.model E Γ) ρ (Term.subst
      (cast (congrArg (Term T ((S.dom g).map F.onSrt)) (F.map_cod g))
        (Term.app (F.onSym g) (fun s x => .var (cast (congrArg (fun l => Var l s) (F.map_dom g)) x))))
      (CtxHom.ofMap F.onSrt (S.dom g) (fun _ y => (a y).translateV (Signature.Hom.toKHom F))))) = _
    erw [Term.eval_subst (D.model E Γ)]
    erw [eval_castApp (D.model E Γ) (F.onSym g) (F.map_dom g) (F.map_cod g)]
    change D.toQ E Γ _ (cast _ (D.op E Γ (F.onSym g) _)) = _
    erw [D.op_img]
    unfold opImg
    erw [cast_cast, cast_eq, toQ_ofQ]
    refine Quotient.sound (Provable.congr g fun s0 y => ?_)
    have h1 : cast (congrArg (fun l => Var l (F.onSrt s0)) (F.map_dom g))
        (cast (congrArg (fun l => Var l (F.onSrt s0)) (F.map_dom g).symm) (Var.map F.onSrt y))
        = Var.map F.onSrt y := castVar_rt (F.map_dom g) _
    simp only [h1]
    refine Quotient.exact (Eq.trans ?_ (ih y))
    erw [ofMap_map_var]
    exact Quotient.out_eq _

/-- Shape of the equations of `E'`. -/
def Good (D : ConsData F) (E : Set (Equation S)) (E' : Set (Equation T)) : Prop :=
  ∀ q ∈ E',
      (∃ n, D.sp q.srt = Sum.inr n ∧ Subsingleton (D.Z n)) ∨
      (∃ (n : D.N) (_ : Var q.ctx (D.sp.symm (Sum.inr n))), IsEmpty (D.Z n)) ∨
      ∃ e0 ∈ E, q = e0.translateK (Signature.Hom.toKHom F)

theorem toQ_inj (D : ConsData F) (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt)
    {x y : D.car E Γ (F.onSrt s)} (h : D.toQ E Γ s x = D.toQ E Γ s y) : x = y := by
  rw [← D.ofQ_toQ E Γ s x, h, D.ofQ_toQ]

theorem sat (D : ConsData F) (E : Set (Equation S)) (E' : Set (Equation T))
    (hE : D.Good E E') (Γ : Ctx S) : (D.model E Γ).Sat E' := by
  intro q hq ρ
  rcases hE q hq with ⟨n, hn, hs⟩ | ⟨n, x, he⟩ | ⟨e0, h0, rfl⟩
  · have : Subsingleton (D.car E Γ q.srt) := by
      show Subsingleton (Sum.elim (Q E Γ) D.Z (D.sp q.srt))
      rw [hn]; exact hs
    exact @Subsingleton.elim (D.car E Γ q.srt) this _ _
  · have e : D.car E Γ (D.sp.symm (Sum.inr n)) = D.Z n := by
      show Sum.elim (Q E Γ) D.Z (D.sp (D.sp.symm (Sum.inr n))) = D.Z n
      rw [Equiv.apply_symm_apply]; rfl
    exact (he.false (cast e (ρ x))).elim
  · apply D.toQ_inj E Γ e0.srt
    refine (eval_translateV D E Γ ρ e0.lhs).trans ?_
    refine Eq.trans ?_ (eval_translateV D E Γ ρ e0.rhs).symm
    exact Quotient.sound (Provable.subst (Provable.ax e0 h0) _)

theorem reflect_sat (D : ConsData F) (E : Set (Equation S)) (E' : Set (Equation T))
    (hE : ∀ Γ, (D.model E Γ).Sat E') {Γ : Ctx S} {s : S.Srt} {u u' : Term S Γ s}
    (h : Provable E' (u.translateV (Signature.Hom.toKHom F))
      (u'.translateV (Signature.Hom.toKHom F))) : Provable E u u' := by
  let ρ0 : Env (D.model E Γ).car (Γ.map F.onSrt) :=
    Env.ofMapC (car := (D.model E Γ).car) F.onSrt Γ
      (fun ⦃s⦄ x => D.ofQ E Γ s (Quotient.mk (setoid E Γ s) (Term.var x)))
  have h1 := Interp.eval_eq_of_provable (hE Γ) h ρ0
  have h1' := congrArg (D.toQ E Γ s) h1
  erw [eval_translateV D E Γ ρ0 u, eval_translateV D E Γ ρ0 u'] at h1'
  have h2 : Provable E (u.subst (D.subst E Γ ρ0)) (u'.subst (D.subst E Γ ρ0)) :=
    Quotient.exact h1'
  have hσ : ∀ ⦃s0 : S.Srt⦄ (y : Var Γ s0), Provable E (D.subst E Γ ρ0 y)
      (CtxHom.id Γ y) := by
    intro s0 y
    show Provable E (Quotient.out (s := setoid E Γ s0)
      (D.toQ E Γ s0 (ρ0 (Var.map F.onSrt y)))) (Term.var y)
    have e : D.toQ E Γ s0 (ρ0 (Var.map F.onSrt y)) = Quotient.mk (setoid E Γ s0) (Term.var y) := by
      show D.toQ E Γ s0 (Env.ofMapC (car := (D.model E Γ).car) F.onSrt Γ _ (Var.map F.onSrt y)) = _
      erw [Env.ofMapC_map]
      exact D.toQ_ofQ E Γ s0 _
    exact Quotient.exact ((Quotient.out_eq (s := setoid E Γ s0) _).trans e)
  have k1 := Provable.subst_right u hσ
  have k2 := Provable.subst_right u' hσ
  rw [Term.subst_id] at k1 k2
  exact k1.symm.trans (h2.trans k2)

theorem reflect (D : ConsData F) (E : Set (Equation S)) (E' : Set (Equation T))
    (hE : D.Good E E') {Γ : Ctx S} {s : S.Srt} {u u' : Term S Γ s}
    (h : Provable E' (u.translateV (Signature.Hom.toKHom F))
      (u'.translateV (Signature.Hom.toKHom F))) : Provable E u u' :=
  D.reflect_sat E E' (D.sat E E' hE) h

end ConsData

/-- Core of conservativity: the term model satisfies `E'`. -/
theorem conservative_core {S T : Signature.{u}} (F : Signature.Hom S T)
    {E : Set (Equation S)} {E' : Set (Equation T)}
    (hF : (Signature.Hom.toKHom F).Resp E E') (D : ConsData F)
    (pure : ∀ (Γ : Ctx S) (s : S.Srt) (t : Term T (Γ.map F.onSrt) (F.onSrt s)),
      ∃ u : Term S Γ s, u.translateV (Signature.Hom.toKHom F) = t)
    (hE : ∀ Γ, (D.model E Γ).Sat E') :
    (CxtE.mapK (Signature.Hom.toKHom F) hF).Full ∧
      (CxtE.mapK (Signature.Hom.toKHom F) hF).Faithful := by
  constructor
  · exact
    { map_surjective := fun {X Y} f => by
        obtain ⟨σ', rfl⟩ : ∃ σ' : (⟨X.as.ctx.map F.onSrt⟩ : Cxt T) ⟶ ⟨Y.as.ctx.map F.onSrt⟩,
            (Quotient.functor (homRel E')).map σ' = f := ⟨Quot.out f, Quot.out_eq f⟩
        let τ : CtxHom X.as.ctx Y.as.ctx := fun s y =>
          (pure X.as.ctx s (σ' (Var.map F.onSrt y))).choose
        refine ⟨(Quotient.functor (homRel E)).map (X := X.as) (Y := Y.as) τ, ?_⟩
        show (Quotient.functor (homRel E')).map
          (CtxHom.translate (Signature.Hom.toKHom F) τ) = _
        refine congrArg _ ?_
        funext s z
        obtain ⟨s0, y, rfl, rfl⟩ := Var.map_surj F.onSrt Y.as.ctx z
        refine (ofMap_map_var _ _ _ y).trans ?_
        exact (pure X.as.ctx s0 (σ' (Var.map F.onSrt y))).choose_spec }
  · exact
    { map_injective := fun {X Y} f g hfg => by
        obtain ⟨σ, rfl⟩ : ∃ σ : X.as ⟶ Y.as, (Quotient.functor (homRel E)).map σ = f :=
          ⟨Quot.out f, Quot.out_eq f⟩
        obtain ⟨τ, rfl⟩ : ∃ τ : X.as ⟶ Y.as, (Quotient.functor (homRel E)).map τ = g :=
          ⟨Quot.out g, Quot.out_eq g⟩
        have hfg' : (Quotient.functor (homRel E')).map
            (CtxHom.translate (Signature.Hom.toKHom F) σ) =
            (Quotient.functor (homRel E')).map (CtxHom.translate (Signature.Hom.toKHom F) τ) := hfg
        have h1 := (Quotient.functor_map_eq_iff (homRel E') _ _).1 hfg'
        refine (Quotient.functor_map_eq_iff (homRel E) _ _).2 (fun s y => ?_)
        have h2 := h1 (Var.map F.onSrt y)
        have e1 : (CtxHom.translate (Signature.Hom.toKHom F) σ) (Var.map F.onSrt y) =
            (σ y).translateV (Signature.Hom.toKHom F) := ofMap_map_var _ _ _ y
        have e2 : (CtxHom.translate (Signature.Hom.toKHom F) τ) (Var.map F.onSrt y) =
            (τ y).translateV (Signature.Hom.toKHom F) := ofMap_map_var _ _ _ y
        rw [e1, e2] at h2
        exact D.reflect_sat E E' hE h2 }


/-- Conservativity of `T` over `S` along `F`. -/
theorem conservative_mapK_fullyFaithful {S T : Signature.{u}} (F : Signature.Hom S T)
    {E : Set (Equation S)} {E' : Set (Equation T)}
    (hF : (Signature.Hom.toKHom F).Resp E E')
    -- the sort splitting
    {N : Type u} (sp : T.Srt ≃ S.Srt ⊕ N) (hsp : ∀ s, sp (F.onSrt s) = Sum.inl s)
    -- `F` is injective on symbols
    (hsym : Function.Injective F.onSym)
    -- the outside carriers, and operations for symbols outside the image of `F`
    (Z : N → Type u)
    (zop : ∀ (Q : S.Srt → Type u) (f : T.Sym), (∀ g, F.onSym g ≠ f) →
      Env (conservMix sp Q Z) (T.dom f) → conservMix sp Q Z (T.cod f))
    -- purity
    (pure : ∀ (Γ : Ctx S) (s : S.Srt) (t : Term T (Γ.map F.onSrt) (F.onSrt s)),
      ∃ u : Term S Γ s, u.translateV (Signature.Hom.toKHom F) = t)
    -- shape of `E'`: vacuous outside, or a translated `E`-equation
    (good : ∀ q ∈ E',
      (∃ n, sp q.srt = Sum.inr n ∧ Subsingleton (Z n)) ∨
      (∃ (n : N) (x : Var q.ctx (sp.symm (Sum.inr n))), IsEmpty (Z n)) ∨
      ∃ e0 ∈ E, q = e0.translateK (Signature.Hom.toKHom F)) :
    (CxtE.mapK (Signature.Hom.toKHom F) hF).Full ∧
      (CxtE.mapK (Signature.Hom.toKHom F) hF).Faithful := by
  exact conservative_core F hF ⟨N, sp, hsp, hsym, Z, zop⟩ pure
    (fun Γ => ConsData.sat ⟨N, sp, hsp, hsym, Z, zop⟩ E E' good Γ)

end AlgDB.Syntax
