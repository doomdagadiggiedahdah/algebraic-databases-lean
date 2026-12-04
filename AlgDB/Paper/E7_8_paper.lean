import AlgDB.Statements
import AlgDB.Paper.E5_13_paper
import AlgDB.Paper.E6_17_paper
import AlgDB.Paper.R7_5
import AlgDB.Tests.ExamplesAux

/-!
# Examples 7.8 and 7.10 (paper, Remark 7.9): `K = Π_G J` and `Δ_F K`

Statements only. Everything is over `TypeEqs_strict_paper` (the Fig. 2 erratum: the printed
cancellation axiom makes `⊤ = ⊥` provable, see `TypeEqs_inconsistent`). Under the literal Fig. 2,
QR would have 12 rows, the same 4 x 3 count as the 12 transforms of Example 6.17.
-/

namespace AlgDB.Paper.E7_8_paper

open CategoryTheory AlgDB.Syntax AlgDB.Syntax.E513 AlgDB.Syntax.SchemaPres AlgDB.Paper.E6_17_paper

/-- Example 7.8: `K = Π_G J` (Fig. 2 erratum: over the strict axioms). -/
noncomputable def K58 : Instance ((T13).schema ES) := (AlgDB.Pi (G13 ES)).obj J58

/-- The counit `Δ_G Π_G J ⟶ J` (Fig. 2 erratum: over the strict axioms). -/
noncomputable def ε58 : (AlgDB.delta (G13 ES)).obj K58 ⟶ J58 :=
  (AlgDB.adjPi (G13 ES)).counit.app J58

/-- The `(f, g)` projection of a QR row to `Fin 7 × Fin 3` (Fig. 2 erratum). -/
noncomputable def qrRow (r : K58.obj.obj (T13.sortObj ES (.inl Ent13.qr))) : Fin 7 × Fin 3 :=
  (J58_emp (ε58.hom.app _ (K58.obj.map (edgeArrow (P := T13) (a := Ent13.qr) (b := Ent13.emp) Edge13.f) r)),
   J58_dept (ε58.hom.app _ (K58.obj.map (edgeArrow (ES := ES) Edge13.g) r)))

/-- Example 7.8: `Δ_G K ≅ J`, the counit is an iso as `G` is fully faithful (Fig. 2 erratum). -/
theorem E7_8_paper_counit_iso : IsIso ε58 :=
  AlgDB.counit_isIso_of_fullyFaithful (G13 ES) (G13_fullyFaithful ES).some (AlgDB.adjPi (G13 ES)) J58


/-! ### Purity over a context with outside variables (helper for `θ58`) -/

/-- E7_8 helper: purity relative to a substitution.  A term of image sort over `Δ` is
`(u.translateV F)[σ]` provided variables and outside-symbol applications are. -/
theorem E7_8_pure_subst {S T : Signature.{0}} (F : Signature.Hom S T)
    (hinj : ∀ s s', F.onSrt s = F.onSrt s' → s = s')
    {Γ : Ctx S} {Δ : Ctx T} (σ : CtxHom Δ (Γ.map F.onSrt))
    (hvar : ∀ {s' : T.Srt} (x : Var Δ s') (s : S.Srt), s' = F.onSrt s →
      ∃ u : Term S Γ s, HEq ((u.translateV (Signature.Hom.toKHom F)).subst σ) (Term.var x))
    (hout : ∀ (f : T.Sym), (∀ g, F.onSym g ≠ f) → ∀ (args : ∀ ⦃s : T.Srt⦄, Var (T.dom f) s → Term T Δ s)
      (s : S.Srt), T.cod f = F.onSrt s →
      ∃ u : Term S Γ s, HEq ((u.translateV (Signature.Hom.toKHom F)).subst σ) (Term.app f args))
    {s' : T.Srt} (t : Term T Δ s') :
    ∀ (s : S.Srt) (h : s' = F.onSrt s),
      ∃ u : Term S Γ s, HEq ((u.translateV (Signature.Hom.toKHom F)).subst σ) t := by
  induction t with
  | var x => intro s h; exact hvar x s h
  | app f args ih =>
    intro s h
    by_cases hf : ∃ g, F.onSym g = f
    · obtain ⟨g, rfl⟩ := hf
      have h1 : S.cod g = s := hinj _ _ ((F.map_cod g).symm.trans h)
      subst h1
      let e1 := F.map_dom g
      refine ⟨.app g (fun s0 y => (ih (s := F.onSrt s0)
        (cast (congrArg (fun l => Var l (F.onSrt s0)) e1.symm) (Var.map F.onSrt y)) s0 rfl).choose), ?_⟩
      show HEq (Term.subst (Term.subst (cast _ (Term.app (F.onSym g) _)) _) σ) _
      erw [Term.subst_subst]
      erw [subst_castApp (F.onSym g) e1 (F.map_cod g)]
      refine (cast_heq _ _).trans (heq_of_eq ?_)
      congr 1
      funext s0 x
      obtain ⟨s1, y, rfl, hx⟩ := Var.map_surj F.onSrt (S.dom g)
        (cast (congrArg (fun l => Var l s0) e1) x)
      have hx' : Var.map F.onSrt y = cast (congrArg (fun l => Var l (F.onSrt s1)) e1) x := hx
      have hx2 : x = cast (congrArg (fun l => Var l (F.onSrt s1)) e1.symm) (Var.map F.onSrt y) := by
        rw [hx']
        exact (castVar_rt e1.symm x).symm
      rw [← hx']
      show Term.subst (CtxHom.ofMap F.onSrt (S.dom g) _ (Var.map F.onSrt y)) σ = _
      erw [ofMap_map_var]
      rw [hx2]
      exact eq_of_heq (ih (s := F.onSrt s1)
        (cast (congrArg (fun l => Var l (F.onSrt s1)) e1.symm) (Var.map F.onSrt y)) s1 rfl).choose_spec
    · exact hout f (fun g hg => hf ⟨g, hg⟩) args s h


open G13ff in
/-- The substitution `emp ↦ q.f`, `dept ↦ q.g` from `[qr]` into the image of `GamI`. -/
def E7_8_σ0 : CtxHom [Sum.inl Ent13.qr] (GamI.map FF.onSrt) := by
  intro s x
  cases x with
  | zero => exact fkT Edge13.f (Term.var Var.zero)
  | succ y =>
    cases y with
    | zero => exact fkT Edge13.g (Term.var Var.zero)
    | succ z => exact nomatch z

/-- A term of sort `qr` over `[qr]` is the variable. -/
theorem E7_8_qr_term {s' : T13.sig.Srt} (t : Term T13.sig [Sum.inl Ent13.qr] s') :
    s' = Sum.inl Ent13.qr → HEq t (Term.var (S := T13.sig) (Var.zero : Var [Sum.inl Ent13.qr] (Sum.inl Ent13.qr))) := by
  induction t with
  | var x =>
    intro h
    cases x with
    | zero => exact HEq.rfl
    | succ y => exact nomatch y
  | app f args ih =>
    intro h
    exfalso
    rcases f with ⟨a, b, e⟩ | att | f
    · cases e <;> cases h
    · cases att <;> cases h
    · cases h

theorem E7_8_FF_inj : ∀ s s' : E58.sig.Srt, G13ff.FF.onSrt s = G13ff.FF.onSrt s' → s = s' := by
  rintro (a | τ) (a' | τ') h
  · cases a <;> cases a' <;> first | rfl | cases h
  · cases h
  · cases h
  · cases h; rfl

theorem E7_8_pure_qr {s' : T13.sig.Srt} (t : Term T13.sig [Sum.inl Ent13.qr] s')
    (s : E58.sig.Srt) (h : s' = G13ff.FF.onSrt s) :
    ∃ u : Term E58.sig GamI s,
      HEq ((u.translateV (Signature.Hom.toKHom G13ff.FF)).subst E7_8_σ0) t := by
  refine E7_8_pure_subst G13ff.FF E7_8_FF_inj E7_8_σ0 ?_ ?_ t s h
  · intro s' x s h
    cases x with
    | zero =>
      exfalso
      rcases s with a | τ
      · cases a <;> cases h
      · cases h
    | succ y => exact nomatch y
  · intro f hf args s h
    rcases f with ⟨a, b, e⟩ | att | f
    · cases e with
      | mgr => exact absurd rfl (hf (.inl ⟨.emp, .emp, .mgr⟩))
      | wrk => exact absurd rfl (hf (.inl ⟨.emp, .dept, .wrk⟩))
      | sec => exact absurd rfl (hf (.inl ⟨.dept, .emp, .sec⟩))
      | f =>
        have hs : s = Sum.inl E58.Ent58.emp := by
          rcases s with a | τ
          · cases a <;> first | rfl | cases h
          · cases h
        subst hs
        refine ⟨Term.var Var.zero, ?_⟩
        refine heq_of_eq ?_
        show fkT Edge13.f (Term.var Var.zero) = _
        unfold fkT
        congr 1
        funext s0 x
        cases x with
        | zero => exact (eq_of_heq (E7_8_qr_term (args Var.zero) rfl)).symm
        | succ y => exact nomatch y
      | g =>
        have hs : s = Sum.inl E58.Ent58.dept := by
          rcases s with a | τ
          · cases a <;> first | rfl | cases h
          · cases h
        subst hs
        refine ⟨Term.var (Var.succ Var.zero), ?_⟩
        refine heq_of_eq ?_
        show fkT Edge13.g (Term.var Var.zero) = _
        unfold fkT
        congr 1
        funext s0 x
        cases x with
        | zero => exact (eq_of_heq (E7_8_qr_term (args Var.zero) rfl)).symm
        | succ y => exact nomatch y
    · cases att
      · exact absurd rfl (hf (.inr (.inl .sal)))
      · exact absurd rfl (hf (.inr (.inl .last)))
      · exact absurd rfl (hf (.inr (.inl .name)))
    · exact absurd rfl (hf (.inr (.inr f)))

open ConsData

/-! ### A copy of `ConsData` over a fixed family of setoids `R` (ground provability) -/

structure CD3 {S T : Signature.{0}} (F : Signature.Hom S T) {Γ : Ctx S} (R : ∀ s, Setoid (Term S Γ s)) where
  hR : ∀ (g : S.Sym) (a a' : ∀ ⦃s⦄, Var (S.dom g) s → Term S Γ s),
    (∀ s (y : Var (S.dom g) s), R s (a y) (a' y)) → R (S.cod g) (Term.app g a) (Term.app g a')
  N : Type
  sp : T.Srt ≃ S.Srt ⊕ N
  hsp : ∀ s, sp (F.onSrt s) = Sum.inl s
  hsym : Function.Injective F.onSym
  Z : N → Type
  zop : ∀ (f : T.Sym), (∀ g, F.onSym g ≠ f) →
    Env (conservMix sp (fun s => Quotient (R s)) Z) (T.dom f) → conservMix sp (fun s => Quotient (R s)) Z (T.cod f)

namespace CD3
variable {S T : Signature.{0}} {F : Signature.Hom S T} {Γ : Ctx S} {R : ∀ s, Setoid (Term S Γ s)}

def car (D : CD3 F R) : T.Srt → Type := conservMix D.sp (fun s => Quotient (R s)) D.Z

theorem mixImg (D : CD3 F R) (s : S.Srt) : D.car (F.onSrt s) = Quotient (R s) :=
  congrArg (Sum.elim (fun s => Quotient (R s)) D.Z) (D.hsp s)

def toQ (D : CD3 F R) (s : S.Srt) (x : D.car (F.onSrt s)) : Quotient (R s) := cast (D.mixImg s) x
def ofQ (D : CD3 F R) (s : S.Srt) (x : Quotient (R s)) : D.car (F.onSrt s) := cast (D.mixImg s).symm x

theorem toQ_ofQ (D : CD3 F R) (s : S.Srt) (x : Quotient (R s)) : D.toQ s (D.ofQ s x) = x := by
  simp [toQ, ofQ]

theorem toQ_inj (D : CD3 F R) (s : S.Srt) {x y : D.car (F.onSrt s)}
    (h : D.toQ s x = D.toQ s y) : x = y := by
  have h1 : D.ofQ s (D.toQ s x) = x := by simp [toQ, ofQ]
  have h2 : D.ofQ s (D.toQ s y) = y := by simp [toQ, ofQ]
  rw [← h1, ← h2, h]

noncomputable def opImg (D : CD3 F R) (g : S.Sym)
    (ρ : Env D.car (T.dom (F.onSym g))) : D.car (T.cod (F.onSym g)) :=
  cast (congrArg D.car (F.map_cod g).symm)
    (D.ofQ (S.cod g) (Quotient.mk (R (S.cod g))
      (Term.app g (fun s0 y => Quotient.out (s := R s0)
        (D.toQ s0 (ρ (cast (congrArg (fun l => Var l (F.onSrt s0)) (F.map_dom g).symm)
          (Var.map F.onSrt y))))))))

noncomputable def opAt (D : CD3 F R) (f : T.Sym) (g : S.Sym)
    (hg : F.onSym g = f) : Env D.car (T.dom f) → D.car (T.cod f) := by
  subst hg
  exact D.opImg g

open Classical in
noncomputable def op (D : CD3 F R) (f : T.Sym) (ρ : Env D.car (T.dom f)) : D.car (T.cod f) :=
  if h : ∃ g, F.onSym g = f then D.opAt f h.choose h.choose_spec ρ
  else D.zop f (fun g hg => h ⟨g, hg⟩) ρ

noncomputable def model (D : CD3 F R) : Interp T := ⟨D.car, D.op⟩

theorem op_img (D : CD3 F R) (g : S.Sym) (ρ : Env D.car (T.dom (F.onSym g))) :
    D.op (F.onSym g) ρ = D.opImg g ρ := by
  have h : ∃ g', F.onSym g' = F.onSym g := ⟨g, rfl⟩
  have key : ∀ g' (hg' : F.onSym g' = F.onSym g) (ρ : Env D.car (T.dom (F.onSym g))),
      D.opAt (F.onSym g) g' hg' ρ = D.opImg g ρ := by
    intro g' hg' ρ
    obtain rfl := D.hsym hg'
    rfl
  unfold op
  exact (dif_pos h).trans (key _ _ _)

noncomputable def subst (D : CD3 F R) {Δ : Ctx S}
    (ρ : Env D.model.car (Δ.map F.onSrt)) : CtxHom Γ Δ :=
  fun s0 y => Quotient.out (s := R s0) (D.toQ s0 (ρ (Var.map F.onSrt y)))

theorem eval_translateV (D : CD3 F R) {Δ : Ctx S}
    (ρ : Env D.model.car (Δ.map F.onSrt)) {s : S.Srt} (u : Term S Δ s) :
    D.toQ s (Term.eval D.model ρ (u.translateV (Signature.Hom.toKHom F))) =
      Quotient.mk (R s) (u.subst (D.subst ρ)) := by
  induction u with
  | var x =>
    show D.toQ _ (ρ (Var.map F.onSrt x)) = Quotient.mk _ (D.subst ρ x)
    exact (Quotient.out_eq _).symm
  | app g a ih =>
    show D.toQ _ (Term.eval D.model ρ (Term.subst
      (cast (congrArg (Term T ((S.dom g).map F.onSrt)) (F.map_cod g))
        (Term.app (F.onSym g) (fun s x => .var (cast (congrArg (fun l => Var l s) (F.map_dom g)) x))))
      (CtxHom.ofMap F.onSrt (S.dom g) (fun _ y => (a y).translateV (Signature.Hom.toKHom F))))) = _
    erw [Term.eval_subst D.model]
    erw [eval_castApp D.model (F.onSym g) (F.map_dom g) (F.map_cod g)]
    change D.toQ _ (cast _ (D.op (F.onSym g) _)) = _
    erw [D.op_img]
    unfold opImg
    erw [cast_cast, cast_eq, toQ_ofQ]
    refine Quotient.sound (D.hR g _ _ fun s0 y => ?_)
    have h1 : cast (congrArg (fun l => Var l (F.onSrt s0)) (F.map_dom g))
        (cast (congrArg (fun l => Var l (F.onSrt s0)) (F.map_dom g).symm) (Var.map F.onSrt y))
        = Var.map F.onSrt y := castVar_rt (F.map_dom g) _
    simp only [h1]
    refine Quotient.exact (Eq.trans ?_ (ih y))
    erw [ofMap_map_var]
    exact Quotient.out_eq _

end CD3

/-! ### Generic satisfaction of `Etot_T13` (copy of `G13ff.satF` for an arbitrary model) -/

open G13ff in
def E78_HS (ES : Set (Equation TypeSide.TypeSig)) (M' : Interp T13.sig) : Prop :=
  ∀ e0 ∈ E58.Etot ES, ∀ ρ : Env M'.car (e0.ctx.map FF.onSrt),
    Term.eval M' ρ (e0.translateK (Signature.Hom.toKHom FF)).lhs =
      Term.eval M' ρ (e0.translateK (Signature.Hom.toKHom FF)).rhs

def E78_Q2 (M' : Interp T13.sig) : Prop :=
  ∀ ρ : Env M'.car [Sum.inl Ent13.qr],
    Term.eval M' ρ (AlgDB.Syntax.E513.leT (at13 .sal (fkT .f (.var .zero))) (at13 .sal (fkT .sec (fkT .g (.var .zero))))) =
    Term.eval M' ρ (AlgDB.Syntax.E513.topT)

def E78_Q3 (M' : Interp T13.sig) : Prop :=
  ∀ ρ : Env M'.car [Sum.inl Ent13.qr],
    Term.eval M' ρ (at13 .name (fkT .wrk (fkT .f (.var .zero)))) = Term.eval M' ρ AlgDB.Syntax.E513.admin

open G13ff
theorem E78_sat_graph (ES : Set (Equation TypeSide.TypeSig)) (M' : Interp T13.sig) (hs : E78_HS ES M') {eg : Equation (Signature.ofQuiver E58.cat.V)}
    (hg : eg ∈ E58.cat.eqns) (e : Equation (Signature.ofQuiver T13.cat.V))
    (he : eg.translateK (Signature.Hom.toKHom FGc) = e) :
    ∀ ρ : Env M'.car (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclGraph)).ctx,
      Term.eval M' ρ (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclGraph)).lhs =
      Term.eval M' ρ (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclGraph)).rhs := by
  have h1 : eg.translateK (Signature.Hom.toKHom E58.prof.sig.inclGraph) ∈ E58.Etot ES :=
    Or.inl (Or.inl ⟨eg, hg, rfl⟩)
  have h2 := (sat_reduct_iff FF M' _).1 (fun ρ => hs _ h1 ρ)
  have h3 := (sat_reduct_iff E58.prof.sig.inclGraph (M'.reduct FF) eg).1 h2
  have hEq : (M'.reduct T13.prof.sig.inclGraph).reduct FGc =
      (M'.reduct FF).reduct E58.prof.sig.inclGraph := by
    rw [Interp.reduct_comp, Interp.reduct_comp, comm_FG]
  subst he
  refine (sat_reduct_iff T13.prof.sig.inclGraph M' _).2 ?_
  refine (sat_reduct_iff FGc (M'.reduct _) eg).2 ?_
  rw [hEq]; exact h3

theorem E78_sat_sig (ES : Set (Equation TypeSide.TypeSig)) (M' : Interp T13.sig) (hs : E78_HS ES M') {e : Equation TypeSide.TypeSig}
    (he : e ∈ ES) :
    ∀ ρ : Env M'.car (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclSig)).ctx,
      Term.eval M' ρ (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclSig)).lhs =
      Term.eval M' ρ (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclSig)).rhs := by
  have h1 : e.translateK (Signature.Hom.toKHom E58.prof.sig.inclSig) ∈ E58.Etot ES :=
    Or.inl (Or.inr ⟨e, he, rfl⟩)
  have h2 := (sat_reduct_iff FF M' _).1 (fun ρ => hs _ h1 ρ)
  have h3 := (sat_reduct_iff E58.prof.sig.inclSig (M'.reduct FF) e).1 h2
  have hEq : M'.reduct T13.prof.sig.inclSig =
      (M'.reduct FF).reduct E58.prof.sig.inclSig := by
    rw [Interp.reduct_comp, comm_FS]
  refine (sat_reduct_iff T13.prof.sig.inclSig M' _).2 ?_
  rw [hEq]; exact h3

theorem E78_sat_img_aux (ES : Set (Equation TypeSide.TypeSig)) (M' : Interp T13.sig) (hs : E78_HS ES M')
    (K : KHom E58.sig T13.sig)
    (hK : K = Signature.Hom.toKHom FF) {e0 : Equation E58.sig} (h0 : e0 ∈ E58.Etot ES)
    (ρ : Env M'.car (e0.ctx.map K.onSrt)) :
    Term.eval M' ρ (e0.translateK K).lhs = Term.eval M' ρ (e0.translateK K).rhs := by
  subst hK
  exact hs _ h0 ρ

theorem E78_sat_obs (ES : Set (Equation TypeSide.TypeSig)) (M' : Interp T13.sig) (hs : E78_HS ES M')
    (hq2 : E78_Q2 M') (hq3 : E78_Q3 M') : M'.Sat (T13.prof.eqns) := by
  rintro q hq ρ
  rcases hq with rfl | rfl | rfl
  · have h1 : E58.obsEq ∈ E58.Etot ES := Or.inr rfl
    have := E78_sat_img_aux ES M' hs BK FF_eq.symm h1 ρ
    exact (congrArg (Term.eval _ ρ) F_obsL).symm.trans (this.trans (congrArg (Term.eval _ ρ) F_obsR))
  · exact hq2 ρ
  · exact hq3 ρ

theorem E78_satF (ES : Set (Equation TypeSide.TypeSig)) (M' : Interp T13.sig) (hs : E78_HS ES M') (hq2 : E78_Q2 M') (hq3 : E78_Q3 M') : M'.Sat (T13.Etot ES) := by
  rintro q hq ρ
  rcases hq with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ho
  · rcases he with rfl | rfl | rfl
    · refine E78_sat_graph ES M' hs (eg := ⟨[.emp], .emp, E58.fk E58.Edge58.mgr (E58.fk E58.Edge58.mgr (.var .zero)), E58.fk E58.Edge58.mgr (.var .zero)⟩) (Or.inl rfl) _ ?_ ρ
      show Equation.translateK (Signature.Hom.toKHom FG) _ = _
      rw [FG_eq]
      simp only [Equation.translateK]
      congr 1
      · erw [tr_fk, tr_fk]; rfl
      · erw [tr_fk]; rfl
    · refine E78_sat_graph ES M' hs (eg := ⟨[.emp], .dept, E58.fk E58.Edge58.wrk (E58.fk E58.Edge58.mgr (.var .zero)), E58.fk E58.Edge58.wrk (.var .zero)⟩) (Or.inr (Or.inl rfl)) _ ?_ ρ
      show Equation.translateK (Signature.Hom.toKHom FG) _ = _
      rw [FG_eq]
      simp only [Equation.translateK]
      congr 1
      · erw [tr_fk, tr_fk]; rfl
      · erw [tr_fk]; rfl
    · refine E78_sat_graph ES M' hs (eg := ⟨[.dept], .dept, E58.fk E58.Edge58.wrk (E58.fk E58.Edge58.sec (.var .zero)), .var .zero⟩) (Or.inr (Or.inr rfl)) _ ?_ ρ
      show Equation.translateK (Signature.Hom.toKHom FG) _ = _
      rw [FG_eq]
      simp only [Equation.translateK]
      congr 1
      · erw [tr_fk, tr_fk]; rfl
  · exact E78_sat_sig ES M' hs he ρ
  · exact E78_sat_obs ES M' hs hq2 hq3 q ho ρ



/-! ### The model `N` of `T13.sig` -/

def E78_Ebig : Set (Equation E58.sig) := P58.Etot ES ∪ EI

/-- Ground provability (the relation of `κ[Γ]/E'` at a sort) on terms over `Γ`. -/
def E78_Rg (s : E58.sig.Srt) : Setoid (Term E58.sig GamI s) :=
  ⟨fun t t' => Provable (AlgPresentation.fullEqns (E58.Etot ES) presI) t.toConst t'.toConst,
    ⟨fun t => .refl _, .symm, .trans⟩⟩

theorem E78_Rg_cong (g : E58.sig.Sym) (a a' : ∀ ⦃s⦄, Var (E58.sig.dom g) s → Term E58.sig GamI s)
    (h : ∀ s (y : Var (E58.sig.dom g) s), E78_Rg s (a y) (a' y)) :
    E78_Rg (E58.sig.cod g) (Term.app g a) (Term.app g a') :=
  Provable.congr (S := E58.sig.withConsts GamI) (Sum.inl g) (fun s y => h s y)

theorem E78_Rg_ax {e : Equation E58.sig} (he : e ∈ E58.Etot ES) (σ : CtxHom GamI e.ctx) :
    E78_Rg e.srt (e.lhs.subst σ) (e.rhs.subst σ) := by
  have h := Provable.subst (Provable.ax (E := AlgPresentation.fullEqns (E58.Etot ES) presI) (e.inclC GamI)
    (Or.inl ⟨e, he, rfl⟩)) (fun s y => (σ y).toConst)
  refine (congrArg₂ (fun a b => Provable (AlgPresentation.fullEqns (E58.Etot ES) presI) a b)
    (Term.toConst_subst e.lhs σ) (Term.toConst_subst e.rhs σ)).mpr ?_
  exact h

theorem E78_Rg_of_prov {s : E58.sig.Srt} {t t' : Term E58.sig GamI s}
    (h : Provable (E58.Etot ES) t t') : E78_Rg s t t' := by
  refine (congrArg₂ (fun a b => Provable (AlgPresentation.fullEqns (E58.Etot ES) presI) a b)
    (Term.toConst_eq t) (Term.toConst_eq t')).mpr ?_
  exact Provable.subst (Provable.inclC GamI (fun e he => Or.inl ⟨e, he, rfl⟩) h) _

theorem E78_Rg_subst {Δ : Ctx E58.sig} {s : E58.sig.Srt} (u : Term E58.sig Δ s)
    (σ σ' : CtxHom GamI Δ) (h : ∀ ⦃s0⦄ (y : Var Δ s0), E78_Rg s0 (σ y) (σ' y)) :
    E78_Rg s (u.subst σ) (u.subst σ') := by
  induction u with
  | var x => exact h x
  | app g a ih => exact E78_Rg_cong g _ _ (fun s y => ih y)

noncomputable def D78 : CD3 FF E78_Rg where
  hR := E78_Rg_cong
  N := Unit
  sp := spF
  hsp := consDataF.hsp
  hsym := FF_sym_inj
  Z := fun _ => PUnit
  zop := by
    rintro (⟨a, b, e⟩ | att | f) hf ρ
    · cases e with
      | mgr => exact absurd rfl (hf (.inl ⟨.emp, .emp, .mgr⟩))
      | wrk => exact absurd rfl (hf (.inl ⟨.emp, .dept, .wrk⟩))
      | sec => exact absurd rfl (hf (.inl ⟨.dept, .emp, .sec⟩))
      | f => exact Quotient.mk ((E78_Rg _)) (Term.var Var.zero)
      | g => exact Quotient.mk ((E78_Rg _)) (Term.var (Var.succ Var.zero))
    · cases att
      · exact absurd rfl (hf (.inr (.inl .sal)))
      · exact absurd rfl (hf (.inr (.inl .last)))
      · exact absurd rfl (hf (.inr (.inl .name)))
    · exact absurd rfl (hf (.inr (.inr f)))


/-! ### Translation lemmas for the qr equations -/

theorem E78_tr_sec {Γ : Ctx E58.sig} (x : Term E58.sig Γ (Sum.inl E58.Ent58.dept)) :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inl ⟨E58.Ent58.dept, E58.Ent58.emp, E58.Edge58.sec⟩) (Term.args1 x)) =
    fkT Edge13.sec (Term.translateV BK x) := by
  unfold Term.translateV
  simp only [Term.translate]
  rw [show BK.onSym (Sum.inl ⟨E58.Ent58.dept, E58.Ent58.emp, E58.Edge58.sec⟩) =
    fkT (Γ := [Sum.inl Ent13.dept]) Edge13.sec (Term.var Var.zero) from
    BK_mgr (a := Ent13.dept) (b := Ent13.emp) Edge13.sec]
  simp only [fkT, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w

theorem E78_tr_wrk {Γ : Ctx E58.sig} (x : Term E58.sig Γ (Sum.inl E58.Ent58.emp)) :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inl ⟨E58.Ent58.emp, E58.Ent58.dept, E58.Edge58.wrk⟩) (Term.args1 x)) =
    fkT Edge13.wrk (Term.translateV BK x) := by
  unfold Term.translateV
  simp only [Term.translate]
  rw [show BK.onSym (Sum.inl ⟨E58.Ent58.emp, E58.Ent58.dept, E58.Edge58.wrk⟩) =
    fkT (Γ := [Sum.inl Ent13.emp]) Edge13.wrk (Term.var Var.zero) from
    BK_mgr (a := Ent13.emp) (b := Ent13.dept) Edge13.wrk]
  simp only [fkT, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w

theorem E78_tr_name {Γ : Ctx E58.sig} (x : Term E58.sig Γ (Sum.inl E58.Ent58.dept)) :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inr (Sum.inl E58.Att58.name)) (Term.args1 x)) =
    at13 Att13.name (Term.translateV BK x) := by
  unfold Term.translateV
  simp only [Term.translate]
  show Term.subst (at13 Att13.name (Term.var Var.zero)) _ = _
  simp only [at13, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w


/-! ### Properties of the model -/

noncomputable abbrev M78 : Interp T13.sig := D78.model

theorem E78_HS_M : E78_HS ES M78 := by
  intro e0 h0 ρ
  apply D78.toQ_inj e0.srt
  refine (D78.eval_translateV ρ e0.lhs).trans ?_
  refine Eq.trans ?_ (D78.eval_translateV ρ e0.rhs).symm
  exact Quotient.sound (E78_Rg_ax h0 _)

theorem E78_op_f (ρ : Env M78.car (T13.sig.dom (Sum.inl ⟨Ent13.qr, Ent13.emp, Edge13.f⟩))) :
    D78.op (Sum.inl ⟨Ent13.qr, Ent13.emp, Edge13.f⟩) ρ =
      (Quotient.mk (E78_Rg _) (Term.var Var.zero) : D78.car (FF.onSrt (Sum.inl E58.Ent58.emp))) := by
  unfold CD3.op
  refine (dif_neg ?_).trans rfl
  rintro ⟨g, hg⟩
  rcases g with ⟨a, b, e⟩ | att | f
  · cases a <;> cases hg
  all_goals cases hg

theorem E78_op_g (ρ : Env M78.car (T13.sig.dom (Sum.inl ⟨Ent13.qr, Ent13.dept, Edge13.g⟩))) :
    D78.op (Sum.inl ⟨Ent13.qr, Ent13.dept, Edge13.g⟩) ρ =
      (Quotient.mk (E78_Rg _) (Term.var (Var.succ Var.zero)) : D78.car (FF.onSrt (Sum.inl E58.Ent58.dept))) := by
  unfold CD3.op
  refine (dif_neg ?_).trans rfl
  rintro ⟨g, hg⟩
  rcases g with ⟨a, b, e⟩ | att | f
  · cases a <;> cases hg
  all_goals cases hg


/-! ### The  equations, the injectivity key -/

theorem E78_eval_σ0_emp (ρ : Env M78.car [Sum.inl Ent13.qr]) :
    D78.toQ (Sum.inl E58.Ent58.emp) (Term.eval M78 ρ (fkT Edge13.f (Term.var Var.zero))) =
      Quotient.mk (E78_Rg _) (Term.var Var.zero) := by
  show D78.toQ (Sum.inl E58.Ent58.emp) (D78.op (Sum.inl ⟨Ent13.qr, Ent13.emp, Edge13.f⟩) _) = _
  refine (congrArg (D78.toQ _) (E78_op_f _)).trans ?_
  exact cast_eq _ _

theorem E78_eval_σ0_dept (ρ : Env M78.car [Sum.inl Ent13.qr]) :
    D78.toQ (Sum.inl E58.Ent58.dept) (Term.eval M78 ρ (fkT Edge13.g (Term.var Var.zero))) =
      Quotient.mk (E78_Rg _) (Term.var (Var.succ Var.zero)) := by
  show D78.toQ (Sum.inl E58.Ent58.dept) (D78.op (Sum.inl ⟨Ent13.qr, Ent13.dept, Edge13.g⟩) _) = _
  refine (congrArg (D78.toQ _) (E78_op_g _)).trans ?_
  exact cast_eq _ _

theorem E78_eval_σ0 (ρ : Env M78.car [Sum.inl Ent13.qr]) (s0 : E58.sig.Srt) (y : Var GamI s0) :
    D78.toQ s0 (Term.eval M78 ρ (E7_8_σ0 (Var.map FF.onSrt y))) =
      Quotient.mk (E78_Rg s0) (Term.var y) := by
  cases y with
  | zero => exact E78_eval_σ0_emp ρ
  | succ y' =>
    cases y' with
    | zero => exact E78_eval_σ0_dept ρ
    | succ z => exact nomatch z
theorem E78_eval_img (ρ : Env M78.car [Sum.inl Ent13.qr]) {s : E58.sig.Srt} (u : Term E58.sig GamI s) :
    D78.toQ s (Term.eval M78 ρ ((u.translateV (Signature.Hom.toKHom FF)).subst E7_8_σ0)) =
      Quotient.mk (E78_Rg s) u := by
  erw [Term.eval_subst M78]
  erw [D78.eval_translateV (fun s x => Term.eval M78 ρ (E7_8_σ0 x)) u]
  refine Quotient.sound ?_
  have hσ : ∀ ⦃s0 : E58.sig.Srt⦄ (y : Var GamI s0),
      E78_Rg s0 (D78.subst (fun s x => Term.eval M78 ρ (E7_8_σ0 x)) y) (CtxHom.id GamI y) := by
    intro s0 y
    show E78_Rg s0 (Quotient.out (s := E78_Rg s0)
      (D78.toQ s0 (Term.eval M78 ρ (E7_8_σ0 (Var.map FF.onSrt y))))) (Term.var y)
    rw [E78_eval_σ0]
    exact Quotient.exact (Quotient.out_eq (s := E78_Rg s0) _)
  have k1 := E78_Rg_subst u _ _ hσ
  rw [Term.subst_id] at k1
  exact k1
theorem E78_eval_img_gen (K : KHom E58.sig T13.sig) (hK : K = Signature.Hom.toKHom FF)
    (σ : CtxHom [Sum.inl Ent13.qr] (GamI.map K.onSrt)) (hσ : HEq σ E7_8_σ0)
    (ρ : Env M78.car [Sum.inl Ent13.qr]) {s : E58.sig.Srt} (u : Term E58.sig GamI s) :
    HEq (Term.eval M78 ρ ((u.translateV K).subst σ)) (D78.ofQ s (Quotient.mk (E78_Rg s) u)) := by
  subst hK
  cases eq_of_heq hσ
  apply heq_of_eq
  apply D78.toQ_inj
  rw [D78.toQ_ofQ]
  exact E78_eval_img ρ u

theorem E78_eval_imgBK (ρ : Env M78.car [Sum.inl Ent13.qr]) {s : E58.sig.Srt} (u : Term E58.sig GamI s) :
    D78.toQ s (Term.eval M78 ρ ((u.translateV BK).subst E7_8_σ0)) =
      Quotient.mk (E78_Rg s) u := by
  have h := eq_of_heq (E78_eval_img_gen BK FF_eq.symm E7_8_σ0 HEq.rfl ρ u)
  exact (congrArg (D78.toQ s) h).trans (D78.toQ_ofQ _ _)

def E78_eq2 : Equation E58.sig :=
  ⟨GamI, Sum.inr TypeSide.TSort.bool,
    E6_17_paper.leT (Term.app (S := E58.sig) (Sum.inr (Sum.inl E58.Att58.sal)) (Term.args1 (Term.var Var.zero)))
      (Term.app (S := E58.sig) (Sum.inr (Sum.inl E58.Att58.sal)) (Term.args1
        (Term.app (S := E58.sig) (Sum.inl ⟨E58.Ent58.dept, E58.Ent58.emp, E58.Edge58.sec⟩) (Term.args1 (Term.var (Var.succ Var.zero)))))),
    E6_17_paper.topT⟩

theorem E78_eq2_mem : E78_eq2 ∈ EI := Or.inr rfl

theorem E78_subst_le {Γ Δ : Ctx T13.sig} (σ : CtxHom Δ Γ) (a b : Term T13.sig Γ (Sum.inr TypeSide.TSort.int)) :
    (AlgDB.Syntax.E513.leT a b).subst σ = AlgDB.Syntax.E513.leT (a.subst σ) (b.subst σ) := by
  simp only [AlgDB.Syntax.E513.leT, Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem E78_Q2_lhs : (E78_eq2.lhs.translateV BK).subst E7_8_σ0 =
    AlgDB.Syntax.E513.leT (at13 .sal (fkT .f (.var .zero))) (at13 .sal (fkT .sec (fkT .g (.var .zero)))) := by
  refine (congrArg (·.subst E7_8_σ0) (tr_le _ _)).trans ?_
  refine (E78_subst_le _ _ _).trans ?_
  refine congrArg₂ AlgDB.Syntax.E513.leT ?_ ?_
  · refine (congrArg (·.subst E7_8_σ0) (tr_sal _)).trans ?_
    simp only [at13, Term.subst]
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ y => cases y
  · refine (congrArg (·.subst E7_8_σ0) (tr_sal _)).trans ?_
    refine (congrArg (fun t => (at13 Att13.sal t).subst E7_8_σ0) (E78_tr_sec _)).trans ?_
    simp only [at13, fkT, Term.subst]
    congr 1
    funext s x
    cases x with
    | zero =>
      show Term.app _ _ = Term.app _ _
      congr 1
      funext s x
      cases x with
      | zero => rfl
      | succ y => cases y
    | succ y => cases y
theorem E78_subst_top {Γ Δ : Ctx T13.sig} (σ : CtxHom Δ Γ) :
    (AlgDB.Syntax.E513.topT (Γ := Γ)).subst σ = AlgDB.Syntax.E513.topT := by
  simp only [AlgDB.Syntax.E513.topT, Term.subst]
  congr 1
  funext s x
  cases x

theorem E78_Q2_rhs : (E78_eq2.rhs.translateV BK).subst E7_8_σ0 = AlgDB.Syntax.E513.topT := by
  refine (congrArg (·.subst E7_8_σ0) tr_top).trans ?_
  exact E78_subst_top _

theorem E78_Q2_M : E78_Q2 M78 := by
  intro ρ
  apply D78.toQ_inj (Sum.inr TypeSide.TSort.bool)
  refine (congrArg (fun t => D78.toQ _ (Term.eval M78 ρ t)) E78_Q2_lhs.symm).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => D78.toQ _ (Term.eval M78 ρ t)) E78_Q2_rhs)
  refine (E78_eval_imgBK ρ E78_eq2.lhs).trans ?_
  refine Eq.trans ?_ (E78_eval_imgBK ρ E78_eq2.rhs).symm
  exact Quotient.sound (Provable.ax (E78_eq2.toConst rfl) (Or.inr ⟨E78_eq2, E78_eq2_mem, rfl, rfl⟩))
open AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith in
theorem E78_dot_eps {Γ : Ctx TypeSig} (a : Term TypeSig Γ TSort.str) : Provable ES (dot a eps) a :=
  ax_inst (e := eqn [TSort.str] TSort.str (dot v0 eps) v0)
    (mem_of_TE (subset_refl _) (by simp [TypeEqs, monoidEqs]) (ne_cancel_ctx _ (by intro h; cases h)))
    (t1 a) (by sbA) (by sbA)

open AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith in
theorem E78_step {Γ : Ctx TypeSig} (a : Term TypeSig Γ TSort.str) (u : List (Fin 52)) (j : Fin 52)
    (h : Provable ES a (strT u)) : Provable ES (dot a (lit j)) (strT (u ++ [j])) :=
  (cong_dot h (E78_dot_eps (lit j)).symm).trans (dot_strT (subset_refl _) u [j])

open AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith in
def E78_admTS : Term TypeSig [] TSort.str :=
  dot (dot (dot (dot (lit 26) (lit 3)) (lit 12)) (lit 8)) (lit 13)

open AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith in
theorem E78_admTS_prov : Provable ES E78_admTS (strT (word "Admin")) := by
  have h0 : Provable ES (lit 26 : Term TypeSig [] TSort.str) (strT [26]) := (E78_dot_eps _).symm
  have h1 := E78_step _ _ 3 h0
  have h2 := E78_step _ _ 12 h1
  have h3 := E78_step _ _ 8 h2
  have h4 := E78_step _ _ 13 h3
  exact h4
open AlgDB.Syntax.TypeSide in
def E78_letP (i : Fin 52) {Γ : Ctx E58.sig} : Term E58.sig Γ (Sum.inr TypeSide.TSort.str) :=
  Term.app (S := E58.sig) (Sum.inr (Sum.inr (TSym.letter i))) Term.args0

open AlgDB.Syntax.TypeSide in
def E78_dotP {Γ : Ctx E58.sig} (a b : Term E58.sig Γ (Sum.inr TypeSide.TSort.str)) : Term E58.sig Γ (Sum.inr TypeSide.TSort.str) :=
  Term.app (S := E58.sig) (Sum.inr (Sum.inr TSym.dot)) (Term.args2 a b)

theorem E78_BK_dot : BK.onSym (Sum.inr (Sum.inr TypeSide.TSym.dot)) =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.dot)) (Term.args2 (Term.var Var.zero) (Term.var (Var.succ Var.zero))) := by
  show Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.dot)) _ = _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem E78_BK_letter (i : Fin 52) : BK.onSym (Sum.inr (Sum.inr (TypeSide.TSym.letter i))) =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr (TypeSide.TSym.letter i))) Term.args0 := by
  show Term.app (S := T13.sig) (Sum.inr (Sum.inr (TypeSide.TSym.letter i))) _ = _
  congr 1; funext s x; cases x

theorem E78_tr_dot {Γ : Ctx E58.sig} (x y : Term E58.sig Γ (Sum.inr TypeSide.TSort.str)) :
    Term.translateV BK (E78_dotP x y) = dotT (Term.translateV BK x) (Term.translateV BK y) := by
  unfold Term.translateV E78_dotP
  simp only [Term.translate]
  rw [E78_BK_dot]
  simp only [dotT, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w with
    | zero => rfl
    | succ u => cases u

theorem E78_tr_letter {Γ : Ctx E58.sig} (i : Fin 52) :
    Term.translateV BK (E78_letP i (Γ := Γ)) = letT i := by
  unfold Term.translateV E78_letP
  simp only [Term.translate]
  rw [E78_BK_letter]
  simp only [letT, Term.subst]
  congr 1
  funext s z; cases z

theorem E78_subst_dotT {Γ Δ : Ctx T13.sig} (σ : CtxHom Δ Γ) (a b : Term T13.sig Γ (Sum.inr TypeSide.TSort.str)) :
    (dotT a b).subst σ = dotT (a.subst σ) (b.subst σ) := by
  simp only [dotT, Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem E78_subst_letT {Γ Δ : Ctx T13.sig} (σ : CtxHom Δ Γ) (i : Fin 52) :
    (letT (Γ := Γ) i).subst σ = letT i := by
  simp only [letT, Term.subst]
  congr 1
  funext s x; cases x

def E78_adm58 {Γ : Ctx E58.sig} : Term E58.sig Γ (Sum.inr TypeSide.TSort.str) :=
  E78_dotP (E78_dotP (E78_dotP (E78_dotP (E78_letP 26) (E78_letP 3)) (E78_letP 12)) (E78_letP 8)) (E78_letP 13)

theorem E78_adm58_img : (E78_adm58.translateV BK).subst E7_8_σ0 = AlgDB.Syntax.E513.admin := by
  unfold E78_adm58
  refine (congrArg (·.subst E7_8_σ0) (E78_tr_dot _ _)).trans ?_
  refine (E78_subst_dotT _ _ _).trans ?_
  refine congrArg₂ dotT ?_ (Eq.trans (congrArg (·.subst E7_8_σ0) (E78_tr_letter 13)) (E78_subst_letT _ _))
  refine (congrArg (·.subst E7_8_σ0) (E78_tr_dot _ _)).trans ?_
  refine (E78_subst_dotT _ _ _).trans ?_
  refine congrArg₂ dotT ?_ (Eq.trans (congrArg (·.subst E7_8_σ0) (E78_tr_letter 8)) (E78_subst_letT _ _))
  refine (congrArg (·.subst E7_8_σ0) (E78_tr_dot _ _)).trans ?_
  refine (E78_subst_dotT _ _ _).trans ?_
  refine congrArg₂ dotT ?_ (Eq.trans (congrArg (·.subst E7_8_σ0) (E78_tr_letter 12)) (E78_subst_letT _ _))
  refine (congrArg (·.subst E7_8_σ0) (E78_tr_dot _ _)).trans ?_
  refine (E78_subst_dotT _ _ _).trans ?_
  exact congrArg₂ dotT (Eq.trans (congrArg (·.subst E7_8_σ0) (E78_tr_letter 26)) (E78_subst_letT _ _))
    (Eq.trans (congrArg (·.subst E7_8_σ0) (E78_tr_letter 3)) (E78_subst_letT _ _))
theorem E78_mono {S : Signature.{0}} {E E' : Set (Equation S)} (h : E ⊆ E') {Γ : Ctx S} {s : S.Srt}
    {t t' : Term S Γ s} (p : Provable E t t') : Provable E' t t' := by
  induction p with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | ax e he => exact .ax e (h he)
  | congr f _ ih => exact .congr f ih
  | subst _ σ ih => exact .subst ih σ

theorem E78_emb_dot {Γ : Ctx TypeSide.TypeSig} (a b : Term TypeSide.TypeSig Γ TypeSide.TSort.str) :
    embS P58.prof.sig (AlgDB.Syntax.TypeSide.dot a b) = E78_dotP (embS P58.prof.sig a) (embS P58.prof.sig b) := by
  show Term.app _ _ = Term.app _ _
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem E78_emb_lit {Γ : Ctx TypeSide.TypeSig} (i : Fin 52) :
    embS P58.prof.sig (AlgDB.Syntax.TypeSide.lit (Γ := Γ) i) = E78_letP i := by
  show Term.app _ _ = Term.app _ _
  congr 1
  funext s x; cases x

theorem E78_subst_dotP {Γ Δ : Ctx E58.sig} (σ : CtxHom Δ Γ) (a b : Term E58.sig Γ (Sum.inr TypeSide.TSort.str)) :
    (E78_dotP a b).subst σ = E78_dotP (a.subst σ) (b.subst σ) := by
  simp only [E78_dotP, Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem E78_subst_letP {Γ Δ : Ctx E58.sig} (σ : CtxHom Δ Γ) (i : Fin 52) :
    (E78_letP (Γ := Γ) i).subst σ = E78_letP i := by
  simp only [E78_letP, Term.subst]
  congr 1
  funext s x; cases x

theorem E78_adm58_subst {Γ Δ : Ctx E58.sig} (σ : CtxHom Δ Γ) :
    (E78_adm58 : Term E58.sig Γ _).subst σ = E78_adm58 := by
  simp only [E78_adm58, E78_subst_dotP, E78_subst_letP]

theorem E78_adm58_prov : Provable (E58.Etot ES) (E78_adm58 : Term E58.sig GamI _) adminT := by
  have h := E78_admTS_prov
  have h2 : Provable (E58.Etot ES) (embS P58.prof.sig (Γ := []) E78_admTS) (embS P58.prof.sig (Γ := []) (AlgDB.Syntax.TypeSide.Arith.strT (word "Admin"))) := by
    have := Provable.translateV (F := Signature.Hom.toKHom P58.prof.sig.inclSig) (E' := E58.Etot ES)
      (fun e he => ProfPresentation.inclSig_resp ES P58.prof e he) h
    erw [translateV_inclSig, translateV_inclSig] at this
    exact this
  have h3 := Provable.subst h2 (Γ := GamI) (by intro s x; cases x)
  refine Eq.mpr (congrArg (fun t => Provable (E58.Etot ES) t adminT) ?_) h3
  simp only [E78_admTS, E78_emb_dot, E78_emb_lit]
  exact (E78_adm58_subst _).symm
def E78_eq1 : Equation E58.sig :=
  ⟨GamI, Sum.inr TypeSide.TSort.str,
    Term.app (S := E58.sig) (Sum.inr (Sum.inl E58.Att58.name)) (Term.args1
      (Term.app (S := E58.sig) (Sum.inl ⟨E58.Ent58.emp, E58.Ent58.dept, E58.Edge58.wrk⟩) (Term.args1 (Term.var Var.zero)))),
    adminT⟩

theorem E78_eq1_mem : E78_eq1 ∈ EI := Or.inl rfl

theorem E78_Q3_lhs : (E78_eq1.lhs.translateV BK).subst E7_8_σ0 =
    at13 .name (fkT .wrk (fkT .f (.var .zero))) := by
  refine (congrArg (·.subst E7_8_σ0) (E78_tr_name _)).trans ?_
  refine (congrArg (fun t => (at13 Att13.name t).subst E7_8_σ0) (E78_tr_wrk _)).trans ?_
  simp only [at13, fkT, Term.subst]
  congr 1
  funext s x
  cases x with
  | zero =>
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ y => cases y
  | succ y => cases y

theorem E78_Q3_M : E78_Q3 M78 := by
  intro ρ
  apply D78.toQ_inj (Sum.inr TypeSide.TSort.str)
  refine (congrArg (fun t => D78.toQ _ (Term.eval M78 ρ t)) E78_Q3_lhs.symm).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => D78.toQ _ (Term.eval M78 ρ t)) E78_adm58_img)
  refine (E78_eval_imgBK ρ E78_eq1.lhs).trans ?_
  refine Eq.trans ?_ (E78_eval_imgBK ρ (E78_adm58 (Γ := GamI))).symm
  exact Quotient.sound ((Provable.ax (E78_eq1.toConst rfl) (Or.inr ⟨E78_eq1, E78_eq1_mem, rfl, rfl⟩)).trans (E78_Rg_of_prov E78_adm58_prov).symm)

theorem E78_M_sat : M78.Sat (T13.Etot ES) := E78_satF ES M78 E78_HS_M E78_Q2_M E78_Q3_M
def E78_ρ0 : Env M78.car [Sum.inl Ent13.qr] := by
  intro s x
  cases x with
  | zero => exact PUnit.unit
  | succ y => cases y

/-- Injectivity key: `Etot_T13`-provably equal image terms (at the generic point) are `E_big`-provably equal. -/
theorem E78_key {s : E58.sig.Srt} {u u' : Term E58.sig GamI s}
    (h : Provable (T13.Etot ES) ((u.translateV BK).subst E7_8_σ0) ((u'.translateV BK).subst E7_8_σ0)) :
    E78_Rg s u u' := by
  have h1 := Interp.eval_eq_of_provable E78_M_sat h E78_ρ0
  have h2 := congrArg (D78.toQ s) h1
  exact Quotient.exact ((E78_eval_imgBK E78_ρ0 u).symm.trans (h2.trans (E78_eval_imgBK E78_ρ0 u')))


noncomputable def E78_m : SchemaPres.PresMor ES E58 T13 :=
  SchemaPres.PresMor.build kg13 α13 G13_respG (G13_respO ES)

theorem E78_m_map : (E78_m).toMapping = G13 ES := rfl
theorem E78_m_KT : (E78_m).KT.toKHom = BK := rfl

noncomputable def E78_B0 : Alg (CxtE (T13.Etot ES)) :=
  AlgPresentation.quotAlg (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr])

noncomputable def E78_A : Alg (CxtE (E58.Etot ES)) := (SchemaPres.Kstar E78_m).obj E78_B0


noncomputable def E78_pt : E78_A.obj.obj (AlgPresentation.genObj (E58.Etot ES) presI) :=
  (Quotient.functor (homRel (AlgPresentation.fullEqns (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr])))).map
    (show (⟨[]⟩ : Cxt (T13.sig.withConsts [Sum.inl Ent13.qr])) ⟶ ⟨GamI.map FF.onSrt⟩ from
      fun s y => (E7_8_σ0 y).toConst)


theorem E78_provC {S : Signature.{0}} {E : Set (Equation S)} {Γ : Ctx S} {F : Set (Equation (S.withConsts Γ))}
    (hF : ∀ e ∈ E, e.inclC Γ ∈ F) {s : S.Srt} {t t' : Term S Γ s} (h : Provable E t t') :
    Provable F t.toConst t'.toConst := by
  refine (congrArg₂ (fun a b => Provable F a b) (Term.toConst_eq t) (Term.toConst_eq t')).mpr ?_
  exact Provable.subst (Provable.inclC Γ hF h) _

theorem E78_Kf_singleTo {Δ : Ctx E58.sig} {s : E58.sig.Srt} (t : Term E58.sig Δ s) :
    (SchemaPres.Kf E78_m).map ((Quotient.functor (homRel (E58.Etot ES))).map (AlgPresentation.singleTo t)) =
      (Quotient.functor (homRel (T13.Etot ES))).map (AlgPresentation.singleTo (t.translateV BK)) := by
  refine congrArg (Quot.mk _) ?_
  funext s' y
  cases y with
  | zero => rfl
  | succ y => exact nomatch y

abbrev E78_F : Set (Equation (T13.sig.withConsts [Sum.inl Ent13.qr])) :=
  AlgPresentation.fullEqns (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr])

theorem E78_A_map_pt {s : E58.sig.Srt} (t : Term E58.sig GamI s) :
    E78_A.obj.map ((Quotient.functor (homRel (E58.Etot ES))).map (AlgPresentation.singleTo t)) E78_pt =
      (Quotient.functor (homRel (E78_F))).map
        (show (⟨[]⟩ : Cxt (T13.sig.withConsts [Sum.inl Ent13.qr])) ⟶ ⟨[BK.onSrt s]⟩ from
          AlgPresentation.singleTo (((t.translateV BK).subst E7_8_σ0).toConst)) := by
  refine (congrArg (fun f => E78_B0.obj.map f E78_pt) (E78_Kf_singleTo t)).trans ?_
  refine congrArg (Quot.mk _) ?_
  funext s' y
  cases y with
  | zero => exact (Term.toConst_subst (t.translateV BK) E7_8_σ0).symm
  | succ y => exact nomatch y

theorem E78_mem_of {s : E58.sig.Srt} (l r : Term E58.sig GamI s)
    (he : (⟨GamI, s, l, r⟩ : Equation E58.sig) ∈ presI.eqns)
    (hP : Provable (T13.Etot ES) ((l.translateV BK).subst E7_8_σ0) ((r.translateV BK).subst E7_8_σ0)) :
    E78_A.obj.map ((presI.eqnHoms (E58.Etot ES) _ he).1) E78_pt =
      E78_A.obj.map ((presI.eqnHoms (E58.Etot ES) _ he).2) E78_pt := by
  refine (E78_A_map_pt l).trans (Eq.trans ?_ (E78_A_map_pt r).symm)
  refine CategoryTheory.Quotient.sound _ (fun s' x => ?_)
  match s', x with
  | _, .zero => exact E78_provC (fun e he => Or.inl ⟨e, he, rfl⟩) hP

theorem E78_adminT_img : Provable (T13.Etot ES)
    ((adminT.translateV BK : Term T13.sig _ _).subst E7_8_σ0) AlgDB.Syntax.E513.admin := by
  have h := Provable.translateV (F := E78_m.KT.toKHom) E78_m.KT.resp
    (Provable.symm E78_adm58_prov)
  have h2 := Provable.subst h E7_8_σ0
  exact Eq.mp (congrArg (fun t => Provable (T13.Etot ES) _ t) E78_adm58_img) h2

theorem E78_pt_mem : E78_pt ∈ presI.solSet (E58.Etot ES) E78_A := by
  intro e he
  rcases e with ⟨c, s, l, r⟩
  have hc' : c = GamI := presI.inCtx _ he
  subst hc'
  have he0 := he
  refine E78_mem_of l r he0 ?_
  rcases he with he | he
  · cases he
    refine Eq.mpr (congrArg (fun t => Provable (T13.Etot ES) t _) E78_Q3_lhs) ?_
    exact Provable.trans (Provable.ax (E := T13.Etot ES)
      ⟨[Sum.inl Ent13.qr], Sum.inr TypeSide.TSort.str, at13 .name (fkT .wrk (fkT .f (.var .zero))), AlgDB.Syntax.E513.admin⟩
      (Or.inr (Or.inr (Or.inr rfl)))) (Provable.symm E78_adminT_img)
  · cases he
    refine Eq.mpr (congrArg₂ (fun a b => Provable (T13.Etot ES) a b) E78_Q2_lhs E78_Q2_rhs) ?_
    exact Provable.ax (E := T13.Etot ES)
      ⟨[Sum.inl Ent13.qr], Sum.inr TypeSide.TSort.bool,
        AlgDB.Syntax.E513.leT (at13 .sal (fkT .f (.var .zero))) (at13 .sal (fkT .sec (fkT .g (.var .zero)))),
        AlgDB.Syntax.E513.topT⟩ (Or.inr (Or.inr (Or.inl rfl)))

theorem E78_elt_norm {S : Signature.{0}} {E : Set (Equation S)} {P : AlgPresentation S} {s : S.Srt}
    (x : (AlgPresentation.quotAlg E P).obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)) :
    ∃ u : Term S P.ctx s, x = (Quotient.functor (homRel (AlgPresentation.fullEqns E P))).map
        (show (⟨[]⟩ : Cxt (S.withConsts P.ctx)) ⟶ ⟨[s]⟩ from AlgPresentation.singleTo u.toConst) := by
  induction x using Quot.inductionOn with
  | _ g =>
    refine ⟨(g (s := s) Var.zero).fromConst, congrArg (Quot.mk _) ?_⟩
    funext s' y
    cases y with
    | zero => exact (Term.toConst_fromConst _).symm
    | succ y => exact nomatch y

theorem E78_toA_single {s : E58.sig.Srt} (u : Term E58.sig GamI s) :
    AlgPresentation.toA E78_A E78_pt E78_pt_mem ((Quotient.functor (homRel (E58.Etot ES))).obj ⟨[s]⟩)
      ((Quotient.functor (homRel (AlgPresentation.fullEqns (E58.Etot ES) presI))).map
        (show (⟨[]⟩ : Cxt (E58.sig.withConsts GamI)) ⟶ ⟨[s]⟩ from AlgPresentation.singleTo u.toConst)) =
    (Quotient.functor (homRel (E78_F))).map
        (show (⟨[]⟩ : Cxt (T13.sig.withConsts [Sum.inl Ent13.qr])) ⟶ ⟨[BK.onSrt s]⟩ from
          AlgPresentation.singleTo (((u.translateV BK).subst E7_8_σ0).toConst)) := by
  have hs : AlgPresentation.sigmaOf (P := presI) (AlgPresentation.singleTo u.toConst) = AlgPresentation.singleTo u := by
    funext s' y
    cases y with
    | zero => exact Term.fromConst_toConst u
    | succ y => exact nomatch y
  exact (congrArg (fun v : CtxHom GamI [s] => E78_A.obj.map ((Quotient.functor (homRel (E58.Etot ES))).map
      (show (⟨GamI⟩ : Cxt E58.sig) ⟶ ⟨[s]⟩ from v)) E78_pt) hs).trans (E78_A_map_pt u)

theorem E78_prov_F {s : T13.sig.Srt} {t t' : Term T13.sig [Sum.inl Ent13.qr] s}
    (h : Provable E78_F t.toConst t'.toConst) : Provable (T13.Etot ES) t t' := by
  have := Provable.elimC (E := T13.Etot ES) (Ψ := [Sum.inl Ent13.qr]) ?_ (CtxHom.id _) h (fun _ y => nomatch y)
  · erw [Term.elimC_toConst, Term.elimC_toConst, Term.subst_id, Term.subst_id] at this
    exact this
  · intro e he
    rcases he with ⟨e0, h0, rfl⟩ | ⟨e0, h0, _, _⟩
    · exact ⟨e0, h0, rfl⟩
    · exact absurd h0 id

theorem E78_tr_K (K : KHom E58.sig T13.sig) (hK : K = Signature.Hom.toKHom FF)
    (σ : CtxHom [Sum.inl Ent13.qr] (GamI.map K.onSrt)) (hσ : HEq σ E7_8_σ0) {s : E58.sig.Srt} (u : Term E58.sig GamI s) :
    HEq ((u.translateV K).subst σ) ((u.translateV (Signature.Hom.toKHom FF)).subst E7_8_σ0) := by
  subst hK
  cases eq_of_heq hσ
  rfl

theorem E78_g_bij (s : E58.sig.Srt) :
    Function.Bijective (AlgPresentation.toA E78_A E78_pt E78_pt_mem ((Quotient.functor (homRel (E58.Etot ES))).obj ⟨[s]⟩)) := by
  constructor
  · intro x y hxy
    obtain ⟨u, rfl⟩ := E78_elt_norm x
    obtain ⟨u', rfl⟩ := E78_elt_norm y
    have hxy' := (E78_toA_single u).symm.trans (hxy.trans (E78_toA_single u'))
    have h1 := (Quotient.functor_map_eq_iff (homRel E78_F) _ _).1 hxy' Var.zero
    have h3 := E78_key (E78_prov_F h1)
    refine CategoryTheory.Quotient.sound _ (fun s' x => ?_)
    match s', x with
    | _, .zero => exact h3
  · intro y
    obtain ⟨t, rfl⟩ := E78_elt_norm (E := T13.Etot ES) (P := AlgPresentation.free [Sum.inl Ent13.qr]) (s := BK.onSrt s) y
    obtain ⟨u, hu⟩ := E7_8_pure_qr t s rfl
    refine ⟨_, (E78_toA_single u).trans ?_⟩
    have h : (u.translateV BK).subst E7_8_σ0 = t := by
      exact eq_of_heq ((E78_tr_K BK FF_eq.symm E7_8_σ0 HEq.rfl u).trans hu)
    exact congrArg (fun w => (Quotient.functor (homRel E78_F)).map
      (show (⟨[]⟩ : Cxt (T13.sig.withConsts [Sum.inl Ent13.qr])) ⟶ ⟨[BK.onSrt s]⟩ from
        AlgPresentation.singleTo w.toConst)) h

theorem E78_natTrans_bij {T : Signature.{0}} {A B : Alg (Cxt T)} (φ : A.obj ⟶ B.obj)
    (h : ∀ s, Function.Bijective (φ.app ⟨[s]⟩)) (Γ : Ctx T) :
    Function.Bijective (φ.app ⟨Γ⟩) := by
  have hnat : ∀ a, eComp B Γ (φ.app ⟨Γ⟩ a) = fun s x => φ.app ⟨[s]⟩ (eComp A Γ a x) := by
    intro a
    funext s x
    exact (NatTrans.naturality_apply φ (show (⟨Γ⟩ : Cxt T) ⟶ ⟨[s]⟩ from CtxHom.proj x) a).symm
  have iA := (eComp_bij A Γ)
  have iB := (eComp_bij B Γ)
  constructor
  · intro a b hab
    apply iA.1
    have := congrArg (eComp B Γ) hab
    rw [hnat, hnat] at this
    funext s x
    exact (h s).1 (congrFun (congrFun this s) x)
  · intro b
    choose g hg using fun s => (h s).2
    obtain ⟨a, ha⟩ := iA.2 (fun s x => g s (eComp B Γ b x))
    refine ⟨a, iB.1 ?_⟩
    rw [hnat, ha]
    funext s x
    exact hg s _

noncomputable abbrev E78_g : AlgPresentation.quotAlg (E58.Etot ES) presI ⟶ E78_A :=
  AlgPresentation.toAlgHom E78_A E78_pt E78_pt_mem

theorem E78_g_bij_all (X : CxtE (E58.Etot ES)) : Function.Bijective ((E78_g).hom.app X) := by
  obtain ⟨⟨Γ⟩⟩ := X
  exact E78_natTrans_bij (A := AlgPresentation.Aq (AlgPresentation.quotAlg (E58.Etot ES) presI))
    (B := AlgPresentation.Aq E78_A)
    (Functor.whiskerLeft (Quotient.functor (homRel (E58.Etot ES))) (E78_g).hom)
    (fun s => E78_g_bij s) Γ

instance E78_g_isIso : IsIso (E78_g) := by
  have h1 : IsIso (E78_g).hom := by
    have : ∀ X, IsIso ((E78_g).hom.app X) := fun X => by
      rw [isIso_iff_bijective]; exact E78_g_bij_all X
    exact NatIso.isIso_of_isIso_app _
  have h2 : IsIso ((IsAlg _).ι.map (E78_g)) := h1
  exact isIso_of_reflects_iso (E78_g) (IsAlg _).ι

/-- The QR entity as a collage object. -/
abbrev qrObj : (T13.schema ES).Collage := T13.sortObj ES (.inl Ent13.qr)

section QE
open AlgPresentation
variable {S : Signature.{0}} (E : Set (Equation S)) (Γ : Ctx S)

noncomputable def E78_qeEquiv (X : CxtE E) :
    (quotAlg E (free Γ)).obj.obj X ≃ ((Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ X) := by
  let P : AlgPresentation S := free Γ
  let F := fullEqns E P
  have hF : ∀ e ∈ F, ∃ e₀ ∈ E, e = e₀.inclC Γ := by
    rintro _ (⟨e₀, he₀, rfl⟩ | ⟨e, he, _⟩)
    · exact ⟨e₀, he₀, rfl⟩
    · exact False.elim he
  have hF' : ∀ e ∈ E, e.inclC Γ ∈ F := fun e he => Or.inl ⟨e, he, rfl⟩
  exact
    { toFun := Quot.lift
        (fun σ : CtxHom (S := S.withConsts Γ) [] X.as.ctx =>
          (Quot.mk _ (fun _ y => (σ y).fromConst) :
            (Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ X))
        (fun a b h => by
          have h' : homRel F a b := (HomRel.compClosure_iff_self (homRel F) _ _).1 h
          apply Quot.sound
          apply HomRel.CompClosure.of
          intro _ y
          exact Provable.elimC hF (CtxHom.id Γ) (h' y) _)
      invFun := Quot.lift
        (fun τ : CtxHom Γ X.as.ctx =>
          (Quot.mk _ (fun _ y => (τ y).toConst) :
            (Quotient.functor (homRel F)).obj ⟨[]⟩ ⟶ (Quotient.functor (homRel F)).obj ⟨X.as.ctx⟩))
        (fun a b h => by
          have h' : homRel E a b := (HomRel.compClosure_iff_self (homRel E) _ _).1 h
          apply Quot.sound
          apply HomRel.CompClosure.of
          intro _ y
          exact (congrArg₂ (fun x z => Provable F x z) (Term.toConst_eq _) (Term.toConst_eq _)).mpr
            ((Provable.inclC Γ hF' (h' y)).subst _))
      left_inv := fun q => Quot.inductionOn q fun σ => congrArg (Quot.mk _)
        (funext fun _ => funext fun y => Term.toConst_fromConst (σ y))
      right_inv := fun q => Quot.inductionOn q fun τ => congrArg (Quot.mk _)
        (funext fun _ => funext fun y => Term.fromConst_toConst (τ y)) }

theorem E78_qeEquiv_map {X : CxtE E} (f : genObj E (free Γ) ⟶ X) :
    E78_qeEquiv E Γ X ((quotAlg E (free Γ)).obj.map f (gen E (free Γ))) = f := by
  obtain ⟨f0, rfl⟩ : ∃ f₀, (Quotient.functor (homRel E)).map f₀ = f := ⟨Quot.out f, Quot.out_eq f⟩
  have hk := AlgPresentation.key (E := E) (P := free Γ) (Θ := X) (fun _ y => (f0 y).toConst)
  have hs : sigmaOf (P := free Γ) (fun _ y => (f0 y).toConst) = f0 := by
    funext s' y; exact Term.fromConst_toConst (f0 y)
  rw [hs] at hk
  rw [hk]
  exact congrArg (Quot.mk _) (funext fun _ => funext fun y => Term.fromConst_toConst (f0 y))
end QE

noncomputable def E78_psi : (T13.schema ES).yI qrObj ⟶ (T13.R6_7_restr ES).obj E78_B0 :=
  ((T13.schema ES).yIEquiv qrObj _).symm
    (AlgPresentation.gen (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr]))

theorem E78_psi_app (X : (T13.schema ES).Collage) (h : qrObj ⟶ X) :
    (E78_psi).hom.app X h =
      E78_B0.obj.map ((T13.collageIncl ES).map h)
        (AlgPresentation.gen (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr])) := rfl

theorem E78_psi_bij (X : (T13.schema ES).Collage) : Function.Bijective ((E78_psi).hom.app X) := by
  obtain ⟨ff⟩ := T13.collageIncl_fullyFaithful ES
  have h1 : ∀ h : qrObj ⟶ X, (E78_psi).hom.app X h =
      (E78_qeEquiv (T13.Etot ES) [Sum.inl Ent13.qr] ((T13.collageIncl ES).obj X)).symm
        ((T13.collageIncl ES).map h) := by
    intro h
    refine (Equiv.eq_symm_apply _).2 ?_
    exact (congrArg (E78_qeEquiv (T13.Etot ES) [Sum.inl Ent13.qr] ((T13.collageIncl ES).obj X))
      (E78_psi_app X h)).trans (E78_qeEquiv_map _ _ _)
  have hb := (Equiv.bijective (E78_qeEquiv (T13.Etot ES) [Sum.inl Ent13.qr]
    ((T13.collageIncl ES).obj X)).symm).comp (ff.map_bijective qrObj X)
  constructor
  · intro a b hab
    exact hb.1 (((h1 a).symm.trans (hab.trans (h1 b))))
  · intro y
    obtain ⟨a, ha⟩ := hb.2 y
    exact ⟨a, (h1 a).trans ha⟩

theorem E78_incl_edge {a b : Ent13} (e : Edge13 a b) :
    (T13.collageIncl ES).map (edgeArrow (ES := ES) (P := T13) (a := a) (b := b) e) =
   (Quotient.functor (homRel (T13.Etot ES))).map (AlgPresentation.singleTo (S := T13.sig) (Γ := [Sum.inl a]) (s := Sum.inl b) (fkT e (Term.var Var.zero))) := by
  refine congrArg (Quot.mk _) ?_
  funext s y
  cases y with
  | zero =>
    show Term.app _ _ = Term.app _ _
    congr 1
    funext s' x
    cases x with
    | zero => rfl
    | succ x => exact nomatch x
  | succ y => exact nomatch y

theorem E78_psi_edge {b : Ent13} (e : Edge13 Ent13.qr b) :
    E78_psi.hom.app (T13.sortObj ES (.inl b)) (edgeArrow (ES := ES) (P := T13) (a := Ent13.qr) (b := b) e) =
      Quot.mk _ (AlgPresentation.singleTo (S := T13.sig.withConsts [Sum.inl Ent13.qr]) (Γ := [])
        ((fkT e (Term.var Var.zero) : Term T13.sig [Sum.inl Ent13.qr] (Sum.inl b)).toConst)) := by
  let g0 : CtxHom (S := T13.sig.withConsts [Sum.inl Ent13.qr]) [] [Sum.inl b] :=
    AlgPresentation.singleTo ((fkT e (Term.var Var.zero) : Term T13.sig [Sum.inl Ent13.qr] (Sum.inl b)).toConst)
  have hk := AlgPresentation.key (E := T13.Etot ES) (P := AlgPresentation.free [Sum.inl Ent13.qr])
    (Θ := (Quotient.functor (homRel (T13.Etot ES))).obj ⟨[Sum.inl b]⟩) g0
  have hs : AlgPresentation.sigmaOf (S := T13.sig) (P := AlgPresentation.free (S := T13.sig) [Sum.inl Ent13.qr]) g0 =
      (AlgPresentation.singleTo (S := T13.sig) (Γ := [Sum.inl Ent13.qr]) (s := Sum.inl b) (fkT e (Term.var Var.zero))) := by
    funext s' y
    cases y with
    | zero => exact Term.fromConst_toConst _
    | succ y => exact nomatch y
  refine Eq.trans ?_ hk
  refine Eq.trans (congrArg (fun f => E78_B0.obj.map f
    (AlgPresentation.gen (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr]))) (E78_incl_edge e)) ?_
  exact (congrArg (fun f => (AlgPresentation.quotAlg (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr])).obj.map
    ((Quotient.functor (homRel (T13.Etot ES))).map f) (AlgPresentation.gen (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr]))) hs.symm)

instance E78_psi_isIso : IsIso E78_psi := by
  have h1 : IsIso E78_psi.hom := by
    have : ∀ X, IsIso ((E78_psi).hom.app X) := fun X => by
      rw [isIso_iff_bijective]; exact E78_psi_bij X
    exact NatIso.isIso_of_isIso_app _
  have h2 : IsIso ((IsInstance _).ι.map E78_psi) := h1
  exact isIso_of_reflects_iso (E78_psi) (IsInstance _).ι

noncomputable def E78_yIso : (T13.schema ES).yI qrObj ≅ (T13.R6_7_restr ES).obj E78_B0 :=
  asIso E78_psi


noncomputable def E78_θ : (AlgDB.delta (G13 ES)).obj ((T13.schema ES).yI qrObj) ≅ I58 :=
  (AlgDB.delta (G13 ES)).mapIso (E78_yIso ≪≫ Iso.refl _) ≪≫
    (((SchemaPres.deltaRestrIso (ES := ES) E78_m).app E78_B0).symm) ≪≫
    ((E58.R6_7_restr ES).mapIso (asIso E78_g)).symm ≪≫ Iso.refl _


theorem E78_g_genElem_emp :
    E78_g.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.emp) .zero) =
      E78_A.obj.map ((Quotient.functor (homRel (E58.Etot ES))).map
        (AlgPresentation.singleTo (Term.var (.zero : Var GamI (.inl AlgDB.Syntax.E58.Ent58.emp)) : Term E58.sig GamI _))) E78_pt := by
  have hn := ConcreteCategory.congr_hom (E78_g.hom.naturality
    ((Quotient.functor (homRel (E58.Etot ES))).map (AlgPresentation.singleTo (Term.var (.zero : Var GamI (.inl AlgDB.Syntax.E58.Ent58.emp)) : Term E58.sig GamI _))))
    (AlgPresentation.gen (E58.Etot ES) presI)
  have hgen : E78_g.hom.app (AlgPresentation.genObj (E58.Etot ES) presI) (AlgPresentation.gen (E58.Etot ES) presI) = E78_pt :=
    AlgPresentation.toA_gen E78_A E78_pt E78_pt_mem
  refine Eq.trans hn ?_
  exact congrArg (fun p => E78_A.obj.map _ p) hgen

theorem E78_g_genElem_dept :
    E78_g.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.dept) (.succ .zero)) =
      E78_A.obj.map ((Quotient.functor (homRel (E58.Etot ES))).map
        (AlgPresentation.singleTo (Term.var (.succ .zero : Var GamI (.inl AlgDB.Syntax.E58.Ent58.dept)) : Term E58.sig GamI _))) E78_pt := by
  have hn := ConcreteCategory.congr_hom (E78_g.hom.naturality
    ((Quotient.functor (homRel (E58.Etot ES))).map (AlgPresentation.singleTo (Term.var (.succ .zero : Var GamI (.inl AlgDB.Syntax.E58.Ent58.dept)) : Term E58.sig GamI _))))
    (AlgPresentation.gen (E58.Etot ES) presI)
  have hgen : E78_g.hom.app (AlgPresentation.genObj (E58.Etot ES) presI) (AlgPresentation.gen (E58.Etot ES) presI) = E78_pt :=
    AlgPresentation.toA_gen E78_A E78_pt E78_pt_mem
  refine Eq.trans hn ?_
  exact congrArg (fun p => E78_A.obj.map _ p) hgen


theorem E78_θ_emp : (E78_θ).inv.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.emp) .zero) =
    edgeArrow (ES := ES) (P := T13) (a := Ent13.qr) (b := Ent13.emp) Edge13.f := by
  have hx : ∀ y, (E78_θ).inv.hom.app (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.emp)) y =
      (inv E78_psi).hom.app ((G13 ES).collage.obj (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.emp)))
        (E78_B0.obj.map ((eqToIso (SchemaPres.collage_comm E78_m).symm).hom.app (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.emp))) (E78_g.hom.app _ y)) := fun y => rfl
  have e1 : (eqToIso (SchemaPres.collage_comm E78_m).symm).hom.app (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.emp)) = 𝟙 _ := by
    rw [eqToIso.hom, eqToHom_app]; rfl
  have hy : E78_B0.obj.map ((eqToIso (SchemaPres.collage_comm E78_m).symm).hom.app (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.emp)))
      (E78_g.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.emp) .zero)) =
      E78_psi.hom.app (T13.sortObj ES (.inl Ent13.emp)) (edgeArrow (ES := ES) (P := T13) (a := Ent13.qr) (b := Ent13.emp) Edge13.f) := by
    refine (congrArg (fun m => E78_B0.obj.map m (E78_g.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.emp) .zero))) e1).trans ?_
    refine (ConcreteCategory.congr_hom (E78_B0.obj.map_id _) _).trans ?_
    refine (E78_g_genElem_emp).trans ?_
    refine (E78_A_map_pt _).trans ?_
    exact (E78_psi_edge Edge13.f).symm
  have := congrArg (fun φ => φ.hom.app (T13.sortObj ES (.inl Ent13.emp)) (edgeArrow (ES := ES) (P := T13) (a := Ent13.qr) (b := Ent13.emp) Edge13.f)) (IsIso.hom_inv_id E78_psi)
  exact (hx _).trans ((congrArg (fun z => (inv E78_psi).hom.app _ z) hy).trans this)

theorem E78_θ_dept : (E78_θ).inv.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.dept) (.succ .zero)) =
    edgeArrow (ES := ES) (P := T13) (a := Ent13.qr) (b := Ent13.dept) Edge13.g := by
  have hx : ∀ y, (E78_θ).inv.hom.app (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.dept)) y =
      (inv E78_psi).hom.app ((G13 ES).collage.obj (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.dept)))
        (E78_B0.obj.map ((eqToIso (SchemaPres.collage_comm E78_m).symm).hom.app (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.dept))) (E78_g.hom.app _ y)) := fun y => rfl
  have e1 : (eqToIso (SchemaPres.collage_comm E78_m).symm).hom.app (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.dept)) = 𝟙 _ := by
    rw [eqToIso.hom, eqToHom_app]; rfl
  have hy : E78_B0.obj.map ((eqToIso (SchemaPres.collage_comm E78_m).symm).hom.app (E58.sortObj ES (.inl AlgDB.Syntax.E58.Ent58.dept)))
      (E78_g.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.dept) (.succ .zero))) =
      E78_psi.hom.app (T13.sortObj ES (.inl Ent13.dept)) (edgeArrow (ES := ES) (P := T13) (a := Ent13.qr) (b := Ent13.dept) Edge13.g) := by
    refine (congrArg (fun m => E78_B0.obj.map m (E78_g.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.dept) (.succ .zero)))) e1).trans ?_
    refine (ConcreteCategory.congr_hom (E78_B0.obj.map_id _) _).trans ?_
    refine (E78_g_genElem_dept).trans ?_
    refine (E78_A_map_pt _).trans ?_
    exact (E78_psi_edge Edge13.g).symm
  have := congrArg (fun φ => φ.hom.app (T13.sortObj ES (.inl Ent13.dept)) (edgeArrow (ES := ES) (P := T13) (a := Ent13.qr) (b := Ent13.dept) Edge13.g)) (IsIso.hom_inv_id E78_psi)
  exact (hx _).trans ((congrArg (fun z => (inv E78_psi).hom.app _ z) hy).trans this)

/-- Helper (b), Remark 7.9: `Δ_G y(QR) ≅ I` (Fig. 2 erratum: over the strict axioms). -/
noncomputable def θ58 : (AlgDB.delta (G13 ES)).obj ((T13.schema ES).yI qrObj) ≅ I58 := E78_θ

/-- Helper: `θ` sends the generator `e` of `I` to the arrow `f : QR → Emp`. -/
theorem θ58_emp : θ58.inv.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.emp) .zero) =
    edgeArrow (ES := ES) (P := T13) (a := Ent13.qr) (b := Ent13.emp) Edge13.f := E78_θ_emp

/-- Helper: `θ` sends the generator `d` of `I` to the arrow `g : QR → Dept`. -/
theorem θ58_dept : θ58.inv.hom.app _ (genElem presI (s := .inl AlgDB.Syntax.E58.Ent58.dept) (.succ .zero)) =
    edgeArrow (ES := ES) (P := T13) (a := Ent13.qr) (b := Ent13.dept) Edge13.g := E78_θ_dept

/-- Remark 7.9: `K(QR) ≃ (I ⟶ J)`, via the Pi adjunction, Yoneda and `θ` (Fig. 2 erratum). -/
noncomputable def E7_9_paper_equiv :
    K58.obj.obj (T13.sortObj ES (.inl Ent13.qr)) ≃ (I58 ⟶ J58) :=
  (AlgDB.piEquiv (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj).trans
    (θ58.homCongr (Iso.refl J58))

theorem E7_9_paper_equiv_eval (r : K58.obj.obj qrObj) :
    evalGen (E7_9_paper_equiv r) = qrRow r := by
  have hE : E7_9_paper_equiv r = θ58.inv ≫
      AlgDB.piEquiv (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj r := by
    show θ58.inv ≫ (AlgDB.piEquiv (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj r ≫ (Iso.refl J58).hom) = _
    simp
  unfold evalGen qrRow
  rw [hE]
  refine Prod.ext ?_ ?_
  · show J58_emp ((AlgDB.piEquiv (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj r).hom.app _
        (θ58.inv.hom.app _ _)) = _
    rw [θ58_emp]
    exact congrArg J58_emp (AlgDB.counit_app_map (G13 ES) (AlgDB.adjPi (G13 ES)) J58 _ _ _ r).symm
  · show J58_dept ((AlgDB.piEquiv (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj r).hom.app _
        (θ58.inv.hom.app _ _)) = _
    rw [θ58_dept]
    exact congrArg J58_dept (AlgDB.counit_app_map (G13 ES) (AlgDB.adjPi (G13 ES)) J58 _ _ _ r).symm

/-- Example 7.8: QR has 3 rows (Fig. 2 erratum: 12 under the literal Fig. 2). -/
theorem E7_8_paper_card :
    Nat.card (K58.obj.obj (T13.sortObj ES (.inl Ent13.qr))) = 3 :=
  (Nat.card_congr E7_9_paper_equiv).trans E6_17_paper_card

/-- Example 7.8: the rows are (e2,d1), (e6,d1), (e6,d2) (Fig. 2 erratum). -/
theorem E7_8_paper_rows : Set.range qrRow = {(1, 0), (5, 0), (5, 1)} := by
  have h : Set.range qrRow = Set.range evalGen := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨_, E7_9_paper_equiv_eval r⟩
    · rintro ⟨f, rfl⟩
      exact ⟨E7_9_paper_equiv.symm f, by rw [← E7_9_paper_equiv_eval]; simp⟩
  rw [h, E6_17_paper_range]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Example 7.10: `Δ_F K` (Fig. 2 erratum: over the strict axioms). -/
noncomputable def DK58 : Instance ((R14).schema ES) := (AlgDB.delta (F14 ES)).obj K58

/-- Example 7.10: three rows (Fig. 2 erratum: 12 under the literal Fig. 2). -/
theorem E7_10_paper_card :
    Nat.card (DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A))) = 3 := by
  have h : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A)) =
      K58.obj.obj (T13.sortObj ES (.inl Ent13.qr)) := by
    show K58.obj.obj (.ent ((F14 ES).E.obj (R14.entObj Vtx14.A))) = _
    rw [F14_ent ES]
    rfl
  rw [h]
  exact E7_8_paper_card

/-- The value of attribute `a` at a row of `Δ_F K`, read in `J_t` through the counit. -/
noncomputable def aVal (a : Att14) (r : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A))) :=
  J58data.sortEquiv J58_sat _
    (ε58.hom.app (E58.sortObj ES (.inr (R14.prof.sig.tgt a)))
      (DK58.obj.map (attObs (ES := ES) (P := R14) a) r))

open AlgPresentation in
noncomputable def E78_zG {S : Signature.{0}} {ES : Set (Equation S)} {P : SchemaPres S} (X : AlgPresentation P.sig)
    {s : P.sig.Srt} (t : Term P.sig X.ctx s) : (P.instSem ES X).obj.obj (P.sortObj ES s) :=
  Eq.mpr (congrArg (AlgPresentation.quotAlg (P.Etot ES) X).obj.obj (P.collageObj_sortObj_aux ES s))
    ((AlgPresentation.quotAlg (P.Etot ES) X).obj.map
      ((Quotient.functor (homRel (P.Etot ES))).map (AlgPresentation.singleTo t))
      (AlgPresentation.gen (P.Etot ES) X))

open AlgPresentation in
theorem E78_compat_term {S : Signature.{0}} {ES : Set (Equation S)} {Mt : InterpE ES} {P : SchemaPres S}
    (T : P.TableData ES Mt) (h : T.interp.Sat (P.Etot ES)) (X : AlgPresentation P.sig)
    (f : P.instSem ES X ⟶ T.toInstance h) (s : P.sig.Srt) (t : Term P.sig X.ctx s) :
    T.sortEquiv h s (f.hom.app _ (E78_zG (ES := ES) X t)) = t.eval T.interp (ptEnv T h X f) := by
  let σ := (Quotient.functor (homRel (P.Etot ES))).map (singleTo t : (⟨X.ctx⟩ : Cxt P.sig) ⟶ ⟨[s]⟩)
  have n : (gHom T h X f).hom.app _ ((quotAlg (P.Etot ES) X).obj.map σ (gen (P.Etot ES) X)) =
      (T.alg h).obj.map σ (ptOf T h X f) :=
    ConcreteCategory.congr_hom ((gHom T h X f).hom.naturality σ) (gen (P.Etot ES) X)
  have n2 := n.trans (FE_obj_map (P.Etot ES) ⟨T.interp, h⟩ _ _)
  have e1 := gHom_app T h X f (P.sortObj ES s) (E78_zG (ES := ES) X t)
  cases s <;>
  exact (congrArg (envEquiv (car := T.interp.car) _) (e1.trans n2)).trans rfl
noncomputable abbrev E78_obsArrow {τ : TypeSide.TSort} (u : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr τ)) :
    T13.sortObj ES (.inl Ent13.qr) ⟶ T13.sortObj ES (.inr τ) :=
  SchemaPres.obsClass (ES := ES) (P := T13) Ent13.qr τ u

theorem E78_incl_obs {τ : TypeSide.TSort} (u : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr τ)) :
    (T13.collageIncl ES).map (E78_obsArrow u) =
   (Quotient.functor (homRel (T13.Etot ES))).map (AlgPresentation.singleTo (S := T13.sig) (Γ := [Sum.inl Ent13.qr]) (s := Sum.inr τ) u) := by
  refine congrArg (Quot.mk _) ?_
  funext s y
  cases y with
  | zero => rfl
  | succ y => exact nomatch y
theorem E78_psi_obs {τ : TypeSide.TSort} (u : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr τ)) :
    E78_psi.hom.app (T13.sortObj ES (.inr τ)) (E78_obsArrow u) =
      Quot.mk _ (AlgPresentation.singleTo (S := T13.sig.withConsts [Sum.inl Ent13.qr]) (Γ := [])
        (u.toConst)) := by
  let g0 : CtxHom (S := T13.sig.withConsts [Sum.inl Ent13.qr]) [] [Sum.inr τ] :=
    AlgPresentation.singleTo (u.toConst)
  have hk := AlgPresentation.key (E := T13.Etot ES) (P := AlgPresentation.free [Sum.inl Ent13.qr])
    (Θ := (Quotient.functor (homRel (T13.Etot ES))).obj ⟨[Sum.inr τ]⟩) g0
  have hs : AlgPresentation.sigmaOf (S := T13.sig) (P := AlgPresentation.free (S := T13.sig) [Sum.inl Ent13.qr]) g0 =
      (AlgPresentation.singleTo (S := T13.sig) (Γ := [Sum.inl Ent13.qr]) (s := Sum.inr τ) u) := by
    funext s' y
    cases y with
    | zero => exact Term.fromConst_toConst _
    | succ y => exact nomatch y
  refine Eq.trans ?_ hk
  refine Eq.trans (congrArg (fun f => E78_B0.obj.map f
    (AlgPresentation.gen (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr]))) (E78_incl_obs u)) ?_
  exact (congrArg (fun f => (AlgPresentation.quotAlg (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr])).obj.map
    ((Quotient.functor (homRel (T13.Etot ES))).map f) (AlgPresentation.gen (T13.Etot ES) (AlgPresentation.free [Sum.inl Ent13.qr]))) hs.symm)

theorem E78_g_zG {τ : TypeSide.TSort} (t : Term E58.sig GamI (Sum.inr τ)) :
    E78_g.hom.app _ (E78_zG (ES := ES) (P := E58) presI t) =
      E78_A.obj.map ((Quotient.functor (homRel (E58.Etot ES))).map
        (AlgPresentation.singleTo t)) E78_pt := by
  have hn := ConcreteCategory.congr_hom (E78_g.hom.naturality
    ((Quotient.functor (homRel (E58.Etot ES))).map (AlgPresentation.singleTo t)))
    (AlgPresentation.gen (E58.Etot ES) presI)
  have hgen : E78_g.hom.app (AlgPresentation.genObj (E58.Etot ES) presI) (AlgPresentation.gen (E58.Etot ES) presI) = E78_pt :=
    AlgPresentation.toA_gen E78_A E78_pt E78_pt_mem
  refine Eq.trans hn ?_
  exact congrArg (fun p => E78_A.obj.map _ p) hgen

theorem E78_θ_zG {τ : TypeSide.TSort} (t : Term E58.sig GamI (Sum.inr τ)) :
    (E78_θ).inv.hom.app _ (E78_zG (ES := ES) (P := E58) presI t) =
      E78_obsArrow (((t.translateV BK).subst E7_8_σ0 : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr τ))) := by
  have hx : ∀ y, (E78_θ).inv.hom.app (E58.sortObj ES (.inr τ)) y =
      (inv E78_psi).hom.app ((G13 ES).collage.obj (E58.sortObj ES (.inr τ)))
        (E78_B0.obj.map ((eqToIso (SchemaPres.collage_comm E78_m).symm).hom.app (E58.sortObj ES (.inr τ))) (E78_g.hom.app _ y)) := fun y => rfl
  have e1 : (eqToIso (SchemaPres.collage_comm E78_m).symm).hom.app (E58.sortObj ES (.inr τ)) = 𝟙 _ := by
    rw [eqToIso.hom, eqToHom_app]; rfl
  have hy : E78_B0.obj.map ((eqToIso (SchemaPres.collage_comm E78_m).symm).hom.app (E58.sortObj ES (.inr τ)))
      (E78_g.hom.app _ (E78_zG (ES := ES) (P := E58) presI t)) =
      E78_psi.hom.app (T13.sortObj ES (.inr τ)) (E78_obsArrow (((t.translateV BK).subst E7_8_σ0 : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr τ)))) := by
    refine (congrArg (fun m => E78_B0.obj.map m (E78_g.hom.app _ (E78_zG (ES := ES) (P := E58) presI t))) e1).trans ?_
    refine (ConcreteCategory.congr_hom (E78_B0.obj.map_id _) _).trans ?_
    refine (E78_g_zG t).trans ?_
    refine (E78_A_map_pt _).trans ?_
    exact (E78_psi_obs _).symm
  have := congrArg (fun φ => φ.hom.app (T13.sortObj ES (.inr τ)) (E78_obsArrow (((t.translateV BK).subst E7_8_σ0 : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr τ))))) (IsIso.hom_inv_id E78_psi)
  exact (hx _).trans ((congrArg (fun z => (inv E78_psi).hom.app _ z) hy).trans this)
theorem E78_val_term (r : K58.obj.obj qrObj) {τ : TypeSide.TSort} (t : Term E58.sig GamI (Sum.inr τ)) :
    J58data.sortEquiv J58_sat (Sum.inr τ)
      (ε58.hom.app (E58.sortObj ES (.inr τ))
        (K58.obj.map (E78_obsArrow (((t.translateV BK).subst E7_8_σ0 : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr τ)))) r)) =
      t.eval J58data.interp (envOf (qrRow r)) := by
  have h1 := AlgDB.counit_app_map (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj (E58.sortObj ES (.inr τ))
    (E78_obsArrow (((t.translateV BK).subst E7_8_σ0 : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr τ)))) r
  have hE : E7_9_paper_equiv r = θ58.inv ≫
      AlgDB.piEquiv (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj r := by
    show θ58.inv ≫ (AlgDB.piEquiv (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj r ≫ (Iso.refl J58).hom) = _
    simp
  have hz := E78_θ_zG t
  have hc : ∀ {A B C : Instance ((E58).schema ES)} (f : A ⟶ B) (g : B ⟶ C) (X) (y : A.obj.obj X),
      (f ≫ g).hom.app X y = g.hom.app X (f.hom.app X y) := fun _ _ _ _ => rfl
  have hid := congrArg (fun φ => φ.hom.app (E58.sortObj ES (.inr τ)) (E78_zG (ES := ES) (P := E58) presI t))
    (E78_θ.inv_hom_id)
  have h3 : (AlgDB.piEquiv (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj r).hom.app (E58.sortObj ES (.inr τ))
      (E78_obsArrow (((t.translateV BK).subst E7_8_σ0 : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr τ)))) =
      (E7_9_paper_equiv r).hom.app _ (E78_zG (ES := ES) (P := E58) presI t) := by
    have e2 : AlgDB.piEquiv (G13 ES) (AlgDB.adjPi (G13 ES)) J58 qrObj r = E78_θ.hom ≫ E7_9_paper_equiv r := by
      rw [hE]; exact (Iso.hom_inv_id_assoc _ _).symm
    rw [e2]
    refine (hc _ _ _ _).trans ?_
    refine congrArg ((E7_9_paper_equiv r).hom.app _) ?_
    refine Eq.trans (congrArg (fun y => E78_θ.hom.hom.app _ y) hz.symm) ?_
    exact ((hc E78_θ.inv E78_θ.hom _ _).symm.trans hid)
  refine (congrArg (J58data.sortEquiv J58_sat (Sum.inr τ)) (h1.trans h3)).trans ?_
  refine (E78_compat_term J58data J58_sat presI (E7_9_paper_equiv r) _ t).trans ?_
  have := ptEnv_eq (E7_9_paper_equiv r)
  rw [this, E7_9_paper_equiv_eval]
open AlgDB.Syntax.E58 in
noncomputable def E78_at (α : Att58) (t : Term E58.sig GamI (Sum.inl (E58.prof.sig.src α))) :
    Term E58.sig GamI (Sum.inr (E58.prof.sig.tgt α)) :=
  Term.app (S := E58.sig) (.inr (.inl α)) (Term.args1 t)
open AlgDB.Syntax.E58 in
noncomputable def E78_fk {a b : Ent58} (e : a ⟶ b) (t : Term E58.sig GamI (Sum.inl a)) :
    Term E58.sig GamI (Sum.inl b) :=
  Term.app (S := E58.sig) (.inl ⟨a, b, e⟩) (Term.args1 t)
open AlgDB.Syntax.E58 in
noncomputable def E78_tLast : Term E58.sig GamI (Sum.inr TypeSide.TSort.str) :=
  E78_at Att58.last (.var .zero)
open AlgDB.Syntax.E58 in
noncomputable def E78_tName : Term E58.sig GamI (Sum.inr TypeSide.TSort.str) :=
  E78_at Att58.name (.var (.succ .zero))
open AlgDB.Syntax.E58 in
noncomputable def E78_tDiff : Term E58.sig GamI (Sum.inr TypeSide.TSort.int) :=
  Term.app (S := E58.sig) (.inr (.inr TypeSide.TSym.add))
    (Term.args2 (E78_at Att58.sal (E78_fk Edge58.sec (.var (.succ .zero))))
      (Term.app (S := E58.sig) (.inr (.inr TypeSide.TSym.neg)) (Term.args1 (E78_at Att58.sal (.var .zero)))))
theorem E78_BK_add : BK.onSym (Sum.inr (Sum.inr TypeSide.TSym.add)) =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.add)) (Term.args2 (Term.var Var.zero) (Term.var (Var.succ Var.zero))) := by
  show Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.add)) _ = _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem E78_BK_neg : BK.onSym (Sum.inr (Sum.inr TypeSide.TSym.neg)) =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.neg)) (Term.args1 (Term.var Var.zero)) := by
  show Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.neg)) _ = _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ y => cases y

theorem E78_tr_last {Γ : Ctx E58.sig} (x : Term E58.sig Γ (Sum.inl E58.Ent58.emp)) :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inr (Sum.inl E58.Att58.last)) (Term.args1 x)) =
    at13 Att13.last (Term.translateV BK x) := by
  unfold Term.translateV
  simp only [Term.translate]
  show Term.subst (at13 Att13.last (Term.var Var.zero)) _ = _
  simp only [at13, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w

theorem E78_tr_sal {Γ : Ctx E58.sig} (x : Term E58.sig Γ (Sum.inl E58.Ent58.emp)) :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inr (Sum.inl E58.Att58.sal)) (Term.args1 x)) =
    at13 Att13.sal (Term.translateV BK x) := by
  unfold Term.translateV
  simp only [Term.translate]
  show Term.subst (at13 Att13.sal (Term.var Var.zero)) _ = _
  simp only [at13, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w

theorem E78_tr_add {Γ : Ctx E58.sig} (x y : Term E58.sig Γ (Sum.inr TypeSide.TSort.int)) :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inr (Sum.inr TypeSide.TSym.add)) (Term.args2 x y)) =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.add)) (Term.args2 (Term.translateV BK x) (Term.translateV BK y)) := by
  unfold Term.translateV
  simp only [Term.translate]
  rw [E78_BK_add]
  simp only [Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w with
    | zero => rfl
    | succ w => cases w

theorem E78_tr_neg {Γ : Ctx E58.sig} (x : Term E58.sig Γ (Sum.inr TypeSide.TSort.int)) :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inr (Sum.inr TypeSide.TSym.neg)) (Term.args1 x)) =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.neg)) (Term.args1 (Term.translateV BK x)) := by
  unfold Term.translateV
  simp only [Term.translate]
  rw [E78_BK_neg]
  simp only [Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w
theorem E78_subst_at {Γ Δ : Ctx T13.sig} (σ : CtxHom Δ Γ) (α : Att13) (t : Term T13.sig Γ (Sum.inl (sig13.src α))) :
    (at13 α t).subst σ = at13 α (t.subst σ) := by
  simp only [at13, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w

theorem E78_subst_fk {Γ Δ : Ctx T13.sig} (σ : CtxHom Δ Γ) {a b : Ent13} (e : Edge13 a b) (t : Term T13.sig Γ (Sum.inl a)) :
    (fkT e t).subst σ = fkT e (t.subst σ) := by
  simp only [fkT, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w

theorem E78_subst_add {Γ Δ : Ctx T13.sig} (σ : CtxHom Δ Γ) (a b : Term T13.sig Γ (Sum.inr TypeSide.TSort.int)) :
    (Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.add)) (Term.args2 a b)).subst σ =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.add)) (Term.args2 (a.subst σ) (b.subst σ)) := by
  simp only [Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem E78_subst_neg {Γ Δ : Ctx T13.sig} (σ : CtxHom Δ Γ) (a : Term T13.sig Γ (Sum.inr TypeSide.TSort.int)) :
    (Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.neg)) (Term.args1 a)).subst σ =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.neg)) (Term.args1 (a.subst σ)) := by
  simp only [Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y

theorem E78_tv_var0 : Term.translateV BK (Term.var (Var.zero : Var GamI (Sum.inl E58.Ent58.emp))) =
    (Term.var Var.zero : Term T13.sig (GamI.map FF.onSrt) _) := rfl

theorem E78_α_last : (((E78_tLast.translateV BK).subst E7_8_σ0 : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr TypeSide.TSort.str))) = α14 Att14.empLast := by
  refine (congrArg (fun u => Term.subst u E7_8_σ0) (E78_tr_last (Term.var Var.zero))).trans ?_
  refine (E78_subst_at _ _ _).trans ?_
  rfl
theorem E78_α_name : (((E78_tName.translateV BK).subst E7_8_σ0 : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr TypeSide.TSort.str))) = α14 Att14.deptName := by
  refine (congrArg (fun u => Term.subst u E7_8_σ0) (E78_tr_name (Term.var (.succ .zero)))).trans ?_
  refine (E78_subst_at _ _ _).trans ?_
  rfl

theorem E78_α_diff : (((E78_tDiff.translateV BK).subst E7_8_σ0 : Term T13.sig [Sum.inl Ent13.qr] (Sum.inr TypeSide.TSort.int))) = α14 Att14.diff := by
  refine (congrArg (fun u => Term.subst u E7_8_σ0) (E78_tr_add _ _)).trans ?_
  refine (E78_subst_add _ _ _).trans ?_
  refine (congrArg₂ (fun a b => Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.add)) (Term.args2 a b)) ?_ ?_)
  · refine (congrArg (fun u => Term.subst u E7_8_σ0) (E78_tr_sal _)).trans ?_
    refine (E78_subst_at _ _ _).trans ?_
    refine congrArg (at13 Att13.sal) ?_
    refine (congrArg (fun u => Term.subst u E7_8_σ0) (E78_tr_sec _)).trans ?_
    refine (E78_subst_fk _ _ _).trans ?_
    rfl
  · refine (congrArg (fun u => Term.subst u E7_8_σ0) (E78_tr_neg _)).trans ?_
    refine (E78_subst_neg _ _).trans ?_
    refine congrArg (fun a => Term.app (S := T13.sig) (Sum.inr (Sum.inr TypeSide.TSym.neg)) (Term.args1 a)) ?_
    refine (congrArg (fun u => Term.subst u E7_8_σ0) (E78_tr_sal _)).trans ?_
    refine (E78_subst_at _ _ _).trans ?_
    rfl
theorem E78_aVal_empLast (r : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A))) :
    aVal .empLast r = J58data.sortEquiv J58_sat (Sum.inr TypeSide.TSort.str)
      (ε58.hom.app (E58.sortObj ES (.inr TypeSide.TSort.str))
        (K58.obj.map (E78_obsArrow (α14 Att14.empLast)) r)) := by
  have h := F14_empLast ES
  unfold aVal
  refine congrArg (J58data.sortEquiv J58_sat _) (congrArg (ε58.hom.app _) ?_)
  exact congrArg (fun q => K58.obj.map q r) h
def env1 {car : TypeSide.TypeSig.Srt → Type} {a : TypeSide.TypeSig.Srt} (x : car a) : Env car [a] :=
  fun _ v => match v with
    | .zero => x

theorem E78_inclC_neg {Γ : Ctx TypeSide.TypeSig} (x : Term TypeSide.TypeSig [] TypeSide.TSort.int) :
    Term.inclC Γ (TypeSide.neg x) = Term.app (S := TypeSide.TypeSig.withConsts Γ) (.inl TypeSide.TSym.neg)
      (Term.args1 (Term.inclC Γ x)) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v with
  | zero => rfl
  | succ v => cases v

theorem E78_inclC_add {Γ : Ctx TypeSide.TypeSig} (x y : Term TypeSide.TypeSig [] TypeSide.TSort.int) :
    Term.inclC Γ (TypeSide.add x y) = Term.app (S := TypeSide.TypeSig.withConsts Γ) (.inl TypeSide.TSym.add)
      (Term.args2 (Term.inclC Γ x) (Term.inclC Γ y)) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v

theorem E78_numC_neg (b : ℤ) :
    Mt58.obj.op TypeSide.TSym.neg (env1 (numC b)) = numC (-b) := by
  have h1 : Mt58.obj.op TypeSide.TSym.neg (env1 (numC b)) =
      presElem ES Jpres (Term.app (S := TypeSide.TypeSig.withConsts Jpres.ctx) (.inl TypeSide.TSym.neg)
        (Term.args1 (Term.inclC Jpres.ctx (TypeSide.Arith.num b)))) := by
    rw [← op_presElem ES Jpres TypeSide.TSym.neg (Term.args1 (Term.inclC Jpres.ctx (TypeSide.Arith.num b)))]
    congr 1
    funext s v; cases v with
    | zero => rfl
    | succ v => cases v
  refine h1.trans ?_
  have := Provable.inclC (E := ES) Jpres.ctx (F := AlgPresentation.fullEqns ES Jpres)
    (fun e he => Or.inl ⟨e, he, rfl⟩) (TypeSide.Arith.num_neg (ES := ES) (Γ := []) Set.Subset.rfl b)
  rw [E78_inclC_neg] at this
  exact presElem_congr ES Jpres this

theorem E78_numC_sub (a b : ℤ) :
    Mt58.obj.op TypeSide.TSym.add (env2 (numC a) (Mt58.obj.op TypeSide.TSym.neg (env1 (numC b)))) = numC (a - b) := by
  rw [E78_numC_neg]
  have h1 : Mt58.obj.op TypeSide.TSym.add (env2 (numC a) (numC (-b))) =
      presElem ES Jpres (Term.app (S := TypeSide.TypeSig.withConsts Jpres.ctx) (.inl TypeSide.TSym.add)
        (Term.args2 (Term.inclC Jpres.ctx (TypeSide.Arith.num a)) (Term.inclC Jpres.ctx (TypeSide.Arith.num (-b))))) := by
    rw [← op_presElem ES Jpres TypeSide.TSym.add (Term.args2 (Term.inclC Jpres.ctx (TypeSide.Arith.num a)) (Term.inclC Jpres.ctx (TypeSide.Arith.num (-b))))]
    congr 1
    funext s v; cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v
  refine h1.trans ?_
  have := Provable.inclC (E := ES) Jpres.ctx (F := AlgPresentation.fullEqns ES Jpres)
    (fun e he => Or.inl ⟨e, he, rfl⟩) (TypeSide.Arith.num_add (ES := ES) (Γ := []) Set.Subset.rfl a (-b))
  rw [E78_inclC_add] at this
  rw [sub_eq_add_neg]
  exact presElem_congr ES Jpres this
theorem E78_tDiff_eval (p : Fin 7 × Fin 3) :
    E78_tDiff.eval J58data.interp (envOf p) =
      Mt58.obj.op TypeSide.TSym.add (env2 (J58data.att AlgDB.Syntax.E58.Att58.sal (AlgDB.Tests.Ex.jsec p.2))
        (Mt58.obj.op TypeSide.TSym.neg (env1 (J58data.att AlgDB.Syntax.E58.Att58.sal p.1)))) := by
  show Mt58.obj.op TypeSide.TSym.add _ = _
  congr 1
  funext s v
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero =>
      show Mt58.obj.op TypeSide.TSym.neg _ = _
      congr 1
      funext s v
      cases v with
      | zero => rfl
      | succ v => cases v
    | succ v => cases v

theorem E78_aVal_deptName (r : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A))) :
    aVal .deptName r = J58data.sortEquiv J58_sat (Sum.inr TypeSide.TSort.str)
      (ε58.hom.app (E58.sortObj ES (.inr TypeSide.TSort.str))
        (K58.obj.map (E78_obsArrow (α14 Att14.deptName)) r)) := by
  have h := F14_deptName ES
  unfold aVal
  refine congrArg (J58data.sortEquiv J58_sat _) (congrArg (ε58.hom.app _) ?_)
  exact congrArg (fun q => K58.obj.map q r) h

theorem E78_aVal_diff (r : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A))) :
    aVal .diff r = J58data.sortEquiv J58_sat (Sum.inr TypeSide.TSort.int)
      (ε58.hom.app (E58.sortObj ES (.inr TypeSide.TSort.int))
        (K58.obj.map (E78_obsArrow (α14 Att14.diff)) r)) := by
  have h := F14_diff ES
  unfold aVal
  refine congrArg (J58data.sortEquiv J58_sat _) (congrArg (ε58.hom.app _) ?_)
  exact congrArg (fun q => K58.obj.map q r) h

theorem E78_aVal_last_eq (r : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A))) :
    (aVal .empLast r : Mt58.obj.car TypeSide.TSort.str) = J58data.att AlgDB.Syntax.E58.Att58.last (qrRow r).1 := by
  refine (E78_aVal_empLast r).trans ?_
  rw [← E78_α_last]
  exact E78_val_term r E78_tLast

theorem E78_aVal_name_eq (r : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A))) :
    (aVal .deptName r : Mt58.obj.car TypeSide.TSort.str) = J58data.att AlgDB.Syntax.E58.Att58.name (qrRow r).2 := by
  refine (E78_aVal_deptName r).trans ?_
  rw [← E78_α_name]
  exact E78_val_term r E78_tName

theorem E78_aVal_diff_eq (r : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A))) :
    (aVal .diff r : Mt58.obj.car TypeSide.TSort.int) =
      Mt58.obj.op TypeSide.TSym.add (env2 (J58data.att AlgDB.Syntax.E58.Att58.sal (AlgDB.Tests.Ex.jsec (qrRow r).2))
        (Mt58.obj.op TypeSide.TSym.neg (env1 (J58data.att AlgDB.Syntax.E58.Att58.sal (qrRow r).1)))) := by
  refine (E78_aVal_diff r).trans ?_
  rw [← E78_α_diff]
  exact (E78_val_term r E78_tDiff).trans (E78_tDiff_eval _)
noncomputable def E78_Ftrip (p : Fin 7 × Fin 3) : Mt58.obj.car TypeSide.TSort.str × Mt58.obj.car TypeSide.TSort.str × Mt58.obj.car TypeSide.TSort.int :=
  (J58data.att AlgDB.Syntax.E58.Att58.last p.1, J58data.att AlgDB.Syntax.E58.Att58.name p.2,
    Mt58.obj.op TypeSide.TSym.add (env2 (J58data.att AlgDB.Syntax.E58.Att58.sal (AlgDB.Tests.Ex.jsec p.2))
        (Mt58.obj.op TypeSide.TSym.neg (env1 (J58data.att AlgDB.Syntax.E58.Att58.sal p.1)))))

theorem E78_trip (r : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A))) :
    (((aVal .empLast r : Mt58.obj.car TypeSide.TSort.str), (aVal .deptName r : Mt58.obj.car TypeSide.TSort.str),
      (aVal .diff r : Mt58.obj.car TypeSide.TSort.int))) = E78_Ftrip (qrRow r) :=
  Prod.ext (E78_aVal_last_eq r) (Prod.ext (E78_aVal_name_eq r) (E78_aVal_diff_eq r))

theorem E78_Ftrip10 : E78_Ftrip (1, 0) = (strC "Noether", strC "HR", numC 100) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (E78_numC_sub 300 200).trans (congrArg numC (by norm_num))

theorem E78_Ftrip50 : E78_Ftrip (5, 0) = (strC "Euclid", strC "HR", numC 150) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (E78_numC_sub 300 150).trans (congrArg numC (by norm_num))

theorem E78_Ftrip51 : E78_Ftrip (5, 1) = (strC "Euclid", strC "Admin", numC 0) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (E78_numC_sub 150 150).trans (congrArg numC (by norm_num))

theorem E78_rows_final :
    Set.range (fun r => ((aVal .empLast r : Mt58.obj.car AlgDB.Syntax.TypeSide.TSort.str),
      (aVal .deptName r : Mt58.obj.car AlgDB.Syntax.TypeSide.TSort.str), (aVal .diff r : Mt58.obj.car AlgDB.Syntax.TypeSide.TSort.int))) =
      {(strC "Noether", strC "HR", numC 100), (strC "Euclid", strC "HR", numC 150),
       (strC "Euclid", strC "Admin", numC 0)} := by
  have e : (fun r : DK58.obj.obj (R14.sortObj ES (.inl Vtx14.A)) => ((aVal .empLast r : Mt58.obj.car AlgDB.Syntax.TypeSide.TSort.str),
      (aVal .deptName r : Mt58.obj.car AlgDB.Syntax.TypeSide.TSort.str), (aVal .diff r : Mt58.obj.car AlgDB.Syntax.TypeSide.TSort.int))) =
      E78_Ftrip ∘ qrRow := funext E78_trip
  refine (congrArg Set.range e).trans ?_
  refine (Set.range_comp E78_Ftrip qrRow).trans ?_
  refine (congrArg (fun S => E78_Ftrip '' S) E7_8_paper_rows).trans ?_
  simp only [Set.image_insert_eq, Set.image_singleton]
  rw [E78_Ftrip10, E78_Ftrip50, E78_Ftrip51]
  rfl

/-- Example 7.10: the `(emp_last, dept_name, diff)` triples are (Noether, HR, 100),
(Euclid, HR, 150), (Euclid, Admin, 0), read in `J_t` (Fig. 2 erratum). -/
theorem E7_10_paper_rows :
    Set.range (fun r => ((aVal .empLast r : Mt58.obj.car AlgDB.Syntax.TypeSide.TSort.str),
      (aVal .deptName r : Mt58.obj.car AlgDB.Syntax.TypeSide.TSort.str), (aVal .diff r : Mt58.obj.car AlgDB.Syntax.TypeSide.TSort.int))) =
      {(strC "Noether", strC "HR", numC 100), (strC "Euclid", strC "HR", numC 150),
       (strC "Euclid", strC "Admin", numC 0)} := E78_rows_final

end AlgDB.Paper.E7_8_paper
