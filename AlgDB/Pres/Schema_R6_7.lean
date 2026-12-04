import AlgDB.Pres.Schema
import AlgDB.Paper.P4_22

/-!
# R6_7 architecture: `S-Inst ≃ Cxt_Ξ̃/Etot-Alg`

Restriction `R : Alg (CxtE Etot) ⥤ Instance S`, `A ↦ collageIncl ⋙ A.obj`.
The sub-lemmas `R6_7_faithful`, `R6_7_full` live here; essential surjectivity is `R6_7_essSurj''`
(Schema_R6_7_es.lean) and the assembled Remark 6.7 is `R6_7_paper_closed` (R6_7_close.lean).
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

namespace SchemaPres

variable {S : Signature.{u}} (ES : Set (Equation S)) (P : SchemaPres S)

/-- Restriction of a `Cxt_Ξ̃/Etot`-algebra along the collage. -/
noncomputable def R6_7_restr : Alg (CxtE (P.Etot ES)) ⥤ Instance (P.schema ES) :=
  (IsInstance (P.schema ES)).lift
    ((IsAlg (CxtE (P.Etot ES))).ι ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj (P.collageIncl ES))
    (fun A => by
      have h1 : PreservesFiniteProducts (P.ιTy ES) := CxtE.mapK_preservesFiniteProducts _ _
      have h2 : PreservesFiniteProducts A.obj := A.property
      exact (inferInstance : PreservesFiniteProducts (P.ιTy ES ⋙ A.obj)))

theorem R6_7_collageObj_sortObj (s : P.sig.Srt) :
    P.collageObj ES (P.sortObj ES s) = (Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩ := by
  cases s <;> rfl

/-- The variable `v : s` of `Θ` as a morphism `Θ ⟶ sortObj s` of the theory. -/
noncomputable def R6_7_proj {Θ : Ctx P.sig} {s : P.sig.Srt} (v : Var Θ s) :
    (Quotient.functor (homRel (P.Etot ES))).obj ⟨Θ⟩ ⟶ P.collageObj ES (P.sortObj ES s) :=
  (Quotient.functor (homRel (P.Etot ES))).map
      (show (⟨Θ⟩ : Cxt P.sig) ⟶ ⟨[s]⟩ from CtxHom.proj v) ≫
    eqToHom (P.R6_7_collageObj_sortObj ES s).symm

/-! ### (1) term analysis (the part w-errata's conservativity work should discharge)

Every morphism `Θ → (y : b)` of `Cxt_Ξ̃/Etot` into an entity sort is a variable of `Θ`
followed by an arrow of `S_e`. -/

/-- Syntactic form of an entity-sort term in any context: a variable followed by a term in one
variable. -/
theorem R6_7_ent_syn (Θ : Ctx P.sig) {s : P.sig.Srt} (t : Term P.sig Θ s) :
    ∀ (b : P.V) (_ : s = Sum.inl b), ∃ (a : P.V) (v : Var Θ (Sum.inl a))
      (q : Term P.sig [Sum.inl a] (Sum.inl b)), HEq t (q.subst (CtxHom.proj v)) := by
  induction t with
  | var x =>
    intro b h
    subst h
    exact ⟨b, x, Term.var Var.zero, HEq.rfl⟩
  | app f args ih =>
    intro b h
    rcases f with e | att | f
    · have h1 : e.2.1 = b := Sum.inl.inj h
      subst h1
      obtain ⟨a, v, q0, h0⟩ := ih (s := Sum.inl e.1) Var.zero e.1 rfl
      refine ⟨a, v, @Term.app P.sig [Sum.inl a] (Sum.inl e) (fun s0 y => ?_), ?_⟩
      · cases y with
        | zero => exact q0
        | succ z => cases z
      · refine heq_of_eq ?_
        show Term.app _ _ = Term.app _ _
        congr 1
        funext s0 y
        cases y with
        | zero => exact eq_of_heq h0
        | succ z => cases z
    · change Sum.inr _ = Sum.inl b at h
      cases h
    · change Sum.inr _ = Sum.inl b at h
      cases h

/-- EASY/MED-HARD (hard): morphisms into an entity sort are `proj v ≫ (arrow of S_e)`. -/
theorem R6_7_term_ent (Θ : Ctx P.sig) (b : P.V)
    (f : (Quotient.functor (homRel (P.Etot ES))).obj ⟨Θ⟩ ⟶
      P.collageObj ES (P.sortObj ES (.inl b))) :
    ∃ (a : P.V) (v : Var Θ (.inl a)) (g : P.sortObj ES (.inl a) ⟶ P.sortObj ES (.inl b)),
      f = P.R6_7_proj ES v ≫ P.collageMap ES g := by
  obtain ⟨σ, rfl⟩ : ∃ σ : (⟨Θ⟩ : Cxt P.sig) ⟶ ⟨[Sum.inl b]⟩,
      (Quotient.functor (homRel (P.Etot ES))).map σ = f := ⟨Quot.out f, Quot.out_eq f⟩
  obtain ⟨a, v, q, hq⟩ := P.R6_7_ent_syn Θ (σ Var.zero) b rfl
  have hq := eq_of_heq hq
  obtain ⟨u, hu⟩ := pure_inl (Γ := [a]) P.prof.sig q b rfl
  have hq' : q = u.translateV (Signature.Hom.toKHom P.prof.sig.inclGraph) :=
    ((translateV_inclGraph P.prof.sig u).trans (eq_of_heq hu)).symm
  refine ⟨a, v, ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj b)
    ((Quotient.functor (homRel P.cat.eqns)).map
      (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[b]⟩ from CtxHom.single u)), ?_⟩
  subst hq'
  have key : σ = CtxHom.comp (CtxHom.proj v)
      (CtxHom.single (Term.translateV (Signature.Hom.toKHom P.prof.sig.inclGraph) u)) := by
    funext s0 x
    cases x with
    | zero => exact hq
    | succ z => cases z
  have hcomp := (Quotient.functor (homRel (P.Etot ES))).map_comp
    (show (⟨Θ⟩ : Cxt P.sig) ⟶ ⟨[Sum.inl a]⟩ from CtxHom.proj v)
    (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inl b]⟩ from
      CtxHom.single (Term.translateV (Signature.Hom.toKHom P.prof.sig.inclGraph) u))
  have htr : CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclGraph)
      (CtxHom.single u) = CtxHom.single
        (Term.translateV (Signature.Hom.toKHom P.prof.sig.inclGraph) u) := by
    funext s0 x
    cases x with
    | zero => rfl
    | succ z => cases z
  rw [key]
  refine hcomp.trans ?_
  unfold R6_7_proj
  rw [Category.assoc]
  congr 1
  have h2 : P.collageMap ES (X := .ent (P.entObj a)) (Y := .ent (P.entObj b)) (ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj b)
      ((Quotient.functor (homRel P.cat.eqns)).map
        (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[b]⟩ from CtxHom.single u))) =
      (Quotient.functor (homRel (P.Etot ES))).map
        (CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclGraph) (CtxHom.single u)) := rfl
  erw [h2, htr]
  exact (Category.id_comp _).symm

/-- An atomic type-sort term: a variable or an attribute applied to an entity term; as a
morphism it is `proj v ≫ (collage arrow)`. -/
def R6_7_ATy {Θ : Ctx P.sig} {s' : S.Srt} (u : Term P.sig Θ (Sum.inr s')) : Prop :=
  ∃ (s : P.sig.Srt) (v : Var Θ s) (m : P.sortObj ES s ⟶ P.sortObj ES (Sum.inr s')),
    (Quotient.functor (homRel (P.Etot ES))).map
      (show (⟨Θ⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr s']⟩ from CtxHom.single u) =
      P.R6_7_proj ES v ≫ P.collageMap ES m

/-- A type-sort term is a `Σ`-skeleton over atoms. -/
def R6_7_Good {Θ : Ctx P.sig} {τ : S.Srt} (w : Term P.sig Θ (Sum.inr τ)) : Prop :=
  ∃ (Δ : Ctx S) (σ' : Term S Δ τ) (k : ∀ ⦃s : S.Srt⦄, Var Δ s → Term P.sig Θ (Sum.inr s)),
    w = (embS P.prof.sig σ').subst (CtxHom.ofMap (T := P.sig) (Sum.inr : S.Srt → P.sig.Srt) Δ k) ∧
    ∀ ⦃s : S.Srt⦄ (y : Var Δ s), P.R6_7_ATy ES (k y)

theorem R6_7_embS_subst {Γ Δ : Ctx S} {s : S.Srt} (t : Term S Γ s) (ρ : CtxHom Δ Γ) :
    embS P.prof.sig (t.subst ρ) = (embS P.prof.sig t).subst
      (CtxHom.ofMap (T := P.sig) (Sum.inr : S.Srt → P.sig.Srt) Γ (fun _ y => embS P.prof.sig (ρ y))) := by
  induction t with
  | var x =>
    show embS P.prof.sig (ρ x) = (Term.var (Var.map Sum.inr x)).subst _
    exact (ofMap_map_var (T := P.sig) Sum.inr Γ (fun _ y => embS P.prof.sig (ρ y)) x).symm
  | app f a ih =>
    show Term.app _ _ = Term.app _ _
    congr 1
    refine ofMap_eq_of (T := P.sig) Sum.inr (S.dom f) _
      (fun _ x => ((CtxHom.ofMap (T := P.sig) Sum.inr (S.dom f) (fun _ y => embS P.prof.sig (a y))) x).subst _) ?_
    intro s y
    show _ = _
    have h1 := ofMap_map_var (T := P.sig) Sum.inr (S.dom f) (fun _ y => embS P.prof.sig (a y)) y
    erw [h1]
    exact (ih y).symm

theorem R6_7_embS_subst_ofMap {Θ : Ctx P.sig} {Δ0 Δ' : Ctx S} {s : S.Srt} (σ : Term S Δ0 s)
    (ι : CtxHom Δ' Δ0)
    (k0 : ∀ ⦃s : S.Srt⦄, Var Δ0 s → Term P.sig Θ (Sum.inr s))
    (k' : ∀ ⦃s : S.Srt⦄, Var Δ' s → Term P.sig Θ (Sum.inr s))
    (hk : ∀ ⦃s : S.Srt⦄ (y : Var Δ0 s),
      (embS P.prof.sig (ι y)).subst (CtxHom.ofMap (T := P.sig) Sum.inr Δ' k') = k0 y) :
    (embS P.prof.sig σ).subst (CtxHom.ofMap (T := P.sig) Sum.inr Δ0 k0) =
      (embS P.prof.sig (σ.subst ι)).subst (CtxHom.ofMap (T := P.sig) Sum.inr Δ' k') := by
  rw [P.R6_7_embS_subst σ ι]
  erw [Term.subst_subst]
  congr 1
  refine ofMap_eq_of (T := P.sig) Sum.inr Δ0 k0 _ ?_
  intro s y
  show ((CtxHom.ofMap (T := P.sig) Sum.inr Δ0 (fun _ y => embS P.prof.sig (ι y)))
    (Var.map Sum.inr y)).subst _ = _
  have h1 := ofMap_map_var (T := P.sig) Sum.inr Δ0 (fun _ y => embS P.prof.sig (ι y)) y
  erw [h1]
  exact hk y

theorem R6_7_good_list (Θ : Ctx P.sig) : ∀ (L : Ctx S)
    (ρ : ∀ ⦃s : S.Srt⦄, Var L s → Term P.sig Θ (Sum.inr s)),
    (∀ ⦃s : S.Srt⦄ (y : Var L s), P.R6_7_Good ES (ρ y)) →
    ∃ (Δ : Ctx S) (κ : CtxHom Δ L)
      (k : ∀ ⦃s : S.Srt⦄, Var Δ s → Term P.sig Θ (Sum.inr s)),
      (∀ ⦃s : S.Srt⦄ (y : Var L s), ρ y =
        (embS P.prof.sig (κ y)).subst (CtxHom.ofMap (T := P.sig) Sum.inr Δ k)) ∧
      ∀ ⦃s : S.Srt⦄ (y : Var Δ s), P.R6_7_ATy ES (k y) := by
  intro L
  induction L with
  | nil =>
    intro ρ _
    exact ⟨[], (fun _ y => nomatch y), (fun _ y => nomatch y), (fun _ y => nomatch y),
      (fun _ y => nomatch y)⟩
  | cons t L ih =>
    intro ρ hρ
    obtain ⟨Δ1, σ1, k1, e1, a1⟩ := hρ (Var.zero : Var (t :: L) t)
    obtain ⟨Δ2, κ2, k2, e2, a2⟩ := ih (fun _ y => ρ (Var.succ y)) (fun _ y => hρ (Var.succ y))
    let ι1 : CtxHom (Δ1 ++ Δ2) Δ1 := fun _ x => .var (x.inl Δ2)
    let ι2 : CtxHom (Δ1 ++ Δ2) Δ2 := fun _ x => .var (x.inr Δ1)
    let k : ∀ ⦃s : S.Srt⦄, Var (Δ1 ++ Δ2) s → Term P.sig Θ (Sum.inr s) :=
      fun _ x => Sum.elim (fun y => k1 y) (fun y => k2 y) (Var.split Δ1 x)
    have hk1 : ∀ ⦃s : S.Srt⦄ (y : Var Δ1 s),
        (embS P.prof.sig (ι1 y)).subst (CtxHom.ofMap (T := P.sig) Sum.inr (Δ1 ++ Δ2) k) = k1 y := by
      intro s y
      change (Term.var (Var.map (Sum.inr : S.Srt → P.sig.Srt) (y.inl Δ2)) : Term P.sig _ _).subst _ = _
      refine (Term.subst_var (S := P.sig) _ _).trans ?_
      refine (ofMap_map_var (T := P.sig) Sum.inr (Δ1 ++ Δ2) k (y.inl Δ2)).trans ?_
      show Sum.elim _ _ (Var.split Δ1 (y.inl Δ2)) = _
      rw [Var.split_inl]; rfl
    have hk2 : ∀ ⦃s : S.Srt⦄ (y : Var Δ2 s),
        (embS P.prof.sig (ι2 y)).subst (CtxHom.ofMap (T := P.sig) Sum.inr (Δ1 ++ Δ2) k) = k2 y := by
      intro s y
      change (Term.var (Var.map (Sum.inr : S.Srt → P.sig.Srt) (y.inr Δ1)) : Term P.sig _ _).subst _ = _
      refine (Term.subst_var (S := P.sig) _ _).trans ?_
      refine (ofMap_map_var (T := P.sig) Sum.inr (Δ1 ++ Δ2) k (y.inr Δ1)).trans ?_
      show Sum.elim _ _ (Var.split Δ1 (y.inr Δ1)) = _
      rw [Var.split_inr]; rfl
    refine ⟨Δ1 ++ Δ2, (fun _ y => by
        cases y with
        | zero => exact σ1.subst ι1
        | succ z => exact (κ2 z).subst ι2), k, ?_, ?_⟩
    · intro s y
      cases y with
      | zero =>
        refine e1.trans ?_
        exact P.R6_7_embS_subst_ofMap σ1 ι1 k1 k hk1
      | succ z =>
        refine (e2 z).trans ?_
        exact P.R6_7_embS_subst_ofMap (κ2 z) ι2 k2 k hk2
    · intro s x
      refine Var.append_induction (P := fun x => P.R6_7_ATy ES (k x)) ?_ ?_ x
      · intro y
        show P.R6_7_ATy ES (Sum.elim _ _ (Var.split Δ1 (y.inl Δ2)))
        rw [Var.split_inl]; exact a1 y
      · intro y
        show P.R6_7_ATy ES (Sum.elim _ _ (Var.split Δ1 (y.inr Δ1)))
        rw [Var.split_inr]; exact a2 y

theorem R6_7_ATy_var {Θ : Ctx P.sig} {s' : S.Srt} (x : Var Θ (Sum.inr s')) :
    P.R6_7_ATy ES (Term.var x) := by
  refine ⟨Sum.inr s', x, 𝟙 _, ?_⟩
  rw [P.collageMap_id ES (P.sortObj ES (Sum.inr s'))]
  unfold R6_7_proj
  have : eqToHom (P.R6_7_collageObj_sortObj ES (Sum.inr s')).symm = 𝟙 _ := eqToHom_refl _ _
  rw [this]
  erw [Category.comp_id, Category.comp_id]
  rfl

theorem R6_7_ATy_att {Θ : Ctx P.sig} (att : P.prof.sig.Att)
    (args : CtxHom Θ [Sum.inl (P.prof.sig.src att)]) :
    P.R6_7_ATy ES (@Term.app P.sig Θ (Sum.inr (Sum.inl att)) args) := by
  obtain ⟨a, v, q, hq⟩ := P.R6_7_ent_syn Θ (args Var.zero) (P.prof.sig.src att) rfl
  have hq := eq_of_heq hq
  let u0 : Term P.sig [Sum.inl a] (Sum.inr (P.prof.sig.tgt att)) :=
    @Term.app P.sig [Sum.inl a] (Sum.inr (Sum.inl att)) (fun s0 y => by
      cases y with
      | zero => exact q
      | succ z => cases z)
  refine ⟨Sum.inl a, v, (Quotient.functor (homRel (P.Etot ES))).map
    (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr (P.prof.sig.tgt att)]⟩ from CtxHom.single u0), ?_⟩
  have key : CtxHom.single (@Term.app P.sig Θ (Sum.inr (Sum.inl att)) args) =
      CtxHom.comp (CtxHom.proj v) (CtxHom.single u0) := by
    funext s0 x
    cases x with
    | zero =>
      show Term.app _ _ = Term.app _ _
      congr 1
      funext s1 y
      cases y with
      | zero => exact hq
      | succ z => cases z
    | succ z => cases z
  have hcomp := (Quotient.functor (homRel (P.Etot ES))).map_comp
    (show (⟨Θ⟩ : Cxt P.sig) ⟶ ⟨[Sum.inl a]⟩ from CtxHom.proj v)
    (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr (P.prof.sig.tgt att)]⟩ from CtxHom.single u0)
  refine (congrArg (Quotient.functor (homRel (P.Etot ES))).map key).trans (hcomp.trans ?_)
  unfold R6_7_proj
  rw [Category.assoc]
  congr 1
  have : eqToHom (P.R6_7_collageObj_sortObj ES (Sum.inl a)).symm = 𝟙 _ := eqToHom_refl _ _
  erw [this]
  exact (Category.id_comp _).symm

theorem R6_7_good (Θ : Ctx P.sig) {s : P.sig.Srt} (w : Term P.sig Θ s) :
    ∀ (τ : S.Srt) (h : s = Sum.inr τ), P.R6_7_Good ES (τ := τ) (h ▸ w) := by
  induction w with
  | var x =>
    intro τ h
    subst h
    refine ⟨[τ], Term.var Var.zero, (fun ⦃s0⦄ (y : Var [τ] s0) => by
      cases y with
      | zero => exact Term.var x
      | succ z => cases z), rfl, ?_⟩
    intro s y
    cases y with
    | zero => exact P.R6_7_ATy_var ES x
    | succ z => cases z
  | app f args ih =>
    intro τ h
    rcases f with e | att | f
    · change Sum.inl _ = Sum.inr τ at h
      cases h
    · have h1 : P.prof.sig.tgt att = τ := Sum.inr.inj h
      subst h1
      refine ⟨[P.prof.sig.tgt att], Term.var Var.zero, (fun ⦃s0⦄ (y : Var [P.prof.sig.tgt att] s0) => by
        cases y with
        | zero => exact @Term.app P.sig Θ (Sum.inr (Sum.inl att)) args
        | succ z => cases z), rfl, ?_⟩
      intro s y
      cases y with
      | zero => exact P.R6_7_ATy_att ES att args
      | succ z => cases z
    · have h1 : S.cod f = τ := Sum.inr.inj h
      subst h1
      obtain ⟨Δ, κ, k, e, hat⟩ := P.R6_7_good_list ES Θ (S.dom f)
        (fun _ y => args (Var.map Sum.inr y))
        (fun _ y => ih (Var.map Sum.inr y) _ rfl)
      refine ⟨Δ, Term.app f κ, k, ?_, hat⟩
      show Term.app _ _ = Term.app _ _
      congr 1
      funext s0 x
      obtain ⟨s1, y, rfl, rfl⟩ := Var.map_surj Sum.inr (S.dom f) x
      have h1 := ofMap_map_var (T := P.sig) Sum.inr (S.dom f) (fun _ y => embS P.prof.sig (κ y)) y
      show _ = ((CtxHom.ofMap (T := P.sig) Sum.inr (S.dom f) (fun _ y => embS P.prof.sig (κ y)))
        (Var.map Sum.inr y)).subst _
      erw [h1]
      exact e y

theorem R6_7_term_ty_aux (Θ : Ctx P.sig) (τ : S.Srt)
    (f : (Quotient.functor (homRel (P.Etot ES))).obj ⟨Θ⟩ ⟶
      P.collageObj ES (P.sortObj ES (.inr τ))) :
    ∃ (Δ : Ctx S) (σ : (Quotient.functor (homRel ES)).obj ⟨Δ⟩ ⟶
        (Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
      (lift : (Quotient.functor (homRel (P.Etot ES))).obj ⟨Θ⟩ ⟶
        (P.ιTy ES).obj ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)),
      f = lift ≫ (P.ιTy ES).map σ ∧
      ∀ ⦃s' : S.Srt⦄ (y : Var Δ s'), ∃ (s : P.sig.Srt) (v : Var Θ s)
        (m : P.sortObj ES s ⟶ P.sortObj ES (.inr s')),
        lift ≫ (P.ιTy ES).map ((Quotient.functor (homRel ES)).map
            (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y)) =
          P.R6_7_proj ES v ≫ P.collageMap ES m := by
  obtain ⟨σ0, rfl⟩ : ∃ σ0 : (⟨Θ⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr τ]⟩,
      (Quotient.functor (homRel (P.Etot ES))).map σ0 = f := ⟨Quot.out f, Quot.out_eq f⟩
  obtain ⟨Δ, σ', k, hw, hat⟩ := P.R6_7_good ES Θ (σ0 Var.zero) τ rfl
  have hσ0 : σ0 = CtxHom.single (σ0 Var.zero) := by
    funext s0 x
    cases x with
    | zero => rfl
    | succ z => cases z
  let L : (⟨Θ⟩ : Cxt P.sig) ⟶ ⟨Δ.map Sum.inr⟩ := CtxHom.ofMap (T := P.sig) Sum.inr Δ k
  refine ⟨Δ, (Quotient.functor (homRel ES)).map
    (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[τ]⟩ from CtxHom.single σ'),
    (Quotient.functor (homRel (P.Etot ES))).map L, ?_, ?_⟩
  · have hc := (Quotient.functor (homRel (P.Etot ES))).map_comp L
      (show (⟨Δ.map Sum.inr⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr τ]⟩ from
        CtxHom.single (embS P.prof.sig σ'))
    have h2 : (P.ιTy ES).map ((Quotient.functor (homRel ES)).map
        (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[τ]⟩ from CtxHom.single σ')) =
        (Quotient.functor (homRel (P.Etot ES))).map
          (CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclSig) (CtxHom.single σ')) := rfl
    have htr : CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclSig) (CtxHom.single σ') =
        CtxHom.single (embS P.prof.sig σ') := by
      funext s0 x
      cases x with
      | zero => exact translateV_inclSig P.prof.sig σ'
      | succ z => cases z
    erw [h2, htr]
    refine Eq.trans ?_ hc.symm
    refine congrArg (Quotient.functor (homRel (P.Etot ES))).map ?_
    refine hσ0.trans ?_
    funext s0 x
    cases x with
    | zero => exact hw
    | succ z => cases z
  · intro s' y
    obtain ⟨s, v, m, hm⟩ := hat y
    refine ⟨s, v, m, Eq.trans ?_ hm⟩
    have hc := (Quotient.functor (homRel (P.Etot ES))).map_comp L
      (show (⟨Δ.map Sum.inr⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr s']⟩ from
        CtxHom.proj (Var.map Sum.inr y))
    have h2 : (P.ιTy ES).map ((Quotient.functor (homRel ES)).map
        (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y)) =
        (Quotient.functor (homRel (P.Etot ES))).map
          (CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclSig) (CtxHom.proj y)) := rfl
    have htr : CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclSig) (CtxHom.proj y) =
        CtxHom.proj (Var.map Sum.inr y) := by
      funext s0 x
      cases x with
      | zero => rfl
      | succ z => cases z
    erw [h2, htr]
    refine Eq.trans hc.symm ?_
    refine congrArg (Quotient.functor (homRel (P.Etot ES))).map ?_
    funext s0 x
    cases x with
    | zero => exact ofMap_map_var (T := P.sig) Sum.inr Δ k y
    | succ z => cases z


/-- HARD: morphisms into a type sort are a `Σ`-morphism applied to a tuple, each component being
a variable followed by a collage arrow (an observable, or a type-side arrow) into a type sort. -/
theorem R6_7_term_ty (Θ : Ctx P.sig) (τ : S.Srt)
    (f : (Quotient.functor (homRel (P.Etot ES))).obj ⟨Θ⟩ ⟶
      P.collageObj ES (P.sortObj ES (.inr τ))) :
    ∃ (Δ : Ctx S) (σ : (Quotient.functor (homRel ES)).obj ⟨Δ⟩ ⟶
        (Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
      (lift : (Quotient.functor (homRel (P.Etot ES))).obj ⟨Θ⟩ ⟶
        (P.ιTy ES).obj ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)),
      f = lift ≫ (P.ιTy ES).map σ ∧
      ∀ ⦃s' : S.Srt⦄ (y : Var Δ s'), ∃ (s : P.sig.Srt) (v : Var Θ s)
        (m : P.sortObj ES s ⟶ P.sortObj ES (.inr s')),
        lift ≫ (P.ιTy ES).map ((Quotient.functor (homRel ES)).map
            (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y)) =
          P.R6_7_proj ES v ≫ P.collageMap ES m :=
  P.R6_7_term_ty_aux ES Θ τ f

/-! ### (2) restriction is faithful and full -/

/-- MED (no term analysis needed: every object is a finite product of sort objects, and algebras
preserve products). -/
noncomputable def R6_7_Aq (B : Alg (CxtE (P.Etot ES))) : Alg (Cxt P.sig) :=
  haveI := Q_preservesFiniteProducts (P.Etot ES)
  haveI : PreservesFiniteProducts B.obj := B.property
  ⟨(Quotient.functor (homRel (P.Etot ES))) ⋙ B.obj,
    (inferInstance : PreservesFiniteProducts ((Quotient.functor (homRel (P.Etot ES))) ⋙ B.obj))⟩

theorem R6_7_faithful : (P.R6_7_restr ES).Faithful where
  map_injective {A B} f g h := by
    have key : ∀ s : P.sig.Srt, f.hom.app ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩) =
        g.hom.app ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩) := by
      intro s
      have := congrArg (fun k => k.hom.app (P.sortObj ES s)) h
      cases s <;> exact this
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext Θ
    obtain ⟨⟨Γ⟩⟩ := Θ
    ext a
    refine (eComp_bij (P.R6_7_Aq ES B) Γ).1 ?_
    funext s v
    have n1 := ConcreteCategory.congr_hom (f.hom.naturality
      ((Quotient.functor (homRel (P.Etot ES))).map
        (show (⟨Γ⟩ : Cxt P.sig) ⟶ ⟨[s]⟩ from CtxHom.proj v))) a
    have n2 := ConcreteCategory.congr_hom (g.hom.naturality
      ((Quotient.functor (homRel (P.Etot ES))).map
        (show (⟨Γ⟩ : Cxt P.sig) ⟶ ⟨[s]⟩ from CtxHom.proj v))) a
    have k := ConcreteCategory.congr_hom (key s) (A.obj.map ((Quotient.functor (homRel (P.Etot ES))).map
        (show (⟨Γ⟩ : Cxt P.sig) ⟶ ⟨[s]⟩ from CtxHom.proj v)) a)
    exact n1.symm.trans (k.trans n2)

/-- `Type`-side restriction of an algebra: `Cxt_Σ ⥤ Cxt_Σ/E_Σ ⥤ Cxt_Ξ̃/Etot ⥤ Set`. -/
noncomputable def R6_7_Ty (B : Alg (CxtE (P.Etot ES))) : Alg (Cxt S) :=
  haveI := Q_preservesFiniteProducts ES
  haveI : PreservesFiniteProducts B.obj := B.property
  haveI : PreservesFiniteProducts (P.ιTy ES) := CxtE.mapK_preservesFiniteProducts _ _
  ⟨(Quotient.functor (homRel ES)) ⋙ P.ιTy ES ⋙ B.obj,
    (inferInstance : PreservesFiniteProducts
      ((Quotient.functor (homRel ES)) ⋙ P.ιTy ES ⋙ B.obj))⟩

abbrev R6_7_ty (t : CxtE ES) : (P.schema ES).Collage := .ty t

/-- Components of a morphism of restrictions at the sort objects. -/
noncomputable def R6_7_phis {A B : Alg (CxtE (P.Etot ES))}
    (φ : (P.R6_7_restr ES).obj A ⟶ (P.R6_7_restr ES).obj B) :
    ∀ s : P.sig.Srt, A.obj.obj ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩) →
      B.obj.obj ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩)
  | .inl a => φ.hom.app (P.sortObj ES (.inl a))
  | .inr τ => φ.hom.app (P.sortObj ES (.inr τ))

theorem R6_7_phis_nat {A B : Alg (CxtE (P.Etot ES))}
    (φ : (P.R6_7_restr ES).obj A ⟶ (P.R6_7_restr ES).obj B)
    {X Y : (P.schema ES).Collage} (m : X ⟶ Y) (x : A.obj.obj (P.collageObj ES X)) :
    φ.hom.app Y (A.obj.map (P.collageMap ES m) x) =
      B.obj.map (P.collageMap ES m) (φ.hom.app X x) :=
  ConcreteCategory.congr_hom (φ.hom.naturality m) x

/-- The component of the extension at the context `Γ`. -/
noncomputable def R6_7_etaC {A B : Alg (CxtE (P.Etot ES))}
    (φ : (P.R6_7_restr ES).obj A ⟶ (P.R6_7_restr ES).obj B) (Γ : Ctx P.sig) :
    A.obj.obj ((Quotient.functor (homRel (P.Etot ES))).obj ⟨Γ⟩) →
      B.obj.obj ((Quotient.functor (homRel (P.Etot ES))).obj ⟨Γ⟩) :=
  fun a => (Equiv.ofBijective _ (eComp_bij (P.R6_7_Aq ES B) Γ)).symm
    (fun s v => P.R6_7_phis ES φ s (eComp (P.R6_7_Aq ES A) Γ a v))

theorem R6_7_etaC_proj {A B : Alg (CxtE (P.Etot ES))}
    (φ : (P.R6_7_restr ES).obj A ⟶ (P.R6_7_restr ES).obj B) {Γ : Ctx P.sig} {s : P.sig.Srt}
    (v : Var Γ s) (a : A.obj.obj ((Quotient.functor (homRel (P.Etot ES))).obj ⟨Γ⟩)) :
    B.obj.map ((Quotient.functor (homRel (P.Etot ES))).map
      (show (⟨Γ⟩ : Cxt P.sig) ⟶ ⟨[s]⟩ from CtxHom.proj v)) (P.R6_7_etaC ES φ Γ a) =
    P.R6_7_phis ES φ s (A.obj.map ((Quotient.functor (homRel (P.Etot ES))).map
      (show (⟨Γ⟩ : Cxt P.sig) ⟶ ⟨[s]⟩ from CtxHom.proj v)) a) := by
  have h := (Equiv.ofBijective _ (eComp_bij (P.R6_7_Aq ES B) Γ)).apply_symm_apply
    (fun s v => P.R6_7_phis ES φ s (eComp (P.R6_7_Aq ES A) Γ a v))
  exact congrArg (fun e => @e s v) h

theorem R6_7_key {A B : Alg (CxtE (P.Etot ES))}
    (φ : (P.R6_7_restr ES).obj A ⟶ (P.R6_7_restr ES).obj B) (Θ : Ctx P.sig) (s : P.sig.Srt)
    (f : (Quotient.functor (homRel (P.Etot ES))).obj ⟨Θ⟩ ⟶
      (Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩)
    (a : A.obj.obj ((Quotient.functor (homRel (P.Etot ES))).obj ⟨Θ⟩)) :
    P.R6_7_phis ES φ s (A.obj.map f a) = B.obj.map f (P.R6_7_etaC ES φ Θ a) := by
  have hproj : ∀ {s : P.sig.Srt} (v : Var Θ s),
      φ.hom.app (P.sortObj ES s) (A.obj.map (P.R6_7_proj ES v) a) =
        B.obj.map (P.R6_7_proj ES v) (P.R6_7_etaC ES φ Θ a) := by
    intro s v
    cases s <;> exact (P.R6_7_etaC_proj ES φ v a).symm
  cases s with
  | inl b =>
    obtain ⟨c, v, g, hf⟩ := P.R6_7_term_ent ES Θ b f
    subst hf
    have h1 := P.R6_7_phis_nat ES φ (X := P.sortObj ES (.inl c)) (Y := P.sortObj ES (.inl b))
      g (A.obj.map (P.R6_7_proj ES v) a)
    have h2 := hproj v
    show φ.hom.app (P.sortObj ES (.inl b)) _ = _
    refine (congrArg _ (ConcreteCategory.congr_hom (A.obj.map_comp _ _) a)).trans ?_
    refine h1.trans ?_
    refine Eq.trans (congrArg _ h2) ?_
    exact (ConcreteCategory.congr_hom (B.obj.map_comp _ _) _).symm
  | inr τ =>
    obtain ⟨Δ, σ, lift, hf, hy⟩ := P.R6_7_term_ty ES Θ τ f
    subst hf
    have hlift : φ.hom.app (P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
        (A.obj.map lift a) = B.obj.map lift (P.R6_7_etaC ES φ Θ a) := by
      refine (eComp_bij (P.R6_7_Ty ES B) Δ).1 ?_
      funext s' y
      obtain ⟨s, v, m, hm⟩ := hy y
      have n := P.R6_7_phis_nat ES φ
        (X := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
        (Y := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨[s']⟩))
        ((Quotient.functor (homRel ES)).map
          (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y)) (A.obj.map lift a)
      have e1 : A.obj.map (P.collageMap ES
          (X := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
          (Y := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨[s']⟩))
          ((Quotient.functor (homRel ES)).map
            (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y))) (A.obj.map lift a) =
          A.obj.map (P.collageMap ES m) (A.obj.map (P.R6_7_proj ES v) a) := by
        refine (ConcreteCategory.congr_hom (A.obj.map_comp _ _) a).symm.trans ?_
        refine Eq.trans (congrArg (fun k => A.obj.map k a) hm) ?_
        exact ConcreteCategory.congr_hom (A.obj.map_comp _ _) a
      have n2 := P.R6_7_phis_nat ES φ (X := P.sortObj ES s) (Y := P.sortObj ES (.inr s')) m
        (A.obj.map (P.R6_7_proj ES v) a)
      have h2 : φ.hom.app (P.sortObj ES s) (A.obj.map (P.R6_7_proj ES v) a) =
          B.obj.map (P.R6_7_proj ES v) (P.R6_7_etaC ES φ Θ a) := by
        cases s <;> exact (P.R6_7_etaC_proj ES φ v a).symm
      show B.obj.map (P.collageMap ES
          (X := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
          (Y := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨[s']⟩))
          ((Quotient.functor (homRel ES)).map
            (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y)))
          (φ.hom.app (P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)) (A.obj.map lift a)) =
        B.obj.map (P.collageMap ES
          (X := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
          (Y := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨[s']⟩))
          ((Quotient.functor (homRel ES)).map
            (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y))) (B.obj.map lift
              (P.R6_7_etaC ES φ Θ a))
      refine n.symm.trans ?_
      refine (congrArg _ e1).trans ?_
      refine n2.trans ?_
      refine (congrArg _ h2).trans ?_
      refine (ConcreteCategory.congr_hom (B.obj.map_comp _ _) _).symm.trans ?_
      refine Eq.trans (congrArg (fun k => B.obj.map k (P.R6_7_etaC ES φ Θ a)) hm.symm) ?_
      exact ConcreteCategory.congr_hom (B.obj.map_comp _ _) _
    have n := P.R6_7_phis_nat ES φ
      (X := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
      (Y := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)) σ (A.obj.map lift a)
    show φ.hom.app (P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)) _ = _
    refine (congrArg _ (ConcreteCategory.congr_hom (A.obj.map_comp _ _) a)).trans ?_
    refine n.trans ?_
    refine (congrArg _ hlift).trans ?_
    exact (ConcreteCategory.congr_hom (B.obj.map_comp _ _) _).symm

theorem R6_7_etaC_ty {A B : Alg (CxtE (P.Etot ES))}
    (φ : (P.R6_7_restr ES).obj A ⟶ (P.R6_7_restr ES).obj B) (Δ : Ctx S)
    (x : A.obj.obj (P.collageObj ES (P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)))) :
    P.R6_7_etaC ES φ (Δ.map Sum.inr) x =
      φ.hom.app (P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)) x := by
  symm
  refine (eComp_bij (P.R6_7_Ty ES B) Δ).1 ?_
  funext s' y
  have n := P.R6_7_phis_nat ES φ
    (X := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
    (Y := P.R6_7_ty ES ((Quotient.functor (homRel ES)).obj ⟨[s']⟩))
    ((Quotient.functor (homRel ES)).map
      (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y)) x
  have k := P.R6_7_key ES φ (Δ.map Sum.inr) (Sum.inr s')
    (P.ιTy ES |>.map ((Quotient.functor (homRel ES)).map
      (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y))) x
  exact n.symm.trans k

theorem R6_7_etaC_ent {A B : Alg (CxtE (P.Etot ES))}
    (φ : (P.R6_7_restr ES).obj A ⟶ (P.R6_7_restr ES).obj B) (a : P.V)
    (x : A.obj.obj (P.collageObj ES (P.sortObj ES (.inl a)))) :
    P.R6_7_etaC ES φ [Sum.inl a] x = φ.hom.app (P.sortObj ES (.inl a)) x := by
  have h := P.R6_7_etaC_proj ES φ (Γ := [Sum.inl a]) (Var.zero) x
  have hid : (Quotient.functor (homRel (P.Etot ES))).map
      (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inl a]⟩ from CtxHom.proj Var.zero) = 𝟙 _ :=
    (congrArg (fun k => (Quotient.functor (homRel (P.Etot ES))).map
      (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inl a]⟩ from k)) (proj_zero_eq _)).trans
      ((Quotient.functor (homRel (P.Etot ES))).map_id _)
  rw [hid, B.obj.map_id, A.obj.map_id] at h
  exact h

/-- MED-HARD, from `R6_7_term_ent`, `R6_7_term_ty`. -/
theorem R6_7_full : (P.R6_7_restr ES).Full where
  map_surjective {A B} φ := by
    let η : A.obj ⟶ B.obj :=
      { app := fun X => TypeCat.ofHom (P.R6_7_etaC ES φ X.as.ctx)
        naturality := by
          intro X Y g
          obtain ⟨⟨Γ⟩⟩ := X
          obtain ⟨⟨Δ⟩⟩ := Y
          obtain ⟨σ, rfl⟩ : ∃ σ : (⟨Γ⟩ : Cxt P.sig) ⟶ ⟨Δ⟩,
              (Quotient.functor (homRel (P.Etot ES))).map σ = g := ⟨Quot.out g, Quot.out_eq g⟩
          ext a
          refine (eComp_bij (P.R6_7_Aq ES B) Δ).1 ?_
          funext s y
          have k := P.R6_7_key ES φ Γ s
            ((Quotient.functor (homRel (P.Etot ES))).map σ ≫
              (Quotient.functor (homRel (P.Etot ES))).map
                (show (⟨Δ⟩ : Cxt P.sig) ⟶ ⟨[s]⟩ from CtxHom.proj y)) a
          have e1 := P.R6_7_etaC_proj ES φ y (A.obj.map ((Quotient.functor (homRel (P.Etot ES))).map σ) a)
          show B.obj.map ((Quotient.functor (homRel (P.Etot ES))).map
              (show (⟨Δ⟩ : Cxt P.sig) ⟶ ⟨[s]⟩ from CtxHom.proj y))
              (P.R6_7_etaC ES φ Δ (A.obj.map ((Quotient.functor (homRel (P.Etot ES))).map σ) a)) =
            B.obj.map ((Quotient.functor (homRel (P.Etot ES))).map
              (show (⟨Δ⟩ : Cxt P.sig) ⟶ ⟨[s]⟩ from CtxHom.proj y))
              (B.obj.map ((Quotient.functor (homRel (P.Etot ES))).map σ)
                (P.R6_7_etaC ES φ Γ a))
          refine e1.trans ?_
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (B.obj.map_comp _ _) _)
          refine Eq.trans ?_ k
          exact congrArg _ (ConcreteCategory.congr_hom (A.obj.map_comp _ _) a).symm }
    refine ⟨ObjectProperty.homMk η, ?_⟩
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext c
    ext x
    cases c with
    | ent e =>
      obtain ⟨⟨⟨Θ⟩⟩, a, ha⟩ := e
      change Θ = [a] at ha
      subst ha
      exact (P.R6_7_etaC_ent ES φ a x)
    | ty t =>
      obtain ⟨⟨Δ⟩⟩ := t
      exact (P.R6_7_etaC_ty ES φ Δ x)

end SchemaPres

end AlgDB.Syntax
