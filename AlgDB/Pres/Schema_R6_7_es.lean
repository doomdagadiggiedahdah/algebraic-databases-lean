import AlgDB.Pres.Schema_R6_7
import AlgDB.Pres.Schema_R6_7_ent

/-!
# R6_7 essential surjectivity (leaf): the `Ξ̃`-interpretation `M_I` of an instance `I`

`R6_7_es_M I` has carriers `I(sortObj s)`; `R6_7_es_sat` says it satisfies `Etot`; `R6_7_es_iso`
says the descended algebra (P4_22E, `AobjE`) restricts back to `I`; `R6_7_essSurj''` assembles.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

namespace SchemaPres

variable {S : Signature.{u}} (ES : Set (Equation S)) (P : SchemaPres S) (I : Instance (P.schema ES))

/-- The type-side algebra `I_t` as a `Cxt_Σ`-algebra. -/
noncomputable def R6_7_es_At : Alg (Cxt S) :=
  haveI := Q_preservesFiniteProducts ES
  haveI : PreservesFiniteProducts ((P.schema ES).ιT ⋙ I.obj) := I.property
  ⟨Quotient.functor (homRel ES) ⋙ (P.schema ES).ιT ⋙ I.obj,
    (inferInstance : PreservesFiniteProducts (Quotient.functor (homRel ES) ⋙ (P.schema ES).ιT ⋙ I.obj))⟩

/-- An edge `e : a ⟶ b` of the graph as an arrow of `S_e`. -/
def R6_7_es_edge (e : Σ (a b : P.V), a ⟶ b) : P.entObj e.1 ⟶ P.entObj e.2.1 :=
  ObjectProperty.homMk ((Quotient.functor (homRel P.cat.eqns)).map
    (show (⟨[e.1]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[e.2.1]⟩ from
      CtxHom.single (Term.app (S := Signature.ofQuiver P.V) e (fun _ x => Term.var x))))

/-- An attribute `att : a → τ` as an observable of `S_o(a, τ)`. -/
def R6_7_es_att (att : P.prof.sig.Att) :
    ((P.schema ES).O.obj (op (P.entObj (P.prof.sig.src att)))).obj
      ((Quotient.functor (homRel ES)).obj ⟨[P.prof.sig.tgt att]⟩) :=
  (Quotient.functor (homRel (P.Etot ES))).map
    (show (⟨[Sum.inl (P.prof.sig.src att)]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr (P.prof.sig.tgt att)]⟩ from
      CtxHom.single (Term.app (S := P.sig) (Sum.inr (Sum.inl att)) (fun _ x => Term.var x)))

/-- (1) The `Ξ̃`-interpretation of an instance: carriers `I(sortObj s)`; edges act by `I` on `S_e`,
attributes by `I` on the corresponding observable, `Σ`-symbols by `I_t`. -/
noncomputable def R6_7_es_M : Interp P.sig where
  car s := I.obj.obj (P.sortObj ES s)
  op f := match f with
    | Sum.inl e => fun ρ =>
        I.obj.map (X := .ent (P.entObj e.1)) (Y := .ent (P.entObj e.2.1))
          (P.R6_7_es_edge e) (ρ Var.zero)
    | Sum.inr (Sum.inl att) => fun ρ =>
        I.obj.map (X := .ent (P.entObj (P.prof.sig.src att)))
          (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[P.prof.sig.tgt att]⟩))
          (P.R6_7_es_att ES att) (ρ Var.zero)
    | Sum.inr (Sum.inr f) => fun ρ =>
        (P.R6_7_es_At ES I).obj.map
          (show (⟨S.dom f⟩ : Cxt S) ⟶ ⟨[S.cod f]⟩ from
            CtxHom.single (Term.app f (fun _ x => Term.var x)))
          ((Equiv.ofBijective (eComp (P.R6_7_es_At ES I) (S.dom f))
            (eComp_bij (P.R6_7_es_At ES I) (S.dom f))).symm
            (fun _ y => ρ (Var.map Sum.inr y)))

/-- Unfolding: an edge symbol acts by `I` on its `S_e`-arrow. -/
theorem R6_7_es_M_op_edge (e : Σ (a b : P.V), a ⟶ b)
    (ρ : Env (P.R6_7_es_M ES I).car (P.sig.dom (Sum.inl e))) :
    (P.R6_7_es_M ES I).op (Sum.inl e) ρ =
      I.obj.map (X := .ent (P.entObj e.1)) (Y := .ent (P.entObj e.2.1))
        (P.R6_7_es_edge e) (ρ Var.zero) := rfl

/-- Unfolding: an attribute symbol acts by `I` on its observable. -/
theorem R6_7_es_M_op_attr (att : P.prof.sig.Att)
    (ρ : Env (P.R6_7_es_M ES I).car (P.sig.dom (Sum.inr (Sum.inl att)))) :
    (P.R6_7_es_M ES I).op (Sum.inr (Sum.inl att)) ρ =
      I.obj.map (X := .ent (P.entObj (P.prof.sig.src att)))
        (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[P.prof.sig.tgt att]⟩))
        (P.R6_7_es_att ES att) (ρ Var.zero) := rfl

/-- Unfolding: a `Σ`-symbol acts by `I_t` through `eComp`. -/
theorem R6_7_es_M_op_sigma (f : S.Sym)
    (ρ : Env (P.R6_7_es_M ES I).car (P.sig.dom (Sum.inr (Sum.inr f)))) :
    (P.R6_7_es_M ES I).op (Sum.inr (Sum.inr f)) ρ =
      (P.R6_7_es_At ES I).obj.map
        (show (⟨S.dom f⟩ : Cxt S) ⟶ ⟨[S.cod f]⟩ from
          CtxHom.single (Term.app f (fun _ x => Term.var x)))
        ((Equiv.ofBijective (eComp (P.R6_7_es_At ES I) (S.dom f))
          (eComp_bij (P.R6_7_es_At ES I) (S.dom f))).symm
          (fun _ y => ρ (Var.map Sum.inr y))) := rfl

/-- Helper for (2): path evaluation of an embedded term, by recursion on the term. -/
theorem R6_7_es_path_aux {a b : P.V} (t : Term (Signature.ofQuiver P.V) [a] b)
    (ρ : I.obj.obj (P.sortObj ES (Sum.inl a))) :
    Term.eval (P.R6_7_es_M ES I) (Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a) ρ)
        (AlgDB.Syntax.embG P.prof.sig t) =
      (show (P.R6_7_es_M ES I).car (Sum.inl b) from
        I.obj.map (X := .ent (P.entObj a)) (Y := .ent (P.entObj b))
        (ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj b)
          ((Quotient.functor (homRel P.cat.eqns)).map
            (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[b]⟩ from CtxHom.single t))) ρ) :=
  match t with
  | .var .zero => by
    have h1 : (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[a]⟩ from
        CtxHom.single (Term.var Var.zero)) = 𝟙 _ := by
      funext s y
      match s, y with
      | _, .zero => rfl
    have h2 : (ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj a)
          ((Quotient.functor (homRel P.cat.eqns)).map
            (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[a]⟩ from
              CtxHom.single (Term.var Var.zero)))) = 𝟙 _ := by
      rw [h1, (Quotient.functor (homRel P.cat.eqns)).map_id]; rfl
    refine Eq.trans ?_ (congrArg (fun f => (ConcreteCategory.hom (I.obj.map f)) ρ) h2.symm)
    have h3 : I.obj.map (X := .ent (P.entObj a)) (Y := .ent (P.entObj a)) (𝟙 _) = 𝟙 _ :=
      I.obj.map_id _
    erw [h3]
    rfl
  | .app e args => by
    have ih := R6_7_es_path_aux (args Var.zero) ρ
    have hc : (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[e.2.1]⟩ from
        CtxHom.single (Term.app (S := Signature.ofQuiver P.V) e args)) =
        (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[e.1]⟩ from CtxHom.single (args Var.zero)) ≫
        (show (⟨[e.1]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[e.2.1]⟩ from
          CtxHom.single (Term.app (S := Signature.ofQuiver P.V) e (fun _ x => Term.var x))) := by
      funext s y
      match s, y with
      | _, .zero =>
        show Term.app e args = Term.app e _
        congr 1
        funext s' z
        match s', z with
        | _, .zero => rfl
    have hm : (ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj e.2.1)
          ((Quotient.functor (homRel P.cat.eqns)).map
            (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[e.2.1]⟩ from
              CtxHom.single (Term.app (S := Signature.ofQuiver P.V) e args)))) =
        ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj e.1)
          ((Quotient.functor (homRel P.cat.eqns)).map
            (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[e.1]⟩ from
              CtxHom.single (args Var.zero))) ≫ P.R6_7_es_edge e := by
      rw [hc, (Quotient.functor (homRel P.cat.eqns)).map_comp]
      rfl
    refine ((R6_7_es_M_op_edge ES P I e _).trans (congrArg _ ih)).trans ?_
    refine Eq.trans ?_ (congrArg (fun f => (ConcreteCategory.hom (I.obj.map f)) ρ) hm.symm)
    have h4 := I.obj.map_comp (X := .ent (P.entObj a)) (Y := .ent (P.entObj e.1))
      (Z := .ent (P.entObj e.2.1))
      (ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj e.1)
          ((Quotient.functor (homRel P.cat.eqns)).map
            (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[e.1]⟩ from
              CtxHom.single (args Var.zero)))) (P.R6_7_es_edge e)
    erw [h4]
    rfl

/-- (2) Path evaluation: a graph path term `t` evaluates to `I` of the `S_e`-arrow it presents. -/
theorem R6_7_es_path {a b : P.V} (t : Term (Signature.ofQuiver P.V) [a] b)
    (ρ : I.obj.obj (P.sortObj ES (Sum.inl a))) :
    Term.eval (P.R6_7_es_M ES I) (Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a) ρ)
        (t.translateV (Signature.Hom.toKHom P.prof.sig.inclGraph)) =
      (show (P.R6_7_es_M ES I).car (Sum.inl b) from
        I.obj.map (X := .ent (P.entObj a)) (Y := .ent (P.entObj b))
        (ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj b)
          ((Quotient.functor (homRel P.cat.eqns)).map
            (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[b]⟩ from CtxHom.single t))) ρ) := by
  rw [AlgDB.Syntax.translateV_inclGraph P.prof.sig t]
  exact R6_7_es_path_aux ES P I t ρ

/-- Helper: acting by a typeside arrow after an observable is the observable of the substitution. -/
theorem R6_7_es_attr_comp {a : P.V} {Δ : Ctx S} {s0 : S.Srt}
    (σ : CtxHom (S := P.sig) [Sum.inl a] (Δ.map Sum.inr)) (t' : Term S Δ s0)
    (u : Term P.sig [Sum.inl a] (Sum.inr s0)) (hu : (embS P.prof.sig t').subst σ = u)
    (ρ : I.obj.obj (P.sortObj ES (Sum.inl a))) :
    ConcreteCategory.hom (I.obj.map (X := .ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
        (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[s0]⟩))
        ((Quotient.functor (homRel ES)).map (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s0]⟩ from CtxHom.single t')))
      (ConcreteCategory.hom (I.obj.map (X := .ent (P.entObj a))
        (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
        (show ((P.schema ES).O.obj (op (P.entObj a))).obj ((Quotient.functor (homRel ES)).obj ⟨Δ⟩) from
          (Quotient.functor (homRel (P.Etot ES))).map
            (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨Δ.map Sum.inr⟩ from σ))) ρ) =
    ConcreteCategory.hom (I.obj.map (X := .ent (P.entObj a))
        (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[s0]⟩))
        (show ((P.schema ES).O.obj (op (P.entObj a))).obj ((Quotient.functor (homRel ES)).obj ⟨[s0]⟩) from
          (Quotient.functor (homRel (P.Etot ES))).map
            (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr s0]⟩ from CtxHom.single u))) ρ := by
  refine Eq.trans (ConcreteCategory.congr_hom (I.obj.map_comp
    (X := .ent (P.entObj a)) (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
    (Z := .ty ((Quotient.functor (homRel ES)).obj ⟨[s0]⟩)) _ _) ρ).symm ?_
  refine congrArg (fun g => ConcreteCategory.hom (I.obj.map (X := .ent (P.entObj a))
    (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[s0]⟩)) g) ρ) ?_
  refine Eq.trans (b := (Quotient.functor (homRel (P.Etot ES))).map
      (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨Δ.map Sum.inr⟩ from σ) ≫
    (P.ιTy ES).map ((Quotient.functor (homRel ES)).map (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s0]⟩ from CtxHom.single t')))
    rfl ?_
  refine Eq.trans (congrArg (_ ≫ ·) (mapK_map (Signature.Hom.toKHom P.prof.sig.inclSig)
    (ProfPresentation.inclSig_resp ES P.prof) _)) ?_
  refine Eq.trans (Functor.map_comp (Quotient.functor (homRel (P.Etot ES))) _ _).symm ?_
  refine congrArg _ ?_
  have e1 : CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclSig) (CtxHom.single t') =
      CtxHom.single (embS P.prof.sig t') := by
    funext s x
    match s, x with
    | _, .zero => exact translateV_inclSig P.prof.sig t'
    | _, .succ y => exact nomatch y
  show hM σ ≫ hM (CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclSig) (CtxHom.single t')) = _
  rw [e1]
  exact (comp_single σ (embS P.prof.sig t')).trans (congrArg CtxHom.single hu)

theorem R6_7_es_attr_gen {a : P.V} (ρ : I.obj.obj (P.sortObj ES (Sum.inl a))) :
    ∀ {s : P.sig.Srt} (t : Term P.sig [Sum.inl a] s) {τ : S.Srt} (h : s = Sum.inr τ),
    HEq (Term.eval (P.R6_7_es_M ES I) (Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a) ρ) t)
      (I.obj.map (X := .ent (P.entObj a)) (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩))
        (show ((P.schema ES).O.obj (op (P.entObj a))).obj
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) from
          (Quotient.functor (homRel (P.Etot ES))).map
            (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr τ]⟩ from
              CtxHom.single (h ▸ t))) ρ) := by
  intro s t
  induction t with
  | var x => intro τ h; cases x with
    | zero => cases h
    | succ y => exact nomatch y
  | app f args ih =>
    intro τ h
    rcases f with e | att | f
    · cases h
    · obtain rfl : P.prof.sig.tgt att = τ := Sum.inr.inj h
      obtain ⟨p, hp⟩ := P.R6_7_ent_path (args (s := Sum.inl (P.prof.sig.src att)) Var.zero)
      refine heq_of_eq ?_
      show (P.R6_7_es_M ES I).op (Sum.inr (Sum.inl att)) _ = _
      refine (R6_7_es_M_op_attr ES P I att _).trans ?_
      have h1 : Term.eval (P.R6_7_es_M ES I)
          (Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a) ρ)
          (args (s := Sum.inl (P.prof.sig.src att)) Var.zero) =
          I.obj.map (X := .ent (P.entObj a)) (Y := .ent (P.entObj (P.prof.sig.src att)))
            (ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj (P.prof.sig.src att))
              ((Quotient.functor (homRel P.cat.eqns)).map
                (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[P.prof.sig.src att]⟩ from
                  CtxHom.single p))) ρ := by
        rw [hp]; exact R6_7_es_path ES P I p ρ
      show I.obj.map _ (Term.eval (P.R6_7_es_M ES I) _ (args (s := Sum.inl (P.prof.sig.src att)) Var.zero)) = _
      rw [h1]
      refine Eq.trans (ConcreteCategory.congr_hom (I.obj.map_comp
        (X := .ent (P.entObj a)) (Y := .ent (P.entObj (P.prof.sig.src att)))
        (Z := .ty ((Quotient.functor (homRel ES)).obj ⟨[P.prof.sig.tgt att]⟩)) _ _) ρ).symm ?_
      refine congrArg (fun g => ConcreteCategory.hom (I.obj.map (X := .ent (P.entObj a))
        (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[P.prof.sig.tgt att]⟩)) g) ρ) ?_
      refine Eq.trans (b := (P.entIncl ES).map (ObjectProperty.homMk (X := P.entObj a)
        (Y := P.entObj (P.prof.sig.src att)) ((Quotient.functor (homRel P.cat.eqns)).map
          (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[P.prof.sig.src att]⟩ from
            CtxHom.single p))) ≫ R6_7_es_att ES P att) rfl ?_
      refine Eq.trans (congrArg (· ≫ R6_7_es_att ES P att)
        (mapK_map (Signature.Hom.toKHom P.prof.sig.inclGraph) (ProfPresentation.inclGraph_resp ES P.prof) _)) ?_
      show _ ≫ (Quotient.functor (homRel (P.Etot ES))).map
        (show (⟨[Sum.inl (P.prof.sig.src att)]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr (P.prof.sig.tgt att)]⟩ from
          CtxHom.single (Term.app (S := P.sig) (Sum.inr (Sum.inl att)) (fun _ x => Term.var x))) = _
      refine Eq.trans (Functor.map_comp (Quotient.functor (homRel (P.Etot ES))) _ _).symm ?_
      refine congrArg _ ?_
      refine (comp_single _ _).trans (congrArg CtxHom.single ?_)
      show Term.app _ (fun s x => (Term.var x).subst _) = Term.app _ args
      congr 1
      funext s x
      match s, x with
      | _, .zero => exact hp.symm
      | _, .succ y => exact nomatch y
    · obtain rfl : S.cod f = τ := Sum.inr.inj h
      refine heq_of_eq ?_
      show (P.R6_7_es_M ES I).op (Sum.inr (Sum.inr f)) _ = _
      refine (R6_7_es_M_op_sigma ES P I f _).trans ?_
      let σ : CtxHom (S := P.sig) [Sum.inl a] ((S.dom f).map Sum.inr) := args
      have hx : (Equiv.ofBijective (eComp (P.R6_7_es_At ES I) (S.dom f))
          (eComp_bij (P.R6_7_es_At ES I) (S.dom f))).symm
          (fun _ y => Term.eval (P.R6_7_es_M ES I)
            (Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a) ρ)
            (args (Var.map Sum.inr y))) =
          ConcreteCategory.hom (I.obj.map (X := .ent (P.entObj a))
            (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨S.dom f⟩))
            (show ((P.schema ES).O.obj (op (P.entObj a))).obj
                ((Quotient.functor (homRel ES)).obj ⟨S.dom f⟩) from
              (Quotient.functor (homRel (P.Etot ES))).map
                (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨(S.dom f).map Sum.inr⟩ from σ))) ρ := by
        refine (Equiv.symm_apply_eq _).2 ?_
        funext s0 y
        refine Eq.trans (eq_of_heq (ih (Var.map Sum.inr y) (τ := s0) rfl)) ?_
        exact (R6_7_es_attr_comp ES P I σ (Term.var y) (args (Var.map Sum.inr y)) rfl ρ).symm
      rw [hx]
      exact R6_7_es_attr_comp ES P I σ (Term.app f (fun _ x => Term.var x))
        (Term.app (S := P.sig) (Sum.inr (Sum.inr f)) args) (by
          simp only [embS, Term.subst]
          congr 1
          funext s x
          obtain ⟨s0, y, rfl, rfl⟩ := Var.map_surj Sum.inr (S.dom f) x
          erw [ofMap_map_var]
          rfl) ρ

/-- (3) Attribute/`Σ` evaluation (w-inst): a `Ξ̃`-term of a type sort in context `(x : a)`
evaluates to `I` of the observable it presents. -/
theorem R6_7_es_attr {a : P.V} {τ : S.Srt} (t : Term P.sig [Sum.inl a] (Sum.inr τ))
    (ρ : I.obj.obj (P.sortObj ES (Sum.inl a))) :
    Term.eval (P.R6_7_es_M ES I) (Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a) ρ) t =
      (show (P.R6_7_es_M ES I).car (Sum.inr τ) from
      I.obj.map (X := .ent (P.entObj a)) (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩))
        (show ((P.schema ES).O.obj (op (P.entObj a))).obj
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) from
          (Quotient.functor (homRel (P.Etot ES))).map
            (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr τ]⟩ from CtxHom.single t)) ρ) :=
  eq_of_heq (R6_7_es_attr_gen ES P I ρ t rfl)


/-- Helper: evaluating an embedded Sigma-term in M_I is evaluating it in interpOfAlg I_t. -/
theorem R6_7_es_attr_embS {Δ : Ctx S} (ρ : Env (P.R6_7_es_M ES I).car (Δ.map Sum.inr))
    {s : S.Srt} (u : Term S Δ s) :
    Term.eval (P.R6_7_es_M ES I) ρ (embS P.prof.sig u) =
      Term.eval (interpOfAlg (P.R6_7_es_At ES I))
        (fun _ x => ρ (Var.map Sum.inr x)) u := by
  induction u with
  | var x => rfl
  | app f a ih =>
    show (P.R6_7_es_M ES I).op (Sum.inr (Sum.inr f)) _ = _
    refine (R6_7_es_M_op_sigma ES P I f _).trans ?_
    show _ = (interpOfAlg (P.R6_7_es_At ES I)).op f _
    show _ = (P.R6_7_es_At ES I).obj.map _ _
    congr 2
    funext s0 y
    have h0 : CtxHom.ofMap (T := P.prof.sig.tilde) Sum.inr (S.dom f) (fun _ y => embS P.prof.sig (a y))
        (Var.map Sum.inr y) = embS P.prof.sig (a y) := ofMap_map_var _ _ _ y
    exact (congrArg (fun t => Term.eval (P.R6_7_es_M ES I) ρ t) h0).trans (ih y)

/-- (3b) `M_I` satisfies the typeside equations `E_Σ` (since `I_t` is a `Cxt_Σ/E_Σ`-algebra). -/
theorem R6_7_es_sat_sigma (e : Equation S) (he : e ∈ ES) (ρ : Env (P.R6_7_es_M ES I).car
    (e.ctx.map Sum.inr)) :
    Term.eval (P.R6_7_es_M ES I) ρ
        (e.lhs.translateV (Signature.Hom.toKHom P.prof.sig.inclSig)) =
      Term.eval (P.R6_7_es_M ES I) ρ
        (e.rhs.translateV (Signature.Hom.toKHom P.prof.sig.inclSig)) := by
  rw [translateV_inclSig, translateV_inclSig]
  refine (R6_7_es_attr_embS ES P I ρ e.lhs).trans (Eq.trans ?_ (R6_7_es_attr_embS ES P I ρ e.rhs).symm)
  set A := P.R6_7_es_At ES I
  obtain ⟨a, ha⟩ := (eComp_bij A e.ctx).2 (fun _ x => ρ (Var.map Sum.inr x))
  rw [← ha, ← interpOfAlg_eval, ← interpOfAlg_eval]
  have hq : (Quotient.functor (homRel ES)).map (hS e.lhs) =
      (Quotient.functor (homRel ES)).map (hS e.rhs) :=
    CategoryTheory.Quotient.sound _ (fun s x => match s, x with | _, .zero => Provable.ax e he | _, .succ y => nomatch y)
  show (I.obj.map ((P.schema ES).ιT.map ((Quotient.functor (homRel ES)).map (hS e.lhs)))) a = _
  rw [hq]; rfl


/-- (4) `M_I` satisfies `Etot`, from (2), (3), (3b). -/
theorem R6_7_es_sat : (P.R6_7_es_M ES I).Sat (P.Etot ES) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he)
  · -- graph equations: both sides evaluate through `R6_7_es_path`
    intro ρ
    obtain ⟨a, ha⟩ := P.cat.unary e0 he0
    obtain ⟨ctx0, srt0, l, r⟩ := e0
    simp only at ha
    subst ha
    have hρ : ρ = Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a)
        (ρ Var.zero) := by
      funext s y
      match s, y with
      | _, .zero => rfl
    rw [hρ]
    refine (R6_7_es_path ES P I l _).trans (Eq.trans ?_ (R6_7_es_path ES P I r _).symm)
    have hq : (Quotient.functor (homRel P.cat.eqns)).map
        (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[srt0]⟩ from CtxHom.single l) =
        (Quotient.functor (homRel P.cat.eqns)).map
        (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[srt0]⟩ from CtxHom.single r) :=
      CategoryTheory.Quotient.sound _ (fun s' x => by
        match s', x with
        | _, .zero => exact Provable.ax _ he0)
    exact congrArg (fun f => (ConcreteCategory.hom
      (I.obj.map (X := .ent (P.entObj a)) (Y := .ent (P.entObj srt0))
        (ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj srt0) f))) (ρ Var.zero)) hq
  · -- typeside equations
    exact fun ρ => R6_7_es_sat_sigma ES P I e0 he0 ρ
  · -- profunctor equations: both sides evaluate through `R6_7_es_attr`
    intro ρ
    obtain ⟨⟨a, ha⟩, ⟨τ, hτ⟩⟩ := P.prof.isProf e he
    obtain ⟨ctx0, srt0, l, r⟩ := e
    simp only at ha hτ
    subst ha hτ
    have hρ : ρ = Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a)
        (ρ Var.zero) := by
      funext s y
      match s, y with
      | _, .zero => rfl
    rw [hρ]
    refine (R6_7_es_attr ES P I l _).trans (Eq.trans ?_ (R6_7_es_attr ES P I r _).symm)
    have hq : (Quotient.functor (homRel (P.Etot ES))).map
        (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr τ]⟩ from CtxHom.single l) =
        (Quotient.functor (homRel (P.Etot ES))).map
        (show (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨[Sum.inr τ]⟩ from CtxHom.single r) :=
      CategoryTheory.Quotient.sound _ (fun s' x => by
        match s', x with
        | _, .zero => exact Provable.ax (E := P.Etot ES) ⟨[Sum.inl a], Sum.inr τ, l, r⟩ (Or.inr he))
    exact congrArg (fun f => (ConcreteCategory.hom
      (I.obj.map (X := .ent (P.entObj a))
        (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩))
        (show ((P.schema ES).O.obj (op (P.entObj a))).obj
            ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) from f))) (ρ Var.zero)) hq

/-! ### Helpers for (5) -/

theorem R6_7_es_comp_single {Γ Δ : Ctx S} {s : S.Srt} (v : CtxHom Γ Δ) (w : Term S Δ s) :
    (show (⟨Γ⟩ : Cxt S) ⟶ ⟨Δ⟩ from v) ≫ (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.single w) =
      (show (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.single (w.subst v)) := by
  funext s' x
  match s', x with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

/-- The comparison `I_t⟨Γ⟩ → Env M.car (Γ.map inr)`. -/
noncomputable def R6_7_es_psi (Γ : Ctx S) (x : (P.R6_7_es_At ES I).obj.obj ⟨Γ⟩) :
    Env (P.R6_7_es_M ES I).car (Γ.map Sum.inr) :=
  Env.ofMap (car := (P.R6_7_es_M ES I).car) Sum.inr Γ
    (fun _ y => eComp (P.R6_7_es_At ES I) Γ x y)

/-- `Σ`-terms evaluate in `M` through `I_t`. -/
theorem R6_7_es_sigma_eval {Γ : Ctx S} {s : S.Srt} (u : Term S Γ s)
    (x : (P.R6_7_es_At ES I).obj.obj ⟨Γ⟩) :
    Term.eval (P.R6_7_es_M ES I) (P.R6_7_es_psi ES I Γ x) (embS P.prof.sig u) =
      (P.R6_7_es_At ES I).obj.map
        (show (⟨Γ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.single u) x := by
  induction u with
  | var y =>
    show (P.R6_7_es_psi ES I Γ x) (Var.map Sum.inr y) = _
    exact Env.ofMap_map (car := (P.R6_7_es_M ES I).car) Sum.inr Γ _ y
  | app f a ih =>
    refine (R6_7_es_M_op_sigma ES P I f _).trans ?_
    have key : ((Equiv.ofBijective (eComp (P.R6_7_es_At ES I) (S.dom f))
            (eComp_bij (P.R6_7_es_At ES I) (S.dom f))).symm
          (fun _ y => Term.eval (P.R6_7_es_M ES I) (P.R6_7_es_psi ES I Γ x)
            (CtxHom.ofMap (T := P.prof.sig.tilde) Sum.inr (S.dom f)
              (fun _ y => embS P.prof.sig (a y)) (Var.map Sum.inr y)))) =
        (P.R6_7_es_At ES I).obj.map (show (⟨Γ⟩ : Cxt S) ⟶ ⟨S.dom f⟩ from a) x := by
      refine (Equiv.symm_apply_eq _).2 ?_
      funext s y
      have h1 := congrArg (fun w => Term.eval (P.R6_7_es_M ES I) (P.R6_7_es_psi ES I Γ x) w)
        (ofMap_map_var (T := P.prof.sig.tilde) Sum.inr (S.dom f)
          (fun _ y => embS P.prof.sig (a y)) y)
      have h2 := ConcreteCategory.congr_hom ((P.R6_7_es_At ES I).obj.map_comp
        (show (⟨Γ⟩ : Cxt S) ⟶ ⟨S.dom f⟩ from a)
        (show (⟨S.dom f⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.single (Term.var y))) x
      have h3 := congrArg (fun g => (ConcreteCategory.hom ((P.R6_7_es_At ES I).obj.map g)) x)
        (R6_7_es_comp_single a (Term.var y))
      exact (h1.trans (ih y)).trans (h3.symm.trans h2)
    rw [key]
    have h2 := ConcreteCategory.congr_hom ((P.R6_7_es_At ES I).obj.map_comp
      (show (⟨Γ⟩ : Cxt S) ⟶ ⟨S.dom f⟩ from a)
      (show (⟨S.dom f⟩ : Cxt S) ⟶ ⟨[S.cod f]⟩ from
        CtxHom.single (Term.app f (fun _ x => Term.var x)))) x
    have h3 := congrArg (fun g => (ConcreteCategory.hom ((P.R6_7_es_At ES I).obj.map g)) x)
      (R6_7_es_comp_single a (Term.app f (fun _ x => Term.var x)))
    exact h2.symm.trans h3

/-- The comparison on entity objects: `I(c) → Env M.car (Γ.map inl)`. -/
noncomputable def R6_7_es_etaE (c : P.Ent) (x : I.obj.obj (.ent c)) :
    Env (P.R6_7_es_M ES I).car (c.obj.as.ctx.map Sum.inl) :=
  Env.ofMap (car := (P.R6_7_es_M ES I).car) Sum.inl c.obj.as.ctx
    (fun s y => (show (P.R6_7_es_M ES I).car (Sum.inl s) from
      I.obj.map (X := .ent c) (Y := .ent (P.entObj s))
        (ObjectProperty.homMk (X := c) (Y := P.entObj s)
          ((Quotient.functor (homRel P.cat.eqns)).map
            (show c.obj.as ⟶ (⟨[s]⟩ : Cxt (Signature.ofQuiver P.V)) from CtxHom.proj y))) x))

/-- The comparison on type objects: `I(t) → Env M.car (Γ.map inr)`. -/
noncomputable def R6_7_es_etaT (t : CxtE ES) (x : I.obj.obj (.ty t)) :
    Env (P.R6_7_es_M ES I).car (t.as.ctx.map Sum.inr) :=
  Env.ofMap (car := (P.R6_7_es_M ES I).car) Sum.inr t.as.ctx
    (fun s y => (show (P.R6_7_es_M ES I).car (Sum.inr s) from
      I.obj.map (X := .ty t) (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[s]⟩))
        ((Quotient.functor (homRel ES)).map
            (show t.as ⟶ (⟨[s]⟩ : Cxt S) from CtxHom.proj y)) x))

theorem R6_7_es_etaE_single (a : P.V) (x : I.obj.obj (.ent (P.entObj a))) :
    P.R6_7_es_etaE ES I (P.entObj a) x =
      Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a) x := by
  funext s y
  match s, y with
  | _, .zero =>
    have h1 : (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[a]⟩ from
        CtxHom.proj (Var.zero : Var [a] a)) = 𝟙 _ := by
      funext s y
      match s, y with
      | _, .zero => rfl
    show (ConcreteCategory.hom (I.obj.map (X := .ent (P.entObj a)) (Y := .ent (P.entObj a))
      (ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj a)
        ((Quotient.functor (homRel P.cat.eqns)).map
          (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[a]⟩ from
            CtxHom.proj (Var.zero : Var [a] a)))))) x = x
    rw [h1, (Quotient.functor (homRel P.cat.eqns)).map_id]
    have h3 : I.obj.map (X := .ent (P.entObj a)) (Y := .ent (P.entObj a)) (𝟙 _) = 𝟙 _ :=
      I.obj.map_id _
    erw [h3]
    rfl

theorem R6_7_es_natEE (c c' : P.Ent) (f : c ⟶ c') (x : I.obj.obj (.ent c)) :
    (ConcreteCategory.hom ((AobjE (P.Etot ES) ⟨P.R6_7_es_M ES I, P.R6_7_es_sat ES I⟩).obj.map
        (P.collageMap ES (X := .ent c) (Y := .ent c') f))) (P.R6_7_es_etaE ES I c x) =
      P.R6_7_es_etaE ES I c' ((ConcreteCategory.hom (I.obj.map (X := .ent c) (Y := .ent c') f)) x) := by
  obtain ⟨⟨⟨Γ⟩⟩, a, ha⟩ := c
  obtain ⟨⟨⟨Γ'⟩⟩, b, hb⟩ := c'
  change Γ = [a] at ha
  change Γ' = [b] at hb
  subst ha hb
  obtain ⟨σ, hσ⟩ : ∃ σ : (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[b]⟩,
      (Quotient.functor (homRel P.cat.eqns)).map σ = f.hom := Quot.exists_rep f.hom
  obtain rfl : f = ObjectProperty.homMk (X := P.entObj a) (Y := P.entObj b)
      ((Quotient.functor (homRel P.cat.eqns)).map σ) :=
    by apply ObjectProperty.hom_ext; exact hσ.symm
  have hσ' : σ = CtxHom.single (σ Var.zero) := by
    funext s y
    match s, y with
    | _, .zero => rfl
  erw [R6_7_es_etaE_single ES P I a x]
  refine Eq.trans ?_ (R6_7_es_etaE_single ES P I b _).symm
  funext s y
  match s, y with
  | _, .zero =>
    have hp := R6_7_es_path ES P I (σ Var.zero) x
    rw [← hσ'] at hp
    exact hp

theorem R6_7_es_ofMap_eta {α : Type u} {T : Signature.{u}} {car : T.Srt → Type u} (g : α → T.Srt) :
    ∀ (l : List α) (ρ : Env car (l.map g)), Env.ofMap g l (fun _ y => ρ (Var.map g y)) = ρ
  | [], ρ => funext fun _ => funext fun x => nomatch x
  | a :: l, ρ => by
    funext s x
    match s, x with
    | _, .zero => rfl
    | _, .succ y =>
      exact congrFun (congrFun (R6_7_es_ofMap_eta g l (fun _ z => ρ z.succ)) _) y

theorem R6_7_es_natTT (t t' : CxtE ES) (g : t ⟶ t') (x : I.obj.obj (.ty t)) :
    (ConcreteCategory.hom ((AobjE (P.Etot ES) ⟨P.R6_7_es_M ES I, P.R6_7_es_sat ES I⟩).obj.map
        (P.collageMap ES (X := .ty t) (Y := .ty t') g))) (P.R6_7_es_etaT ES I t x) =
      P.R6_7_es_etaT ES I t' ((ConcreteCategory.hom (I.obj.map (X := .ty t) (Y := .ty t') g)) x) := by
  obtain ⟨⟨Γ⟩⟩ := t
  obtain ⟨⟨Δ⟩⟩ := t'
  obtain ⟨τ, hτ⟩ : ∃ τ : (⟨Γ⟩ : Cxt S) ⟶ ⟨Δ⟩,
      (Quotient.functor (homRel ES)).map τ = g := Quot.exists_rep g
  subst hτ
  refine (R6_7_es_ofMap_eta (T := P.sig) (car := (P.R6_7_es_M ES I).car) Sum.inr Δ _).symm.trans ?_
  refine congrArg (Env.ofMap (T := P.sig) (car := (P.R6_7_es_M ES I).car) Sum.inr Δ) ?_
  funext s y
  have h1 : (ConcreteCategory.hom
          ((AobjE (P.Etot ES) ⟨P.R6_7_es_M ES I, P.R6_7_es_sat ES I⟩).obj.map
            (P.collageMap ES (X := .ty ((Quotient.functor (homRel ES)).obj ⟨Γ⟩))
              (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
              ((Quotient.functor (homRel ES)).map τ))))
        (P.R6_7_es_etaT ES I ((Quotient.functor (homRel ES)).obj ⟨Γ⟩) x) (Var.map Sum.inr y) =
      Term.eval (P.R6_7_es_M ES I) (P.R6_7_es_psi ES I Γ x) (embS P.prof.sig (τ y)) := by
    have h := ofMap_map_var (T := P.prof.sig.tilde) Sum.inr Δ
      (fun _ y => (τ y).translateV (Signature.Hom.toKHom P.prof.sig.inclSig)) y
    refine Eq.trans (congrArg (fun w => Term.eval (P.R6_7_es_M ES I)
      (P.R6_7_es_psi ES I Γ x) w) h) ?_
    rw [AlgDB.Syntax.translateV_inclSig P.prof.sig (τ y)]
  refine h1.trans ((R6_7_es_sigma_eval ES P I (τ y) x).trans ?_)
  have h2 := ConcreteCategory.congr_hom ((P.R6_7_es_At ES I).obj.map_comp τ
    (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s]⟩ from CtxHom.proj y)) x
  have h3 := congrArg (fun g => (ConcreteCategory.hom ((P.R6_7_es_At ES I).obj.map g)) x)
    (R6_7_es_comp_single τ (Term.var y))
  exact (h3.symm.trans h2)

theorem R6_7_es_natET (c : P.Ent) (t : CxtE ES) (f : (Schema.Collage.ent c : (P.schema ES).Collage) ⟶ Schema.Collage.ty t)
    (x : I.obj.obj (.ent c)) :
    (ConcreteCategory.hom ((AobjE (P.Etot ES) ⟨P.R6_7_es_M ES I, P.R6_7_es_sat ES I⟩).obj.map
        (P.collageMap ES (X := .ent c) (Y := .ty t) f))) (P.R6_7_es_etaE ES I c x) =
      P.R6_7_es_etaT ES I t ((ConcreteCategory.hom (I.obj.map (X := .ent c) (Y := .ty t) f)) x) := by
  obtain ⟨⟨⟨Γ⟩⟩, a, ha⟩ := c
  obtain ⟨⟨Δ⟩⟩ := t
  change Γ = [a] at ha
  subst ha
  obtain ⟨σ, hσ⟩ : ∃ σ : (⟨[Sum.inl a]⟩ : Cxt P.sig) ⟶ ⟨Δ.map Sum.inr⟩,
      (Quotient.functor (homRel (P.Etot ES))).map σ = f := Quot.exists_rep f
  subst hσ
  refine (R6_7_es_ofMap_eta (T := P.sig) (car := (P.R6_7_es_M ES I).car) Sum.inr Δ _).symm.trans ?_
  refine congrArg (Env.ofMap (T := P.sig) (car := (P.R6_7_es_M ES I).car) Sum.inr Δ) ?_
  funext s y
  have e1 : (ConcreteCategory.hom
      ((AobjE (P.Etot ES) ⟨P.R6_7_es_M ES I, P.R6_7_es_sat ES I⟩).obj.map
        (P.collageMap ES (X := .ent ⟨(Quotient.functor (homRel P.cat.eqns)).obj ⟨[a]⟩, ⟨a, rfl⟩⟩)
          (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
          ((Quotient.functor (homRel (P.Etot ES))).map σ))))
      (P.R6_7_es_etaE ES I ⟨(Quotient.functor (homRel P.cat.eqns)).obj ⟨[a]⟩, ⟨a, rfl⟩⟩ x)
      (Var.map Sum.inr y) =
      Term.eval (P.R6_7_es_M ES I)
        (Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a) x) (σ (Var.map Sum.inr y)) := by
    erw [R6_7_es_etaE_single ES P I a x]
    rfl
  refine e1.trans ?_
  refine (R6_7_es_attr ES P I (σ (Var.map Sum.inr y)) x).trans ?_
  exact (R6_7_es_attr_comp ES P I σ (Term.var y) (σ (Var.map Sum.inr y)) rfl x).symm

/-- The comparison natural transformation `I ⟶ collageIncl ⋙ A`. -/
noncomputable def R6_7_es_eta :
    I.obj ⟶ P.collageIncl ES ⋙
      (AobjE (P.Etot ES) ⟨P.R6_7_es_M ES I, P.R6_7_es_sat ES I⟩).obj where
  app X := TypeCat.ofHom (match X with
    | .ent c => fun x => P.R6_7_es_etaE ES I c x
    | .ty t => fun x => P.R6_7_es_etaT ES I t x)
  naturality := by
    rintro (c | t) (c' | t') f
    · ext x
      exact (R6_7_es_natEE ES P I c c' f x).symm
    · ext x
      exact (R6_7_es_natET ES P I c t' f x).symm
    · exact PEmpty.elim f
    · ext x
      exact (R6_7_es_natTT ES P I t t' f x).symm

theorem R6_7_es_ofMap_bij {α : Type u} {T : Signature.{u}} {car : T.Srt → Type u} (g : α → T.Srt)
    (l : List α) :
    Function.Bijective (fun (h : ∀ ⦃s : α⦄, Var l s → car (g s)) => Env.ofMap g l h) := by
  constructor
  · intro h h' e
    funext s y
    have := congrFun (congrFun e (g s)) (Var.map g y)
    exact (Env.ofMap_map g l h y).symm.trans (this.trans (Env.ofMap_map g l h' y))
  · intro ρ
    exact ⟨fun _ y => ρ (Var.map g y), R6_7_es_ofMap_eta g l ρ⟩

theorem R6_7_es_etaE_bij (c : P.Ent) : Function.Bijective (P.R6_7_es_etaE ES I c) := by
  obtain ⟨⟨⟨Γ⟩⟩, a, ha⟩ := c
  change Γ = [a] at ha
  subst ha
  change Function.Bijective (P.R6_7_es_etaE ES I (P.entObj a))
  have : P.R6_7_es_etaE ES I (P.entObj a) =
      fun x => Env.single (car := (P.R6_7_es_M ES I).car) (s := Sum.inl a) x :=
    funext fun x => R6_7_es_etaE_single ES P I a x
  rw [this]
  constructor
  · intro x y e
    exact congrFun (congrFun e (Sum.inl a)) Var.zero
  · intro ρ
    refine ⟨ρ Var.zero, ?_⟩
    funext s y
    match s, y with
    | _, .zero => rfl

theorem R6_7_es_etaT_bij (t : CxtE ES) : Function.Bijective (P.R6_7_es_etaT ES I t) := by
  obtain ⟨⟨Δ⟩⟩ := t
  have h1 : P.R6_7_es_etaT ES I ⟨⟨Δ⟩⟩ =
      (fun h => Env.ofMap (T := P.sig) (car := (P.R6_7_es_M ES I).car) Sum.inr Δ h) ∘
        eComp (P.R6_7_es_At ES I) Δ := rfl
  rw [h1]
  exact (R6_7_es_ofMap_bij (T := P.sig) (car := (P.R6_7_es_M ES I).car) Sum.inr Δ).comp
    (eComp_bij (P.R6_7_es_At ES I) Δ)

/-- (5) The descended algebra restricts back to `I` (natural iso over the collage). -/
theorem R6_7_es_iso :
    Nonempty (P.collageIncl ES ⋙ (AobjE (P.Etot ES) ⟨P.R6_7_es_M ES I, P.R6_7_es_sat ES I⟩).obj ≅
      I.obj) := by
  have hall : ∀ X, IsIso ((P.R6_7_es_eta ES I).app X) := by
    rintro (c | t)
    · exact (isIso_iff_bijective _).2 (P.R6_7_es_etaE_bij ES I c)
    · exact (isIso_iff_bijective _).2 (P.R6_7_es_etaT_bij ES I t)
  have : IsIso (P.R6_7_es_eta ES I) := NatIso.isIso_of_isIso_app _
  exact ⟨(asIso (P.R6_7_es_eta ES I)).symm⟩

theorem R6_7_essSurj'' : (P.R6_7_restr ES).EssSurj where
  mem_essImage I := by
    obtain ⟨e⟩ := P.R6_7_es_iso ES I
    exact ⟨AobjE (P.Etot ES) ⟨P.R6_7_es_M ES I, P.R6_7_es_sat ES I⟩,
      ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e⟩⟩

end SchemaPres

end AlgDB.Syntax
