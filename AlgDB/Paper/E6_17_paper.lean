import AlgDB.Pres.Twin
import AlgDB.Pres.R6_7_close
import AlgDB.Pres.Instance
import AlgDB.Paper.E6_17
import AlgDB.Paper.E6_18
import AlgDB.Pres.TypeArith
import AlgDB.Syntax.ConsReduct

/-!
# Examples 6.3, 6.16, 6.17, 6.18 from the paper's own presentations (Fig. 2 erratum applied)

All typeside statements are over the corrected typeside `ES := TypeSide.TypeEqs_strict_paper`
(model `TypeSide.stdInterp_sat_strict_paper`); Fig. 2 literally is inconsistent
(`TypeSide.TypeEqs_inconsistent`, `⊤ ≈ ⊥`).
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

namespace SchemaPres

variable {S : Signature.{0}} {ES : Set (Equation S)} (P : SchemaPres S)

/-- Table data on a presented schema over a model `Mt` of the typeside: entity sets, edge functions
and attribute functions (the content of Fig. 4). -/
structure TableData (ES : Set (Equation S)) (Mt : InterpE ES) where
  ent : P.V → Type
  edge : ∀ {a b : P.V}, (a ⟶ b) → ent a → ent b
  att : ∀ α : P.prof.sig.Att, ent (P.prof.sig.src α) → Mt.obj.car (P.prof.sig.tgt α)

variable {Mt : InterpE ES}

/-- The `Ξ̃`-structure given by table data. -/
def TableData.interp {P : SchemaPres S} (T : P.TableData ES Mt) : Interp P.sig where
  car := Sum.elim T.ent Mt.obj.car
  op
    | .inl ⟨_, _, e⟩, ρ => T.edge e (ρ Var.zero)
    | .inr (.inl α), ρ => T.att α (ρ Var.zero)
    | .inr (.inr f), ρ => Mt.obj.op f (fun _ x => ρ (Var.map Sum.inr x))

/-- The algebra over `Cxt_Ξ̃/Etot` of table data satisfying all equations. -/
noncomputable def TableData.alg {P : SchemaPres S} (T : P.TableData ES Mt) (h : T.interp.Sat (P.Etot ES)) :
    Alg (CxtE (P.Etot ES)) :=
  (FE (P.Etot ES)).obj ⟨T.interp, h⟩

/-- The `S`-instance of table data (Remark 6.7). -/
noncomputable def TableData.toInstance {P : SchemaPres S} (T : P.TableData ES Mt) (h : T.interp.Sat (P.Etot ES)) :
    Instance (P.schema ES) :=
  (Classical.choose (P.R6_7_paper_closed ES)).functor.obj (T.alg h)


/-- `Env car [s] ≃ car s`. -/
def envEquiv {car : S.Srt → Type} (s : S.Srt) : Env car [s] ≃ car s where
  toFun ρ := ρ Var.zero
  invFun a := Env.single a
  left_inv ρ := by
    funext s' x
    match s', x with
    | _, .zero => rfl
    | _, .succ y => exact nomatch y
  right_inv _ := rfl

/-- The edge generator `e : a → b` as a morphism of the entity category (the path `x.e`). -/
def edgeMor {a b : P.V} (e : a ⟶ b) : P.entObj a ⟶ P.entObj b :=
  ObjectProperty.homMk ((Quotient.functor (homRel P.cat.eqns)).map
    (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[b]⟩ from
      CtxHom.single (Term.app (S := Signature.ofQuiver P.V) ⟨a, b, e⟩ (Term.args1 (.var .zero)))))

/-- The attribute generator `α` as an observable `x : src α ⊢ x.α : tgt α` (a collage arrow). -/
def attObs (α : P.prof.sig.Att) :
    P.sortObj ES (.inl (P.prof.sig.src α)) ⟶ P.sortObj ES (.inr (P.prof.sig.tgt α)) :=
  show ((P.schema ES).O.obj (op (P.entObj (P.prof.sig.src α)))).obj
      ((Quotient.functor (homRel ES)).obj ⟨[P.prof.sig.tgt α]⟩) from
    (Quotient.functor (homRel (P.Etot ES))).map
      (CtxHom.single (S := P.sig) (Term.app (S := P.sig) (.inr (.inl α))
        (Term.args1 (.var .zero))))

variable {P} (T : P.TableData ES Mt) (h : T.interp.Sat (P.Etot ES))

/-- The comparison iso of Remark 6.7 for table data. -/
noncomputable def TableData.iso :
    (T.toInstance h).obj ≅ P.collageIncl ES ⋙ (T.alg h).obj :=
  Classical.choice (Classical.choose_spec (P.R6_7_paper_closed ES) (T.alg h))

/-- Rows of the instance of table data at sort `s`, as the given sets. -/
noncomputable def TableData.sortEquiv (s : P.sig.Srt) :
    (T.toInstance h).obj.obj (P.sortObj ES s) ≃ T.interp.car s :=
  ((T.iso h).app (P.sortObj ES s)).toEquiv.trans
    ((Equiv.cast (congrArg (T.alg h).obj.obj (P.collageObj_sortObj_aux ES s))).trans
      (envEquiv (car := T.interp.car) s))

end SchemaPres

section TypeAlg
open AlgPresentation

variable {S : Signature.{0}} (E : Set (Equation S)) (X : AlgPresentation S)

/-- The model of `E` underlying the presented algebra `κ[Γ]/E'` (via essential surjectivity of `FE`). -/
noncomputable def presModel : InterpE E := (FE E).objPreimage (quotAlg E X)

/-- A ground term over `Σ + Γ` as an element of the carrier of `presModel`. -/
noncomputable def presElem {s : S.Srt} (t : Term (S.withConsts X.ctx) [] s) : (presModel E X).obj.car s :=
  SchemaPres.envEquiv (car := (presModel E X).obj.car) s
    (((FE E).objObjPreimageIso (quotAlg E X)).inv.hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩)
      ((Quotient.functor (homRel (fullEqns E X))).map (fun _ x => match x with | .zero => t)))

end TypeAlg

end AlgDB.Syntax

namespace AlgDB.Syntax
open CategoryTheory

/-! ## Spec theorems of the generic builder (statements; proofs pending) -/

namespace SchemaPres

variable {S : Signature.{0}} {ES : Set (Equation S)} {Mt : InterpE ES} {P : SchemaPres S}
  (T : P.TableData ES Mt) (h : T.interp.Sat (P.Etot ES))


/-- The descended algebra of a model acts on morphisms by evaluation. -/
theorem FE_obj_map {S : Signature.{0}} (E : Set (Equation S)) (M : InterpE E) {X Y : Cxt S} (σ : X ⟶ Y)
    (a : ((FE E).obj M).obj.obj ((Quotient.functor (homRel E)).obj X)) :
    ((FE E).obj M).obj.map ((Quotient.functor (homRel E)).map σ) a = M.obj.toFunctor.map σ a :=
  congrArg (fun f => f a) (congrArg ConcreteCategory.hom (Quotient.lift_map_functor_map (homRel E) M.obj.toFunctor (fun _ _ σ τ h => (Interp.sat_iff_descends M.obj E).1 M.property σ τ h) σ))

/-- The collage arrow of a foreign key `e : a → b`. -/
def edgeArrow {a b : P.V} (e : a ⟶ b) : P.sortObj ES (.inl a) ⟶ P.sortObj ES (.inl b) :=
  P.edgeMor e

/-- The builder's instance has the given entity sets and foreign-key functions. -/
theorem TableData.edge_spec {a b : P.V} (e : a ⟶ b) (x : (T.toInstance h).obj.obj (P.sortObj ES (.inl a))) :
    T.sortEquiv h (.inl b) ((T.toInstance h).obj.map (P.edgeArrow (ES := ES) e) x) =
      T.edge e (T.sortEquiv h (.inl a) x) := by
  unfold SchemaPres.TableData.sortEquiv
  simp only [Equiv.trans_apply]
  have nat := (T.iso h).hom.naturality (P.edgeArrow (ES := ES) e)
  have h1 := ConcreteCategory.congr_hom nat x
  have h2 : ((T.iso h).hom.app (P.sortObj ES (.inl b))) ((T.toInstance h).obj.map (P.edgeArrow (ES := ES) e) x) = (T.alg h).obj.map ((P.collageIncl ES).map (P.edgeArrow (ES := ES) e)) ((T.iso h).hom.app (P.sortObj ES (.inl a)) x) := h1
  change SchemaPres.envEquiv (car := T.interp.car) (.inl b) (((T.iso h).hom.app (P.sortObj ES (.inl b))) ((T.toInstance h).obj.map (P.edgeArrow (ES := ES) e) x)) = T.edge e (SchemaPres.envEquiv (car := T.interp.car) (.inl a) ((T.iso h).hom.app (P.sortObj ES (.inl a)) x))
  rw [h2]
  generalize ((T.iso h).hom.app (P.sortObj ES (.inl a))) x = y
  have key := FE_obj_map (P.Etot ES) ⟨T.interp, h⟩ (CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclGraph) (show (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[b]⟩ from CtxHom.single (Term.app (S := Signature.ofQuiver P.V) ⟨a,b,e⟩ (Term.args1 (.var .zero))))) y
  refine (congrArg (SchemaPres.envEquiv (car := T.interp.car) (Sum.inl b)) key).trans ?_
  rfl


/-- The builder's instance has the given attribute functions. -/
theorem TableData.att_spec (α : P.prof.sig.Att)
    (x : (T.toInstance h).obj.obj (P.sortObj ES (.inl (P.prof.sig.src α)))) :
    T.sortEquiv h (.inr (P.prof.sig.tgt α)) ((T.toInstance h).obj.map (P.attObs (ES := ES) α) x) =
      T.att α (T.sortEquiv h (.inl (P.prof.sig.src α)) x) := by
  unfold SchemaPres.TableData.sortEquiv
  have nat := (T.iso h).hom.naturality (P.attObs (ES := ES) α)
  have h1 := ConcreteCategory.congr_hom nat x
  have h2 : ((T.iso h).hom.app (P.sortObj ES (.inr (P.prof.sig.tgt α)))) ((T.toInstance h).obj.map (P.attObs (ES := ES) α) x) = (T.alg h).obj.map ((P.collageIncl ES).map (P.attObs (ES := ES) α)) ((T.iso h).hom.app (P.sortObj ES (.inl (P.prof.sig.src α))) x) := h1
  change SchemaPres.envEquiv (car := T.interp.car) (.inr (P.prof.sig.tgt α)) (((T.iso h).hom.app (P.sortObj ES (.inr (P.prof.sig.tgt α)))) ((T.toInstance h).obj.map (P.attObs (ES := ES) α) x)) = T.att α (SchemaPres.envEquiv (car := T.interp.car) (.inl (P.prof.sig.src α)) ((T.iso h).hom.app (P.sortObj ES (.inl (P.prof.sig.src α))) x))
  rw [h2]
  generalize ((T.iso h).hom.app (P.sortObj ES (.inl (P.prof.sig.src α)))) x = y
  have key := FE_obj_map (P.Etot ES) ⟨T.interp, h⟩ (CtxHom.single (S := P.sig) (Term.app (S := P.sig) (.inr (.inl α)) (Term.args1 (.var .zero)))) y
  refine (congrArg (SchemaPres.envEquiv (car := T.interp.car) (.inr (P.prof.sig.tgt α))) key).trans ?_
  rfl


theorem TD_reduct_eq : T.interp.reduct P.prof.sig.inclSig = Mt.obj := by
  show Interp.mk (fun s => Mt.obj.car s) _ = Interp.mk (fun s => Mt.obj.car s) _
  refine congrArg _ (funext fun f => funext fun ρ => ?_)
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  refine heq_of_eq (congrArg (Mt.obj.op f) (funext fun s => funext fun x => ?_))
  exact Env.ofMapC_map (car := T.interp.car) P.prof.sig.inclSig.onSrt (S.dom f) (fun _ y => ρ y) x

theorem TD_eval_congr {M N : Interp S} (h : M = N) {Γ : Ctx S} (ρ : Env M.car Γ) {s : S.Srt}
    (u : Term S Γ s) : Term.eval M ρ u = cast (congrArg (fun K => K.car s) h.symm)
      (Term.eval N (cast (congrArg (fun K => Env K.car Γ) h) ρ) u) := by
  subst h; rfl

/-- environments over `Γ.map inr` are environments over `Γ` for the reduct. -/
noncomputable def TD_envEquiv (Γ : Ctx S) :
    Env T.interp.car (Γ.map P.prof.sig.inclSig.onSrt) ≃ Env Mt.obj.car Γ where
  toFun ρ := fun _ y => ρ (Var.map P.prof.sig.inclSig.onSrt y)
  invFun ρ := Env.ofMapC (car := T.interp.car) P.prof.sig.inclSig.onSrt Γ (fun _ y => ρ y)
  left_inv ρ := by
    funext s x
    obtain ⟨s1, y, rfl, rfl⟩ := Var.map_surj P.prof.sig.inclSig.onSrt Γ x
    exact Env.ofMapC_map (car := T.interp.car) P.prof.sig.inclSig.onSrt Γ _ y
  right_inv ρ := by
    funext s y
    exact Env.ofMapC_map (car := T.interp.car) P.prof.sig.inclSig.onSrt Γ (fun _ y => ρ y) y

noncomputable def TD_mapKIso :
    Cxt.mapK (Signature.Hom.toKHom P.prof.sig.inclSig) ⋙ T.interp.toFunctor ≅ Mt.obj.toFunctor :=
  NatIso.ofComponents (fun Γ => (TD_envEquiv T Γ.ctx).toIso) (by
    intro X Y σ
    ext ρ
    funext s y
    show Term.eval T.interp ρ (CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclSig) σ
        (Var.map P.prof.sig.inclSig.onSrt y)) =
      Term.eval Mt.obj (fun _ y => ρ (Var.map P.prof.sig.inclSig.onSrt y)) (σ y)
    unfold CtxHom.translate
    erw [ofMap_map_var]
    erw [eval_translateV_hom]
    exact TD_eval_congr (TD_reduct_eq T) _ _)

/-- The type side of the builder's instance is the algebra of the model `Mt`. -/
theorem TableData.type_part :
    Nonempty (P.ιTy ES ⋙ (T.alg h).obj ≅ ((FE ES).obj Mt).obj) := by
  refine ⟨Quotient.natIsoLift (homRel ES) ?_⟩
  have e1 : Quotient.functor (homRel ES) ⋙ P.ιTy ES =
      Cxt.mapK (Signature.Hom.toKHom P.prof.sig.inclSig) ⋙ Quotient.functor (homRel (P.Etot ES)) :=
    Quotient.lift_spec (homRel ES) _ (Cxt.mapK_quot_eq _ (ProfPresentation.inclSig_resp ES P.prof))
  refine (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso e1) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (Quotient.lift.isLift (homRel (P.Etot ES)) T.interp.toFunctor
        (fun _ _ σ τ hh => (Interp.sat_iff_descends T.interp _).1 h σ τ hh)) ≪≫ TD_mapKIso T ≪≫
    (Quotient.lift.isLift (homRel ES) Mt.obj.toFunctor
      (fun _ _ σ τ hh => (Interp.sat_iff_descends Mt.obj ES).1 Mt.property σ τ hh)).symm


end SchemaPres

end AlgDB.Syntax

namespace AlgDB.Syntax
open CategoryTheory AlgPresentation
section Bridge
variable {S : Signature.{0}} (E : Set (Equation S)) (X : AlgPresentation S)

/-- Helper (w-d2): the environment of `presModel` corresponding to a substitution `g : [] ⟶ Θ`. -/
noncomputable def presEnv (Θ : Ctx S) (g : CtxHom (S := S.withConsts X.ctx) [] Θ) : Env (presModel E X).obj.car Θ :=
  ((FE E).objObjPreimageIso (quotAlg E X)).inv.hom.app ((Quotient.functor (homRel E)).obj ⟨Θ⟩)
    ((Quotient.functor (homRel (fullEqns E X))).map g)

theorem presElem_eq {s : S.Srt} (t : Term (S.withConsts X.ctx) [] s) :
    presElem E X t = SchemaPres.envEquiv (car := (presModel E X).obj.car) s
      (presEnv E X [s] (fun _ x => match x with | .zero => t)) := by
  unfold presElem presEnv
  congr 4
  funext s x; cases x with
  | zero => rfl
  | succ v => cases v

theorem presEnv_op (f : S.Sym) (g : CtxHom (S := S.withConsts X.ctx) [] (S.dom f)) :
    (presModel E X).obj.op f (presEnv E X (S.dom f) g) =
      presElem E X (Term.app (S := S.withConsts X.ctx) (.inl f) (fun _ y => g y)) := by
  let σ : (⟨S.dom f⟩ : Cxt S) ⟶ ⟨[S.cod f]⟩ := fun _ x => match x with
    | .zero => Term.app (S := S) f (fun _ y => Term.var y)
  have nat := ConcreteCategory.congr_hom (((FE E).objObjPreimageIso (quotAlg E X)).inv.hom.naturality ((Quotient.functor (homRel E)).map σ)) ((Quotient.functor (homRel (fullEqns E X))).map g)
  have key := SchemaPres.FE_obj_map E (presModel E X) σ (presEnv E X (S.dom f) g)
  let c0 : CtxHom (S := S.withConsts X.ctx) [] [S.cod f] := fun _ x => match x with
    | .zero => Term.app (S := S.withConsts X.ctx) (.inl f) (fun _ y => g y)
  have hmap : (quotAlg E X).obj.map ((Quotient.functor (homRel E)).map σ) ((Quotient.functor (homRel (fullEqns E X))).map g)
      = (Quotient.functor (homRel (fullEqns E X))).map c0 := by
    show ((Quotient.functor (homRel (fullEqns E X))).map g) ≫ (quotLift E X).map ((Quotient.functor (homRel E)).map σ) = _
    rw [Quotient.lift_map_functor_map]
    refine (Functor.map_comp (Quotient.functor (homRel (fullEqns E X))) g ((inclCxt X.ctx).map σ)).symm.trans ?_
    congr 1
    funext s x; cases x with
    | zero => rfl
    | succ v => cases v
  have h1 : ∀ c : CtxHom (S := S.withConsts X.ctx) [] [S.cod f],
      c Var.zero = Term.app (S := S.withConsts X.ctx) (.inl f) (fun _ y => g y) →
      presEnv E X [S.cod f] c = (presModel E X).obj.toFunctor.map σ (presEnv E X (S.dom f) g) := by
    intro c hc
    have hcc : c = c0 := by
      funext s x; cases x with
      | zero => exact hc
      | succ v => cases v
    subst hcc
    rw [← key]
    unfold presEnv
    exact Eq.trans (congrArg _ hmap.symm) nat
  refine Eq.trans ?_ (presElem_eq E X _).symm
  have h2 := congrArg (SchemaPres.envEquiv (car := (presModel E X).obj.car) (S.cod f)) (h1 c0 rfl)
  have h3 : (presModel E X).obj.op f (presEnv E X (S.dom f) g) = SchemaPres.envEquiv (car := (presModel E X).obj.car) (S.cod f) (presEnv E X [S.cod f] c0) := h2.symm
  rw [h3]
  congr 2
  funext s x; cases x with
  | zero => rfl
  | succ v => cases v
end Bridge
end AlgDB.Syntax



namespace AlgDB.Syntax
open CategoryTheory AlgPresentation
section Bridge2
variable {S : Signature.{0}} (E : Set (Equation S)) (X : AlgPresentation S)

theorem presEnv_map {Θ Θ' : Ctx S} (σ : (⟨Θ⟩ : Cxt S) ⟶ ⟨Θ'⟩)
    (g : CtxHom (S := S.withConsts X.ctx) [] Θ) (c : CtxHom (S := S.withConsts X.ctx) [] Θ')
    (hc : ∀ (s : S.Srt) (y : Var Θ' s), c y = (Term.inclC X.ctx (σ y)).subst (S := S.withConsts X.ctx) g) :
    presEnv E X Θ' c = (presModel E X).obj.toFunctor.map σ (presEnv E X Θ g) := by
  have nat := ConcreteCategory.congr_hom (((FE E).objObjPreimageIso (quotAlg E X)).inv.hom.naturality ((Quotient.functor (homRel E)).map σ)) ((Quotient.functor (homRel (fullEqns E X))).map g)
  have key := SchemaPres.FE_obj_map E (presModel E X) σ (presEnv E X Θ g)
  have hmap : (quotAlg E X).obj.map ((Quotient.functor (homRel E)).map σ) ((Quotient.functor (homRel (fullEqns E X))).map g)
      = (Quotient.functor (homRel (fullEqns E X))).map c := by
    show ((Quotient.functor (homRel (fullEqns E X))).map g) ≫ (quotLift E X).map ((Quotient.functor (homRel E)).map σ) = _
    rw [Quotient.lift_map_functor_map]
    refine (Functor.map_comp (Quotient.functor (homRel (fullEqns E X))) g ((inclCxt X.ctx).map σ)).symm.trans ?_
    congr 1
    funext s y
    exact (hc s y).symm
  rw [← key]
  unfold presEnv
  exact Eq.trans (congrArg _ hmap.symm) nat

theorem presEnv_var {Θ : Ctx S} (g : CtxHom (S := S.withConsts X.ctx) [] Θ) {s : S.Srt} (y : Var Θ s) :
    presEnv E X Θ g y = presElem E X (g y) := by
  let σ : (⟨Θ⟩ : Cxt S) ⟶ ⟨[s]⟩ := fun _ x => match x with | .zero => Term.var y
  let c0 : CtxHom (S := S.withConsts X.ctx) [] [s] := fun _ x => match x with | .zero => g y
  have h := presEnv_map E X σ g c0 (fun s' x => by cases x with
    | zero => rfl
    | succ v => cases v)
  have h3 : presElem E X (g y) = SchemaPres.envEquiv (car := (presModel E X).obj.car) s (presEnv E X [s] c0) :=
    presElem_eq E X (g y)
  rw [h3, h]
  rfl

theorem op_presElem (f : S.Sym) (g : CtxHom (S := S.withConsts X.ctx) [] (S.dom f)) :
    (presModel E X).obj.op f (fun s y => presElem E X (g y)) =
      presElem E X (Term.app (S := S.withConsts X.ctx) (.inl f) (fun _ y => g y)) := by
  rw [← presEnv_op E X f g]
  congr 1
  funext s y
  exact (presEnv_var E X g y).symm

end Bridge2
end AlgDB.Syntax

namespace AlgDB.Syntax
open CategoryTheory AlgPresentation TypeSide TypeSide.Arith

section ToConst

theorem toConst_c0 (Γ : Ctx TypeSig) :
    (c0 : Term TypeSig Γ .int).toConst = Term.inclC Γ (c0 : Term TypeSig [] .int) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v

theorem toConst_c1 (Γ : Ctx TypeSig) :
    (c1 : Term TypeSig Γ .int).toConst = Term.inclC Γ (c1 : Term TypeSig [] .int) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v

theorem toConst_top (Γ : Ctx TypeSig) :
    (top : Term TypeSig Γ .bool).toConst = Term.inclC Γ (top : Term TypeSig [] .bool) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v

theorem toConst_natT (Γ : Ctx TypeSig) (n : ℕ) :
    (natT n : Term TypeSig Γ .int).toConst = Term.inclC Γ (natT n : Term TypeSig [] .int) := by
  induction n with
  | zero => exact toConst_c0 Γ
  | succ k ih =>
    show Term.app _ _ = Term.app _ _
    congr 1; funext s v; cases v with
    | zero => exact ih
    | succ v => cases v with
      | zero => exact toConst_c1 Γ
      | succ v => cases v

theorem toConst_num (Γ : Ctx TypeSig) (n : ℤ) :
    (num n : Term TypeSig Γ .int).toConst = Term.inclC Γ (num n : Term TypeSig [] .int) := by
  cases n with
  | ofNat k => exact toConst_natT Γ k
  | negSucc k =>
    show Term.app _ _ = Term.app _ _
    congr 1; funext s v; cases v with
    | zero => exact toConst_natT Γ (k+1)
    | succ v => cases v

theorem toConst_le (Γ : Ctx TypeSig) (x y : Term TypeSig Γ .int) :
    (le x y).toConst = Term.app (S := TypeSig.withConsts Γ) (.inl TSym.le)
      (Term.args2 x.toConst y.toConst) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v

end ToConst

section PresCongr
variable {S : Signature.{0}} (E : Set (Equation S)) (X : AlgPresentation S)

theorem presElem_congr {s : S.Srt} {t t' : Term (S.withConsts X.ctx) [] s}
    (h : Provable (fullEqns E X) t t') : presElem E X t = presElem E X t' := by
  unfold presElem
  congr 2
  exact CategoryTheory.Quotient.sound (homRel (fullEqns E X)) (fun s' x => by
    cases x with
    | zero => exact h
    | succ v => cases v)


theorem presElem_prov {s : S.Srt} {t t' : Term (S.withConsts X.ctx) [] s}
    (h : presElem E X t = presElem E X t') : Provable (fullEqns E X) t t' := by
  unfold presElem at h
  have h1 := (SchemaPres.envEquiv (car := (presModel E X).obj.car) s).injective h
  set I := (FE E).objObjPreimageIso (quotAlg E X)
  set c := (Quotient.functor (homRel E)).obj ⟨[s]⟩
  have e1 : I.inv.hom.app c ≫ I.hom.hom.app c = 𝟙 _ := by
    have := congrArg (fun m => m.hom.app c) I.inv_hom_id
    simpa using this
  have key := fun a => ConcreteCategory.congr_hom e1 a
  have h2 := (key _).symm.trans ((congrArg _ h1).trans (key _))
  have h3 := (CategoryTheory.Quotient.functor_map_eq_iff (homRel (fullEqns E X)) _ _).1 h2
  exact h3 Var.zero
end PresCongr

end AlgDB.Syntax

namespace AlgDB.Syntax
open CategoryTheory AlgPresentation TypeSide TypeSide.Arith

theorem eval_embS_T {S : Signature.{0}} {ES : Set (Equation S)} {Mt : InterpE ES} {P : SchemaPres S}
    (T : P.TableData ES Mt) {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) (ρ : Env T.interp.car (Γ.map Sum.inr)) :
    (embS P.prof.sig t).eval T.interp ρ = t.eval Mt.obj (fun _ y => ρ (Var.map Sum.inr y)) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    show Mt.obj.op f _ = Mt.obj.op f _
    congr 1; funext s y
    exact (congrArg (Term.eval T.interp ρ) (ofMap_map_var (T := P.prof.sig.tilde) Sum.inr
      (S.dom f) (fun _ y => embS P.prof.sig (args y)) y)).trans (ih y)


theorem provable_toConst {Γ : Ctx TypeSig} {s : TSort} {t t' : Term TypeSig Γ s}
    {ES : Set (Equation TypeSig)} {F : Set (Equation (TypeSig.withConsts Γ))}
    (hF : ∀ e ∈ ES, e.inclC Γ ∈ F) (h : Provable ES t t') : Provable F t.toConst t'.toConst := by
  refine (congrArg₂ (fun a b => Provable F a b) (Term.toConst_eq t) (Term.toConst_eq t')).mpr ?_
  exact Provable.subst (Provable.inclC Γ hF h) _

end AlgDB.Syntax


namespace AlgDB.Syntax
open CategoryTheory Opposite
namespace SchemaPres
variable {S : Signature.{0}} {ES : Set (Equation S)} {Mt : InterpE ES} {P : SchemaPres S}
  (T : P.TableData ES Mt) (h : T.interp.Sat (P.Etot ES))

noncomputable def Rff : (P.R6_7_restr ES).FullyFaithful :=
  haveI := P.R6_7_faithful ES
  haveI := P.R6_7_full ES
  Functor.FullyFaithful.ofFullyFaithful _

noncomputable def iJ : T.toInstance h ≅ (P.R6_7_restr ES).obj (T.alg h) := ObjectProperty.isoMk _ (T.iso h)

variable (X : AlgPresentation P.sig)

noncomputable def gHom (f : P.instSem ES X ⟶ T.toInstance h) :
    AlgPresentation.quotAlg (P.Etot ES) X ⟶ T.alg h :=
  (Rff (ES := ES) (P := P)).preimage (show (P.R6_7_restr ES).obj (AlgPresentation.quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (T.alg h) from f ≫ (iJ T h).hom)

theorem gHom_app (f : P.instSem ES X ⟶ T.toInstance h) (c : (P.schema ES).Collage)
    (x : (P.instSem ES X).obj.obj c) :
    (T.iso h).hom.app c (f.hom.app c x) = (gHom T h X f).hom.app (P.collageIncl ES |>.obj c) x := by
  have := (Rff (ES := ES) (P := P)).map_preimage (show (P.R6_7_restr ES).obj (AlgPresentation.quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (T.alg h) from f ≫ (iJ T h).hom)
  have h2 := ConcreteCategory.congr_hom ((congrArg (fun m : (P.R6_7_restr ES).obj (AlgPresentation.quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (T.alg h) => m.hom.app c) this)) x
  exact h2.symm


open AlgPresentation in
/-- The point `f(gen)` of a transform out of a presented instance. -/
noncomputable def ptOf (f : P.instSem ES X ⟶ T.toInstance h) : (T.alg h).obj.obj (genObj (P.Etot ES) X) :=
  (gHom T h X f).hom.app (genObj (P.Etot ES) X) (gen (P.Etot ES) X)

open AlgPresentation in
theorem alg_mem_solSet (g : quotAlg (P.Etot ES) X ⟶ T.alg h) :
    g.hom.app (genObj (P.Etot ES) X) (gen (P.Etot ES) X) ∈ X.solSet (P.Etot ES) (T.alg h) := by
  intro e he
  have h0 := gen_mem_solSet (P.Etot ES) X e he
  have n1 := ConcreteCategory.congr_hom (g.hom.naturality (X.eqnHoms (P.Etot ES) e he).1) (gen (P.Etot ES) X)
  have n2 := ConcreteCategory.congr_hom (g.hom.naturality (X.eqnHoms (P.Etot ES) e he).2) (gen (P.Etot ES) X)
  refine Eq.trans n1.symm (Eq.trans (congrArg (ConcreteCategory.hom (g.hom.app _)) h0) n2)

open AlgPresentation in
theorem ptOf_mem (f : P.instSem ES X ⟶ T.toInstance h) : ptOf T h X f ∈ X.solSet (P.Etot ES) (T.alg h) :=
  alg_mem_solSet T h X _

open AlgPresentation in
theorem ptOf_inj : Function.Injective (ptOf T h X) := by
  intro f1 f2 e
  have u := universal (E := P.Etot ES) (P := X) (T.alg h) _ (ptOf_mem T h X f1)
  have e1 : gHom T h X f1 = gHom T h X f2 := by
    obtain ⟨g0, -, hu⟩ := u
    exact (hu _ rfl).trans (hu _ e.symm).symm
  have e2 : f1 ≫ (iJ T h).hom = f2 ≫ (iJ T h).hom := by
    have a1 := (Rff (ES := ES) (P := P)).map_preimage (show (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (T.alg h) from f1 ≫ (iJ T h).hom)
    have a2 := (Rff (ES := ES) (P := P)).map_preimage (show (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (T.alg h) from f2 ≫ (iJ T h).hom)
    exact a1.symm.trans ((congrArg _ e1).trans a2)
  exact (cancel_mono _).1 e2

open AlgPresentation in
theorem ptOf_surj (a : (T.alg h).obj.obj (genObj (P.Etot ES) X)) (ha : a ∈ X.solSet (P.Etot ES) (T.alg h)) :
    ∃ f, ptOf T h X f = a := by
  let g := toAlgHom (T.alg h) a ha
  let f : P.instSem ES X ⟶ T.toInstance h :=
    (show (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (T.alg h) from (P.R6_7_restr ES).map g) ≫ (iJ T h).inv
  have hg : gHom T h X f = g := by
    unfold gHom
    refine (Rff (ES := ES) (P := P)).map_injective ?_
    rw [(Rff (ES := ES) (P := P)).map_preimage]
    exact ((Category.assoc _ _ _).trans (by rw [Iso.inv_hom_id, Category.comp_id]))
  refine ⟨f, ?_⟩
  unfold ptOf
  rw [hg]
  exact toA_gen (T.alg h) a ha

end SchemaPres
end AlgDB.Syntax

namespace AlgDB.Syntax
open CategoryTheory Opposite
namespace SchemaPres
variable {S : Signature.{0}} {ES : Set (Equation S)} {Mt : InterpE ES} {P : SchemaPres S}
  (T : P.TableData ES Mt) (h : T.interp.Sat (P.Etot ES)) (X : AlgPresentation P.sig)

/-- generic generator element (same as the paper's `genElem`). -/
noncomputable def genElemG {s : P.sig.Srt} (y : Var X.ctx s) :
    (P.instSem ES X).obj.obj (P.sortObj ES s) :=
  Eq.mpr (congrArg (AlgPresentation.quotAlg (P.Etot ES) X).obj.obj (P.collageObj_sortObj_aux ES s))
    ((AlgPresentation.quotAlg (P.Etot ES) X).obj.map
      ((Quotient.functor (homRel (P.Etot ES))).map (AlgPresentation.singleTo (.var y)))
      (AlgPresentation.gen (P.Etot ES) X))

open AlgPresentation in
/-- the point as an environment -/
noncomputable def ptEnv (f : P.instSem ES X ⟶ T.toInstance h) : Env T.interp.car X.ctx :=
  ptOf T h X f

open AlgPresentation in
theorem mem_solSet_iff (a : (T.alg h).obj.obj (genObj (P.Etot ES) X)) :
    a ∈ X.solSet (P.Etot ES) (T.alg h) ↔
    ∀ e (he : e ∈ X.eqns),
      (cast (congrArg (fun Δ => Term P.sig Δ e.srt) (X.inCtx e he)) e.lhs).eval T.interp (a : Env T.interp.car X.ctx) =
      (cast (congrArg (fun Δ => Term P.sig Δ e.srt) (X.inCtx e he)) e.rhs).eval T.interp (a : Env T.interp.car X.ctx) := by
  constructor
  · intro H e he
    have := H e he
    exact congrArg (fun r => r Var.zero)
      ((FE_obj_map (P.Etot ES) ⟨T.interp, h⟩ _ a).symm.trans (this.trans (FE_obj_map (P.Etot ES) ⟨T.interp, h⟩ _ a)))
  · intro H e he
    refine (FE_obj_map (P.Etot ES) ⟨T.interp, h⟩ _ a).trans (Eq.trans ?_ (FE_obj_map (P.Etot ES) ⟨T.interp, h⟩ _ a).symm)
    funext s x
    cases x with
    | zero => exact H e he
    | succ v => cases v

open AlgPresentation in
theorem compat (f : P.instSem ES X ⟶ T.toInstance h) (s : P.sig.Srt) (y : Var X.ctx s) :
    T.sortEquiv h s (f.hom.app _ (genElemG X y)) = ptEnv T h X f y := by
  let σ := (Quotient.functor (homRel (P.Etot ES))).map (singleTo (.var y) : (⟨X.ctx⟩ : Cxt P.sig) ⟶ ⟨[s]⟩)
  have n : (gHom T h X f).hom.app _ ((quotAlg (P.Etot ES) X).obj.map σ (gen (P.Etot ES) X)) =
      (T.alg h).obj.map σ (ptOf T h X f) :=
    ConcreteCategory.congr_hom ((gHom T h X f).hom.naturality σ) (gen (P.Etot ES) X)
  have n2 := n.trans (FE_obj_map (P.Etot ES) ⟨T.interp, h⟩ _ _)
  have e1 := gHom_app T h X f (P.sortObj ES s) (genElemG X y)
  cases s <;>
  exact (congrArg (envEquiv (car := T.interp.car) _) (e1.trans n2)).trans rfl

open AlgPresentation in
theorem instHom_inj : Function.Injective (ptEnv T h X) := fun f g e => ptOf_inj T h X e

open AlgPresentation in
theorem instHom_range (ρ : Env T.interp.car X.ctx) :
    (∃ f : P.instSem ES X ⟶ T.toInstance h, ptEnv T h X f = ρ) ↔
    ∀ e (he : e ∈ X.eqns),
      (cast (congrArg (fun Δ => Term P.sig Δ e.srt) (X.inCtx e he)) e.lhs).eval T.interp ρ =
      (cast (congrArg (fun Δ => Term P.sig Δ e.srt) (X.inCtx e he)) e.rhs).eval T.interp ρ := by
  constructor
  · rintro ⟨f, rfl⟩
    exact (mem_solSet_iff T h X (ptOf T h X f)).1 (ptOf_mem T h X f)
  · intro H
    obtain ⟨f, hf⟩ := ptOf_surj T h X ρ ((mem_solSet_iff T h X ρ).2 H)
    exact ⟨f, hf⟩

end SchemaPres
end AlgDB.Syntax

namespace AlgDB.Syntax
open CategoryTheory Opposite
namespace SchemaPres
variable {S : Signature.{0}} {ES : Set (Equation S)} {P : SchemaPres S} (X X2 : AlgPresentation P.sig)
open AlgPresentation

/-- (generic) a transform between presented instances, as an algebra map. -/
noncomputable def gHomP (f : P.instSem ES X ⟶ P.instSem ES X2) :
    quotAlg (P.Etot ES) X ⟶ quotAlg (P.Etot ES) X2 :=
  (Rff (ES := ES) (P := P)).preimage
    (show (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X2) from f)

theorem gHomP_app (f : P.instSem ES X ⟶ P.instSem ES X2) (c : (P.schema ES).Collage)
    (x : (P.instSem ES X).obj.obj c) :
    (gHomP X X2 f).hom.app (P.collageIncl ES |>.obj c) x = f.hom.app c x := by
  have := (Rff (ES := ES) (P := P)).map_preimage
    (show (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X2) from f)
  exact ConcreteCategory.congr_hom ((congrArg (fun m : (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X2) => m.hom.app c) this)) x

noncomputable def ptOfP (f : P.instSem ES X ⟶ P.instSem ES X2) :
    (quotAlg (P.Etot ES) X2).obj.obj (genObj (P.Etot ES) X) :=
  (gHomP X X2 f).hom.app (genObj (P.Etot ES) X) (gen (P.Etot ES) X)

theorem alg_mem_solSet' (B : Alg (CxtE (P.Etot ES))) (g : quotAlg (P.Etot ES) X ⟶ B) :
    g.hom.app (genObj (P.Etot ES) X) (gen (P.Etot ES) X) ∈ X.solSet (P.Etot ES) B := by
  intro e he
  have h0 := gen_mem_solSet (P.Etot ES) X e he
  have n1 := ConcreteCategory.congr_hom (g.hom.naturality (X.eqnHoms (P.Etot ES) e he).1) (gen (P.Etot ES) X)
  have n2 := ConcreteCategory.congr_hom (g.hom.naturality (X.eqnHoms (P.Etot ES) e he).2) (gen (P.Etot ES) X)
  refine Eq.trans n1.symm (Eq.trans (congrArg (ConcreteCategory.hom (g.hom.app _)) h0) n2)

theorem ptOfP_mem (f : P.instSem ES X ⟶ P.instSem ES X2) :
    ptOfP X X2 f ∈ X.solSet (P.Etot ES) (quotAlg (P.Etot ES) X2) :=
  alg_mem_solSet' X _ _

theorem ptOfP_inj : Function.Injective (ptOfP (ES := ES) (P := P) X X2) := by
  intro f1 f2 e
  have u := universal (E := P.Etot ES) (P := X) (quotAlg (P.Etot ES) X2) _ (ptOfP_mem X X2 f1)
  have e1 : gHomP X X2 f1 = gHomP X X2 f2 := by
    obtain ⟨g0, -, hu⟩ := u
    exact (hu _ rfl).trans (hu _ e.symm).symm
  have a1 := (Rff (ES := ES) (P := P)).map_preimage
    (show (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X2) from f1)
  have a2 := (Rff (ES := ES) (P := P)).map_preimage
    (show (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X2) from f2)
  exact a1.symm.trans ((congrArg _ e1).trans a2)

theorem ptOfP_surj (a : (quotAlg (P.Etot ES) X2).obj.obj (genObj (P.Etot ES) X))
    (ha : a ∈ X.solSet (P.Etot ES) (quotAlg (P.Etot ES) X2)) :
    ∃ f : P.instSem ES X ⟶ P.instSem ES X2, ptOfP X X2 f = a := by
  let g := toAlgHom (quotAlg (P.Etot ES) X2) a ha
  let f : P.instSem ES X ⟶ P.instSem ES X2 :=
    show (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X) ⟶ (P.R6_7_restr ES).obj (quotAlg (P.Etot ES) X2) from
      (P.R6_7_restr ES).map g
  have hg : gHomP X X2 f = g := by
    unfold gHomP
    exact (Rff (ES := ES) (P := P)).preimage_map g
  refine ⟨f, ?_⟩
  unfold ptOfP
  rw [hg]
  exact toA_gen (quotAlg (P.Etot ES) X2) a ha

end SchemaPres
end AlgDB.Syntax



/-! ## Example 6.3 (Fig. 4): the instance `J` -/

namespace AlgDB.Paper.E6_17_paper

open AlgDB.Syntax AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith AlgDB.Syntax.E58 SchemaPres
open CategoryTheory

/-- The corrected typeside of Fig. 2 (erratum: Fig. 2 literally is inconsistent,
`TypeSide.TypeEqs_inconsistent`, `⊤ ≈ ⊥`; see `TypeEqs_strict_paper`). -/
abbrev ES : Set (Equation TypeSig) := TypeSide.TypeEqs_strict_paper

/-- The word of a string over the 52 letters (`'a'..'z'`, `'A'..'Z'`). -/
def word (s : String) : List (Fin 52) :=
  s.toList.map fun c =>
    ⟨(if c.isLower then c.toNat - 97 else c.toNat - 65 + 26) % 52, Nat.mod_lt _ (by decide)⟩

/-- `J_t = κ[x : Int]/(150 ≤ x = ⊤)` (Example 6.3), as a presentation over `TypeSig`. -/
def Jpres : AlgPresentation TypeSig where
  ctx := [TSort.int]
  eqns := {⟨[TSort.int], TSort.bool, le (num 150) (.var .zero), top⟩}
  inCtx := by
    rintro e rfl
    exact Equation.inCtx_mk _ _

/-- The model of `ES` presenting `J_t`. -/
noncomputable abbrev Mt58 : InterpE ES := presModel ES Jpres

/-- Hypatia's unknown salary, the labelled null `x`. -/
noncomputable def xnull : Mt58.obj.car TSort.int :=
  presElem ES Jpres (Term.toConst (S := TypeSig) (Γ := Jpres.ctx) (.var .zero))

/-- The constant `n` of `J_t`. -/
noncomputable def numC (n : ℤ) : Mt58.obj.car TSort.int :=
  presElem ES Jpres (Term.inclC Jpres.ctx (num n))

/-- The string constant `s` of `J_t`. -/
noncomputable def strC (s : String) : Mt58.obj.car TSort.str :=
  presElem ES Jpres (Term.inclC Jpres.ctx (strT (word s)))

/-- Fig. 4 as table data over `J_t`: columns `wrk, mgr, sec, last, name, sal`. -/
noncomputable def J58data : (AlgDB.Syntax.E58).TableData ES Mt58 where
  ent := fun a => match a with | Ent58.emp => Fin 7 | Ent58.dept => Fin 3
  edge := fun {a b} e => match a, b, e with
    | _, _, Edge58.mgr => fun x => (AlgDB.Tests.Ex.jmgr x)
    | _, _, Edge58.wrk => fun x => (AlgDB.Tests.Ex.jwrk x)
    | _, _, Edge58.sec => fun x => (AlgDB.Tests.Ex.jsec x)
  att := fun α => match α with
    | Att58.sal => fun i => (![numC 250, numC 200, numC 300, numC 400, numC 100, numC 150, xnull] i)
    | Att58.last => fun i =>
        (![strC "Gauss", strC "Noether", strC "Einstein", strC "Turing", strC "Newton",
          strC "Euclid", strC "Hypatia"] i)
    | Att58.name => fun i => (![strC "HR", strC "Admin", strC "IT"] i)


/-- The environment of two values. -/
def env2 {car : TypeSig.Srt → Type} {a b : TypeSig.Srt} (x : car a) (y : car b) : Env car [a, b] :=
  fun _ v => match v with
    | .zero => x
    | .succ .zero => y

theorem row_le (t u : GroundTerm (TypeSig.withConsts Jpres.ctx) TSort.int)
    (x y : Mt58.obj.car TSort.int) (hx : x = presElem ES Jpres t) (hy : y = presElem ES Jpres u)
    (h : presElem ES Jpres
      (Term.app (S := TypeSig.withConsts Jpres.ctx) (.inl TSym.le) (Term.args2 t u)) =
      presElem ES Jpres (Term.inclC Jpres.ctx (top : Term TypeSig [] TSort.bool))) :
    Mt58.obj.op TSym.le (env2 x y) = Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
  subst hx hy
  have h1 : Mt58.obj.op TSym.le (env2 (presElem ES Jpres t) (presElem ES Jpres u)) =
      presElem ES Jpres (Term.app (S := TypeSig.withConsts Jpres.ctx) (.inl TSym.le) (Term.args2 t u)) := by
    rw [← op_presElem ES Jpres TSym.le (Term.args2 t u)]
    congr 1
    funext s v; cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v
  have h2 : Mt58.obj.op TSym.top (fun _ v => nomatch v) =
      presElem ES Jpres (Term.inclC Jpres.ctx (top : Term TypeSig [] TSort.bool)) := by
    have h2' := op_presElem ES Jpres TSym.top (fun _ v => nomatch v)
    refine (congrArg (Mt58.obj.op TSym.top) (funext fun s => funext fun v => nomatch v)).trans (h2'.trans ?_)
    congr 2
    funext s v; cases v
  rw [h1, h2]
  exact h

theorem inclC_le {Γ : Ctx TypeSig} (x y : Term TypeSig [] TSort.int) :
    Term.inclC Γ (le x y) = Term.app (S := TypeSig.withConsts Γ) (.inl TSym.le)
      (Term.args2 (Term.inclC Γ x) (Term.inclC Γ y)) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v

theorem row_num (a b : ℤ) (h : a ≤ b) :
    Mt58.obj.op TSym.le (env2 (numC a) (numC b)) = Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
  refine row_le _ _ _ _ rfl rfl ?_
  have := Provable.inclC (E := ES) Jpres.ctx (F := AlgPresentation.fullEqns ES Jpres)
    (fun e he => Or.inl ⟨e, he, rfl⟩) (le_num_top (ES := ES) (Γ := []) Set.Subset.rfl h)
  rw [inclC_le] at this
  exact presElem_congr ES Jpres this

theorem row_xx :
    Mt58.obj.op TSym.le (env2 xnull xnull) = Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
  refine row_le _ _ _ _ rfl rfl ?_
  have := provable_toConst (F := AlgPresentation.fullEqns ES Jpres) (Γ := Jpres.ctx)
    (fun e he => Or.inl ⟨e, he, rfl⟩) (le_refl' (ES := ES) (Γ := Jpres.ctx) Set.Subset.rfl (Term.var Var.zero))
  rw [toConst_le, toConst_top] at this
  exact presElem_congr ES Jpres this

theorem aux150 :
    presElem ES Jpres (s := TSort.bool)
      (Term.app (S := TypeSig.withConsts Jpres.ctx) (.inl TSym.le)
        (Term.args2 (Term.inclC Jpres.ctx (num 150))
          (Term.toConst (S := TypeSig) (Γ := Jpres.ctx) (.var .zero)))) =
    presElem ES Jpres (s := TSort.bool) (Term.inclC Jpres.ctx top) := by
  have hax : Provable (AlgPresentation.fullEqns ES Jpres)
      (Term.toConst (S := TypeSig) (Γ := Jpres.ctx) (le (num 150) (.var .zero)))
      (Term.toConst (S := TypeSig) (Γ := Jpres.ctx) top) :=
    Provable.ax (Equation.toConst (Γ := Jpres.ctx) (⟨[TSort.int], TSort.bool, le (num 150) (.var .zero), top⟩ : Equation TypeSig) rfl)
      (Or.inr ⟨⟨[TSort.int], TSort.bool, le (num 150) (.var .zero), top⟩, rfl, rfl, rfl⟩)
  rw [toConst_le, toConst_num, toConst_top] at hax
  exact presElem_congr ES Jpres hax


theorem row_150x :
    Mt58.obj.op TSym.le (env2 (numC 150) xnull) = Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
  refine row_le _ _ _ _ rfl rfl ?_
  exact aux150


/-- The Fig. 4 data satisfies `E_e ∪ E_Σ ∪ E_o` (path equations, typeside `ES`, and
`x.sal ≤ x.mgr.sal = ⊤`, using `150 ≤ x = ⊤`). Over the corrected typeside. -/
theorem J58_sat : J58data.interp.Sat ((AlgDB.Syntax.E58).Etot ES) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he) ρ
  · rcases he0 with rfl | rfl | rfl
    · show AlgDB.Tests.Ex.jmgr (AlgDB.Tests.Ex.jmgr (ρ Var.zero)) = AlgDB.Tests.Ex.jmgr (ρ Var.zero)
      exact (by decide : ∀ i : Fin 7, AlgDB.Tests.Ex.jmgr (AlgDB.Tests.Ex.jmgr i) = AlgDB.Tests.Ex.jmgr i) _
    · show AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jmgr (ρ Var.zero)) = AlgDB.Tests.Ex.jwrk (ρ Var.zero)
      exact (by decide : ∀ i : Fin 7, AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jmgr i) = AlgDB.Tests.Ex.jwrk i) _
    · show AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jsec (ρ Var.zero)) = ρ Var.zero
      exact (by decide : ∀ i : Fin 3, AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jsec i) = i) _
  · show (e0.lhs.translateV _).eval J58data.interp ρ = (e0.rhs.translateV _).eval J58data.interp ρ
    refine (congrArg (Term.eval J58data.interp ρ) (translateV_inclSig _ e0.lhs)).trans
      (Eq.trans ?_ (congrArg (Term.eval J58data.interp ρ) (translateV_inclSig _ e0.rhs)).symm)
    exact (eval_embS_T J58data e0.lhs ρ).trans ((Mt58.property e0 he0 _).trans (eval_embS_T J58data e0.rhs ρ).symm)
  · rcases he with rfl
    have key : ∀ i : Fin 7, Mt58.obj.op TSym.le
        (env2 (J58data.att Att58.sal i) (J58data.att Att58.sal (AlgDB.Tests.Ex.jmgr i))) =
        Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
      intro i
      fin_cases i
      · exact row_num 250 250 (by norm_num)
      · exact row_num 200 400 (by norm_num)
      · exact row_num 300 300 (by norm_num)
      · exact row_num 400 400 (by norm_num)
      · exact row_num 100 250 (by norm_num)
      · exact row_150x
      · exact row_xx
    show Mt58.obj.op TSym.le _ = Mt58.obj.op TSym.top _
    refine Eq.trans (congrArg _ ?_) (Eq.trans (key (ρ Var.zero)) (congrArg _ ?_))
    · funext s v; cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v
    · funext s v; cases v

/-- **Example 6.3**: the instance `J` of Fig. 4, over the corrected typeside `ES`. -/
noncomputable def J58 : Instance ((AlgDB.Syntax.E58).schema ES) := J58data.toInstance J58_sat

/-- `J(Emp) ≃ Fin 7`. -/
noncomputable def J58_emp : J58.obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.emp)) ≃ Fin 7 :=
  J58data.sortEquiv J58_sat (.inl Ent58.emp)

/-- `J(Dept) ≃ Fin 3`. -/
noncomputable def J58_dept : J58.obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.dept)) ≃ Fin 3 :=
  J58data.sortEquiv J58_sat (.inl Ent58.dept)

/-- The type side of `J` is the presented algebra `J_t = κ[x : Int]/(150 ≤ x = ⊤)`. -/
theorem J58_typeAlg : Nonempty (((FE ES).obj Mt58) ≅ AlgPresentation.quotAlg ES Jpres) :=
  ⟨(FE ES).objObjPreimageIso (AlgPresentation.quotAlg ES Jpres)⟩

theorem J58_typePart :
    Nonempty ((AlgDB.Syntax.E58).ιTy ES ⋙ (J58data.alg J58_sat).obj ≅ ((FE ES).obj Mt58).obj) :=
  J58data.type_part J58_sat

/-- The table columns of Fig. 4 are the twin's `jwrk, jmgr, jsec` (`AlgDB.Tests.Ex`). -/
theorem J58_cols_twin :
    J58data.edge (a := Ent58.emp) (b := Ent58.dept) Edge58.wrk = AlgDB.Tests.Ex.jwrk ∧
    J58data.edge (a := Ent58.emp) (b := Ent58.emp) Edge58.mgr = AlgDB.Tests.Ex.jmgr ∧
    J58data.edge (a := Ent58.dept) (b := Ent58.emp) Edge58.sec = AlgDB.Tests.Ex.jsec :=
  ⟨rfl, rfl, rfl⟩

/-- `(150 ≤ x) = ⊤` holds in `J(Bool)` (it is the presenting equation of `J_t`). -/
theorem J58_150_le_x :
    presElem ES Jpres (s := TSort.bool)
      (Term.app (S := TypeSig.withConsts Jpres.ctx) (.inl TSym.le)
        (Term.args2 (Term.inclC Jpres.ctx (num 150))
          (Term.toConst (S := TypeSig) (Γ := Jpres.ctx) (.var .zero)))) =
    presElem ES Jpres (s := TSort.bool) (Term.inclC Jpres.ctx top) := by
  have hax : Provable (AlgPresentation.fullEqns ES Jpres)
      (Term.toConst (S := TypeSig) (Γ := Jpres.ctx) (le (num 150) (.var .zero)))
      (Term.toConst (S := TypeSig) (Γ := Jpres.ctx) top) :=
    Provable.ax (Equation.toConst (Γ := Jpres.ctx) (⟨[TSort.int], TSort.bool, le (num 150) (.var .zero), top⟩ : Equation TypeSig) rfl)
      (Or.inr ⟨⟨[TSort.int], TSort.bool, le (num 150) (.var .zero), top⟩, rfl, rfl, rfl⟩)
  rw [toConst_le, toConst_num, toConst_top] at hax
  exact presElem_congr ES Jpres hax


theorem eval_closed_gen {Γ : Ctx TypeSig} (g : CtxHom (S := TypeSig.withConsts Jpres.ctx) [] Γ)
    (ρ : Env Mt58.obj.car Γ) (hρ : ∀ (s : TypeSig.Srt) (y : Var Γ s), ρ y = presElem ES Jpres (g y))
    {s : TypeSig.Srt} (t : Term TypeSig Γ s) :
    t.eval Mt58.obj ρ = presElem ES Jpres ((Term.inclC Jpres.ctx t).subst (S := TypeSig.withConsts Jpres.ctx) g) := by
  induction t with
  | var x => exact hρ _ x
  | app f a ih =>
    show Mt58.obj.op f _ = _
    refine Eq.trans (congrArg (Mt58.obj.op f) (funext fun s => funext fun y => ih y)) ?_
    exact op_presElem ES Jpres f (fun s y => ((Term.inclC Jpres.ctx (a y)).subst (S := TypeSig.withConsts Jpres.ctx) g))

theorem eval_closed {s : TypeSig.Srt} (t : Term TypeSig [] s) (ρ : Env Mt58.obj.car []) :
    t.eval Mt58.obj ρ = presElem ES Jpres (Term.inclC Jpres.ctx t) := by
  have h := eval_closed_gen (CtxHom.id (S := TypeSig.withConsts Jpres.ctx) []) ρ (fun _ y => nomatch y) t
  exact h.trans (congrArg _ (Term.subst_id _))

/-! ## Soundness model for `J_t` -/

/-- The standard model with the constants `c_x` interpreted by `v`. -/
def MG {Γ : Ctx TypeSig} (v : Env stdInterp.car Γ) : Interp (TypeSig.withConsts Γ) where
  car := stdInterp.car
  op
    | .inl f, ρ => stdInterp.op f ρ
    | .inr ⟨s, x⟩, _ => v x

theorem eval_MG_inclC {Γ : Ctx TypeSig} (v : Env stdInterp.car Γ) {Δ : Ctx TypeSig} {s : TypeSig.Srt}
    (t : Term TypeSig Δ s) (ρ : Env stdInterp.car Δ) :
    (Term.inclC Γ t).eval (MG v) ρ = t.eval stdInterp ρ := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show stdInterp.op f _ = stdInterp.op f _
    congr 1; funext s y; exact ih y

theorem eval_MG_toConst {Γ : Ctx TypeSig} (v : Env stdInterp.car Γ) {s : TypeSig.Srt} (t : Term TypeSig Γ s)
    (ρ : Env stdInterp.car []) :
    (Term.toConst t).eval (MG v) ρ = t.eval stdInterp v := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show stdInterp.op f _ = stdInterp.op f _
    congr 1; funext s y; exact ih y

/-- `x ↦ N`. -/
def vN (N : ℤ) : Env stdInterp.car Jpres.ctx := fun _ x => match x with | .zero => (N : ℤ)

abbrev MN (N : ℤ) := MG (vN N)

theorem MN_sat (N : ℤ) (hN : 150 ≤ N) : (MN N).Sat (AlgPresentation.fullEqns ES Jpres) := by
  rintro e (⟨e0, he0, rfl⟩ | ⟨e0, he0, h, rfl⟩) ρ
  · exact (eval_MG_inclC _ e0.lhs ρ).trans
      ((stdInterp_sat_strict_paper e0 he0 ρ).trans (eval_MG_inclC _ e0.rhs ρ).symm)
  · have : e0 = ⟨[TSort.int], TSort.bool, le (num 150) (.var .zero), top⟩ := he0
    subst this
    have key : evB (vN N) (le (num 150) (.var .zero) : Term TypeSig Jpres.ctx TSort.bool) =
        evB (vN N) (top : Term TypeSig Jpres.ctx TSort.bool) := by
      rw [ev_le, eval_num]
      show decide ((150:ℤ) ≤ N) = true
      simpa using hN
    exact (eval_MG_toConst (vN N) _ ρ).trans (key.trans (eval_MG_toConst (vN N) _ ρ).symm)

/-- Soundness of `presElem`-equality in `MN N`. -/
theorem presElem_sound (N : ℤ) (hN : 150 ≤ N) {s : TypeSig.Srt} {t t' : Term (TypeSig.withConsts Jpres.ctx) [] s}
    (h : presElem ES Jpres t = presElem ES Jpres t') (ρ : Env (MN N).car []) :
    t.eval (MN N) ρ = t'.eval (MN N) ρ :=
  Interp.eval_eq_of_provable (MN_sat N hN) (presElem_prov ES Jpres h) ρ

/-! ## Examples 6.16 and 6.18: the presented instances `I` and `I'` -/

abbrev P58 : SchemaPres TypeSig := AlgDB.Syntax.E58

/-- Generators of `I`: `e : Emp, d : Dept`. -/
def GamI : Ctx P58.sig := [.inl Ent58.emp, .inl Ent58.dept]
/-- Generator of `I'`: `e' : Emp`. -/
def GamI' : Ctx P58.sig := [.inl Ent58.emp]

private abbrev fkT {Γ : Ctx P58.sig} {a b : Ent58} (e : a ⟶ b) (t : Term P58.sig Γ (.inl a)) :
    Term P58.sig Γ (.inl b) :=
  Term.app (S := P58.sig) (.inl ⟨a, b, e⟩) (Term.args1 t)

private abbrev attT {Γ : Ctx P58.sig} (α : Att58) (t : Term P58.sig Γ (.inl (P58.prof.sig.src α))) :
    Term P58.sig Γ (.inr (P58.prof.sig.tgt α)) :=
  Term.app (S := P58.sig) (.inr (.inl α)) (Term.args1 t)

/-- The string constant `Admin : Str` as a `Ξ̃`-term (the paper's `'Admin'`). -/
def adminT {Γ : Ctx P58.sig} : Term P58.sig Γ (.inr TSort.str) :=
  Term.subst (S := P58.sig) (Γ := Γ)
    (embS P58.prof.sig (strT (Γ := []) (word "Admin")))
    (by intro s x; cases x)

theorem adminT_eval (ρ : Env J58data.interp.car GamI) : (adminT (Γ := GamI)).eval J58data.interp ρ = strC "Admin" := by
  unfold adminT
  refine (Term.eval_subst J58data.interp _ _ ρ).trans ?_
  refine (eval_embS_T J58data (strT (Γ := []) (word "Admin")) _).trans ?_
  exact eval_closed _ _

/-- `⊤ : Bool` as a `Ξ̃`-term. -/
def topT {Γ : Ctx P58.sig} : Term P58.sig Γ (.inr TSort.bool) :=
  Term.app (S := P58.sig) (.inr (.inr TSym.top)) Term.args0

/-- `a ≤ b` as a `Ξ̃`-term. -/
def leT {Γ : Ctx P58.sig} (a b : Term P58.sig Γ (.inr TSort.int)) : Term P58.sig Γ (.inr TSort.bool) :=
  Term.app (S := P58.sig) (.inr (.inr TSym.le)) (Term.args2 a b)

/-- Equations (28): `e.wrk.name = Admin`, `(e.sal ≤ d.sec.sal) = ⊤`. -/
def EI : Set (Equation P58.sig) :=
  {⟨GamI, .inr TSort.str, attT Att58.name (fkT Edge58.wrk (.var .zero)), adminT⟩,
   ⟨GamI, .inr TSort.bool,
    leT (attT Att58.sal (.var .zero)) (attT Att58.sal (fkT Edge58.sec (.var (.succ .zero)))), topT⟩}

/-- Equations of `I'` (Example 6.18): `e'.wrk.name = Admin`, `(e'.sal ≤ e'.wrk.sec.sal) = ⊤`. -/
def EI' : Set (Equation P58.sig) :=
  {⟨GamI', .inr TSort.str, attT Att58.name (fkT Edge58.wrk (.var .zero)), adminT⟩,
   ⟨GamI', .inr TSort.bool,
    leT (attT Att58.sal (.var .zero)) (attT Att58.sal (fkT Edge58.sec (fkT Edge58.wrk (.var .zero)))), topT⟩}

/-- The presentation `(Γ_I, E_I)` of Example 6.16. -/
def presI : AlgPresentation P58.sig where
  ctx := GamI
  eqns := EI
  inCtx := by rintro e (rfl | rfl) <;> exact Equation.inCtx_mk _ _

/-- The presentation `(Γ_I', E_I')` of Example 6.18. -/
def presI' : AlgPresentation P58.sig where
  ctx := GamI'
  eqns := EI'
  inCtx := by rintro e (rfl | rfl) <;> exact Equation.inCtx_mk _ _

/-- **Example 6.16**: the presented instance `I` of Fig. 5 (over the corrected typeside `ES`). -/
noncomputable def I58 : Instance (P58.schema ES) := P58.instSem ES presI

/-- **Example 6.18**: the presented instance `I'`. -/
noncomputable def I'58 : Instance (P58.schema ES) := P58.instSem ES presI'

/-- The generator `y : s` of a presented instance, as an element of `X(s)`. -/
noncomputable def genElem (X : AlgPresentation P58.sig) {s : P58.sig.Srt} (y : Var X.ctx s) :
    (P58.instSem ES X).obj.obj (P58.sortObj ES s) :=
  Eq.mpr (congrArg (AlgPresentation.quotAlg (P58.Etot ES) X).obj.obj (P58.collageObj_sortObj_aux ES s))
    ((AlgPresentation.quotAlg (P58.Etot ES) X).obj.map
      ((Quotient.functor (homRel (P58.Etot ES))).map (AlgPresentation.singleTo (.var y)))
      (AlgPresentation.gen (P58.Etot ES) X))

/-- Evaluating a transform `I → J` at the generators `(e, d)`, as an element of `Fin 7 × Fin 3`. -/
noncomputable def evalGen (f : I58 ⟶ J58) : Fin 7 × Fin 3 :=
  (J58_emp (f.hom.app _ (genElem presI (s := .inl Ent58.emp) .zero)),
   J58_dept (f.hom.app _ (genElem presI (s := .inl Ent58.dept) (.succ .zero))))

/-! ## Classification of transforms `I → J` (Example 6.17) -/

/-- The salary column as ground terms over `Σ + Γ`. -/
def salT : Fin 7 → Term (TypeSig.withConsts Jpres.ctx) [] TSort.int
  | 0 => Term.inclC Jpres.ctx (num 250)
  | 1 => Term.inclC Jpres.ctx (num 200)
  | 2 => Term.inclC Jpres.ctx (num 300)
  | 3 => Term.inclC Jpres.ctx (num 400)
  | 4 => Term.inclC Jpres.ctx (num 100)
  | 5 => Term.inclC Jpres.ctx (num 150)
  | 6 => Term.toConst (S := TypeSig) (Γ := Jpres.ctx) (.var .zero)

/-- The salary column evaluated at `x = 301`. -/
def salN : Fin 7 → ℤ := ![250, 200, 300, 400, 100, 150, 301]

theorem sal_eq (i : Fin 7) : J58data.att Att58.sal i = presElem ES Jpres (salT i) := by
  fin_cases i <;> rfl

theorem salT_eval (i : Fin 7) (ρ : Env (MN 301).car []) : (salT i).eval (MN 301) ρ = salN i := by
  fin_cases i <;>
  first
  | exact (eval_MG_inclC _ _ ρ).trans (eval_num _ _)
  | rfl

theorem row_le_inv (t u : Term (TypeSig.withConsts Jpres.ctx) [] TSort.int)
    (h : Mt58.obj.op TSym.le (env2 (presElem ES Jpres t) (presElem ES Jpres u)) =
      Mt58.obj.op TSym.top (fun _ v => nomatch v)) :
    presElem ES Jpres
      (Term.app (S := TypeSig.withConsts Jpres.ctx) (.inl TSym.le) (Term.args2 t u)) =
      presElem ES Jpres (Term.inclC Jpres.ctx (top : Term TypeSig [] TSort.bool)) := by
  have h1 : Mt58.obj.op TSym.le (env2 (presElem ES Jpres t) (presElem ES Jpres u)) =
      presElem ES Jpres (Term.app (S := TypeSig.withConsts Jpres.ctx) (.inl TSym.le) (Term.args2 t u)) := by
    rw [← op_presElem ES Jpres TSym.le (Term.args2 t u)]
    congr 1
    funext s v; cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v
  have h2 : Mt58.obj.op TSym.top (fun _ v => nomatch v) =
      presElem ES Jpres (Term.inclC Jpres.ctx (top : Term TypeSig [] TSort.bool)) := by
    have h2' := op_presElem ES Jpres TSym.top (fun _ v => nomatch v)
    refine (congrArg (Mt58.obj.op TSym.top) (funext fun s => funext fun v => nomatch v)).trans (h2'.trans ?_)
    congr 2
    funext s v; cases v
  rw [← h1, ← h2]
  exact h

def ρ00 : Env (MN 301).car [] := fun _ v => nomatch v

theorem sal_le_sound (i j : Fin 7)
    (h : Mt58.obj.op TSym.le (env2 (J58data.att Att58.sal i) (J58data.att Att58.sal j)) =
      Mt58.obj.op TSym.top (fun _ v => nomatch v)) : salN i ≤ salN j := by
  rw [sal_eq, sal_eq] at h
  have h3 := (presElem_sound 301 (by norm_num) (row_le_inv _ _ h) (fun _ v => nomatch v)).trans
    (eval_MG_inclC (vN 301) (top : Term TypeSig [] TSort.bool) (fun _ v => nomatch v))
  have h4 : decide ((show ℤ from (salT i).eval (MN 301) ρ00) ≤ (show ℤ from (salT j).eval (MN 301) ρ00)) = true := h3
  rw [salT_eval, salT_eval] at h4
  simpa using h4

/-- The environment of a pair. -/
def envOf (p : Fin 7 × Fin 3) : Env J58data.interp.car presI.ctx := fun _ v =>
  match v with
  | .zero => p.1
  | .succ .zero => p.2

theorem ptEnv_eq (f : I58 ⟶ J58) : ptEnv J58data J58_sat presI f = envOf (evalGen f) := by
  funext s v
  cases v with
  | zero => exact (compat J58data J58_sat presI f _ .zero).symm
  | succ v => cases v with
    | zero => exact (compat J58data J58_sat presI f _ (.succ .zero)).symm
    | succ v => cases v

theorem eq2_eval (ρ : Env J58data.interp.car GamI) :
    (leT (attT Att58.sal (.var .zero)) (attT Att58.sal (fkT Edge58.sec (.var (.succ .zero)))) :
      Term P58.sig GamI (.inr TSort.bool)).eval J58data.interp ρ =
    Mt58.obj.op TSym.le (env2 (J58data.att Att58.sal (ρ Var.zero : Fin 7))
      (J58data.att Att58.sal (AlgDB.Tests.Ex.jsec (ρ (Var.succ Var.zero) : Fin 3)))) := by
  show Mt58.obj.op TSym.le _ = _
  congr 1
  funext s v; cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v

theorem topT_eval (ρ : Env J58data.interp.car GamI) :
    (topT : Term P58.sig GamI (.inr TSort.bool)).eval J58data.interp ρ =
    Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
  show Mt58.obj.op TSym.top _ = _
  congr 1; funext s v; cases v

theorem name_ne (k : Fin 3) (h : J58data.att Att58.name k = strC "Admin") : k = 1 := by
  have key : ∀ a b : String, String.ofList ((word a).map letterChar) ≠ String.ofList ((word b).map letterChar) →
      strC a = strC b → False := by
    intro a b hab h
    let ρ0 : Env stdInterp.car [] := fun _ v => nomatch v
    have := (eval_MG_inclC (vN 301) (strT (Γ := [])  (word a)) ρ00).symm.trans
      ((presElem_sound 301 (by norm_num) h ρ00).trans
        (eval_MG_inclC (vN 301) (strT (Γ := []) (word b)) ρ00))
    exact hab (by rw [← eval_strT ρ0, ← eval_strT ρ0]; exact this)
  fin_cases k
  · exact (key "HR" "Admin" (by decide +kernel) h).elim
  · rfl
  · exact (key "IT" "Admin" (by decide +kernel) h).elim

theorem exists_of_valid (p : Fin 7 × Fin 3) (h1 : AlgDB.Tests.Ex.jwrk p.1 = 1)
    (h2 : Mt58.obj.op TSym.le (env2 (J58data.att Att58.sal p.1)
      (J58data.att Att58.sal (AlgDB.Tests.Ex.jsec p.2))) = Mt58.obj.op TSym.top (fun _ v => nomatch v)) :
    ∃ f : I58 ⟶ J58, evalGen f = p := by
  obtain ⟨f, hf⟩ := (instHom_range J58data J58_sat presI (envOf p)).2 (by
    intro e he
    rcases he with rfl | rfl
    · refine Eq.trans ?_ (adminT_eval _).symm
      show J58data.att Att58.name (AlgDB.Tests.Ex.jwrk p.1) = _
      rw [h1]; rfl
    · refine (eq2_eval _).trans (Eq.trans ?_ (topT_eval _).symm)
      exact h2)
  refine ⟨f, ?_⟩
  have hf' : envOf (evalGen f) = envOf p := (ptEnv_eq f).symm.trans hf
  exact Prod.ext (congrFun (congrFun hf' (.inl Ent58.emp)) Var.zero)
    (congrFun (congrFun hf' (.inl Ent58.dept)) (Var.succ Var.zero))

theorem valid_of_exists (f : I58 ⟶ J58) :
    AlgDB.Tests.Ex.jwrk (evalGen f).1 = 1 ∧ salN (evalGen f).1 ≤ salN (AlgDB.Tests.Ex.jsec (evalGen f).2) := by
  have H := (instHom_range J58data J58_sat presI (ptEnv J58data J58_sat presI f)).1 ⟨f, rfl⟩
  rw [ptEnv_eq] at H
  have H1 := H ⟨GamI, .inr TSort.str, attT Att58.name (fkT Edge58.wrk (.var .zero)), adminT⟩ (Or.inl rfl)
  have H2 := H ⟨GamI, .inr TSort.bool, leT (attT Att58.sal (.var .zero))
    (attT Att58.sal (fkT Edge58.sec (.var (.succ .zero)))), topT⟩ (Or.inr rfl)
  have H1' : J58data.att Att58.name (AlgDB.Tests.Ex.jwrk (evalGen f).1) = strC "Admin" :=
    H1.trans (adminT_eval _)
  have H2' : Mt58.obj.op TSym.le (env2 (J58data.att Att58.sal (evalGen f).1)
      (J58data.att Att58.sal (AlgDB.Tests.Ex.jsec (evalGen f).2))) = Mt58.obj.op TSym.top (fun _ v => nomatch v) :=
    ((eq2_eval _).symm.trans H2).trans (topT_eval _)
  exact ⟨name_ne _ H1', sal_le_sound _ _ H2'⟩

/-- **Example 6.17** (paper form). Over the corrected typeside `ES` (`TypeEqs_strict_paper`, the
Fig. 2 erratum `TypeEqs_inconsistent`), a transform `I → J` is determined by its values at the
generators `(e, d)`. (Over Fig. 2 read literally the Bool sort collapses and there would be 12
transforms, not 3.) -/
theorem E6_17_paper_inj : Function.Injective evalGen := by
  intro f g h
  apply instHom_inj J58data J58_sat presI
  rw [ptEnv_eq, ptEnv_eq, h]




/-- **Example 6.17**: the values at `(e, d)` of transforms `I → J` are exactly
`(e6,d1), (e2,d1), (e6,d2)` (0-based `(5,0), (1,0), (5,1)`). Over the corrected `ES`. -/
theorem E6_17_paper_range : Set.range evalGen = {(5, 0), (1, 0), (5, 1)} := by
  ext p
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨n1, n2⟩ := valid_of_exists f
    have key : ∀ (i : Fin 7) (j : Fin 3), AlgDB.Tests.Ex.jwrk i = 1 →
        salN i ≤ salN (AlgDB.Tests.Ex.jsec j) →
        (i, j) = (5, 0) ∨ (i, j) = (1, 0) ∨ (i, j) = (5, 1) := by decide +kernel
    have := key _ _ n1 n2
    simpa using this
  · rintro (h | h | h)
    · subst h; exact exists_of_valid _ rfl (row_num 150 300 (by norm_num))
    · subst h; exact exists_of_valid _ rfl (row_num 200 300 (by norm_num))
    · subst h; exact exists_of_valid _ rfl (row_num 150 150 (by norm_num))


/-- **Example 6.17**: there are exactly three transforms `I → J`. Over the corrected `ES`. -/
theorem E6_17_paper_card : Nat.card (I58 ⟶ J58) = 3 := by
  rw [Nat.card_congr (Equiv.ofInjective evalGen E6_17_paper_inj)]
  rw [E6_17_paper_range, Nat.card_coe_set_eq]
  exact Set.ncard_eq_three.mpr ⟨_, _, _, by decide, by decide, by decide, rfl⟩

/-- The element `e.wrk.sec` of `I(Emp)`. -/
noncomputable def eWrkSec : I58.obj.obj (P58.sortObj ES (.inl Ent58.emp)) :=
  I58.obj.map (P58.edgeArrow (ES := ES) (Edge58.sec : Ent58.dept ⟶ Ent58.emp))
    (I58.obj.map (P58.edgeArrow (ES := ES) (Edge58.wrk : Ent58.emp ⟶ Ent58.dept))
      (genElem presI (s := .inl Ent58.emp) .zero))

/-- Evaluating a transform `I' → I` at the generator `e'`. -/
noncomputable def evalGen' (f : I'58 ⟶ I58) : I58.obj.obj (P58.sortObj ES (.inl Ent58.emp)) :=
  f.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero)

/-! ### Example 6.18 helpers -/
section E618Helpers
open AlgDB.Syntax.AlgPresentation

theorem single_zero_id :
    (singleTo (Term.var Var.zero : Term P58.sig GamI' (.inl Ent58.emp)) : (⟨GamI'⟩ : Cxt P58.sig) ⟶ ⟨[.inl Ent58.emp]⟩)
      = 𝟙 _ := by
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y

theorem evalGen'_eq (f : I'58 ⟶ I58) : evalGen' f = ptOfP presI' presI f := by
  have h1 := gHomP_app presI' presI f (P58.sortObj ES (.inl Ent58.emp)) (genElem presI' (s := .inl Ent58.emp) .zero)
  refine h1.symm.trans ?_
  have nat := ConcreteCategory.congr_hom
    ((gHomP presI' presI f).hom.naturality ((Quotient.functor (homRel (P58.Etot ES))).map
      (singleTo (Term.var Var.zero : Term P58.sig GamI' (.inl Ent58.emp)) : (⟨GamI'⟩ : Cxt P58.sig) ⟶ ⟨[.inl Ent58.emp]⟩)))
    (gen (P58.Etot ES) presI')
  unfold genElem
  refine nat.trans ?_
  rw [single_zero_id]
  have hm : (quotAlg (P58.Etot ES) presI).obj.map ((Quotient.functor (homRel (P58.Etot ES))).map (𝟙 (⟨GamI'⟩ : Cxt P58.sig))) = 𝟙 _ := by
    rw [(Quotient.functor (homRel (P58.Etot ES))).map_id]; exact ((quotAlg (P58.Etot ES) presI).obj).map_id _
  refine (congrArg (fun m => ConcreteCategory.hom ((gHomP presI' presI f).hom.app ((Quotient.functor (homRel (P58.Etot ES))).obj ⟨GamI'⟩) ≫ m) (gen (P58.Etot ES) presI')) hm).trans ?_
  rfl

abbrev SigC (X : AlgPresentation P58.sig) : Signature := P58.sig.withConsts X.ctx

/-- foreign key applied to a term over `Σ + Γ`. -/
def fkC {X : AlgPresentation P58.sig} {Δ : Ctx (SigC X)} {a b : Ent58} (e : a ⟶ b)
    (t : Term (SigC X) Δ (.inl a)) : Term (SigC X) Δ (.inl b) :=
  Term.app (S := SigC X) (.inl (.inl ⟨a, b, e⟩)) (Term.args1 t)

/-- the generator constant `y`. -/
def cst {X : AlgPresentation P58.sig} {s : P58.sig.Srt} (y : Var X.ctx s) : Term (SigC X) [] s :=
  Term.toConst (S := P58.sig) (Γ := X.ctx) (.var y)

/-- the element of `X(Q⟨[s]⟩)` given by a ground term. -/
def elt (X : AlgPresentation P58.sig) {s : P58.sig.Srt} (t : Term (SigC X) [] s) :
    (quotAlg (P58.Etot ES) X).obj.obj ((Quotient.functor (homRel (P58.Etot ES))).obj ⟨[s]⟩) :=
  (Quotient.functor (homRel (fullEqns (P58.Etot ES) X))).map
    (show (⟨[]⟩ : Cxt (SigC X)) ⟶ ⟨[s]⟩ from fun _ x => match x with | .zero => t)

theorem wrk_elt (X : AlgPresentation P58.sig) (t : Term (SigC X) [] (.inl Ent58.emp)) :
    (P58.instSem ES X).obj.map (P58.edgeArrow (ES := ES) Edge58.wrk) (elt X t) = elt X (fkC Edge58.wrk t) := by
  refine CategoryTheory.Quotient.sound _ (fun s x => ?_)
  cases x with
  | zero =>
    first
    | exact Provable.refl _
    | (refine Provable.congr _ (fun s x => ?_); cases x with | zero => exact Provable.refl _ | succ y => cases y)
    | (simp [Term.subst, CtxHom.comp]; exact Provable.refl _)
  | succ y => cases y


theorem edge_elt (X : AlgPresentation P58.sig) {a b : Ent58} (e : a ⟶ b) (t : Term (SigC X) [] (.inl a)) :
    (P58.instSem ES X).obj.map (P58.edgeArrow (ES := ES) e) (elt X t) = elt X (fkC e t) := by
  refine CategoryTheory.Quotient.sound _ (fun s x => ?_)
  cases x with
  | zero =>
    refine Provable.congr _ (fun s x => ?_)
    cases x with
    | zero => exact Provable.refl _
    | succ y => cases y
  | succ y => cases y

end E618Helpers

section E618Gen
open AlgDB.Syntax.AlgPresentation

theorem genElem_eq (X : AlgPresentation P58.sig) {a : Ent58} (y : Var X.ctx (.inl a)) :
    genElem X y = elt X (cst y) := by
  unfold genElem elt cst
  cases a <;>
  (refine (CategoryTheory.Quotient.sound _ (fun s' x => ?_))
   cases x with
   | zero => exact Provable.refl _
   | succ y => cases y)

theorem arr_mgr_mgr : P58.edgeArrow (ES := ES) (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) ≫ P58.edgeArrow (ES := ES) (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) = P58.edgeArrow (ES := ES) (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) := by
  unfold SchemaPres.edgeArrow SchemaPres.edgeMor
  apply ObjectProperty.hom_ext
  refine ((Quotient.functor (homRel P58.cat.eqns)).map_comp _ _).symm.trans ?_
  refine CategoryTheory.Quotient.sound _ (fun s x => ?_)
  cases x with
  | zero =>
    change Provable Ee _ _
    refine Provable.trans (Provable.congr _ (fun s' x => ?_)) (AlgDB.Syntax.E58Twin.ax1 (Γ := [Ent58.emp]) (Term.var Var.zero))
    cases x with
    | zero => exact Provable.refl _
    | succ y => cases y
  | succ y => cases y

theorem arr_mgr_wrk : P58.edgeArrow (ES := ES) (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) ≫ P58.edgeArrow (ES := ES) (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) = P58.edgeArrow (ES := ES) (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) := by
  unfold SchemaPres.edgeArrow SchemaPres.edgeMor
  apply ObjectProperty.hom_ext
  refine ((Quotient.functor (homRel P58.cat.eqns)).map_comp _ _).symm.trans ?_
  refine CategoryTheory.Quotient.sound _ (fun s x => ?_)
  cases x with
  | zero =>
    change Provable Ee _ _
    refine Provable.trans (Provable.congr _ (fun s' x => ?_)) (AlgDB.Syntax.E58Twin.ax2 (Γ := [Ent58.emp]) (Term.var Var.zero))
    cases x with
    | zero => exact Provable.refl _
    | succ y => cases y
  | succ y => cases y

theorem arr_sec_wrk : P58.edgeArrow (ES := ES) (Edge58.sec : Ent58.dept ⟶ Ent58.emp) ≫ P58.edgeArrow (ES := ES) (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) = 𝟙 _ := by
  unfold SchemaPres.edgeArrow SchemaPres.edgeMor
  apply ObjectProperty.hom_ext
  refine ((Quotient.functor (homRel P58.cat.eqns)).map_comp _ _).symm.trans ?_
  refine Eq.trans ?_ ((Quotient.functor (homRel P58.cat.eqns)).map_id _)
  refine CategoryTheory.Quotient.sound _ (fun s x => ?_)
  cases x with
  | zero =>
    have h := AlgDB.Syntax.E58Twin.ax3 (Γ := [Ent58.dept]) (Term.var Var.zero)
    change Provable Ee _ _
    refine Provable.trans (Provable.congr _ (fun s' x => ?_)) h
    cases x with
    | zero => exact Provable.refl _
    | succ y => cases y
  | succ y => cases y

abbrev mgrM (X : AlgPresentation P58.sig) (x : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.emp))) :
    (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.emp)) :=
  (P58.instSem ES X).obj.map (P58.edgeArrow (ES := ES) (Edge58.mgr : Ent58.emp ⟶ Ent58.emp)) x
abbrev wrkM (X : AlgPresentation P58.sig) (x : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.emp))) :
    (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.dept)) :=
  (P58.instSem ES X).obj.map (P58.edgeArrow (ES := ES) (Edge58.wrk : Ent58.emp ⟶ Ent58.dept)) x
abbrev secM (X : AlgPresentation P58.sig) (x : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.dept))) :
    (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.emp)) :=
  (P58.instSem ES X).obj.map (P58.edgeArrow (ES := ES) (Edge58.sec : Ent58.dept ⟶ Ent58.emp)) x

theorem L_mm (X : AlgPresentation P58.sig) (x) : mgrM X (mgrM X x) = mgrM X x := by
  have := ConcreteCategory.congr_hom ((P58.instSem ES X).obj.map_comp (P58.edgeArrow (ES := ES) (Edge58.mgr : Ent58.emp ⟶ Ent58.emp)) (P58.edgeArrow (ES := ES) (Edge58.mgr : Ent58.emp ⟶ Ent58.emp))) x
  rw [arr_mgr_mgr] at this
  exact this.symm

theorem L_wm (X : AlgPresentation P58.sig) (x) : wrkM X (mgrM X x) = wrkM X x := by
  have := ConcreteCategory.congr_hom ((P58.instSem ES X).obj.map_comp (P58.edgeArrow (ES := ES) (Edge58.mgr : Ent58.emp ⟶ Ent58.emp)) (P58.edgeArrow (ES := ES) (Edge58.wrk : Ent58.emp ⟶ Ent58.dept))) x
  rw [arr_mgr_wrk] at this
  exact this.symm

theorem L_ws (X : AlgPresentation P58.sig) (y) : wrkM X (secM X y) = y := by
  have := ConcreteCategory.congr_hom ((P58.instSem ES X).obj.map_comp (P58.edgeArrow (ES := ES) (Edge58.sec : Ent58.dept ⟶ Ent58.emp)) (P58.edgeArrow (ES := ES) (Edge58.wrk : Ent58.emp ⟶ Ent58.dept))) y
  rw [arr_sec_wrk, (P58.instSem ES X).obj.map_id] at this
  exact this.symm

/-- the generating elements e, d -/
noncomputable abbrev e0 (X : AlgPresentation P58.sig) (y : Var X.ctx (.inl Ent58.emp)) : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.emp)) := genElem X y
noncomputable abbrev d0 (X : AlgPresentation P58.sig) (y : Var X.ctx (.inl Ent58.dept)) : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.dept)) := genElem X y

def GoodE (x : I58.obj.obj (P58.sortObj ES (.inl Ent58.emp))) : Prop :=
  x = genElem presI (s := .inl Ent58.emp) .zero ∨ x = mgrM presI (genElem presI (s := .inl Ent58.emp) .zero) ∨
  x = secM presI (wrkM presI (genElem presI (s := .inl Ent58.emp) .zero)) ∨
  x = mgrM presI (secM presI (wrkM presI (genElem presI (s := .inl Ent58.emp) .zero))) ∨
  x = secM presI (genElem presI (s := .inl Ent58.dept) (.succ .zero)) ∨
  x = mgrM presI (secM presI (genElem presI (s := .inl Ent58.dept) (.succ .zero)))

def GoodD (y : I58.obj.obj (P58.sortObj ES (.inl Ent58.dept))) : Prop :=
  y = wrkM presI (genElem presI (s := .inl Ent58.emp) .zero) ∨ y = genElem presI (s := .inl Ent58.dept) (.succ .zero)

theorem GoodE_mgr {x} (h : GoodE x) : GoodE (mgrM presI x) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · rw [L_mm]; exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [L_mm]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rw [L_mm]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem GoodE_wrk {x} (h : GoodE x) : GoodD (wrkM presI x) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · rw [L_wm]; exact Or.inl rfl
  · rw [L_ws]; exact Or.inl rfl
  · rw [L_wm, L_ws]; exact Or.inl rfl
  · rw [L_ws]; exact Or.inr rfl
  · rw [L_wm, L_ws]; exact Or.inr rfl

theorem GoodD_sec {y} (h : GoodD y) : GoodE (secM presI y) := by
  rcases h with rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

def GoodS : (s : P58.sig.Srt) → (quotAlg (P58.Etot ES) presI).obj.obj ((Quotient.functor (homRel (P58.Etot ES))).obj ⟨[s]⟩) → Prop
  | .inl Ent58.emp, x => GoodE x
  | .inl Ent58.dept, y => GoodD y
  | .inr _, _ => True

theorem gen_good : ∀ {s : P58.sig.Srt} (t : Term (SigC presI) [] s), GoodS s (elt presI t)
  | _, .var x => by cases x
  | _, .app f args => by
    have ih : ∀ ⦃s : P58.sig.Srt⦄ (v : Var ((SigC presI).dom f) s), GoodS s (elt presI (args v)) := fun _ v => gen_good (args v)
    rcases f with ((⟨a, b, e⟩ | α | op) | ⟨s', y⟩)
    · have hA : (Term.app (S := SigC presI) (.inl (.inl ⟨a, b, e⟩)) args : Term (SigC presI) [] _) = fkC e (args Var.zero) := by
        unfold fkC
        congr 1
        funext s x
        cases x with
        | zero => rfl
        | succ y => cases y
      have ih0 := ih Var.zero
      show GoodS (.inl b) (elt presI (Term.app (S := SigC presI) (.inl (.inl ⟨a, b, e⟩)) args))
      rw [hA]
      cases e with
      | mgr => show GoodE _; rw [← edge_elt]; exact GoodE_mgr ih0
      | wrk => show GoodD _; rw [← edge_elt]; exact GoodE_wrk ih0
      | sec => show GoodE _; rw [← edge_elt]; exact GoodD_sec ih0
    · exact trivial
    · exact trivial
    · have hA : (Term.app (S := SigC presI) (.inr ⟨s', y⟩) args : Term (SigC presI) [] _) = cst y := by
        unfold cst Term.toConst
        congr 1
        funext s x
        cases x
      show GoodS s' (elt presI (Term.app (S := SigC presI) (.inr ⟨s', y⟩) args))
      rw [hA]
      cases y with
      | zero => exact Or.inl (genElem_eq presI _).symm
      | succ y' => cases y' with
        | zero => exact Or.inr (genElem_eq presI _).symm
        | succ y'' => cases y''
theorem elt_surj (X : AlgPresentation P58.sig) {s : P58.sig.Srt}
    (a : (quotAlg (P58.Etot ES) X).obj.obj ((Quotient.functor (homRel (P58.Etot ES))).obj ⟨[s]⟩)) :
    ∃ t : Term (SigC X) [] s, elt X t = a := by
  obtain ⟨m, rfl⟩ : ∃ m₀, (Quotient.functor (homRel (fullEqns (P58.Etot ES) X))).map m₀ = a := ⟨Quot.out a, Quot.out_eq a⟩
  refine ⟨m Var.zero, ?_⟩
  unfold elt
  congr 1
  funext s' x
  cases x with
  | zero => rfl
  | succ y => cases y


theorem map_elt {X : AlgPresentation P58.sig} {s s' : P58.sig.Srt} (u : Term P58.sig [s] s') (t : Term (SigC X) [] s) :
    (quotAlg (P58.Etot ES) X).obj.map ((Quotient.functor (homRel (P58.Etot ES))).map (singleTo u)) (elt X t) =
      elt X (Term.subst (S := SigC X) (Term.inclC X.ctx u) (fun _ x => match x with | .zero => t)) := by
  refine CategoryTheory.Quotient.sound _ (fun s x => ?_)
  cases x with
  | zero => exact Provable.refl _
  | succ y => cases y

theorem eWrkSec_eq : eWrkSec = elt presI (fkC Edge58.sec (fkC Edge58.wrk (cst (s := .inl Ent58.emp) (Var.zero : Var presI.ctx _)))) := by
  unfold eWrkSec
  erw [genElem_eq presI]
  erw [edge_elt, edge_elt]

def attC' {X : AlgPresentation P58.sig} {Δ : Ctx (SigC X)} (α : Att58) (t : Term (SigC X) Δ (.inl (P58.prof.sig.src α))) :
    Term (SigC X) Δ (.inr (P58.prof.sig.tgt α)) :=
  Term.app (S := SigC X) (.inl (.inr (.inl α))) (Term.args1 t)

theorem closed_eq {S : Signature.{0}} (C : Ctx S) {Γ Γ' Δ : Ctx S} {s : S.Srt} (g : Term S [] s)
    (ν : CtxHom Γ []) (ν' : CtxHom Γ' [])
    (θ : CtxHom (S := S.withConsts C) Δ Γ) (θ' : CtxHom (S := S.withConsts C) Δ Γ') :
    Term.subst (S := S.withConsts C) (Term.inclC C (Term.subst g ν)) θ =
    Term.subst (S := S.withConsts C) (Term.inclC C (Term.subst g ν')) θ' := by
  rw [Term.inclC_subst, Term.inclC_subst]
  refine (Term.subst_subst (S := S.withConsts C) _ _ _).trans (Eq.trans ?_ (Term.subst_subst (S := S.withConsts C) _ _ _).symm)
  congr 1
  funext s x
  exact nomatch x

theorem admin_closed {X : AlgPresentation P58.sig} {Γ Γ' Δ : Ctx P58.sig} (θ : CtxHom (S := SigC X) Δ Γ) (θ' : CtxHom (S := SigC X) Δ Γ') :
    Term.subst (S := SigC X) (Term.inclC X.ctx (adminT (Γ := Γ))) θ = Term.subst (S := SigC X) (Term.inclC X.ctx (adminT (Γ := Γ'))) θ' :=
  closed_eq X.ctx _ _ _ θ θ'

abbrev fkT' {Γ : Ctx P58.sig} {a b : Ent58} (e : a ⟶ b) (t : Term P58.sig Γ (.inl a)) :
    Term P58.sig Γ (.inl b) :=
  Term.app (S := P58.sig) (.inl ⟨a, b, e⟩) (Term.args1 t)

abbrev attT' {Γ : Ctx P58.sig} (α : Att58) (t : Term P58.sig Γ (.inl (P58.prof.sig.src α))) :
    Term P58.sig Γ (.inr (P58.prof.sig.tgt α)) :=
  Term.app (S := P58.sig) (.inr (.inl α)) (Term.args1 t)

def cE : Term (SigC presI) [] (.inl Ent58.emp) := cst (s := .inl Ent58.emp) (Var.zero : Var presI.ctx _)

theorem ax1 : Provable (fullEqns (P58.Etot ES) presI) (attC' (X := presI) Att58.name (fkC Edge58.wrk cE))
    (Term.subst (S := SigC presI) (Term.inclC presI.ctx (adminT (Γ := GamI))) (fun _ x => (Term.var x).toConst)) := by
  have hax := Provable.ax (E := fullEqns (P58.Etot ES) presI)
    ((⟨GamI, .inr TSort.str, attT' Att58.name (fkT' Edge58.wrk (.var .zero)), adminT⟩ : Equation P58.sig).toConst (Γ := presI.ctx) rfl)
    (Or.inr ⟨_, Or.inl rfl, rfl, rfl⟩)
  refine (congrArg (fun r => Provable (fullEqns (P58.Etot ES) presI) _ r) (Term.toConst_eq (adminT (Γ := GamI)))).mp ?_
  refine Provable.trans (Provable.congr _ (fun s x => ?_)) hax
  cases x with
  | zero =>
    refine Provable.congr _ (fun s x => ?_)
    cases x with
    | zero => exact Provable.refl _
    | succ y => cases y
  | succ y => cases y


theorem refl0 : Provable (P58.Etot ES) (leT (Term.var Var.zero : Term P58.sig [.inr TSort.int] _) (Term.var Var.zero)) topT := by
  have := Provable.translateV (ProfPresentation.inclSig_resp ES P58.prof)
    (le_refl' (ES := ES) (Γ := [TSort.int]) Set.Subset.rfl (Term.var Var.zero))
  have h2 := (congrArg₂ (fun x y => Provable (ProfPresentation.fullEqns ES P58.prof) x y)
    (translateV_inclSig (P := P58.prof.sig) _) (translateV_inclSig (P := P58.prof.sig) _)).mp this
  have e1 : embS P58.prof.sig (le (Term.var Var.zero : Term TypeSig [TSort.int] TSort.int) (Term.var Var.zero)) = leT (Term.var Var.zero : Term P58.sig [.inr TSort.int] _) (Term.var Var.zero) := by
    show Term.app _ _ = Term.app _ _
    congr 1; funext s v; cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v
  have e2 : embS P58.prof.sig (top : Term TypeSig [TSort.int] TSort.bool) = topT := by
    show Term.app _ _ = Term.app _ _
    congr 1; funext s v; exact nomatch v
  exact (congrArg₂ (fun x y => Provable (P58.Etot ES) x y) e1 e2).mp h2


theorem elt_prov {X : AlgPresentation P58.sig} {s : P58.sig.Srt} {t t' : Term (SigC X) [] s}
    (h : elt X t = elt X t') : Provable (fullEqns (P58.Etot ES) X) t t' :=
  (CategoryTheory.Quotient.functor_map_eq_iff (homRel (fullEqns (P58.Etot ES) X)) _ _).1 h Var.zero

theorem prov_wsw (X : AlgPresentation P58.sig) (t : Term (SigC X) [] (.inl Ent58.dept)) :
    Provable (fullEqns (P58.Etot ES) X) (fkC Edge58.wrk (fkC Edge58.sec t)) t := by
  apply elt_prov
  have := L_ws X (elt X t)
  unfold wrkM secM at this
  erw [edge_elt, edge_elt] at this
  exact this

theorem topT_subst {X : AlgPresentation P58.sig} {Γ Γ' Δ : Ctx P58.sig} (θ : CtxHom (S := SigC X) Δ Γ) (θ' : CtxHom (S := SigC X) Δ Γ') :
    Term.subst (S := SigC X) (Term.inclC X.ctx (topT (Γ := Γ))) θ = Term.subst (S := SigC X) (Term.inclC X.ctx (topT (Γ := Γ'))) θ' := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; exact nomatch v


theorem elt_eq {X : AlgPresentation P58.sig} {s : P58.sig.Srt} {t t' : Term (SigC X) [] s}
    (h : Provable (fullEqns (P58.Etot ES) X) t t') : elt X t = elt X t' :=
  CategoryTheory.Quotient.sound _ (fun s x => by cases x with | zero => exact h | succ y => cases y)

def salT' (t : Term (SigC presI) [] (.inl Ent58.emp)) : Term (SigC presI) [] (.inr TSort.int) := attC' Att58.sal t

def wE : Term (SigC presI) [] (.inl Ent58.dept) := fkC Edge58.wrk cE
def TE : Term (SigC presI) [] (.inl Ent58.emp) := fkC Edge58.sec wE

theorem sub_att {X : AlgPresentation P58.sig} {Γ : Ctx P58.sig} (α : Att58)
    (t : Term P58.sig Γ (.inl (P58.prof.sig.src α))) (σ : CtxHom (S := SigC X) [] Γ) :
    Term.subst (S := SigC X) (Term.inclC X.ctx (attT' α t)) σ =
      attC' (X := X) α (Term.subst (S := SigC X) (Term.inclC X.ctx t) σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v with
  | zero => rfl
  | succ v => cases v

theorem sub_fk {X : AlgPresentation P58.sig} {Γ : Ctx P58.sig} {a b : Ent58} (e : a ⟶ b)
    (t : Term P58.sig Γ (.inl a)) (σ : CtxHom (S := SigC X) [] Γ) :
    Term.subst (S := SigC X) (Term.inclC X.ctx (fkT' e t)) σ =
      fkC (X := X) e (Term.subst (S := SigC X) (Term.inclC X.ctx t) σ) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v with
  | zero => rfl
  | succ v => cases v

theorem eq1_mem :
    (quotAlg (P58.Etot ES) presI).obj.map ((Quotient.functor (homRel (P58.Etot ES))).map
        (singleTo (attT' Att58.name (fkT' Edge58.wrk (Term.var Var.zero : Term P58.sig [.inl Ent58.emp] _))))) (elt presI TE) =
    (quotAlg (P58.Etot ES) presI).obj.map ((Quotient.functor (homRel (P58.Etot ES))).map
        (singleTo (adminT (Γ := [.inl Ent58.emp])))) (elt presI TE) := by
  refine (map_elt _ _).trans (Eq.trans ?_ (map_elt _ _).symm)
  refine elt_eq ?_
  erw [sub_att, sub_fk]
  have hc : Provable (fullEqns (P58.Etot ES) presI) (attC' (X := presI) Att58.name (fkC Edge58.wrk TE))
      (attC' (X := presI) Att58.name (fkC Edge58.wrk cE)) := by
    refine Provable.congr _ (fun s x => ?_)
    cases x with
    | succ y => cases y
    | zero => exact prov_wsw presI (fkC Edge58.wrk cE)
  have hadm := admin_closed (X := presI) (Γ := GamI) (Γ' := [.inl Ent58.emp]) (fun _ x => (Term.var x).toConst) (fun _ x => match x with | .zero => TE)
  refine (hc.trans ax1).trans ?_
  have hP : ∀ {a b : Term (SigC presI) [] (.inr TSort.str)}, a = b → Provable (fullEqns (P58.Etot ES) presI) a b := fun h => h ▸ Provable.refl _
  refine hP ?_
  refine hadm.trans ?_
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y


theorem prov_of_eq {X : AlgPresentation P58.sig} {s : P58.sig.Srt} {a b : Term (SigC X) [] s} (h : a = b) :
    Provable (fullEqns (P58.Etot ES) X) a b := h ▸ Provable.refl _

theorem sub_le {X : AlgPresentation P58.sig} {Γ : Ctx P58.sig} (a b : Term P58.sig Γ (.inr TSort.int)) (σ : CtxHom (S := SigC X) [] Γ) :
    Term.subst (S := SigC X) (Term.inclC X.ctx (leT a b)) σ =
      Term.app (S := SigC X) (.inl (.inr (.inr TSym.le))) (Term.args2 (Term.subst (S := SigC X) (Term.inclC X.ctx a) σ) (Term.subst (S := SigC X) (Term.inclC X.ctx b) σ)) := by
  show Term.app _ _ = Term.app _ _
  congr 1; funext s v; cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v

theorem eq2_mem :
    (quotAlg (P58.Etot ES) presI).obj.map ((Quotient.functor (homRel (P58.Etot ES))).map
        (singleTo (leT (attT' Att58.sal (Term.var Var.zero : Term P58.sig [.inl Ent58.emp] _))
          (attT' Att58.sal (fkT' Edge58.sec (fkT' Edge58.wrk (Term.var Var.zero : Term P58.sig [.inl Ent58.emp] _))))))) (elt presI TE) =
    (quotAlg (P58.Etot ES) presI).obj.map ((Quotient.functor (homRel (P58.Etot ES))).map
        (singleTo (topT (Γ := [.inl Ent58.emp])))) (elt presI TE) := by
  refine (map_elt _ _).trans (Eq.trans ?_ (map_elt _ _).symm)
  refine elt_eq ?_
  have hr := Provable.subst (Provable.inclC (E := P58.Etot ES) presI.ctx (F := fullEqns (P58.Etot ES) presI)
    (fun e he => Or.inl ⟨e, he, rfl⟩) refl0)
    (fun _ x => match x with | .zero => salT' TE)
  have hs2 : Provable (fullEqns (P58.Etot ES) presI) (fkC Edge58.sec (fkC Edge58.wrk TE)) TE := by
    refine Provable.congr _ (fun s x => ?_)
    cases x with
    | succ y => cases y
    | zero => exact prov_wsw presI wE
  refine (prov_of_eq (sub_le _ _ _)).trans ?_
  refine Provable.trans (Provable.congr _ (fun s x => ?_)) (hr.trans (prov_of_eq (topT_subst _ _)))
  cases x with
  | zero => exact prov_of_eq (sub_att _ _ _)
  | succ x => cases x with
    | succ y => cases y
    | zero =>
      refine (prov_of_eq ((sub_att _ _ _).trans (congrArg _ ((sub_fk _ _ _).trans (congrArg _ (sub_fk _ _ _)))))).trans ?_
      refine Provable.congr _ (fun s x => ?_)
      cases x with
      | succ y => cases y
      | zero => exact hs2


theorem eWrkSec_mem : elt presI TE ∈ presI'.solSet (P58.Etot ES) (quotAlg (P58.Etot ES) presI) := by
  intro e he
  rcases he with rfl | rfl
  · exact eq1_mem
  · exact eq2_mem


theorem adminT_eval' (ρ : Env J58data.interp.car GamI') : (adminT (Γ := GamI')).eval J58data.interp ρ = strC "Admin" := by
  unfold adminT
  refine (Term.eval_subst J58data.interp _ _ ρ).trans ?_
  refine (eval_embS_T J58data (strT (Γ := []) (word "Admin")) _).trans ?_
  exact eval_closed _ _

theorem topT_eval' (ρ : Env J58data.interp.car GamI') :
    (topT : Term P58.sig GamI' (.inr TSort.bool)).eval J58data.interp ρ =
    Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
  show Mt58.obj.op TSym.top _ = _
  congr 1; funext s v; cases v

theorem eq2_eval' (ρ : Env J58data.interp.car GamI') :
    (leT (attT' Att58.sal (.var .zero)) (attT' Att58.sal (fkT' Edge58.sec (fkT' Edge58.wrk (.var .zero)))) :
      Term P58.sig GamI' (.inr TSort.bool)).eval J58data.interp ρ =
    Mt58.obj.op TSym.le (env2 (J58data.att Att58.sal (ρ Var.zero : Fin 7))
      (J58data.att Att58.sal (AlgDB.Tests.Ex.jsec (AlgDB.Tests.Ex.jwrk (ρ Var.zero : Fin 7))))) := by
  show Mt58.obj.op TSym.le _ = _
  congr 1
  funext s v; cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v

def envOf' (v : Fin 7) : Env J58data.interp.car GamI' := fun _ x =>
  match x with
  | .zero => v

theorem ptEnv_eq' (m : I'58 ⟶ J58) :
    ptEnv J58data J58_sat presI' m = envOf' (J58_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero))) := by
  funext s v
  cases v with
  | zero => exact (compat J58data J58_sat presI' m _ .zero).symm
  | succ v => cases v

theorem valid_of_exists' (m : I'58 ⟶ J58) :
    AlgDB.Tests.Ex.jwrk (J58_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero))) = 1 ∧
    salN (J58_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero))) ≤
      salN (AlgDB.Tests.Ex.jsec (AlgDB.Tests.Ex.jwrk (J58_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero))))) := by
  have H := (instHom_range J58data J58_sat presI' (ptEnv J58data J58_sat presI' m)).1 ⟨m, rfl⟩
  rw [ptEnv_eq'] at H
  have H1 := H ⟨GamI', .inr TSort.str, attT' Att58.name (fkT' Edge58.wrk (.var .zero)), adminT⟩ (Or.inl rfl)
  have H2 := H ⟨GamI', .inr TSort.bool, leT (attT' Att58.sal (.var .zero))
    (attT' Att58.sal (fkT' Edge58.sec (fkT' Edge58.wrk (.var .zero)))), topT⟩ (Or.inr rfl)
  have H1' : J58data.att Att58.name (AlgDB.Tests.Ex.jwrk (J58_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero)))) = strC "Admin" :=
    H1.trans (adminT_eval' _)
  have H2' : Mt58.obj.op TSym.le (env2 (J58data.att Att58.sal (J58_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero))))
      (J58data.att Att58.sal (AlgDB.Tests.Ex.jsec (AlgDB.Tests.Ex.jwrk (J58_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero))))))) = Mt58.obj.op TSym.top (fun _ v => nomatch v) :=
    ((eq2_eval' _).symm.trans H2).trans (topT_eval' _)
  exact ⟨name_ne _ H1', sal_le_sound _ _ H2'⟩


theorem hom_edge {X : AlgPresentation P58.sig} (h : P58.instSem ES X ⟶ J58) {a b : Ent58} (e : a ⟶ b)
    (x : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl a))) :
    J58data.sortEquiv J58_sat (.inl b) (h.hom.app _ ((P58.instSem ES X).obj.map (P58.edgeArrow (ES := ES) e) x)) =
      J58data.edge e (J58data.sortEquiv J58_sat (.inl a) (h.hom.app _ x)) := by
  have n := ConcreteCategory.congr_hom (h.hom.naturality (P58.edgeArrow (ES := ES) e)) x
  have n' : h.hom.app _ ((P58.instSem ES X).obj.map (P58.edgeArrow (ES := ES) e) x) =
      J58.obj.map (P58.edgeArrow (ES := ES) e) (h.hom.app _ x) := n
  rw [n']
  exact SchemaPres.TableData.edge_spec J58data J58_sat e _

theorem hom_mgr {X : AlgPresentation P58.sig} (h : P58.instSem ES X ⟶ J58)
    (x : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.emp))) :
    J58_emp (h.hom.app _ (mgrM X x)) = AlgDB.Tests.Ex.jmgr (J58_emp (h.hom.app _ x)) :=
  hom_edge h (Edge58.mgr : Ent58.emp ⟶ Ent58.emp) x

theorem hom_wrk {X : AlgPresentation P58.sig} (h : P58.instSem ES X ⟶ J58)
    (x : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.emp))) :
    J58_dept (h.hom.app _ (wrkM X x)) = AlgDB.Tests.Ex.jwrk (J58_emp (h.hom.app _ x)) :=
  hom_edge h (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) x

theorem hom_sec {X : AlgPresentation P58.sig} (h : P58.instSem ES X ⟶ J58)
    (y : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl Ent58.dept))) :
    J58_emp (h.hom.app _ (secM X y)) = AlgDB.Tests.Ex.jsec (J58_dept (h.hom.app _ y)) :=
  hom_edge h (Edge58.sec : Ent58.dept ⟶ Ent58.emp) y


open AlgDB.Tests.Ex in
theorem refute_key : ∀ (c : Fin 7 × Fin 3 → Fin 7), 
    (c = (fun p => p.1) ∨ c = (fun p => jmgr p.1) ∨ c = (fun p => jmgr (jsec (jwrk p.1))) ∨
     c = (fun p => jsec p.2) ∨ c = (fun p => jmgr (jsec p.2))) →
    ¬ (∀ p ∈ [((5 : Fin 7), (0 : Fin 3)), (1, 0), (5, 1)],
        jwrk (c p) = 1 ∧ salN (c p) ≤ salN (jsec (jwrk (c p)))) := by
  intro c hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


open AlgDB.Tests.Ex in
theorem evalGen'_good (g : I'58 ⟶ I58) : evalGen' g = eWrkSec := by
  obtain ⟨t, ht⟩ := elt_surj presI (s := .inl Ent58.emp) (evalGen' g)
  have hg : GoodE (evalGen' g) := by
    rw [← ht]; exact gen_good t
  have V : ∀ k : I58 ⟶ J58, jwrk (J58_emp (k.hom.app _ (evalGen' g))) = 1 ∧
      salN (J58_emp (k.hom.app _ (evalGen' g))) ≤ salN (jsec (jwrk (J58_emp (k.hom.app _ (evalGen' g))))) :=
    fun k => valid_of_exists' (g ≫ k)
  obtain ⟨k1, h1⟩ := exists_of_valid (5, 0) rfl (row_num 150 300 (by norm_num))
  obtain ⟨k2, h2⟩ := exists_of_valid (1, 0) rfl (row_num 200 300 (by norm_num))
  obtain ⟨k3, h3⟩ := exists_of_valid (5, 1) rfl (row_num 150 150 (by norm_num))
  have red : ∀ c : Fin 7 × Fin 3 → Fin 7,
      (c = (fun p => p.1) ∨ c = (fun p => jmgr p.1) ∨ c = (fun p => jmgr (jsec (jwrk p.1))) ∨
       c = (fun p => jsec p.2) ∨ c = (fun p => jmgr (jsec p.2))) →
      (∀ k : I58 ⟶ J58, J58_emp (k.hom.app _ (evalGen' g)) = c (evalGen k)) → False := by
    intro c hmem hc
    apply refute_key c hmem
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have := V k1; rw [hc k1, h1] at this; exact this
    · have := V k2; rw [hc k2, h2] at this; exact this
    · have := V k3; rw [hc k3, h3] at this; exact this
  rcases hg with hx | hx | hx | hx | hx | hx
  · exact (red (fun p => p.1) (Or.inl rfl) (fun k => by rw [hx]; rfl)).elim
  · exact (red (fun p => jmgr p.1) (Or.inr (Or.inl rfl)) (fun k => by
      rw [hx]; exact (hom_mgr k _).trans (congrArg jmgr rfl))).elim
  · exact hx
  · exact (red (fun p => jmgr (jsec (jwrk p.1))) (Or.inr (Or.inr (Or.inl rfl))) (fun k => by
      rw [hx]; exact (hom_mgr k _).trans (congrArg jmgr ((hom_sec k _).trans (congrArg jsec
        ((hom_wrk k _).trans (congrArg jwrk rfl))))))).elim
  · exact (red (fun p => jsec p.2) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun k => by
      rw [hx]; exact (hom_sec k _).trans (congrArg jsec rfl))).elim
  · exact (red (fun p => jmgr (jsec p.2)) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun k => by
      rw [hx]; exact (hom_mgr k _).trans (congrArg jmgr ((hom_sec k _).trans (congrArg jsec rfl))))).elim


theorem range618 : Function.Injective evalGen' ∧ Set.range evalGen' = {eWrkSec} := by
  refine ⟨?_, ?_⟩
  · intro f g h
    simp only [evalGen'_eq] at h
    exact ptOfP_inj presI' presI h
  · ext x
    constructor
    · rintro ⟨g, rfl⟩; exact evalGen'_good g
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      obtain ⟨f, hf⟩ := ptOfP_surj presI' presI (elt presI TE) eWrkSec_mem
      exact ⟨f, ((evalGen'_eq f).trans hf).trans eWrkSec_eq.symm⟩

end E618Gen

/-- **Example 6.18, corrected**: a transform `I' → I` is determined by the image of `e'`, which must
be `e.wrk.sec`. Over the corrected `ES`. -/
theorem E6_18_paper_range : Function.Injective evalGen' ∧ Set.range evalGen' = {eWrkSec} := range618

/-- **Erratum candidate (Example 6.18)**: there is exactly one transform `I' → I`, namely
`[e' ≔ e.wrk.sec]`; the paper's second one `[e' ≔ e]` is not derivable (`I` only knows
`e.sal ≤ d.sec.sal`, and `e.wrk` is not identified with `d`). Cf. `AlgDB.Paper.E6_18`. -/
theorem E6_18_paper_transforms : Nat.card (I'58 ⟶ I58) = 1 := by
  rw [Nat.card_congr (Equiv.ofInjective evalGen' range618.1), range618.2]
  simp

/-- The paper's printed claim "there are only two" is false. -/
theorem E6_18_paper_claim_false : ¬ Nat.card (I'58 ⟶ I58) = 2 := by
  rw [E6_18_paper_transforms]; decide

section E618Rev
open AlgDB.Syntax.AlgPresentation

def GoodE' (x : I'58.obj.obj (P58.sortObj ES (.inl Ent58.emp))) : Prop :=
  x = genElem presI' (s := .inl Ent58.emp) .zero ∨ x = mgrM presI' (genElem presI' (s := .inl Ent58.emp) .zero) ∨
  x = secM presI' (wrkM presI' (genElem presI' (s := .inl Ent58.emp) .zero)) ∨
  x = mgrM presI' (secM presI' (wrkM presI' (genElem presI' (s := .inl Ent58.emp) .zero)))

def GoodD' (y : I'58.obj.obj (P58.sortObj ES (.inl Ent58.dept))) : Prop :=
  y = wrkM presI' (genElem presI' (s := .inl Ent58.emp) .zero)

theorem GoodE'_mgr {x} (h : GoodE' x) : GoodE' (mgrM presI' x) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · rw [L_mm]; exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · rw [L_mm]; exact Or.inr (Or.inr (Or.inr rfl))

theorem GoodE'_wrk {x} (h : GoodE' x) : GoodD' (wrkM presI' x) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact rfl
  · rw [L_wm]; exact rfl
  · rw [L_ws]; exact rfl
  · rw [L_wm, L_ws]; exact rfl

theorem GoodD'_sec {y} (h : GoodD' y) : GoodE' (secM presI' y) := by
  rcases h with rfl
  exact Or.inr (Or.inr (Or.inl rfl))

def GoodS' : (s : P58.sig.Srt) → (quotAlg (P58.Etot ES) presI').obj.obj ((Quotient.functor (homRel (P58.Etot ES))).obj ⟨[s]⟩) → Prop
  | .inl Ent58.emp, x => GoodE' x
  | .inl Ent58.dept, y => GoodD' y
  | .inr _, _ => True

theorem gen_good' : ∀ {s : P58.sig.Srt} (t : Term (SigC presI') [] s), GoodS' s (elt presI' t)
  | _, .var x => by cases x
  | _, .app f args => by
    have ih : ∀ ⦃s : P58.sig.Srt⦄ (v : Var ((SigC presI').dom f) s), GoodS' s (elt presI' (args v)) := fun _ v => gen_good' (args v)
    rcases f with ((⟨a, b, e⟩ | α | op) | ⟨s', y⟩)
    · have hA : (Term.app (S := SigC presI') (.inl (.inl ⟨a, b, e⟩)) args : Term (SigC presI') [] _) = fkC e (args Var.zero) := by
        unfold fkC
        congr 1
        funext s x
        cases x with
        | zero => rfl
        | succ y => cases y
      have ih0 := ih Var.zero
      show GoodS' (.inl b) (elt presI' (Term.app (S := SigC presI') (.inl (.inl ⟨a, b, e⟩)) args))
      rw [hA]
      cases e with
      | mgr => show GoodE' _; rw [← edge_elt]; exact GoodE'_mgr ih0
      | wrk => show GoodD' _; rw [← edge_elt]; exact GoodE'_wrk ih0
      | sec => show GoodE' _; rw [← edge_elt]; exact GoodD'_sec ih0
    · exact trivial
    · exact trivial
    · have hA : (Term.app (S := SigC presI') (.inr ⟨s', y⟩) args : Term (SigC presI') [] _) = cst y := by
        unfold cst Term.toConst
        congr 1
        funext s x
        cases x
      show GoodS' s' (elt presI' (Term.app (S := SigC presI') (.inr ⟨s', y⟩) args))
      rw [hA]
      cases y with
      | zero => exact Or.inl (genElem_eq presI' _).symm
      | succ y' => cases y'


theorem R_gen_app (X X2 : AlgPresentation P58.sig) (f : P58.instSem ES X ⟶ P58.instSem ES X2)
    (a : Ent58) (y : Var X.ctx (.inl a)) :
    f.hom.app _ (genElem X y) =
      (quotAlg (P58.Etot ES) X2).obj.map ((Quotient.functor (homRel (P58.Etot ES))).map
        (singleTo (Term.var y : Term P58.sig X.ctx (.inl a)))) (ptOfP X X2 f) := by
  have h1 := gHomP_app X X2 f (P58.sortObj ES (.inl a)) (genElem X y)
  refine h1.symm.trans ?_
  have nat := ConcreteCategory.congr_hom ((gHomP X X2 f).hom.naturality ((Quotient.functor (homRel (P58.Etot ES))).map
        (singleTo (Term.var y : Term P58.sig X.ctx (.inl a))))) (gen (P58.Etot ES) X)
  unfold genElem
  cases a <;> exact nat

/-- the element of `X(Γ_I)` given by a pair of ground terms. -/
def elt2 (X : AlgPresentation P58.sig) (t1 : Term (SigC X) [] (.inl Ent58.emp))
    (t2 : Term (SigC X) [] (.inl Ent58.dept)) :
    (quotAlg (P58.Etot ES) X).obj.obj (genObj (P58.Etot ES) presI) :=
  (Quotient.functor (homRel (fullEqns (P58.Etot ES) X))).map
    (show (⟨[]⟩ : Cxt (SigC X)) ⟶ ⟨GamI⟩ from fun _ x => match x with
      | .zero => t1
      | .succ .zero => t2)

theorem map_elt2 {X : AlgPresentation P58.sig} {s' : P58.sig.Srt} (u : Term P58.sig GamI s')
    (t1 : Term (SigC X) [] (.inl Ent58.emp)) (t2 : Term (SigC X) [] (.inl Ent58.dept)) :
    (quotAlg (P58.Etot ES) X).obj.map ((Quotient.functor (homRel (P58.Etot ES))).map (singleTo u)) (elt2 X t1 t2) =
      elt X (Term.subst (S := SigC X) (Term.inclC X.ctx u) (fun _ x => match x with
        | .zero => t1
        | .succ .zero => t2)) := by
  refine CategoryTheory.Quotient.sound _ (fun s x => ?_)
  cases x with
  | zero => exact Provable.refl _
  | succ y => cases y

theorem elt2_surj (X : AlgPresentation P58.sig)
    (a : (quotAlg (P58.Etot ES) X).obj.obj (genObj (P58.Etot ES) presI)) :
    ∃ t1 t2, elt2 X t1 t2 = a := by
  obtain ⟨m, rfl⟩ : ∃ m₀, (Quotient.functor (homRel (fullEqns (P58.Etot ES) X))).map m₀ = a := ⟨Quot.out a, Quot.out_eq a⟩
  refine ⟨m Var.zero, m (Var.succ Var.zero), ?_⟩
  unfold elt2
  congr 1
  funext s' x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem elt2_congr {X : AlgPresentation P58.sig} {t1 t1' : Term (SigC X) [] (.inl Ent58.emp)}
    {t2 t2' : Term (SigC X) [] (.inl Ent58.dept)} (h1 : elt X t1 = elt X t1') (h2 : elt X t2 = elt X t2') :
    elt2 X t1 t2 = elt2 X t1' t2' := by
  have p1 := elt_prov h1
  have p2 := elt_prov h2
  refine CategoryTheory.Quotient.sound _ (fun s x => ?_)
  cases x with
  | zero => exact p1
  | succ y => cases y with
    | zero => exact p2
    | succ z => cases z


/-- Variant of Fig. 4 with `sec 1 := 6`, to separate `e'` from `e'.wrk.sec` in `I'`. -/
noncomputable def J59data : (AlgDB.Syntax.E58).TableData ES Mt58 :=
  { J58data with
    edge := fun {a b} e => match a, b, e with
      | _, _, Edge58.mgr => fun x => (AlgDB.Tests.Ex.jmgr x)
      | _, _, Edge58.wrk => fun x => (AlgDB.Tests.Ex.jwrk x)
      | _, _, Edge58.sec => fun x => (![2, 6, 4] : Fin 3 → Fin 7) x }

theorem J59_sat : J59data.interp.Sat ((AlgDB.Syntax.E58).Etot ES) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he) ρ
  · rcases he0 with rfl | rfl | rfl
    · show AlgDB.Tests.Ex.jmgr (AlgDB.Tests.Ex.jmgr (ρ Var.zero)) = AlgDB.Tests.Ex.jmgr (ρ Var.zero)
      exact (by decide : ∀ i : Fin 7, AlgDB.Tests.Ex.jmgr (AlgDB.Tests.Ex.jmgr i) = AlgDB.Tests.Ex.jmgr i) _
    · show AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jmgr (ρ Var.zero)) = AlgDB.Tests.Ex.jwrk (ρ Var.zero)
      exact (by decide : ∀ i : Fin 7, AlgDB.Tests.Ex.jwrk (AlgDB.Tests.Ex.jmgr i) = AlgDB.Tests.Ex.jwrk i) _
    · show AlgDB.Tests.Ex.jwrk ((![2, 6, 4] : Fin 3 → Fin 7) (ρ Var.zero)) = ρ Var.zero
      exact (by decide : ∀ i : Fin 3, AlgDB.Tests.Ex.jwrk ((![2, 6, 4] : Fin 3 → Fin 7) i) = i) _
  · show (e0.lhs.translateV _).eval J59data.interp ρ = (e0.rhs.translateV _).eval J59data.interp ρ
    refine (congrArg (Term.eval J59data.interp ρ) (translateV_inclSig _ e0.lhs)).trans
      (Eq.trans ?_ (congrArg (Term.eval J59data.interp ρ) (translateV_inclSig _ e0.rhs)).symm)
    exact (eval_embS_T J59data e0.lhs ρ).trans ((Mt58.property e0 he0 _).trans (eval_embS_T J59data e0.rhs ρ).symm)
  · rcases he with rfl
    have key : ∀ i : Fin 7, Mt58.obj.op TSym.le
        (env2 (J59data.att Att58.sal i) (J59data.att Att58.sal (AlgDB.Tests.Ex.jmgr i))) =
        Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
      intro i
      fin_cases i
      · exact row_num 250 250 (by norm_num)
      · exact row_num 200 400 (by norm_num)
      · exact row_num 300 300 (by norm_num)
      · exact row_num 400 400 (by norm_num)
      · exact row_num 100 250 (by norm_num)
      · exact row_150x
      · exact row_xx
    show Mt58.obj.op TSym.le _ = Mt58.obj.op TSym.top _
    refine Eq.trans (congrArg _ ?_) (Eq.trans (key (ρ Var.zero)) (congrArg _ ?_))
    · funext s v; cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v
    · funext s v; cases v

noncomputable def J59 : Instance ((AlgDB.Syntax.E58).schema ES) := J59data.toInstance J59_sat

noncomputable def J59_emp : J59.obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.emp)) ≃ Fin 7 :=
  J59data.sortEquiv J59_sat (.inl Ent58.emp)
noncomputable def J59_dept : J59.obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.dept)) ≃ Fin 3 :=
  J59data.sortEquiv J59_sat (.inl Ent58.dept)

theorem adminT_eval59 (ρ : Env J59data.interp.car GamI') : (adminT (Γ := GamI')).eval J59data.interp ρ = strC "Admin" := by
  unfold adminT
  refine (Term.eval_subst J59data.interp _ _ ρ).trans ?_
  refine (eval_embS_T J59data (strT (Γ := []) (word "Admin")) _).trans ?_
  exact eval_closed _ _

theorem topT_eval59 (ρ : Env J59data.interp.car GamI') :
    (topT : Term P58.sig GamI' (.inr TSort.bool)).eval J59data.interp ρ =
    Mt58.obj.op TSym.top (fun _ v => nomatch v) := by
  show Mt58.obj.op TSym.top _ = _
  congr 1; funext s v; cases v

theorem eq2_eval59 (ρ : Env J59data.interp.car GamI') :
    (leT (attT' Att58.sal (.var .zero)) (attT' Att58.sal (fkT' Edge58.sec (fkT' Edge58.wrk (.var .zero)))) :
      Term P58.sig GamI' (.inr TSort.bool)).eval J59data.interp ρ =
    Mt58.obj.op TSym.le (env2 (J59data.att Att58.sal (ρ Var.zero : Fin 7))
      (J59data.att Att58.sal ((![2, 6, 4] : Fin 3 → Fin 7) (AlgDB.Tests.Ex.jwrk (ρ Var.zero : Fin 7))))) := by
  show Mt58.obj.op TSym.le _ = _
  congr 1
  funext s v; cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v

def envOf59 (v : Fin 7) : Env J59data.interp.car GamI' := fun _ x =>
  match x with
  | .zero => v

theorem exists59 : ∃ m : I'58 ⟶ J59,
    J59_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero)) = 5 := by
  obtain ⟨m, hm⟩ := (instHom_range J59data J59_sat presI' (envOf59 5)).2 (by
    intro e he
    rcases he with rfl | rfl
    · refine Eq.trans ?_ (adminT_eval59 _).symm
      show J59data.att Att58.name (AlgDB.Tests.Ex.jwrk 5) = _
      have : AlgDB.Tests.Ex.jwrk 5 = 1 := by decide
      rw [this]; rfl
    · refine (eq2_eval59 _).trans (Eq.trans ?_ (topT_eval59 _).symm)
      exact row_150x)
  refine ⟨m, ?_⟩
  have hp : ptEnv J59data J59_sat presI' m = envOf59 (J59_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero))) := by
    funext s v
    cases v with
    | zero => exact (compat J59data J59_sat presI' m _ .zero).symm
    | succ v => cases v
  have := hp.symm.trans hm
  exact congrFun (congrFun this (.inl Ent58.emp)) Var.zero

theorem hom_edge59 {X : AlgPresentation P58.sig} (h : P58.instSem ES X ⟶ J59) {a b : Ent58} (e : a ⟶ b)
    (x : (P58.instSem ES X).obj.obj (P58.sortObj ES (.inl a))) :
    J59data.sortEquiv J59_sat (.inl b) (h.hom.app _ ((P58.instSem ES X).obj.map (P58.edgeArrow (ES := ES) e) x)) =
      J59data.edge e (J59data.sortEquiv J59_sat (.inl a) (h.hom.app _ x)) := by
  have n := ConcreteCategory.congr_hom (h.hom.naturality (P58.edgeArrow (ES := ES) e)) x
  have n' : h.hom.app _ ((P58.instSem ES X).obj.map (P58.edgeArrow (ES := ES) e) x) =
      J59.obj.map (P58.edgeArrow (ES := ES) e) (h.hom.app _ x) := n
  rw [n']
  exact SchemaPres.TableData.edge_spec J59data J59_sat e _

theorem sep59 : ∃ m : I'58 ⟶ J59,
    J59_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero)) ≠
    J59_emp (m.hom.app _ (secM presI' (wrkM presI' (genElem presI' (s := .inl Ent58.emp) .zero)))) := by
  obtain ⟨m, hm⟩ := exists59
  refine ⟨m, ?_⟩
  have h1 : J59_emp (m.hom.app _ (secM presI' (wrkM presI' (genElem presI' (s := .inl Ent58.emp) .zero)))) = 6 := by
    have a := hom_edge59 m (Edge58.sec : Ent58.dept ⟶ Ent58.emp) (wrkM presI' (genElem presI' (s := .inl Ent58.emp) .zero))
    have b := hom_edge59 m (Edge58.wrk : Ent58.emp ⟶ Ent58.dept) (genElem presI' (s := .inl Ent58.emp) .zero)
    change J59_emp _ = _ at a
    change J59_dept _ = _ at b
    refine a.trans ?_
    show (![2, 6, 4] : Fin 3 → Fin 7) (J59_dept _) = 6
    rw [b]
    show (![2, 6, 4] : Fin 3 → Fin 7) (AlgDB.Tests.Ex.jwrk (J59_emp _)) = 6
    erw [hm]; decide
  rw [h1, hm]; decide

end E618Rev

section E618Rev2
open AlgDB.Syntax.AlgPresentation

def cE' : Term (SigC presI') [] (.inl Ent58.emp) := cst (s := .inl Ent58.emp) (Var.zero : Var presI'.ctx _)
def wE' : Term (SigC presI') [] (.inl Ent58.dept) := fkC Edge58.wrk cE'
def TE' : Term (SigC presI') [] (.inl Ent58.emp) := fkC Edge58.sec wE'

theorem ax1' : Provable (fullEqns (P58.Etot ES) presI') (attC' (X := presI') Att58.name (fkC Edge58.wrk cE'))
    (Term.subst (S := SigC presI') (Term.inclC presI'.ctx (adminT (Γ := GamI'))) (fun _ x => (Term.var x).toConst)) := by
  have hax := Provable.ax (E := fullEqns (P58.Etot ES) presI')
    ((⟨GamI', .inr TSort.str, attT' Att58.name (fkT' Edge58.wrk (.var .zero)), adminT⟩ : Equation P58.sig).toConst (Γ := presI'.ctx) rfl)
    (Or.inr ⟨_, Or.inl rfl, rfl, rfl⟩)
  refine (congrArg (fun r => Provable (fullEqns (P58.Etot ES) presI') _ r) (Term.toConst_eq (adminT (Γ := GamI')))).mp ?_
  refine Provable.trans (Provable.congr _ (fun s x => ?_)) hax
  cases x with
  | zero =>
    refine Provable.congr _ (fun s x => ?_)
    cases x with
    | zero => exact Provable.refl _
    | succ y => cases y
  | succ y => cases y

theorem ax2' : Provable (fullEqns (P58.Etot ES) presI')
    (Term.app (S := SigC presI') (.inl (.inr (.inr TSym.le)))
      (Term.args2 (attC' (X := presI') Att58.sal cE') (attC' (X := presI') Att58.sal (fkC Edge58.sec wE'))))
    (Term.subst (S := SigC presI') (Term.inclC presI'.ctx (topT (Γ := GamI'))) (fun _ x => (Term.var x).toConst)) := by
  have hax := Provable.ax (E := fullEqns (P58.Etot ES) presI')
    ((⟨GamI', .inr TSort.bool, leT (attT' Att58.sal (.var .zero))
      (attT' Att58.sal (fkT' Edge58.sec (fkT' Edge58.wrk (.var .zero)))), topT⟩ : Equation P58.sig).toConst (Γ := presI'.ctx) rfl)
    (Or.inr ⟨_, Or.inr rfl, rfl, rfl⟩)
  refine (congrArg (fun r => Provable (fullEqns (P58.Etot ES) presI') _ r) (Term.toConst_eq (topT (Γ := GamI')))).mp ?_
  refine Provable.trans (Provable.congr _ (fun s x => ?_)) hax
  cases x with
  | zero =>
    refine Provable.congr _ (fun s x => ?_)
    cases x with
    | zero => exact Provable.refl _
    | succ y => cases y
  | succ x => cases x with
    | zero =>
      refine Provable.congr _ (fun s x => ?_)
      cases x with
      | succ y => cases y
      | zero =>
        refine Provable.congr _ (fun s x => ?_)
        cases x with
        | succ y => cases y
        | zero =>
          refine Provable.congr _ (fun s x => ?_)
          cases x with
          | zero => exact Provable.refl _
          | succ y => cases y
    | succ y => cases y

theorem mem_of_prov (t1 : Term (SigC presI') [] (.inl Ent58.emp)) (t2 : Term (SigC presI') [] (.inl Ent58.dept))
    (h1 : Provable (fullEqns (P58.Etot ES) presI') (attC' (X := presI') Att58.name (fkC Edge58.wrk t1))
      (Term.subst (S := SigC presI') (Term.inclC presI'.ctx (adminT (Γ := GamI'))) (fun _ x => (Term.var x).toConst)))
    (h2 : Provable (fullEqns (P58.Etot ES) presI')
      (Term.app (S := SigC presI') (.inl (.inr (.inr TSym.le)))
        (Term.args2 (attC' (X := presI') Att58.sal t1) (attC' (X := presI') Att58.sal (fkC Edge58.sec t2))))
      (Term.subst (S := SigC presI') (Term.inclC presI'.ctx (topT (Γ := GamI'))) (fun _ x => (Term.var x).toConst))) :
    elt2 presI' t1 t2 ∈ presI.solSet (P58.Etot ES) (quotAlg (P58.Etot ES) presI') := by
  intro e he
  rcases he with rfl | rfl
  · refine (map_elt2 _ _ _).trans (Eq.trans ?_ (map_elt2 _ _ _).symm)
    refine elt_eq ?_
    erw [sub_att, sub_fk]
    exact h1.trans (prov_of_eq (admin_closed _ _))
  · refine (map_elt2 _ _ _).trans (Eq.trans ?_ (map_elt2 _ _ _).symm)
    refine elt_eq ?_
    refine (prov_of_eq (sub_le _ _ _)).trans ?_
    refine Provable.trans (Provable.congr _ (fun s x => ?_)) (h2.trans (prov_of_eq (topT_subst _ _)))
    cases x with
    | zero => exact prov_of_eq (sub_att _ _ _)
    | succ x => cases x with
      | succ y => cases y
      | zero => exact prov_of_eq ((sub_att _ _ _).trans (congrArg _ (sub_fk _ _ _)))

theorem mem_cE : elt2 presI' cE' wE' ∈ presI.solSet (P58.Etot ES) (quotAlg (P58.Etot ES) presI') :=
  mem_of_prov _ _ ax1' ax2'

def salT'' (t : Term (SigC presI') [] (.inl Ent58.emp)) : Term (SigC presI') [] (.inr TSort.int) := attC' Att58.sal t

theorem mem_TE : elt2 presI' TE' wE' ∈ presI.solSet (P58.Etot ES) (quotAlg (P58.Etot ES) presI') := by
  refine mem_of_prov _ _ ?_ ?_
  · have hc : Provable (fullEqns (P58.Etot ES) presI') (attC' (X := presI') Att58.name (fkC Edge58.wrk TE'))
        (attC' (X := presI') Att58.name (fkC Edge58.wrk cE')) := by
      refine Provable.congr _ (fun s x => ?_)
      cases x with
      | succ y => cases y
      | zero => exact prov_wsw presI' (fkC Edge58.wrk cE')
    exact hc.trans ax1'
  · have hr := Provable.subst (Provable.inclC (E := P58.Etot ES) presI'.ctx (F := fullEqns (P58.Etot ES) presI')
      (fun e he => Or.inl ⟨e, he, rfl⟩) refl0)
      (fun _ x => match x with | .zero => salT'' TE')
    refine Provable.trans (Provable.congr _ (fun s x => ?_)) (hr.trans (prov_of_eq (topT_subst _ _)))
    cases x with
    | zero => exact Provable.refl _
    | succ x => cases x with
      | succ y => cases y
      | zero => exact Provable.refl _


theorem exists58 : ∃ m : I'58 ⟶ J58,
    J58_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero)) = 5 := by
  obtain ⟨m, hm⟩ := (instHom_range J58data J58_sat presI' (envOf' 5)).2 (by
    intro e he
    rcases he with rfl | rfl
    · refine Eq.trans ?_ (adminT_eval' _).symm
      show J58data.att Att58.name (AlgDB.Tests.Ex.jwrk 5) = _
      have : AlgDB.Tests.Ex.jwrk 5 = 1 := by decide
      rw [this]; rfl
    · refine (eq2_eval' _).trans (Eq.trans ?_ (topT_eval' _).symm)
      exact row_num 150 150 (by norm_num))
  refine ⟨m, ?_⟩
  have hp : ptEnv J58data J58_sat presI' m = envOf' (J58_emp (m.hom.app _ (genElem presI' (s := .inl Ent58.emp) .zero))) :=
    ptEnv_eq' m
  have := hp.symm.trans hm
  exact congrFun (congrFun this (.inl Ent58.emp)) Var.zero

theorem proj1 (t1 : Term (SigC presI') [] (.inl Ent58.emp)) (t2 : Term (SigC presI') [] (.inl Ent58.dept)) :
    (quotAlg (P58.Etot ES) presI').obj.map ((Quotient.functor (homRel (P58.Etot ES))).map
      (singleTo (Term.var (Var.zero : Var presI.ctx (.inl Ent58.emp)) : Term P58.sig presI.ctx (.inl Ent58.emp))))
      (elt2 presI' t1 t2) = elt presI' t1 := by
  refine (map_elt2 _ _ _).trans ?_
  exact elt_eq (Provable.refl _)

theorem proj2 (t1 : Term (SigC presI') [] (.inl Ent58.emp)) (t2 : Term (SigC presI') [] (.inl Ent58.dept)) :
    (quotAlg (P58.Etot ES) presI').obj.map ((Quotient.functor (homRel (P58.Etot ES))).map
      (singleTo (Term.var (Var.succ Var.zero : Var presI.ctx (.inl Ent58.dept)) : Term P58.sig presI.ctx (.inl Ent58.dept))))
      (elt2 presI' t1 t2) = elt presI' t2 := by
  refine (map_elt2 _ _ _).trans ?_
  exact elt_eq (Provable.refl _)

noncomputable def Phi (f : I58 ⟶ I'58) : I'58.obj.obj (P58.sortObj ES (.inl Ent58.emp)) :=
  f.hom.app _ (genElem presI (s := .inl Ent58.emp) .zero)

theorem Phi_pt (f : I58 ⟶ I'58) (t1 : Term (SigC presI') [] (.inl Ent58.emp))
    (t2 : Term (SigC presI') [] (.inl Ent58.dept)) (h : ptOfP presI presI' f = elt2 presI' t1 t2) :
    Phi f = elt presI' t1 := by
  unfold Phi
  refine (R_gen_app presI presI' f Ent58.emp .zero).trans ?_
  rw [h]
  exact proj1 t1 t2

theorem Psi_pt (f : I58 ⟶ I'58) (t1 : Term (SigC presI') [] (.inl Ent58.emp))
    (t2 : Term (SigC presI') [] (.inl Ent58.dept)) (h : ptOfP presI presI' f = elt2 presI' t1 t2) :
    f.hom.app _ (genElem presI (s := .inl Ent58.dept) (.succ .zero)) = elt presI' t2 := by
  refine (R_gen_app presI presI' f Ent58.dept (.succ .zero)).trans ?_
  rw [h]
  exact proj2 t1 t2

end E618Rev2

section E618Rev3
open AlgDB.Syntax.AlgPresentation

theorem Phi_hom (f : I58 ⟶ I'58) : ∃ t1 t2, ptOfP presI presI' f = elt2 presI' t1 t2 := by
  obtain ⟨t1, t2, h⟩ := elt2_surj presI' (ptOfP presI presI' f)
  exact ⟨t1, t2, h.symm⟩

open AlgDB.Tests.Ex in
theorem Phi_good (f : I58 ⟶ I'58) :
    Phi f = genElem presI' (s := .inl Ent58.emp) .zero ∨
    Phi f = secM presI' (wrkM presI' (genElem presI' (s := .inl Ent58.emp) .zero)) := by
  obtain ⟨t1, t2, h⟩ := Phi_hom f
  have g1 : GoodE' (Phi f) := by rw [Phi_pt f t1 t2 h]; exact gen_good' t1
  have g2 : GoodD' (f.hom.app _ (genElem presI (s := .inl Ent58.dept) (.succ .zero))) := by
    rw [Psi_pt f t1 t2 h]; exact gen_good' t2
  obtain ⟨m, hm⟩ := exists58
  have hv : salN (J58_emp (m.hom.app _ (Phi f))) ≤
      salN (jsec (J58_dept (m.hom.app _ (f.hom.app _ (genElem presI (s := .inl Ent58.dept) (.succ .zero)))))) :=
    (valid_of_exists (f ≫ m)).2
  have hd : J58_dept (m.hom.app _ (f.hom.app _ (genElem presI (s := .inl Ent58.dept) (.succ .zero)))) = jwrk 5 := by
    rw [g2]
    exact (hom_wrk m _).trans (congrArg jwrk hm)
  rw [hd] at hv
  rcases g1 with hx | hx | hx | hx
  · exact Or.inl hx
  · exfalso
    have : J58_emp (m.hom.app _ (Phi f)) = jmgr 5 := by
      rw [hx]; exact (hom_mgr m _).trans (congrArg jmgr hm)
    rw [this] at hv
    exact absurd hv (by decide +kernel)
  · exact Or.inr hx
  · exfalso
    have : J58_emp (m.hom.app _ (Phi f)) = jmgr (jsec (jwrk 5)) := by
      rw [hx]
      exact (hom_mgr m _).trans (congrArg jmgr ((hom_sec m _).trans (congrArg jsec
        ((hom_wrk m _).trans (congrArg jwrk hm)))))
    rw [this] at hv
    exact absurd hv (by decide +kernel)

theorem Phi_inj : Function.Injective Phi := by
  intro f g h
  apply ptOfP_inj presI presI'
  obtain ⟨t1, t2, hf⟩ := Phi_hom f
  obtain ⟨s1, s2, hg⟩ := Phi_hom g
  have e1 : elt presI' t1 = elt presI' s1 := by
    rw [← Phi_pt f t1 t2 hf, ← Phi_pt g s1 s2 hg]; exact h
  have g2f : GoodD' (f.hom.app _ (genElem presI (s := .inl Ent58.dept) (.succ .zero))) := by
    rw [Psi_pt f t1 t2 hf]; exact gen_good' t2
  have g2g : GoodD' (g.hom.app _ (genElem presI (s := .inl Ent58.dept) (.succ .zero))) := by
    rw [Psi_pt g s1 s2 hg]; exact gen_good' s2
  have e2 : elt presI' t2 = elt presI' s2 := by
    rw [← Psi_pt f t1 t2 hf, ← Psi_pt g s1 s2 hg]
    exact g2f.trans g2g.symm
  rw [hf, hg]
  exact elt2_congr e1 e2

noncomputable def eT' : I'58.obj.obj (P58.sortObj ES (.inl Ent58.emp)) :=
  secM presI' (wrkM presI' (genElem presI' (s := .inl Ent58.emp) .zero))

theorem eT'_eq : eT' = elt presI' TE' := by
  unfold eT' secM wrkM
  erw [genElem_eq presI']
  erw [edge_elt, edge_elt]
  rfl

theorem Phi_range : Set.range Phi = {genElem presI' (s := .inl Ent58.emp) .zero, eT'} := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    rcases Phi_good f with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro hx
    rcases hx with rfl | rfl
    · obtain ⟨f, hf⟩ := ptOfP_surj presI presI' (elt2 presI' cE' wE') mem_cE
      exact ⟨f, (Phi_pt f cE' wE' hf).trans (genElem_eq presI' _).symm⟩
    · obtain ⟨f, hf⟩ := ptOfP_surj presI presI' (elt2 presI' TE' wE') mem_TE
      exact ⟨f, (Phi_pt f TE' wE' hf).trans eT'_eq.symm⟩

theorem e_ne_eT' : genElem presI' (s := .inl Ent58.emp) .zero ≠ eT' := by
  intro h
  obtain ⟨m, hm⟩ := sep59
  exact hm (congrArg (fun x => J59_emp (m.hom.app _ x)) h)

end E618Rev3

/-- Likely-intended direction: exactly two transforms `I → I'`. -/
theorem E6_18_paper_reverse : Nat.card (I58 ⟶ I'58) = 2 := by
  rw [Nat.card_congr (Equiv.ofInjective Phi Phi_inj), Phi_range, Nat.card_coe_set_eq]
  exact Set.ncard_pair e_ne_eT'

end AlgDB.Paper.E6_17_paper
