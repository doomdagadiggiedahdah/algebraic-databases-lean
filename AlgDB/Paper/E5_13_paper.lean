import AlgDB.Pres.TypeSide
import AlgDB.Pres.Schema
import AlgDB.Pres.Twin
import AlgDB.Paper.E5_4
import AlgDB.Paper.D5_11
import AlgDB.Syntax.Conservative
import AlgDB.Syntax.ConsPure
import AlgDB.Syntax.ConsReduct
import AlgDB.Paper.D4_46_aux

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

namespace SchemaPres

variable {S : Signature.{u}} (ES : Set (Equation S)) (P Q : SchemaPres S)

/-- graph part as presentation in `APr` -/
def gPres : APr.{u} := ⟨Signature.ofQuiver P.V, P.cat.eqns⟩
def tPres : APr.{u} := ⟨P.sig, P.Etot ES⟩
def sPres : APr.{u} := ⟨S, ES⟩

def inclG : gPres P ⟶ tPres ES P :=
  ⟨Signature.Hom.toKHom P.prof.sig.inclGraph, ProfPresentation.inclGraph_resp ES P.prof⟩
def inclS : sPres ES ⟶ tPres ES P :=
  ⟨Signature.Hom.toKHom P.prof.sig.inclSig, ProfPresentation.inclSig_resp ES P.prof⟩


/-- A morphism of schema presentations over the same typeside `(Σ, E_Σ)`: Kleisli translations of
the graph part and of `Ξ̃`, compatible with the inclusions of `G` and `Σ`. -/
structure PresMor where
  KG : gPres P ⟶ gPres Q
  KT : tPres ES P ⟶ tPres ES Q
  comm_g : inclG ES P ≫ KT = KG ≫ inclG ES Q
  comm_s : inclS ES P ≫ KT = inclS ES Q

variable {ES P Q} (m : PresMor ES P Q)

/-- Entity functor. -/
def PresMor.entMap : P.Ent ⥤ Q.Ent where
  obj X := ⟨(cxtMap m.KG).obj X.obj, by
    obtain ⟨⟨⟨Γ⟩⟩, a, h⟩ := X
    change Γ = [a] at h
    subst h
    exact ⟨m.KG.toKHom.onSrt a, rfl⟩⟩
  map f := ObjectProperty.homMk ((cxtMap m.KG).map f.hom)
  map_id _ := by apply ObjectProperty.hom_ext; exact (cxtMap m.KG).map_id _
  map_comp _ _ := by apply ObjectProperty.hom_ext; exact (cxtMap m.KG).map_comp _ _

theorem PresMor.entMap_ι : m.entMap ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ ⋙ cxtMap m.KG := rfl

/-- generic transport of a profunctor along compatible functors -/
def profNat {A1 A2 D1 D2 B : Type*} [Category A1] [Category A2] [Category D1] [Category D2]
    [Category B] (K : D1 ⥤ D2) (L1 : A1 ⥤ D1) (M1 : B ⥤ D1) (F : A1 ⥤ A2) (L2 : A2 ⥤ D2)
    (M2 : B ⥤ D2) (eL : L1 ⋙ K ≅ F ⋙ L2) (eM : M1 ⋙ K ≅ M2) :
    (L1.op ⋙ coyoneda ⋙ (Functor.whiskeringLeft B D1 (Type _)).obj M1) ⟶
      F.op ⋙ (L2.op ⋙ coyoneda ⋙ (Functor.whiskeringLeft B D2 (Type _)).obj M2) where
  app a :=
    { app := fun Γ => TypeCat.ofHom fun f => eL.inv.app a.unop ≫ K.map f ≫ eM.hom.app Γ
      naturality := by
        intro Γ Γ' g
        ext f
        have := eM.hom.naturality g
        simp only [Functor.comp_map] at this
        change eL.inv.app a.unop ≫ K.map (f ≫ M1.map g) ≫ eM.hom.app Γ' =
          (eL.inv.app a.unop ≫ K.map f ≫ eM.hom.app Γ) ≫ M2.map g
        simp only [K.map_comp, Category.assoc]
        rw [this] }
  naturality := by
    intro a b p
    ext Γ f
    have := eL.inv.naturality p.unop
    simp only [Functor.comp_map] at this
    change eL.inv.app b.unop ≫ K.map (L1.map p.unop ≫ f) ≫ eM.hom.app Γ =
      L2.map (F.map p.unop) ≫ (eL.inv.app a.unop ≫ K.map f ≫ eM.hom.app Γ)
    simp only [K.map_comp, Category.assoc]
    rw [← Category.assoc (L2.map _), this]
    simp only [Category.assoc]

theorem PresMor.eqL : (ObjectProperty.ι _ ⋙ P.prof.graphIncl ES) ⋙ cxtMap m.KT =
    m.entMap ⋙ (ObjectProperty.ι _ ⋙ Q.prof.graphIncl ES) := by
  have h : cxtMap (inclG ES P ≫ m.KT) = cxtMap (m.KG ≫ inclG ES Q) := congrArg cxtMap m.comm_g
  rw [cxtMap_comp, cxtMap_comp] at h
  exact congrArg (fun H => (ObjectProperty.ι _ : P.Ent ⥤ _) ⋙ H) h

theorem PresMor.eqM : P.prof.sigIncl ES ⋙ cxtMap m.KT = Q.prof.sigIncl ES := by
  have h : cxtMap (inclS ES P ≫ m.KT) = cxtMap (inclS ES Q) := congrArg cxtMap m.comm_s
  rw [cxtMap_comp] at h
  exact h

/-- The schema mapping induced by a morphism of presentations. -/
def PresMor.toMapping : SchemaMapping (P.schema ES) (Q.schema ES) where
  E := m.entMap
  O := profNat (cxtMap m.KT) (ObjectProperty.ι _ ⋙ P.prof.graphIncl ES) (P.prof.sigIncl ES)
    m.entMap (ObjectProperty.ι _ ⋙ Q.prof.graphIncl ES) (Q.prof.sigIncl ES)
    (eqToIso m.eqL) (eqToIso m.eqM)

/-- The class of a term `(x : a) ⊢ t : τ` as an observable on `a`. -/
def obsClass {ES : Set (Equation S)} {P : SchemaPres S} (a : P.V) (τ : S.Srt) (t : Term P.sig [Sum.inl a] (Sum.inr τ)) :
    ((P.schema ES).O.obj (op (P.entObj a))).obj ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) :=
  (Quotient.functor (homRel (P.Etot ES))).map
    (X := ⟨[Sum.inl a]⟩) (Y := ⟨[Sum.inr τ]⟩) (CtxHom.single t)

/-- The generating attribute `att` as the term `x.att`. -/
def attGen {P : SchemaPres S} (att : P.prof.sig.Att) :
    Term P.sig [Sum.inl (P.prof.sig.src att)] (Sum.inr (P.prof.sig.tgt att)) :=
  Term.app (S := P.sig) (Sum.inr (Sum.inl att)) (Term.args1 (Term.var Var.zero))

section Build

variable (kg : KHom (Signature.ofQuiver P.V) (Signature.ofQuiver Q.V))
  (α : ∀ att : P.prof.sig.Att,
    Term Q.sig [Sum.inl (kg.onSrt (P.prof.sig.src att))] (Sum.inr (P.prof.sig.tgt att)))

/-- The `Ξ̃`-translation determined by graph data `kg` and attribute images `α`. -/
def buildKT : KHom P.sig Q.sig where
  onSrt := Sum.map kg.onSrt id
  onSym
    | .inl ⟨a, b, e⟩ => (kg.onSym ⟨a, b, e⟩).translateV (Signature.Hom.toKHom Q.prof.sig.inclGraph)
    | .inr (.inl att) => α att
    | .inr (.inr f) =>
      have h : List.map (Sum.map kg.onSrt id) (List.map Sum.inr (S.dom f)) =
          List.map Sum.inr (S.dom f) := by
        simp [List.map_map, Function.comp_def]
      h ▸ (Signature.Hom.toKHom Q.prof.sig.inclSig).onSym f


theorem sub_hcast {T : Signature.{u}} (g : T.Sym) {A Δ : Ctx T} (h : A = T.dom g) (σ : CtxHom Δ A) :
    Term.subst (h ▸ (Term.app g (fun s x => Term.var x) : Term T (T.dom g) (T.cod g)) : Term T A (T.cod g)) σ =
      Term.app g (fun s x => σ (cast (congrArg (fun l => Var l s) h.symm) x)) := by
  subst h; rfl

theorem comm_s_aux : (Signature.Hom.toKHom P.prof.sig.inclSig).comp (SchemaPres.buildKT kg α) =
    Signature.Hom.toKHom Q.prof.sig.inclSig := by
  show KHom.mk _ _ = KHom.mk _ _
  congr 1
  funext f
  show Term.translate (SchemaPres.buildKT kg α) _
      (Term.app (S := P.sig) (Sum.inr (Sum.inr f)) (fun s x => Term.var x)) =
    Term.app (S := Q.sig) (Sum.inr (Sum.inr f)) (fun s x => Term.var x)
  have h : List.map (SchemaPres.buildKT kg α).onSrt (P.sig.dom (Sum.inr (Sum.inr f))) =
      Q.sig.dom (Sum.inr (Sum.inr f)) := by
    show List.map (Sum.map kg.onSrt id) (List.map Sum.inr (S.dom f)) = List.map Sum.inr (S.dom f)
    simp [List.map_map, Function.comp_def]
  refine Eq.trans (sub_hcast (T := Q.sig) (Sum.inr (Sum.inr f)) h _) ?_
  congr 1
  funext s x
  obtain ⟨s1, y, rfl, hx⟩ := Var.map_surj (SchemaPres.buildKT kg α).onSrt
    (P.sig.dom (Sum.inr (Sum.inr f))) (cast (congrArg (fun l => Var l s) h.symm) x)
  have hx' : Var.map (SchemaPres.buildKT kg α).onSrt y =
      cast (congrArg (fun l => Var l _) h.symm) x := hx
  have hx2 : x = cast (congrArg (fun l => Var l _) h) (Var.map (SchemaPres.buildKT kg α).onSrt y) := by
    rw [hx']
    exact (AlgDB.Syntax.castVar_rt h x).symm
  rw [← hx']
  erw [ofMap_map_var]
  rw [hx2]
  exact congrArg Term.var (eq_of_heq ((Var.heq_mapComp_map _ _ _ y).trans (cast_heq _ _).symm))

theorem comm_g_aux : (Signature.Hom.toKHom P.prof.sig.inclGraph).comp (SchemaPres.buildKT kg α) =
    kg.comp (Signature.Hom.toKHom Q.prof.sig.inclGraph) := by
  show KHom.mk _ _ = KHom.mk _ _
  congr 1
  funext ⟨a, b, e⟩
  show Term.translate (SchemaPres.buildKT kg α) _
      (Term.app (S := P.sig) (Sum.inl ⟨a, b, e⟩) (fun s x => Term.var x)) = _
  show Term.subst (Term.translateV (Signature.Hom.toKHom Q.prof.sig.inclGraph) (kg.onSym ⟨a, b, e⟩)) _ = _
  unfold Term.translateV
  refine (KHom.subst_translate _ _ _ _).trans ?_
  congr 1
  funext s y
  cases y with
  | zero => rfl
  | succ y => exact nomatch y

theorem translateV_comp_heq {S T U : Signature.{u}} (F : KHom S T) (G : KHom T U) {Γ : Ctx S}
    {s : S.Srt} (t : Term S Γ s) :
    HEq (t.translateV (F.comp G)) ((t.translateV F).translateV G) := by
  rw [Term.translateV_comp, Term.translate_eq_subst]
  refine Term.rename_heq (List.map_map).symm _ ?_ _
  intro s' y
  obtain ⟨s0, x, rfl, hx⟩ := Var.map_surj G.onSrt (Γ.map F.onSrt) y
  rw [← hx]
  erw [ofMap_map_var]
  exact heq_termVar (List.map_map).symm
    (Var.heq_mapComp_map F.onSrt G.onSrt Γ x)

theorem prov_heq {S : Signature.{u}} {E : Set (Equation S)} {Δ1 Δ2 : Ctx S} (e : Δ1 = Δ2) {s : S.Srt}
    {a a' : Term S Δ1 s} {b b' : Term S Δ2 s} (ha : HEq a b) (ha' : HEq a' b')
    (h : Provable E a a') : Provable E b b' := by
  subst e
  rw [← eq_of_heq ha, ← eq_of_heq ha']; exact h

theorem prov_of_comp {S T U : Signature.{u}} {F : KHom S T} {G : KHom T U} {E : Set (Equation U)}
    {Γ : Ctx S} {s : S.Srt} {t t' : Term S Γ s}
    (h : Provable E (t.translateV (F.comp G)) (t'.translateV (F.comp G))) :
    Provable E ((t.translateV F).translateV G) ((t'.translateV F).translateV G) :=
  prov_heq (List.map_map).symm (translateV_comp_heq F G t) (translateV_comp_heq F G t') h


/-- HELPER (to prove): `buildKT` respects the equations; graph and `Σ` parts follow from
`respG`, the `Σ`-part by `Provable.ax`, the profunctor equations by `respO`. -/
theorem buildKT_resp (respG : kg.Resp P.cat.eqns Q.cat.eqns)
    (respO : ∀ e ∈ P.prof.eqns, Provable (Q.Etot ES)
      (e.lhs.translateV (SchemaPres.buildKT kg α)) (e.rhs.translateV (SchemaPres.buildKT kg α))) : (SchemaPres.buildKT kg α).Resp (P.Etot ES) (Q.Etot ES) := by
  intro e he
  rcases he with (⟨e0, h0, rfl⟩ | ⟨e0, h0, rfl⟩) | ho
  · have hc := comm_g_aux kg α
    have hr : ((Signature.Hom.toKHom P.prof.sig.inclGraph).comp (SchemaPres.buildKT kg α)).Resp
        P.cat.eqns (Q.Etot ES) := by
      rw [hc]
      exact KHom.Resp.comp respG (ProfPresentation.inclGraph_resp ES Q.prof)
    exact prov_of_comp (hr e0 h0)
  · have hc := comm_s_aux kg α
    have hr : ((Signature.Hom.toKHom P.prof.sig.inclSig).comp (SchemaPres.buildKT kg α)).Resp
        ES (Q.Etot ES) := by
      rw [hc]
      exact ProfPresentation.inclSig_resp ES Q.prof
    exact prov_of_comp (hr e0 h0)
  · exact respO e ho


/-- HELPER (to prove): `inclGraph_P ≫ buildKT = kg ≫ inclGraph_Q`. -/
theorem buildKT_comm_g : (Signature.Hom.toKHom P.prof.sig.inclGraph).comp (SchemaPres.buildKT kg α) =
    kg.comp (Signature.Hom.toKHom Q.prof.sig.inclGraph) :=
  comm_g_aux kg α

/-- HELPER (to prove): `inclSig_P ≫ buildKT = inclSig_Q`. -/
theorem buildKT_comm_s : (Signature.Hom.toKHom P.prof.sig.inclSig).comp (SchemaPres.buildKT kg α) =
    Signature.Hom.toKHom Q.prof.sig.inclSig :=
  comm_s_aux kg α

/-- A morphism of schema presentations from graph data and attribute images. -/
def PresMor.build (respG : kg.Resp P.cat.eqns Q.cat.eqns)
    (respO : ∀ e ∈ P.prof.eqns, Provable (Q.Etot ES)
      (e.lhs.translateV (SchemaPres.buildKT kg α)) (e.rhs.translateV (SchemaPres.buildKT kg α))) :
    PresMor ES P Q where
  KG := ⟨kg, respG⟩
  KT := ⟨SchemaPres.buildKT kg α, buildKT_resp kg α respG respO⟩
  comm_g := PresHom.ext (buildKT_comm_g kg α)
  comm_s := PresHom.ext (buildKT_comm_s kg α)

/-- HELPER (to prove): the action of the induced mapping on a generating attribute. -/
theorem build_att (respG : kg.Resp P.cat.eqns Q.cat.eqns)
    (respO : ∀ e ∈ P.prof.eqns, Provable (Q.Etot ES)
      (e.lhs.translateV (SchemaPres.buildKT kg α)) (e.rhs.translateV (SchemaPres.buildKT kg α)))
    (att : P.prof.sig.Att) :
    (((PresMor.build kg α respG respO).toMapping.O.app (op (P.entObj (P.prof.sig.src att)))).app
        ((Quotient.functor (homRel ES)).obj ⟨[P.prof.sig.tgt att]⟩))
      (obsClass (ES := ES) (P := P) (P.prof.sig.src att) (P.prof.sig.tgt att) (attGen att)) =
    obsClass (ES := ES) (P := Q) (kg.onSrt (P.prof.sig.src att)) (P.prof.sig.tgt att) (α att) := by
  unfold PresMor.toMapping profNat obsClass
  simp only [eqToIso]
  simp only [eqToHom_app]
  erw [eqToHom_app]
  change 𝟙 _ ≫ (Quotient.functor (homRel (Etot ES Q))).map
      (CtxHom.translate (buildKT kg α) (CtxHom.single (attGen att))) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  congr 1
  funext s x
  cases x with
  | zero =>
    show Term.translateV (buildKT kg α) (attGen att) = α att
    unfold attGen Term.translateV
    simp only [Term.translate]
    refine Eq.trans (congrArg (Term.subst (α att)) (?_ : _ = CtxHom.id _)) (Term.subst_id _)
    funext s x
    cases x with
    | zero => rfl
    | succ y => cases y
  | succ y => cases y


end Build

end SchemaPres

/-! ## Examples 5.7, 5.13, 5.14

**Fig. 2 erratum (all examples below).** The typeside of Fig. 2 as printed is inconsistent
(`TypeSide.TypeEqs_inconsistent`); the corrected equation set is `TypeSide.TypeEqs_strict_paper`.
Every statement is therefore parametrised over `ES : Set (Equation TypeSig)` with
`hM : stdInterp.Sat ES`, instantiable with `TypeEqs_strict_paper`, as in `presented_iso_twin`. Where
the literal Fig. 2 reading would change a claim, this is noted on that declaration. -/

namespace E513

open TypeSide

/-! ### Example 5.7: the unit schema -/

/-- The single vertex of `U`. -/
inductive UVtx : Type u | star

instance : Quiver.{u} UVtx.{u} := ⟨fun _ _ => PEmpty.{u + 1}⟩

/-- **Example 5.7** presentation of `U`: one vertex, no edges, no attributes, no equations. -/
def UPres (S : Signature.{u}) : SchemaPres S where
  cat :=
    { V := UVtx.{u}
      quiver := inferInstance
      eqns := ∅
      unary := fun _ h => h.elim }
  prof :=
    { sig := { Att := PEmpty.{u + 1}, src := fun a => a.elim, tgt := fun a => a.elim }
      eqns := ∅
      isProf := fun _ h => h.elim }

section Model

variable {S : Signature.{u}} (ES : Set (Equation S))

abbrev uSig (S : Signature.{u}) : ProfSig UVtx.{u} S := (UPres S).prof.sig

def uCar : (uSig S).tilde.Srt → Type u :=
  Sum.elim (fun _ => PUnit.{u + 1}) (fun s => Quotient (sigSetoid ES ([] : Ctx S) s))

noncomputable def uOp : (f : (uSig S).tilde.Sym) →
    Env (uCar ES) ((uSig S).tilde.dom f) → uCar ES ((uSig S).tilde.cod f)
  | .inl e, _ => PEmpty.elim (show PEmpty.{u + 1} from e.2.2)
  | .inr (.inl att), _ => PEmpty.elim (show PEmpty.{u + 1} from att)
  | .inr (.inr f), ρ =>
    (Quotient.mk (sigSetoid ES ([] : Ctx S) (S.cod f))
      (Term.app f (fun s0 y =>
        Quotient.out (s := sigSetoid ES ([] : Ctx S) s0) (ρ (s := .inr s0) (Var.map Sum.inr y)))) :
      Quotient (sigSetoid ES ([] : Ctx S) (S.cod f)))

noncomputable def uModel : Interp (uSig S).tilde := ⟨uCar ES, uOp ES⟩

noncomputable def uSubst {Δ : Ctx S} (ρ : Env (uModel ES).car (Δ.map Sum.inr)) :
    CtxHom ([] : Ctx S) Δ := fun s0 y =>
  Quotient.out (s := sigSetoid ES ([] : Ctx S) s0) (ρ (s := .inr s0) (Var.map Sum.inr y))

theorem u_eval_embS {Δ : Ctx S} (ρ : Env (uModel ES).car (Δ.map Sum.inr)) {s : S.Srt}
    (u : Term S Δ s) :
    (embS (uSig S) u).eval (uModel ES) ρ =
      (Quotient.mk (sigSetoid ES ([] : Ctx S) s) (u.subst (uSubst ES ρ)) :
        Quotient (sigSetoid ES ([] : Ctx S) s)) := by
  induction u with
  | var x =>
    show ρ (Var.map Sum.inr x) = Quotient.mk _ (uSubst ES ρ x)
    exact (Quotient.out_eq (s := sigSetoid ES ([] : Ctx S) _) (ρ (Var.map Sum.inr x))).symm
  | app f a ih =>
    show Quotient.mk _ (Term.app f (fun s0 y => Quotient.out (s := sigSetoid ES ([] : Ctx S) s0)
        (Term.eval (uModel ES) ρ
          (CtxHom.ofMap (T := (uSig S).tilde) Sum.inr (S.dom f) (fun _ y => embS (uSig S) (a y))
            (Var.map Sum.inr y))))) =
      Quotient.mk _ (Term.app f (fun _ y => (a y).subst (uSubst ES ρ)))
    apply Quotient.sound
    refine Provable.congr f (fun s0 y => ?_)
    have e1 : Term.eval (uModel ES) ρ
        (CtxHom.ofMap (T := (uSig S).tilde) Sum.inr (S.dom f) (fun _ y => embS (uSig S) (a y))
          (Var.map Sum.inr y)) =
        (Quotient.mk (sigSetoid ES ([] : Ctx S) s0) ((a y).subst (uSubst ES ρ)) :
          Quotient (sigSetoid ES ([] : Ctx S) s0)) := by
      have h0 : CtxHom.ofMap (T := (uSig S).tilde) Sum.inr (S.dom f)
          (fun _ y => embS (uSig S) (a y)) (Var.map Sum.inr y) = embS (uSig S) (a y) :=
        ofMap_map_var _ _ _ y
      exact (congrArg (fun t => Term.eval (uModel ES) ρ t) h0).trans (ih y)
    show Provable ES (Quotient.out (s := sigSetoid ES ([] : Ctx S) s0) _) _
    rw [e1]
    exact Quotient.exact (Quotient.out_eq (s := sigSetoid ES ([] : Ctx S) s0) _)

theorem u_sat : (uModel ES).Sat ((UPres S).Etot ES) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he)
  · exact absurd (show e0 ∈ (∅ : Set _) from he0) (Set.notMem_empty _)
  · intro ρ
    have l1 := (congrArg (Term.eval (uModel ES) ρ) (translateV_inclSig (uSig S) e0.lhs)).trans
      (u_eval_embS ES ρ e0.lhs)
    have r1 := (congrArg (Term.eval (uModel ES) ρ) (translateV_inclSig (uSig S) e0.rhs)).trans
      (u_eval_embS ES ρ e0.rhs)
    exact l1.trans ((Quotient.sound (Provable.subst (Provable.ax e0 he0)
      (uSubst ES ρ))).trans r1.symm)
  · exact absurd (show e ∈ (∅ : Set _) from he) (Set.notMem_empty _)



/-- the generic row -/
noncomputable def urho0 : Env (uModel ES).car [Sum.inl UVtx.star] :=
  Env.single (car := (uModel ES).car) (s := Sum.inl UVtx.star) (PUnit.unit : PUnit.{u+1})

def uEmp {T : Signature.{u}} (Δ : Ctx T) : CtxHom Δ [] := fun _ y => nomatch y

def ug0 : CtxHom (S := (uSig S).tilde) [Sum.inl UVtx.star] (([] : Ctx S).map Sum.inr) :=
  uEmp _

theorem u_ev_emb {τ : S.Srt} (u : Term S [] τ) :
    Term.eval (uModel ES) (urho0 ES) ((embS (uSig S) u).subst ug0) =
      (Quotient.mk (sigSetoid ES ([] : Ctx S) τ) u : Quotient (sigSetoid ES ([] : Ctx S) τ)) := by
  refine (Term.eval_subst (uModel ES) (embS (uSig S) u) ug0 (urho0 ES)).trans ?_
  refine (u_eval_embS ES _ u).trans ?_
  apply Quotient.sound
  have hσ : ∀ ⦃s0 : S.Srt⦄ (y : Var ([] : Ctx S) s0),
      Provable ES (uSubst ES (fun _ y => Term.eval (uModel ES) (urho0 ES) (ug0 y)) y)
        (CtxHom.id ([] : Ctx S) y) := fun _ y => nomatch y
  have k := Provable.subst_right u hσ
  rw [Term.subst_id] at k
  exact k

theorem u_emb_prov {τ : S.Srt} {u u' : Term S [] τ} (h : Provable ES u u') :
    Provable ((UPres S).Etot ES) (embS (uSig S) u) (embS (uSig S) u') := by
  have := Provable.translateV (ProfPresentation.inclSig_resp ES (UPres S).prof) h
  rwa [translateV_inclSig, translateV_inclSig] at this

def uRp : (s : (uSig S).tilde.Srt) → Term (uSig S).tilde [Sum.inl UVtx.star] s → Prop
  | .inl _, _ => True
  | .inr τ, t => Provable ((UPres S).Etot ES) t
      ((embS (uSig S) (Quotient.out (s := sigSetoid ES ([] : Ctx S) τ)
        (Term.eval (uModel ES) (urho0 ES) t))).subst ug0)

theorem u_R : ∀ {s} (t : Term (uSig S).tilde [Sum.inl UVtx.star] s), uRp ES s t := by
  intro s t
  induction t with
  | var x =>
    cases x with
    | zero => trivial
    | succ y => exact nomatch y
  | app f a ih =>
    rcases f with ⟨a', b', e⟩ | att | f
    · exact nomatch e
    · exact nomatch att
    · show Provable _ _ ((embS (uSig S) (Quotient.out (s := sigSetoid ES ([] : Ctx S) (S.cod f))
        (Quotient.mk _ (Term.app f (fun s0 y => Quotient.out (s := sigSetoid ES ([] : Ctx S) s0)
          (Term.eval (uModel ES) (urho0 ES) (a (Var.map Sum.inr y)))))))).subst ug0)
      have h1 := Provable.subst (u_emb_prov ES
        (Quotient.exact (Quotient.out_eq (s := sigSetoid ES ([] : Ctx S) (S.cod f))
          (Quotient.mk _ (Term.app f (fun s0 y => Quotient.out (s := sigSetoid ES ([] : Ctx S) s0)
            (Term.eval (uModel ES) (urho0 ES) (a (Var.map Sum.inr y))))))))) ug0
      refine Provable.trans ?_ (Provable.symm h1)
      refine Provable.congr (S := (uSig S).tilde) (Sum.inr (Sum.inr f)) (fun s0 x => ?_)
      obtain ⟨s1, y, rfl, rfl⟩ := Var.map_surj Sum.inr (S.dom f) x
      refine Provable.trans (ih (Var.map Sum.inr y)) ?_
      erw [ofMap_map_var]
      exact .refl _

/-- The comparison map `Hom_ES(1, Θ) → Hom(x : ∗, ιΘ)`. -/
noncomputable def uPhi (Θ : CxtE ES) :
    ((Quotient.functor (homRel ES)).obj ⟨[]⟩ ⟶ Θ) →
      ((Quotient.functor (homRel ((UPres S).Etot ES))).obj ⟨[Sum.inl UVtx.star]⟩ ⟶
        ((UPres S).prof.sigIncl ES).obj Θ) :=
  fun f => (Quotient.functor (homRel ((UPres S).Etot ES))).map
      (X := ⟨[Sum.inl UVtx.star]⟩) (Y := ⟨([] : Ctx S).map Sum.inr⟩) ug0 ≫
    ((UPres S).prof.sigIncl ES).map f

theorem uPhi_eq {Δ : Ctx S} (σ : CtxHom ([] : Ctx S) Δ) :
    uPhi ES ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)
      ((Quotient.functor (homRel ES)).map (X := ⟨[]⟩) (Y := ⟨Δ⟩) σ) =
    (Quotient.functor (homRel ((UPres S).Etot ES))).map
      (X := ⟨[Sum.inl UVtx.star]⟩) (Y := ⟨Δ.map Sum.inr⟩)
      (CtxHom.comp ug0 (CtxHom.translate (Signature.Hom.toKHom (uSig S).inclSig) σ)) := by
  unfold uPhi
  refine ((Quotient.functor (homRel ((UPres S).Etot ES))).map_comp _ _).symm.trans ?_ |>.symm
  rfl

theorem u_transl_var {Δ : Ctx S} (σ : CtxHom ([] : Ctx S) Δ) {s : S.Srt} (x : Var Δ s) :
    (CtxHom.translate (Signature.Hom.toKHom (uSig S).inclSig) σ) (Var.map Sum.inr x) =
      embS (uSig S) (σ x) :=
  (ofMap_map_var _ _ _ x).trans (translateV_inclSig (uSig S) (σ x))

theorem uPhi_inj (Θ : CxtE ES) : Function.Injective (uPhi ES Θ) := by
  obtain ⟨⟨Δ⟩⟩ := Θ
  intro f g h
  obtain ⟨σ1, rfl⟩ : ∃ σ1 : (⟨[]⟩ : Cxt S) ⟶ ⟨Δ⟩,
      (Quotient.functor (homRel ES)).map σ1 = f := ⟨Quot.out f, Quot.out_eq f⟩
  obtain ⟨σ2, rfl⟩ : ∃ σ2 : (⟨[]⟩ : Cxt S) ⟶ ⟨Δ⟩,
      (Quotient.functor (homRel ES)).map σ2 = g := ⟨Quot.out g, Quot.out_eq g⟩
  have h' := (Quotient.functor_map_eq_iff (homRel ((UPres S).Etot ES)) _ _).1
    ((uPhi_eq ES σ1).symm.trans (h.trans (uPhi_eq ES σ2)))
  refine (Quotient.functor_map_eq_iff (homRel ES) _ _).2 (fun s x => ?_)
  have h2 := h' (Var.map Sum.inr x)
  have h3 : Provable ((UPres S).Etot ES)
      ((embS (uSig S) (σ1 x)).subst ug0) ((embS (uSig S) (σ2 x)).subst ug0) := by
    have e1 := u_transl_var σ1 x
    have e2 := u_transl_var σ2 x
    have h2' : Provable ((UPres S).Etot ES)
        ((CtxHom.translate (Signature.Hom.toKHom (uSig S).inclSig) σ1 (Var.map Sum.inr x)).subst ug0)
        ((CtxHom.translate (Signature.Hom.toKHom (uSig S).inclSig) σ2 (Var.map Sum.inr x)).subst ug0) :=
      h2
    rw [e1, e2] at h2'
    exact h2'
  have h4 := Interp.eval_eq_of_provable (u_sat ES) h3 (urho0 ES)
  rw [u_ev_emb ES, u_ev_emb ES] at h4
  exact Quotient.exact h4

theorem uPhi_surj (Θ : CxtE ES) : Function.Surjective (uPhi ES Θ) := by
  obtain ⟨⟨Δ⟩⟩ := Θ
  intro F
  obtain ⟨ψ, rfl⟩ : ∃ ψ : (⟨[Sum.inl UVtx.star]⟩ : Cxt (uSig S).tilde) ⟶ ⟨Δ.map Sum.inr⟩,
      (Quotient.functor (homRel ((UPres S).Etot ES))).map ψ = F :=
    ⟨Quot.out F, Quot.out_eq F⟩
  let σ : CtxHom ([] : Ctx S) Δ := fun s y => Quotient.out (s := sigSetoid ES ([] : Ctx S) s)
    (Term.eval (uModel ES) (urho0 ES) (ψ (Var.map Sum.inr y)))
  refine ⟨(Quotient.functor (homRel ES)).map (X := ⟨[]⟩) (Y := ⟨Δ⟩) σ, ?_⟩
  refine (uPhi_eq ES σ).trans ?_
  refine (Quotient.functor_map_eq_iff (homRel ((UPres S).Etot ES)) _ _).2 (fun s y => ?_)
  obtain ⟨s0, x, rfl, rfl⟩ := Var.map_surj Sum.inr Δ y
  show Provable _ ((CtxHom.translate (Signature.Hom.toKHom (uSig S).inclSig) σ (Var.map Sum.inr x)).subst ug0) _
  rw [u_transl_var σ x]
  exact Provable.symm (u_R ES (ψ (Var.map Sum.inr x)))

end Model


/-! ### The iso -/

theorem u_term_var : ∀ {Γ : Ctx (Signature.ofQuiver UVtx.{u})} {s} (t : Term _ Γ s),
    ∃ x : Var Γ s, t = .var x
  | _, _, .var x => ⟨x, rfl⟩
  | _, _, .app f a => (f.2.2.elim)

theorem u_term_sub (a : UVtx.{u}) {s} (t t' : Term (Signature.ofQuiver UVtx.{u}) [a] s) : t = t' := by
  obtain ⟨x, rfl⟩ := u_term_var t
  obtain ⟨x', rfl⟩ := u_term_var t'
  cases x with
  | zero => cases x' with
    | zero => rfl
    | succ y => exact nomatch y
  | succ y => exact nomatch y

theorem u_ent_sub {S : Signature.{u}} (X Y : (UPres S).Ent) (f g : X ⟶ Y) : f = g := by
  obtain ⟨⟨⟨ctx⟩⟩, a, ha⟩ := X
  obtain ⟨⟨⟨ctx'⟩⟩, b, hb⟩ := Y
  simp only at ha hb
  subst ha hb
  have key : ∀ (f g : (⟨⟨[a]⟩⟩ : CxtE (UPres S).cat.eqns) ⟶ ⟨⟨[b]⟩⟩), f = g := by
    intro f g
    induction f using Quot.ind with | _ σ => ?_
    induction g using Quot.ind with | _ τ => ?_
    have : σ = τ := by
      funext s y
      exact u_term_sub a _ _
    rw [this]
  exact InducedCategory.hom_ext (key f.hom g.hom)

theorem u_ent_eq {S : Signature.{u}} (c : (UPres S).Ent) : c = (UPres S).entObj UVtx.star := by
  obtain ⟨⟨⟨ctx⟩⟩, a, ha⟩ := c
  simp only at ha
  subst ha
  cases a
  rfl


section Iso

variable {S : Signature.{u}} (ES : Set (Equation S))

def uTo {T : Signature.{u}} {E : Set (Equation T)} (Z : CxtE E) :
    Z ⟶ (Quotient.functor (homRel E)).obj ⟨[]⟩ :=
  (Quotient.functor (homRel E)).map (X := Z.as) (Y := ⟨[]⟩) (uEmp _)

theorem uTo_uniq {T : Signature.{u}} {E : Set (Equation T)} {Z : CxtE E}
    (g : Z ⟶ (Quotient.functor (homRel E)).obj ⟨[]⟩) : g = uTo Z := by
  obtain ⟨σ, rfl⟩ : ∃ σ : Z.as ⟶ (⟨[]⟩ : Cxt T), (Quotient.functor (homRel E)).map σ = g :=
    ⟨Quot.out g, Quot.out_eq g⟩
  congr 1
  funext s x
  exact nomatch x

def uTerm0 {T : Signature.{u}} (E : Set (Equation T)) :
    IsTerminal ((Quotient.functor (homRel E)).obj ⟨[]⟩) :=
  IsTerminal.ofUniqueHom (fun Z => uTo Z) (fun Z g => uTo_uniq g)

noncomputable def uφ (c : (UPres S).Ent) (Θ : CxtE ES) :
    ((Quotient.functor (homRel ES)).obj ⟨[]⟩ ⟶ Θ) →
      (((UPres S).entIncl ES).obj c ⟶ ((UPres S).prof.sigIncl ES).obj Θ) :=
  fun y => uTo (((UPres S).entIncl ES).obj c) ≫ ((UPres S).prof.sigIncl ES).map y

theorem uφ_bij (c : (UPres S).Ent) (Θ : CxtE ES) : Function.Bijective (uφ ES c Θ) := by
  obtain rfl := u_ent_eq c
  exact ⟨uPhi_inj ES Θ, uPhi_surj ES Θ⟩

noncomputable def uε (c : (UPres S).Ent) (Θ : CxtE ES) :=
  Equiv.ofBijective _ (uφ_bij ES c Θ)

theorem uφ_comp (c : (UPres S).Ent) {Θ Θ' : CxtE ES}
    (y : (Quotient.functor (homRel ES)).obj ⟨[]⟩ ⟶ Θ) (h : Θ ⟶ Θ') :
    uφ ES c Θ' (y ≫ h) = uφ ES c Θ y ≫ ((UPres S).prof.sigIncl ES).map h := by
  unfold uφ
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm

theorem uent_map_id (g : (UPres S).entObj UVtx.star ⟶ (UPres S).entObj UVtx.star) :
    ((UPres S).entIncl ES).map g = 𝟙 _ := by
  rw [u_ent_sub _ _ g (𝟙 _)]
  exact ((UPres S).entIncl ES).map_id _

end Iso


theorem sm_ext {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯} (F F' : SchemaMapping S T)
    (hE : F.E = F'.E)
    (hO : ∀ c Θ x, HEq ((F.O.app c).app Θ x) ((F'.O.app c).app Θ x)) : F = F' := by
  obtain ⟨E, O⟩ := F
  obtain ⟨E', O'⟩ := F'
  simp only at hE
  subst hE
  congr 1
  ext c Θ x
  exact eq_of_heq (hO c Θ x)

section Iso2

variable {S : Signature.{u}} (ES : Set (Equation S)) [HasFiniteProducts (CxtE ES)]

noncomputable def uEI : (⊤_ (CxtE ES)) ≅ (Quotient.functor (homRel ES)).obj ⟨[]⟩ :=
  terminalIsTerminal.uniqueUpToIso (uTerm0 ES)

noncomputable def uF : SchemaMapping ((UPres S).schema ES) (unitSchema (CxtE ES)) where
  E := (Functor.const _).obj (Discrete.mk PUnit.unit)
  O :=
    { app := fun c =>
        { app := fun Θ => TypeCat.ofHom (fun x => (uEI ES).hom ≫ ((uε ES c.unop Θ).symm x))
          naturality := by
            intro Θ Θ' h
            ext x
            obtain ⟨y, rfl⟩ := (uε ES c.unop Θ).surjective x
            show (uEI ES).hom ≫ (uε ES c.unop Θ').symm
                (uε ES c.unop Θ y ≫ ((UPres S).prof.sigIncl ES).map h) =
              ((uEI ES).hom ≫ (uε ES c.unop Θ).symm (uε ES c.unop Θ y)) ≫ h
            have key : uε ES c.unop Θ y ≫ ((UPres S).prof.sigIncl ES).map h =
                uε ES c.unop Θ' (y ≫ h) := by
              show uφ ES c.unop Θ y ≫ _ = uφ ES c.unop Θ' _
              unfold uφ
              rw [Functor.map_comp]
              exact Category.assoc _ _ _
            rw [key]
            simp }
      naturality := by
        intro c c' f
        ext Θ x
        show (uEI ES).hom ≫ (uε ES c'.unop Θ).symm
            (((UPres S).entIncl ES).map f.unop ≫ x) = (uEI ES).hom ≫ (uε ES c.unop Θ).symm x
        congr 1
        apply (uε ES c'.unop Θ).injective
        rw [Equiv.apply_symm_apply]
        have h1 : uTo (((UPres S).entIncl ES).obj c'.unop) =
            ((UPres S).entIncl ES).map f.unop ≫ uTo (((UPres S).entIncl ES).obj c.unop) :=
          (uTo_uniq (((UPres S).entIncl ES).map f.unop ≫ uTo (((UPres S).entIncl ES).obj c.unop))).symm
        show _ = uφ ES c'.unop Θ _
        unfold uφ
        rw [h1]
        have e : x = uTo (((UPres S).entIncl ES).obj c.unop) ≫
            ((UPres S).prof.sigIncl ES).map ((uε ES c.unop Θ).symm x) :=
          ((uε ES c.unop Θ).apply_symm_apply x).symm
        exact (congrArg (fun z => ((UPres S).entIncl ES).map f.unop ≫ z) e).trans
          (Category.assoc _ _ _).symm }


noncomputable def uG : SchemaMapping (unitSchema (CxtE ES)) ((UPres S).schema ES) where
  E := Discrete.functor (fun _ => (UPres S).entObj UVtx.star)
  O :=
    { app := fun c =>
        { app := fun Θ => TypeCat.ofHom (fun f =>
            uφ ES ((UPres S).entObj UVtx.star) Θ ((uEI ES).inv ≫ f))
          naturality := by
            intro Θ Θ' h
            ext f
            have e : (uEI ES).inv ≫ f ≫ h = ((uEI ES).inv ≫ f) ≫ h := (Category.assoc _ _ _).symm
            show uφ ES _ Θ' ((uEI ES).inv ≫ f ≫ h) = uφ ES _ Θ ((uEI ES).inv ≫ f) ≫ _
            rw [e]
            exact uφ_comp ES _ _ _ }
      naturality := by
        intro c c' f
        ext Θ x
        show uφ ES _ Θ ((uEI ES).inv ≫ x) =
          ((UPres S).entIncl ES).map (((Discrete.functor fun _ => (UPres S).entObj UVtx.star).map f.unop)) ≫
            uφ ES _ Θ ((uEI ES).inv ≫ x)
        rw [uent_map_id]
        exact (Category.id_comp _).symm }


theorem uFG : uF ES ≫ uG ES = 𝟙 ((UPres S).schema ES) := by
  refine sm_ext _ _ ?_ ?_
  · refine CategoryTheory.Functor.ext (fun c => (u_ent_eq c).symm) (fun a b f => u_ent_sub _ _ _ _)
  · intro c Θ x
    obtain ⟨c, rfl⟩ : ∃ c', c = op c' := ⟨c.unop, rfl⟩
    obtain rfl := u_ent_eq (show (UPres S).Ent from c)
    apply heq_of_eq
    show uφ ES _ Θ ((uEI ES).inv ≫ (uEI ES).hom ≫ ((uε ES _ Θ).symm x)) = x
    rw [Iso.inv_hom_id_assoc]
    exact (uε ES _ Θ).apply_symm_apply x

theorem uGF : uG ES ≫ uF ES = 𝟙 (unitSchema (CxtE ES)) := by
  refine sm_ext _ _ ?_ ?_
  · refine CategoryTheory.Functor.ext (fun c => Discrete.ext (Subsingleton.elim _ _))
      (fun a b f => Subsingleton.elim (α := (Discrete.mk PUnit.unit : Discrete PUnit) ⟶ Discrete.mk PUnit.unit) _ _)
  · intro c Θ x
    apply heq_of_eq
    show (uEI ES).hom ≫ ((uε ES _ Θ).symm (uφ ES _ Θ ((uEI ES).inv ≫ x))) = x
    have : (uε ES ((UPres S).entObj UVtx.star) Θ).symm (uφ ES _ Θ ((uEI ES).inv ≫ x)) = (uEI ES).inv ≫ x :=
      (uε ES ((UPres S).entObj UVtx.star) Θ).symm_apply_apply _
    exact (congrArg (fun z => (uEI ES).hom ≫ z) this).trans (Iso.hom_inv_id_assoc _ _)

theorem E5_7_iso : Nonempty ((UPres S).schema ES ≅ @unitSchema (CxtE ES) _ inferInstance) :=
  ⟨{ hom := uF ES, inv := uG ES, hom_inv_id := uFG ES, inv_hom_id := uGF ES }⟩

end Iso2
/-- **Example 5.7.** `U = ({∗}, κ)` (Example 5.4) is presented by `UPres`: an isomorphism in
`Schema (CxtE ES)`. Fig. 2 erratum: the claim is for any `ES`, so it is unaffected by the choice
between `TypeEqs` (inconsistent) and `TypeEqs_strict_paper`; only the meaning of the observables
changes. -/
theorem E5_7_paper (S : Signature.{u}) (ES : Set (Equation S)) :
    Nonempty ((UPres S).schema ES ≅ @unitSchema (CxtE ES) _ (CxtE.hasFiniteProducts ES)) :=
  @E5_7_iso S ES (CxtE.hasFiniteProducts ES)

/-- **Example 5.7** gloss: with no attributes, the observables of `U` at `τ` are the ground terms
`∅ ⊢ c : τ` modulo `ES`, i.e. the arrows `1 ⟶ τ` of `CxtE ES`. Fig. 2 erratum: under the literal
`TypeEqs` (inconsistent) all ground terms of a sort are identified; under
`TypeEqs_strict_paper` they are the intended constants. -/
theorem E5_7_ground (S : Signature.{u}) (ES : Set (Equation S)) (τ : S.Srt) :
    Nonempty ((((UPres S).schema ES).O.obj (op ((UPres S).entObj UVtx.star))).obj
        ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) ≃
      ((Quotient.functor (homRel ES)).obj ⟨[]⟩ ⟶ (Quotient.functor (homRel ES)).obj ⟨[τ]⟩)) :=
  ⟨(Equiv.ofBijective (uPhi ES ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩))
    ⟨uPhi_inj ES _, uPhi_surj ES _⟩).symm⟩

/-! ### Example 5.13: the schema `T` -/

/-- Entities of Example 5.13. -/
inductive Ent13 | emp | dept | qr

/-- Foreign keys of Example 5.13. -/
inductive Edge13 : Ent13 → Ent13 → Type
  | mgr : Edge13 .emp .emp
  | wrk : Edge13 .emp .dept
  | sec : Edge13 .dept .emp
  | f : Edge13 .qr .emp
  | g : Edge13 .qr .dept

instance : Quiver.{0} Ent13 := ⟨Edge13⟩

/-- The graph signature of `T`. -/
abbrev G13sig := Signature.ofQuiver Ent13

/-- Apply a foreign key to a path term. -/
def fk13 {Γ : Ctx G13sig} {a b : Ent13} (e : a ⟶ b) (t : Term G13sig Γ a) : Term G13sig Γ b :=
  Term.app (S := G13sig) ⟨a, b, e⟩ (Term.args1 t)

/-- The path equations `mgr.mgr = mgr`, `mgr.wrk = wrk`, `sec.wrk = id` (diagrammatic order). -/
def Ee13 : Set (Equation G13sig) :=
  { ⟨[.emp], .emp, fk13 Edge13.mgr (fk13 Edge13.mgr (.var .zero)), fk13 Edge13.mgr (.var .zero)⟩,
    ⟨[.emp], .dept, fk13 Edge13.wrk (fk13 Edge13.mgr (.var .zero)), fk13 Edge13.wrk (.var .zero)⟩,
    ⟨[.dept], .dept, fk13 Edge13.wrk (fk13 Edge13.sec (.var .zero)), .var .zero⟩ }

theorem Ee13_unary : Equation.SetIsUnary Ee13 := by
  rintro e (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- `(G, E_e)` of Example 5.13. -/
def cat13 : CatPresentationSyn.{0} := ⟨Ent13, Ee13, Ee13_unary⟩

/-- Attributes of `T` (`QR` has none). -/
inductive Att13 | sal | last | name

/-- The profunctor signature of `T`. -/
def sig13 : ProfSig Ent13 TypeSig where
  Att := Att13
  src | .sal | .last => .emp | .name => .dept
  tgt | .sal => TSort.int | .last | .name => TSort.str

section ObsTerms

variable {Γ : Ctx sig13.tilde}

/-- `att(t)`. -/
def at13 (att : Att13) (t : Term sig13.tilde Γ (.inl (sig13.src att))) :
    Term sig13.tilde Γ (.inr (sig13.tgt att)) :=
  Term.app (S := sig13.tilde) (.inr (.inl att)) (Term.args1 t)

/-- A foreign key applied to a term, in `Υ̃`. -/
def fkT {a b : Ent13} (e : Edge13 a b) (t : Term sig13.tilde Γ (.inl a)) :
    Term sig13.tilde Γ (.inl b) :=
  Term.app (S := sig13.tilde) (.inl ⟨a, b, e⟩) (Term.args1 t)

/-- A letter constant. -/
def letT (i : Fin 52) : Term sig13.tilde Γ (.inr TSort.str) :=
  Term.app (S := sig13.tilde) (.inr (.inr (TSym.letter i))) Term.args0

/-- String concatenation. -/
def dotT (a b : Term sig13.tilde Γ (.inr TSort.str)) : Term sig13.tilde Γ (.inr TSort.str) :=
  Term.app (S := sig13.tilde) (.inr (.inr TSym.dot)) (Term.args2 a b)

/-- The string `Admin` as `((((A . d) . m) . i) . n)`; `A = 26, d = 3, m = 12, i = 8, n = 13`
(left-nested `dot`). -/
def admin : Term sig13.tilde Γ (.inr TSort.str) :=
  dotT (dotT (dotT (dotT (letT 26) (letT 3)) (letT 12)) (letT 8)) (letT 13)

/-- `a ≤ b`. -/
def leT (a b : Term sig13.tilde Γ (.inr TSort.int)) : Term sig13.tilde Γ (.inr TSort.bool) :=
  Term.app (S := sig13.tilde) (.inr (.inr TSym.le)) (Term.args2 a b)

/-- `⊤`. -/
def topT : Term sig13.tilde Γ (.inr TSort.bool) :=
  Term.app (S := sig13.tilde) (.inr (.inr TSym.top)) Term.args0

/-- `a - b := a + (-b)`. -/
def subT (a b : Term sig13.tilde Γ (.inr TSort.int)) : Term sig13.tilde Γ (.inr TSort.int) :=
  Term.app (S := sig13.tilde) (.inr (.inr TSym.add))
    (Term.args2 a (Term.app (S := sig13.tilde) (.inr (.inr TSym.neg)) (Term.args1 b)))

end ObsTerms

/-- The three observable equations of Example 5.13:
`x : Emp ⊢ (x.sal ≤ x.mgr.sal) = ⊤`, `q : QR ⊢ (q.f.sal ≤ q.g.sec.sal) = ⊤`,
`q : QR ⊢ q.f.wrk.name = Admin`. -/
def Eo13 : Set (Equation sig13.tilde) :=
  { ⟨[.inl .emp], .inr TSort.bool,
      leT (at13 .sal (.var .zero)) (at13 .sal (fkT .mgr (.var .zero))), topT⟩,
    ⟨[.inl .qr], .inr TSort.bool,
      leT (at13 .sal (fkT .f (.var .zero))) (at13 .sal (fkT .sec (fkT .g (.var .zero)))), topT⟩,
    ⟨[.inl .qr], .inr TSort.str, at13 .name (fkT .wrk (fkT .f (.var .zero))), admin⟩ }

theorem Eo13_isProf : sig13.IsProfEquations Eo13 := by
  rintro e (rfl | rfl | rfl) <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **Example 5.13**: the presentation of `T`. Fig. 2 erratum: the observable equation
`q.f.wrk.name = Admin` and `≤`/`⊤` are interpreted through `ES`; under the literal (inconsistent)
`TypeEqs` every observable collapses and `T13_iso_twin` fails. -/
def T13 : SchemaPres TypeSig := ⟨cat13, ⟨sig13, Eo13, Eo13_isProf⟩⟩

/-- Entity inclusion `S ⊆ T`. -/
def inc13 : E58.Ent58 → Ent13 | .emp => .emp | .dept => .dept

/-- Edge inclusion. -/
def incE13 : {a b : E58.Ent58} → E58.Edge58 a b → Edge13 (inc13 a) (inc13 b)
  | _, _, .mgr => .mgr | _, _, .wrk => .wrk | _, _, .sec => .sec

/-- Attribute inclusion. -/
def incA13 : E58.Att58 → Att13 | .sal => .sal | .last => .last | .name => .name

/-- Graph part of `G`. -/
def kg13 : KHom (Signature.ofQuiver E58.Ent58) G13sig where
  onSrt := inc13
  onSym := fun ⟨a, b, e⟩ => fk13 (incE13 e) (.var .zero)

/-- Attribute images of `G`: `att ↦ x.att`. -/
def α13 (att : E58.sig58.Att) :
    Term T13.sig [Sum.inl (kg13.onSrt (E58.sig58.src att))] (Sum.inr (E58.sig58.tgt att)) :=
  match att with
  | .sal => at13 .sal (.var .zero)
  | .last => at13 .last (.var .zero)
  | .name => at13 .name (.var .zero)

theorem tr_fk {Γ : Ctx E58.G} {a b : E58.Ent58} (e : E58.Edge58 a b) (t : Term E58.G Γ a) :
    Term.translateV kg13 (E58.fk e t) = fk13 (incE13 e) (Term.translateV kg13 t) := by
  unfold E58.fk fk13 Term.translateV
  simp only [Term.translate]
  show Term.subst (fk13 (incE13 e) (Term.var Var.zero)) _ = _
  simp only [fk13, Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y


abbrev BK := SchemaPres.buildKT (P := E58) (Q := T13) kg13 α13

theorem BK_le : BK.onSym (Sum.inr (Sum.inr TSym.le)) =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr TSym.le)) (Term.args2 (Term.var Var.zero) (Term.var (Var.succ Var.zero))) := by
  show Term.app (S := T13.sig) (Sum.inr (Sum.inr TSym.le)) _ = _
  congr 1; funext s x
  cases x with
  | zero => rfl
  | succ y => cases y with
    | zero => rfl
    | succ z => cases z

theorem BK_mgr {a b : Ent13} (e : Edge13 a b) :
    Term.translateV (Signature.Hom.toKHom T13.prof.sig.inclGraph) (fk13 (Γ := [a]) e (Term.var Var.zero)) =
    fkT (Γ := [Sum.inl a]) e (Term.var Var.zero) := by
  unfold fk13 Term.translateV
  simp only [Term.translate]
  show Term.subst (Term.app (S := T13.sig) (Sum.inl ⟨a, b, e⟩) _) _ = _
  simp only [fkT, Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y

theorem BK_top : BK.onSym (Sum.inr (Sum.inr TSym.top)) =
    Term.app (S := T13.sig) (Sum.inr (Sum.inr TSym.top)) Term.args0 := by
  show Term.app (S := T13.sig) (Sum.inr (Sum.inr TSym.top)) _ = _
  congr 1; funext s x; cases x

theorem BK_mgrE : BK.onSym (Sum.inl ⟨E58.Ent58.emp, E58.Ent58.emp, E58.Edge58.mgr⟩) =
    fkT (Γ := [Sum.inl Ent13.emp]) Edge13.mgr (Term.var Var.zero) :=
  BK_mgr (a := Ent13.emp) (b := Ent13.emp) Edge13.mgr

theorem tr_le {Γ : Ctx E58.sig} (x y : Term E58.sig Γ (Sum.inr TSort.int)) :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inr (Sum.inr TSym.le)) (Term.args2 x y)) =
    leT (Term.translateV BK x) (Term.translateV BK y) := by
  unfold Term.translateV
  simp only [Term.translate]
  rw [BK_le]
  simp only [leT, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w with
    | zero => rfl
    | succ u => cases u

theorem tr_sal {Γ : Ctx E58.sig} (x : Term E58.sig Γ (Sum.inl E58.Ent58.emp)) :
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

theorem tr_mgr {Γ : Ctx E58.sig} (x : Term E58.sig Γ (Sum.inl E58.Ent58.emp)) :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inl ⟨E58.Ent58.emp, E58.Ent58.emp, E58.Edge58.mgr⟩) (Term.args1 x)) =
    fkT Edge13.mgr (Term.translateV BK x) := by
  unfold Term.translateV
  simp only [Term.translate]
  rw [BK_mgrE]
  simp only [fkT, Term.subst]
  congr 1
  funext s z
  cases z with
  | zero => rfl
  | succ w => cases w

theorem tr_top {Γ : Ctx E58.sig} :
    Term.translateV BK (Term.app (S := E58.sig) (Sum.inr (Sum.inr TSym.top)) (Γ := Γ) Term.args0) =
    topT := by
  unfold Term.translateV
  simp only [Term.translate]
  rw [BK_top]
  simp only [topT, Term.subst]
  congr 1
  funext s z; cases z


theorem G13_respG : kg13.Resp E58.cat58.eqns T13.cat.eqns := by
  rintro e (rfl | rfl | rfl)
  · show Provable T13.cat.eqns (Term.translateV kg13 (E58.fk E58.Edge58.mgr (E58.fk E58.Edge58.mgr (Term.var Var.zero)))) (Term.translateV kg13 (E58.fk E58.Edge58.mgr (Term.var Var.zero)))
    simp only [tr_fk]
    exact Provable.ax (E := Ee13) (⟨[Ent13.emp], Ent13.emp, fk13 Edge13.mgr (fk13 Edge13.mgr (.var .zero)), fk13 Edge13.mgr (.var .zero)⟩ : Equation G13sig) (Or.inl rfl)
  · show Provable T13.cat.eqns (Term.translateV kg13 (E58.fk E58.Edge58.wrk (E58.fk E58.Edge58.mgr (Term.var Var.zero)))) (Term.translateV kg13 (E58.fk E58.Edge58.wrk (Term.var Var.zero)))
    simp only [tr_fk]
    exact Provable.ax (E := Ee13) (⟨[Ent13.emp], Ent13.dept, fk13 Edge13.wrk (fk13 Edge13.mgr (.var .zero)), fk13 Edge13.wrk (.var .zero)⟩ : Equation G13sig) (Or.inr (Or.inl rfl))
  · show Provable T13.cat.eqns (Term.translateV kg13 (E58.fk E58.Edge58.wrk (E58.fk E58.Edge58.sec (Term.var Var.zero)))) (Term.translateV kg13 (Term.var Var.zero : Term E58.G [E58.Ent58.dept] E58.Ent58.dept))
    simp only [tr_fk]
    exact Provable.ax (E := Ee13) (⟨[Ent13.dept], Ent13.dept, fk13 Edge13.wrk (fk13 Edge13.sec (.var .zero)), .var .zero⟩ : Equation G13sig) (Or.inr (Or.inr rfl))


theorem G13_respO (ES : Set (Equation TypeSig)) :
    ∀ e ∈ E58.prof.eqns, Provable (T13.Etot ES)
      (e.lhs.translateV (SchemaPres.buildKT (P := E58) (Q := T13) kg13 α13)) (e.rhs.translateV (SchemaPres.buildKT (P := E58) (Q := T13) kg13 α13)) := by
  rintro e rfl
  have L : Term.translateV BK (E58.obsEq.lhs) =
      leT (at13 Att13.sal (Term.var Var.zero)) (at13 Att13.sal (fkT Edge13.mgr (Term.var Var.zero)))
        (Γ := [Sum.inl Ent13.emp]) :=
    (tr_le _ _).trans (congrArg₂ leT (tr_sal _) ((tr_sal _).trans (congrArg (at13 Att13.sal) (tr_mgr _))))
  have R : Term.translateV BK (E58.obsEq.rhs) = topT (Γ := [Sum.inl Ent13.emp]) := tr_top
  show Provable (T13.Etot ES) (Term.translateV BK (E58.obsEq.lhs)) (Term.translateV BK (E58.obsEq.rhs))
  rw [L, R]
  exact Provable.ax (E := T13.Etot ES) _ (Or.inr (Or.inl rfl))


/-- **Example 5.13**: the inclusion `G : S → T`, from the presentations. -/
def G13 (ES : Set (Equation TypeSig)) : SchemaMapping (E58.schema ES) (T13.schema ES) :=
  (SchemaPres.PresMor.build kg13 α13 G13_respG (G13_respO ES)).toMapping

namespace G13ff

def FF : Signature.Hom E58.sig T13.sig where
  onSrt := Sum.map inc13 id
  onSym
    | .inl ⟨a, b, e⟩ => .inl ⟨inc13 a, inc13 b, incE13 e⟩
    | .inr (.inl att) => .inr (.inl (incA13 att))
    | .inr (.inr f) => .inr (.inr f)
  map_dom := by
    rintro (⟨a, b, e⟩ | att | f)
    · rfl
    · cases att <;> rfl
    · show List.map Sum.inr (TypeSig.dom f) = List.map (Sum.map inc13 id) (List.map Sum.inr (TypeSig.dom f))
      simp [List.map_map, Function.comp_def]
  map_cod := by
    rintro (⟨a, b, e⟩ | att | f)
    · cases e <;> rfl
    · cases att <;> rfl
    · rfl

def spF : T13.sig.Srt ≃ E58.sig.Srt ⊕ Unit where
  toFun
    | .inl .emp => .inl (.inl .emp)
    | .inl .dept => .inl (.inl .dept)
    | .inl .qr => .inr ()
    | .inr τ => .inl (.inr τ)
  invFun
    | .inl (.inl a) => .inl (inc13 a)
    | .inl (.inr τ) => .inr τ
    | .inr _ => .inl .qr
  left_inv := by
    rintro (a | τ)
    · cases a <;> rfl
    · rfl
  right_inv := by
    rintro ((a | τ) | u)
    · cases a <;> rfl
    · rfl
    · cases u; rfl

theorem FF_sym_inj : Function.Injective FF.onSym := by
  rintro (⟨a, b, e⟩ | att | f) (⟨a', b', e'⟩ | att' | f') h
  · cases e <;> cases e' <;> first | rfl | (exfalso; cases h)
  · cases h
  · cases h
  · cases h
  · cases att <;> cases att' <;> first | rfl | (exfalso; cases h)
  · cases h
  · cases h
  · cases h
  · cases h; rfl

noncomputable def consDataF : ConsData FF where
  N := Unit
  sp := spF
  hsp := by
    rintro (a | τ)
    · cases a <;> rfl
    · rfl
  hsym := FF_sym_inj
  Z := fun _ => PEmpty
  zop := by
    rintro Q (⟨a, b, e⟩ | att | f) hf ρ
    · cases e with
      | mgr => exact absurd rfl (hf (.inl ⟨.emp, .emp, .mgr⟩))
      | wrk => exact absurd rfl (hf (.inl ⟨.emp, .dept, .wrk⟩))
      | sec => exact absurd rfl (hf (.inl ⟨.dept, .emp, .sec⟩))
      | f => exact (ρ Var.zero : PEmpty).elim
      | g => exact (ρ Var.zero : PEmpty).elim
    · cases att
      · exact absurd rfl (hf (.inr (.inl .sal)))
      · exact absurd rfl (hf (.inr (.inl .last)))
      · exact absurd rfl (hf (.inr (.inl .name)))
    · exact absurd rfl (hf (.inr (.inr f)))

theorem hleftF : ∀ f : T13.sig.Sym, (∀ g, FF.onSym g ≠ f) →
    ∃ (n : Unit) (_ : Var (T13.sig.dom f) (spF.symm (Sum.inr n))), True := by
  rintro (⟨a, b, e⟩ | att | f) hf
  · cases e with
    | mgr => exact absurd rfl (hf (.inl ⟨.emp, .emp, .mgr⟩))
    | wrk => exact absurd rfl (hf (.inl ⟨.emp, .dept, .wrk⟩))
    | sec => exact absurd rfl (hf (.inl ⟨.dept, .emp, .sec⟩))
    | f => exact ⟨(), Var.zero, trivial⟩
    | g => exact ⟨(), Var.zero, trivial⟩
  · cases att
    · exact absurd rfl (hf (.inr (.inl .sal)))
    · exact absurd rfl (hf (.inr (.inl .last)))
    · exact absurd rfl (hf (.inr (.inl .name)))
  · exact absurd rfl (hf (.inr (.inr f)))

theorem pureF (Γ : Ctx E58.sig) (s : E58.sig.Srt)
    (t : Term T13.sig (Γ.map FF.onSrt) (FF.onSrt s)) :
    ∃ u : Term E58.sig Γ s, u.translateV (Signature.Hom.toKHom FF) = t :=
  (pure_general FF spF (by
    rintro (a | τ)
    · cases a <;> rfl
    · rfl) hleftF t s rfl).imp
    fun _ h => eq_of_heq h


theorem khom_ext {S T : Signature.{u}} (K K' : KHom S T) (h : K.onSrt = K'.onSrt)
    (h2 : ∀ f, HEq (K.onSym f) (K'.onSym f)) : K = K' := by
  cases K; cases K'
  simp only at h
  subst h
  congr
  funext f
  exact eq_of_heq (h2 f)


theorem heq_cast_app {T : Signature.{u}} (g : T.Sym) {Δ1 Δ2 : Ctx T} {s1 s2 : T.Srt}
    (h1 : T.dom g = Δ1) (h2 : T.dom g = Δ2) (e1 : T.cod g = s1) (e2 : T.cod g = s2) :
    HEq (cast (congrArg (Term T Δ1) e1) (Term.app g (fun s x => Term.var (cast (congrArg (fun l => Var l s) h1) x))))
      (cast (congrArg (Term T Δ2) e2) (Term.app g (fun s x => Term.var (cast (congrArg (fun l => Var l s) h2) x)))) := by
  subst h1 h2 e1 e2
  exact HEq.rfl

theorem subst_cast_app {T : Signature.{u}} (g : T.Sym) {A Δ : Ctx T} {X : T.Srt} (e : T.cod g = X)
    (h : T.dom g = A) (σ : CtxHom Δ A) :
    Term.subst (cast (congrArg (Term T A) e) (Term.app g (fun s x => Term.var (cast (congrArg (fun l => Var l s) h) x)))) σ =
      cast (congrArg (Term T Δ) e) (Term.app g (fun s x => σ (cast (congrArg (fun l => Var l s) h) x))) := by
  subst e h; rfl

theorem heq_app_var {T : Signature.{u}} (g : T.Sym) {Δ1 Δ2 : Ctx T}
    (h1 : T.dom g = Δ1) (h2 : T.dom g = Δ2) :
    HEq (Term.app g (fun s x => Term.var (cast (congrArg (fun l => Var l s) h1) x)))
      (Term.app g (fun s x => Term.var (cast (congrArg (fun l => Var l s) h2) x))) := by
  subst h1 h2
  exact HEq.rfl

theorem heq_app_var' {T : Signature.{u}} (g : T.Sym) {Δ1 Δ2 : Ctx T}
    (e1 : ∀ s, Var (T.dom g) s = Var Δ1 s) (e2 : ∀ s, Var (T.dom g) s = Var Δ2 s)
    (h1 : T.dom g = Δ1) (h2 : T.dom g = Δ2) :
    HEq (Term.app g (fun s x => Term.var (cast (e1 s) x)))
      (Term.app g (fun s x => Term.var (cast (e2 s) x))) := by
  subst h1 h2
  exact HEq.rfl

theorem heq_rec_ctx {T : Signature.{u}} {A B : Ctx T} {s : T.Srt} (h : A = B) (t : Term T A s) :
    HEq (h ▸ t) t := by
  subst h; rfl

theorem heq_rec_ctx' {T : Signature.{u}} {A B : Ctx T} {s : T.Srt} (h : B = A) (t : Term T A s) :
    HEq (h ▸ t : Term T B s) t := by
  subst h; rfl

theorem FF_eq : Signature.Hom.toKHom FF = BK := by
  refine khom_ext _ _ rfl ?_
  rintro (⟨a, b, e⟩ | att | f)
  · cases e <;>
    · simp only [Signature.Hom.toKHom, BK, SchemaPres.buildKT, FF]
      simp only [Term.translateV, kg13, fk13, Term.translate]
      rw [subst_cast_app]
      · refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
        apply heq_of_eq
        congr 1
        funext s x
        cases x with
        | zero =>
          erw [cast_eq]
          rfl
        | succ y => exact nomatch y
      all_goals rfl
  · cases att <;>
    · simp only [Signature.Hom.toKHom, BK, SchemaPres.buildKT, FF, α13, at13]
      refine (cast_heq _ _).trans ?_
      apply heq_of_eq
      congr 1
      funext s x
      cases x with
      | zero =>
        erw [cast_eq]
        rfl
      | succ y => exact nomatch y
  · simp only [Signature.Hom.toKHom, BK, SchemaPres.buildKT, FF]
    refine (cast_heq _ _).trans ?_
    refine heq_eqRec_iff.2 ?_
    refine HEq.trans ?_ (cast_heq _ _).symm
    exact heq_app_var' _ _ _ (FF.map_dom (Sum.inr (Sum.inr f))) rfl


def FG : Signature.Hom E58.G G13sig where
  onSrt := inc13
  onSym := fun ⟨a, b, e⟩ => ⟨inc13 a, inc13 b, incE13 e⟩
  map_dom := fun _ => rfl
  map_cod := fun _ => rfl

theorem FG_eq : Signature.Hom.toKHom FG = kg13 := by
  refine khom_ext _ _ rfl ?_
  rintro ⟨a, b, e⟩
  cases e <;>
  · simp only [Signature.Hom.toKHom, FG, kg13, fk13]
    refine (cast_heq _ _).trans ?_
    apply heq_of_eq
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ y => exact nomatch y


def FGc : Signature.Hom (Signature.ofQuiver E58.cat.V) (Signature.ofQuiver T13.cat.V) := FG

theorem comm_FG : (FGc ≫ T13.prof.sig.inclGraph : Signature.Hom (Signature.ofQuiver E58.cat.V) T13.sig) =
    (E58.prof.sig.inclGraph ≫ FF : Signature.Hom (Signature.ofQuiver E58.cat.V) T13.sig) :=
  Signature.Hom.ext_of rfl (funext fun ⟨a, b, e⟩ => rfl)

theorem comm_FS : (E58.prof.sig.inclSig ≫ FF : Signature.Hom TypeSig T13.sig) =
    T13.prof.sig.inclSig :=
  Signature.Hom.ext_of rfl (funext fun f => rfl)

noncomputable abbrev MF (ES : Set (Equation TypeSig)) (Γ : Ctx E58.sig) : Interp T13.sig :=
  consDataF.model (E58.Etot ES) Γ

theorem sat_graphF (ES : Set (Equation TypeSig)) (Γ : Ctx E58.sig) {eg : Equation (Signature.ofQuiver E58.cat.V)}
    (hg : eg ∈ E58.cat.eqns) (e : Equation (Signature.ofQuiver T13.cat.V))
    (he : eg.translateK (Signature.Hom.toKHom FGc) = e) :
    ∀ ρ : Env (MF ES Γ).car (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclGraph)).ctx,
      Term.eval (MF ES Γ) ρ (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclGraph)).lhs =
      Term.eval (MF ES Γ) ρ (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclGraph)).rhs := by
  have h1 : eg.translateK (Signature.Hom.toKHom E58.prof.sig.inclGraph) ∈ E58.Etot ES :=
    Or.inl (Or.inl ⟨eg, hg, rfl⟩)
  have h2 := (sat_reduct_iff FF (MF ES Γ) _).1 (fun ρ => ConsData.sat_img _ _ Γ h1 ρ)
  have h3 := (sat_reduct_iff E58.prof.sig.inclGraph ((MF ES Γ).reduct FF) eg).1 h2
  have hEq : ((MF ES Γ).reduct T13.prof.sig.inclGraph).reduct FGc =
      ((MF ES Γ).reduct FF).reduct E58.prof.sig.inclGraph := by
    rw [Interp.reduct_comp, Interp.reduct_comp, comm_FG]
  subst he
  refine (sat_reduct_iff T13.prof.sig.inclGraph (MF ES Γ) _).2 ?_
  refine (sat_reduct_iff FGc ((MF ES Γ).reduct _) eg).2 ?_
  rw [hEq]; exact h3

theorem sat_sigF (ES : Set (Equation TypeSig)) (Γ : Ctx E58.sig) {e : Equation TypeSig}
    (he : e ∈ ES) :
    ∀ ρ : Env (MF ES Γ).car (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclSig)).ctx,
      Term.eval (MF ES Γ) ρ (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclSig)).lhs =
      Term.eval (MF ES Γ) ρ (e.translateK (Signature.Hom.toKHom T13.prof.sig.inclSig)).rhs := by
  have h1 : e.translateK (Signature.Hom.toKHom E58.prof.sig.inclSig) ∈ E58.Etot ES :=
    Or.inl (Or.inr ⟨e, he, rfl⟩)
  have h2 := (sat_reduct_iff FF (MF ES Γ) _).1 (fun ρ => ConsData.sat_img _ _ Γ h1 ρ)
  have h3 := (sat_reduct_iff E58.prof.sig.inclSig ((MF ES Γ).reduct FF) e).1 h2
  have hEq : (MF ES Γ).reduct T13.prof.sig.inclSig =
      ((MF ES Γ).reduct FF).reduct E58.prof.sig.inclSig := by
    rw [Interp.reduct_comp, comm_FS]
  refine (sat_reduct_iff T13.prof.sig.inclSig (MF ES Γ) _).2 ?_
  rw [hEq]; exact h3

theorem F_obsL : Term.translateV BK (E58.obsEq.lhs) =
      leT (at13 Att13.sal (Term.var Var.zero)) (at13 Att13.sal (fkT Edge13.mgr (Term.var Var.zero)))
        (Γ := [Sum.inl Ent13.emp]) :=
  (tr_le _ _).trans (congrArg₂ leT (tr_sal _) ((tr_sal _).trans (congrArg (at13 Att13.sal) (tr_mgr _))))

theorem F_obsR : Term.translateV BK (E58.obsEq.rhs) = topT (Γ := [Sum.inl Ent13.emp]) := tr_top

theorem sat_img_aux (ES : Set (Equation TypeSig)) (Γ : Ctx E58.sig) (K : KHom E58.sig T13.sig)
    (hK : K = Signature.Hom.toKHom FF) {e0 : Equation E58.sig} (h0 : e0 ∈ E58.Etot ES)
    (ρ : Env (MF ES Γ).car (e0.ctx.map K.onSrt)) :
    Term.eval (MF ES Γ) ρ (e0.translateK K).lhs = Term.eval (MF ES Γ) ρ (e0.translateK K).rhs := by
  subst hK
  exact ConsData.sat_img consDataF (E58.Etot ES) Γ h0 ρ

theorem sat_obsF (ES : Set (Equation TypeSig)) (Γ : Ctx E58.sig) :
    (MF ES Γ).Sat (T13.prof.eqns) := by
  rintro q hq ρ
  rcases hq with rfl | rfl | rfl
  · have h1 : E58.obsEq ∈ E58.Etot ES := Or.inr rfl
    have := sat_img_aux ES Γ BK FF_eq.symm h1 ρ
    exact (congrArg (Term.eval _ ρ) F_obsL).symm.trans (this.trans (congrArg (Term.eval _ ρ) F_obsR))
  · exact (PEmpty.elim (ρ Var.zero : PEmpty))
  · exact (PEmpty.elim (ρ Var.zero : PEmpty))

theorem satF (ES : Set (Equation TypeSig)) (Γ : Ctx E58.sig) : (MF ES Γ).Sat (T13.Etot ES) := by
  rintro q hq ρ
  rcases hq with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ho
  · rcases he with rfl | rfl | rfl
    · refine sat_graphF ES Γ (eg := ⟨[.emp], .emp, E58.fk E58.Edge58.mgr (E58.fk E58.Edge58.mgr (.var .zero)), E58.fk E58.Edge58.mgr (.var .zero)⟩) (Or.inl rfl) _ ?_ ρ
      show Equation.translateK (Signature.Hom.toKHom FG) _ = _
      rw [FG_eq]
      simp only [Equation.translateK]
      congr 1
      · erw [tr_fk, tr_fk]; rfl
      · erw [tr_fk]; rfl
    · refine sat_graphF ES Γ (eg := ⟨[.emp], .dept, E58.fk E58.Edge58.wrk (E58.fk E58.Edge58.mgr (.var .zero)), E58.fk E58.Edge58.wrk (.var .zero)⟩) (Or.inr (Or.inl rfl)) _ ?_ ρ
      show Equation.translateK (Signature.Hom.toKHom FG) _ = _
      rw [FG_eq]
      simp only [Equation.translateK]
      congr 1
      · erw [tr_fk, tr_fk]; rfl
      · erw [tr_fk]; rfl
    · refine sat_graphF ES Γ (eg := ⟨[.dept], .dept, E58.fk E58.Edge58.wrk (E58.fk E58.Edge58.sec (.var .zero)), .var .zero⟩) (Or.inr (Or.inr rfl)) _ ?_ ρ
      show Equation.translateK (Signature.Hom.toKHom FG) _ = _
      rw [FG_eq]
      simp only [Equation.translateK]
      congr 1
      · erw [tr_fk, tr_fk]; rfl
  · exact sat_sigF ES Γ he ρ
  · exact sat_obsF ES Γ q ho ρ


open SchemaPres in
theorem E5_13_collage_comm {ES : Set (Equation TypeSig)} {P Q : SchemaPres TypeSig} (m : PresMor ES P Q) :
    m.toMapping.collage ⋙ Q.collageIncl ES = P.collageIncl ES ⋙ cxtMap m.KT := by
  have hE := m.eqL
  have hM := m.eqM
  refine CategoryTheory.Functor.ext (fun X => ?_) (h_map := fun X Y f => ?_)
  · rcases X with c | t
    · exact (congrArg (fun G => G.obj c) hE).symm
    · exact (congrArg (fun G => G.obj t) hM).symm
  · rcases X with a | s <;> rcases Y with b | t
    · exact Functor.congr_hom hE.symm f
    · simp only [Functor.comp_map, Functor.comp_obj]
      show (eqToIso m.eqL).inv.app a ≫ (cxtMap m.KT).map f ≫ (eqToIso m.eqM).hom.app t = _
      erw [eqToHom_app, eqToHom_app]
      · rfl
      · exact hM
      · exact hE.symm
    · exact PEmpty.elim f
    · exact Functor.congr_hom hM.symm f

theorem E5_13_mapK_ff_aux (ES : Set (Equation TypeSig)) (K : KHom E58.sig T13.sig)
    (hK : Signature.Hom.toKHom FF = K) (hF : K.Resp (E58.Etot ES) (T13.Etot ES)) :
    (CxtE.mapK K hF).Full ∧ (CxtE.mapK K hF).Faithful := by
  subst hK
  exact conservative_core FF hF consDataF pureF (satF ES)

theorem E5_13_G13_ff (ES : Set (Equation TypeSig)) :
    Nonempty (G13 ES).collage.FullyFaithful := by
  let m : SchemaPres.PresMor ES E58 T13 := SchemaPres.PresMor.build kg13 α13 G13_respG (G13_respO ES)
  obtain ⟨hfu, hfa⟩ := E5_13_mapK_ff_aux ES m.KT.toKHom FF_eq m.KT.resp
  have : (cxtMap m.KT).Full := hfu
  have : (cxtMap m.KT).Faithful := hfa
  have hK : (cxtMap m.KT).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful _
  obtain ⟨hP⟩ := E58.collageIncl_fullyFaithful ES
  obtain ⟨hT⟩ := T13.collageIncl_fullyFaithful ES
  haveI : (T13.collageIncl ES).Faithful := hT.faithful
  have hc := E5_13_collage_comm m
  have h2 : (m.toMapping.collage ⋙ T13.collageIncl ES).FullyFaithful := by
    rw [hc]; exact hP.comp hK
  exact ⟨Functor.FullyFaithful.ofCompFaithful h2⟩
end G13ff

/-- **Example 5.13**: `G` is fully faithful on collages (a schema inclusion). -/
theorem G13_fullyFaithful (ES : Set (Equation TypeSig)) :
    Nonempty (G13 ES).collage.FullyFaithful := G13ff.E5_13_G13_ff ES

namespace E5_13_T13twin

open AlgDB.Tests.Ex AlgDB.Tests TypeSide

/-- Entities of the twin as sorts of `G13sig`. -/
def obS : SOb → Ent13 | .emp => .emp | .dept => .dept

/-- Entities of the twin as sorts of `G13sig`. -/
def ob : TOb → Ent13 | .old a => obS a | .new => .qr

/-- Sorts of `G13sig` as entities of the twin. -/
def obj : Ent13 → TOb | .emp => .old .emp | .dept => .old .dept | .qr => .new

/-- An edge as a twin morphism. -/
def edgeHom : {a b : Ent13} → Edge13 a b → (obj a ⟶ obj b)
  | _, _, .mgr => inclT.map SHom.mgr | _, _, .wrk => inclT.map SHom.wrk
  | _, _, .sec => inclT.map SHom.sec | _, _, .f => pf | _, _, .g => pg

/-- Path evaluation from base `c`: the representable interpretation of `G13sig`. -/
def I (c : TOb) : Interp G13sig where
  car s := c ⟶ obj s
  op f ρ := ρ Var.zero ≫ edgeHom f.2.2

theorem I_sat (c : TOb) : (I c).Sat Ee13 := by
  rintro e (rfl | rfl | rfl) ρ
  · show (ρ Var.zero ≫ edgeHom Edge13.mgr) ≫ edgeHom Edge13.mgr = ρ Var.zero ≫ edgeHom Edge13.mgr
    generalize ρ Var.zero = f
    rcases c with c | _
    · cases c <;> cases f <;> rfl
    · rcases f with ⟨i, p⟩; cases i <;> cases p <;> rfl
  · show (ρ Var.zero ≫ edgeHom Edge13.mgr) ≫ edgeHom Edge13.wrk = ρ Var.zero ≫ edgeHom Edge13.wrk
    generalize ρ Var.zero = f
    rcases c with c | _
    · cases c <;> cases f <;> rfl
    · rcases f with ⟨i, p⟩; cases i <;> cases p <;> rfl
  · show (ρ Var.zero ≫ edgeHom Edge13.sec) ≫ edgeHom Edge13.wrk = ρ Var.zero
    generalize ρ Var.zero = f
    rcases c with c | _
    · cases c <;> cases f <;> rfl
    · rcases f with ⟨i, p⟩; cases i <;> cases p <;> rfl

theorem fk_subst {Γ Θ : Ctx G13sig} {a b : Ent13} (e : Edge13 a b) (t : Term G13sig Θ a)
    (σ : CtxHom Γ Θ) : (fk13 e t).subst σ = fk13 e (t.subst σ) := by
  unfold fk13; simp only [Term.subst]; congr 1; funext s x; cases x with
  | zero => rfl
  | succ y => cases y

theorem fk_congr {Γ : Ctx G13sig} {a b : Ent13} (e : Edge13 a b) {t t' : Term G13sig Γ a}
    (h : Provable Ee13 t t') : Provable Ee13 (fk13 e t) (fk13 e t') := by
  refine Provable.congr _ fun s x => ?_
  cases x with
  | zero => exact h
  | succ y => cases y

theorem var_single {Γ : Ctx G13sig} {a : Ent13} (u : Term G13sig Γ a) :
    (Term.var Var.zero : Term G13sig [a] a).subst (CtxHom.single u) = u := rfl

theorem axI {Γ : Ctx G13sig} {a b : Ent13} {l r : Term G13sig [a] b} {u : Term G13sig Γ a}
    (he : (⟨[a], b, l, r⟩ : Equation G13sig) ∈ Ee13) :
    Provable Ee13 (l.subst (CtxHom.single u)) (r.subst (CtxHom.single u)) :=
  (Provable.ax _ he).subst (CtxHom.single u)

theorem ax1 {Γ : Ctx G13sig} (u : Term G13sig Γ .emp) :
    Provable Ee13 (fk13 Edge13.mgr (fk13 Edge13.mgr u)) (fk13 Edge13.mgr u) := by
  have h := axI (u := u) (Or.inl rfl)
  simpa only [fk_subst, var_single] using h

theorem ax2 {Γ : Ctx G13sig} (u : Term G13sig Γ .emp) :
    Provable Ee13 (fk13 Edge13.wrk (fk13 Edge13.mgr u)) (fk13 Edge13.wrk u) := by
  have h := axI (u := u) (Or.inr (Or.inl rfl))
  simpa only [fk_subst, var_single] using h

theorem ax3 {Γ : Ctx G13sig} (u : Term G13sig Γ .dept) :
    Provable Ee13 (fk13 Edge13.wrk (fk13 Edge13.sec u)) u := by
  have h := axI (u := u) (Or.inr (Or.inr rfl))
  simpa only [fk_subst, var_single] using h

/-- The path term of an old normal form, applied to `u`. -/
def pathOn {Γ : Ctx G13sig} : {a b : SOb} → (a ⟶ b) → Term G13sig Γ (obS a) → Term G13sig Γ (obS b)
  | _, _, .idE, u => u
  | _, _, .mgr, u => fk13 Edge13.mgr u
  | _, _, .ws, u => fk13 Edge13.sec (fk13 Edge13.wrk u)
  | _, _, .wsm, u => fk13 Edge13.mgr (fk13 Edge13.sec (fk13 Edge13.wrk u))
  | _, _, .wrk, u => fk13 Edge13.wrk u
  | _, _, .sec, u => fk13 Edge13.sec u
  | _, _, .secm, u => fk13 Edge13.mgr (fk13 Edge13.sec u)
  | _, _, .idD, u => u

theorem pathOn_subst {Γ Θ : Ctx G13sig} {a b : SOb} (f : a ⟶ b) (u : Term G13sig Θ (obS a))
    (σ : CtxHom Γ Θ) : (pathOn f u).subst σ = pathOn f (u.subst σ) := by
  cases f <;> first
    | rfl
    | exact fk_subst _ _ _
    | exact (fk_subst _ _ _).trans (congrArg (fk13 _) (fk_subst _ _ _))
    | exact (fk_subst _ _ _).trans
        (congrArg (fk13 _) ((fk_subst _ _ _).trans (congrArg (fk13 _) (fk_subst _ _ _))))

theorem stepMgr {Γ : Ctx G13sig} {a : SOb} (f : a ⟶ .emp) (u : Term G13sig Γ (obS a)) :
    Provable Ee13 (fk13 Edge13.mgr (pathOn f u)) (pathOn (f ≫ SHom.mgr) u) := by
  cases f
  · exact .refl _
  · exact ax1 _
  · exact .refl _
  · exact ax1 _
  · exact .refl _
  · exact ax1 _

theorem stepWrk {Γ : Ctx G13sig} {a : SOb} (f : a ⟶ .emp) (u : Term G13sig Γ (obS a)) :
    Provable Ee13 (fk13 Edge13.wrk (pathOn f u)) (pathOn (f ≫ SHom.wrk) u) := by
  cases f
  · exact .refl _
  · exact ax2 _
  · exact ax3 _
  · exact (ax2 _).trans (ax3 _)
  · exact ax3 _
  · exact (ax2 _).trans (ax3 _)

theorem stepSec {Γ : Ctx G13sig} {a : SOb} (f : a ⟶ .dept) (u : Term G13sig Γ (obS a)) :
    Provable Ee13 (fk13 Edge13.sec (pathOn f u)) (pathOn (f ≫ SHom.sec) u) := by
  cases f <;> exact .refl _

theorem pathOn_comp {Γ : Ctx G13sig} {a b c : SOb} (f : a ⟶ b) (g : b ⟶ c) (u : Term G13sig Γ (obS a)) :
    Provable Ee13 (pathOn g (pathOn f u)) (pathOn (f ≫ g) u) := by
  cases g
  · have e : f ≫ SHom.idE = f := by cases f <;> rfl
    rw [e]; exact .refl _
  · exact stepMgr f u
  · have e : (f ≫ SHom.wrk) ≫ SHom.sec = f ≫ SHom.ws := by cases f <;> rfl
    rw [← e]; exact (fk_congr _ (stepWrk f u)).trans (stepSec _ u)
  · have e : ((f ≫ SHom.wrk) ≫ SHom.sec) ≫ SHom.mgr = f ≫ SHom.wsm := by cases f <;> rfl
    rw [← e]
    exact (fk_congr _ ((fk_congr _ (stepWrk f u)).trans (stepSec _ u))).trans (stepMgr _ u)
  · exact stepWrk f u
  · exact stepSec f u
  · have e : (f ≫ SHom.sec) ≫ SHom.mgr = f ≫ SHom.secm := by cases f <;> rfl
    rw [← e]; exact (fk_congr _ (stepSec f u)).trans (stepMgr _ u)
  · have e : f ≫ SHom.idD = f := by cases f <;> rfl
    rw [e]; exact .refl _

/-- The generator edge out of `QR`. -/
def edgeQ : (i : QGen) → Edge13 .qr (obS (qgen i)) | .f => .f | .g => .g

/-- A hom out of `new` as a sigma. -/
def newHom {b : SOb} (f : (Ext.new : TOb) ⟶ Ext.old b) : Σ i : QGen, (qgen i ⟶ b) := f

/-- The path term of a twin morphism, applied to `u`. -/
def pathOnT {Γ : Ctx G13sig} : {a b : TOb} → (a ⟶ b) → Term G13sig Γ (ob a) → Term G13sig Γ (ob b)
  | .old _, .old _, f, u => pathOn f u
  | .new, .new, _, u => u
  | .new, .old _, f, u => pathOn (newHom f).2 (fk13 (edgeQ (newHom f).1) u)
  | .old _, .new, f, _ => PEmpty.elim f


theorem pathOnT_subst {Γ Θ : Ctx G13sig} {a b : TOb} (f : a ⟶ b) (u : Term G13sig Θ (ob a))
    (σ : CtxHom Γ Θ) : (pathOnT f u).subst σ = pathOnT f (u.subst σ) := by
  rcases a with a | _ <;> rcases b with b | _
  · exact pathOn_subst f u σ
  · exact PEmpty.elim f
  · refine (pathOn_subst _ _ σ).trans (congrArg (pathOn _) (fk_subst _ _ _))
  · rfl

theorem stepMgrT {Γ : Ctx G13sig} {a : TOb} (f : a ⟶ .old .emp) (u : Term G13sig Γ (ob a)) :
    Provable Ee13 (fk13 Edge13.mgr (pathOnT f u)) (pathOnT (f ≫ inclT.map SHom.mgr) u) := by
  rcases a with a | _
  · exact stepMgr f u
  · rcases f with ⟨i, p⟩
    cases i <;> exact stepMgr p _

theorem stepWrkT {Γ : Ctx G13sig} {a : TOb} (f : a ⟶ .old .emp) (u : Term G13sig Γ (ob a)) :
    Provable Ee13 (fk13 Edge13.wrk (pathOnT f u)) (pathOnT (f ≫ inclT.map SHom.wrk) u) := by
  rcases a with a | _
  · exact stepWrk f u
  · rcases f with ⟨i, p⟩
    cases i <;> exact stepWrk p _

theorem stepSecT {Γ : Ctx G13sig} {a : TOb} (f : a ⟶ .old .dept) (u : Term G13sig Γ (ob a)) :
    Provable Ee13 (fk13 Edge13.sec (pathOnT f u)) (pathOnT (f ≫ inclT.map SHom.sec) u) := by
  rcases a with a | _
  · exact stepSec f u
  · rcases f with ⟨i, p⟩
    cases i <;> exact stepSec p _

theorem stepFT {Γ : Ctx G13sig} {a : TOb} (f : a ⟶ .new) (u : Term G13sig Γ (ob a)) :
    Provable Ee13 (fk13 Edge13.f (pathOnT f u)) (pathOnT (f ≫ pf) u) := by
  rcases a with a | _
  · exact PEmpty.elim f
  · exact .refl _

theorem stepGT {Γ : Ctx G13sig} {a : TOb} (f : a ⟶ .new) (u : Term G13sig Γ (ob a)) :
    Provable Ee13 (fk13 Edge13.g (pathOnT f u)) (pathOnT (f ≫ pg) u) := by
  rcases a with a | _
  · exact PEmpty.elim f
  · exact .refl _

theorem pathOnT_comp {Γ : Ctx G13sig} {a b c : TOb} (f : a ⟶ b) (g : b ⟶ c)
    (u : Term G13sig Γ (ob a)) :
    Provable Ee13 (pathOnT g (pathOnT f u)) (pathOnT (f ≫ g) u) := by
  rcases a with a | _ <;> rcases b with b | _ <;> rcases c with c | _
  · exact pathOn_comp f g u
  · exact PEmpty.elim g
  · exact PEmpty.elim f
  · exact PEmpty.elim f
  · exact pathOn_comp (newHom f).2 g _
  · exact PEmpty.elim g
  · exact .refl _
  · exact .refl _

def idOb : (a : TOb) → a ⟶ obj (ob a) | .old .emp => 𝟙 _ | .old .dept => 𝟙 _ | .new => 𝟙 _

def back {a : TOb} : {b : TOb} → (a ⟶ obj (ob b)) → (a ⟶ b)
  | .old .emp, f => f | .old .dept, f => f | .new, f => f

/-- Evaluate a path term `x : a ⊢ t : s` to its normal form. -/
def ev {a : TOb} {s : G13sig.Srt} (t : Term G13sig [ob a] s) : a ⟶ obj s :=
  t.eval (I a) (Env.single (idOb a))

theorem back_ev_path {a b : TOb} (f : a ⟶ b) : back (ev (pathOnT f (.var .zero))) = f := by
  rcases a with a | _ <;> rcases b with b | _
  · cases a <;> cases b <;> cases f <;> rfl
  · exact PEmpty.elim f
  · rcases f with ⟨i, p⟩; cases i <;> cases p <;> rfl
  · rfl

def pathTo {Γ : Ctx G13sig} {a : TOb} : {s : G13sig.Srt} → (a ⟶ obj s) → Term G13sig Γ (ob a) → Term G13sig Γ s
  | .emp, f, u => pathOnT f u
  | .dept, f, u => pathOnT f u
  | .qr, f, u => pathOnT f u

theorem pathTo_back {Γ : Ctx G13sig} {a b : TOb} (f : a ⟶ obj (ob b)) (u : Term G13sig Γ (ob a)) :
    pathOnT (back f) u = pathTo f u := by
  rcases b with b | _
  · cases b <;> rfl
  · rfl

theorem fk_args {Γ : Ctx G13sig} {a b : Ent13} (e : Edge13 a b) (args : CtxHom Γ [a]) :
    fk13 e (args Var.zero) = Term.app (S := G13sig) ⟨a, b, e⟩ args := by
  unfold fk13; congr 1; funext s x; cases x with
  | zero => rfl
  | succ y => cases y

theorem nf {a : TOb} {s : G13sig.Srt} (t : Term G13sig [ob a] s) :
    Provable Ee13 (pathTo (ev t) (.var .zero)) t := by
  induction t with
  | var x =>
    cases x with
    | zero => rcases a with (a | a) | _ <;> exact .refl _
    | succ y => cases y
  | app f args ih =>
    rcases f with ⟨a', b', e⟩
    cases e
    · exact (fk_args Edge13.mgr args) ▸ ((stepMgrT _ _).symm.trans (fk_congr _ (ih Var.zero)))
    · exact (fk_args Edge13.wrk args) ▸ ((stepWrkT _ _).symm.trans (fk_congr _ (ih Var.zero)))
    · exact (fk_args Edge13.sec args) ▸ ((stepSecT _ _).symm.trans (fk_congr _ (ih Var.zero)))
    · exact (fk_args Edge13.f args) ▸ ((stepFT _ _).symm.trans (fk_congr _ (ih Var.zero)))
    · exact (fk_args Edge13.g args) ▸ ((stepGT _ _).symm.trans (fk_congr _ (ih Var.zero)))


/-- The path of a normal form as a morphism of `Cxt_G`. -/
def sgl {a b : TOb} (f : a ⟶ b) : (⟨[ob a]⟩ : Cxt G13sig) ⟶ ⟨[ob b]⟩ :=
  CtxHom.single (pathOnT f (.var .zero))

theorem pathOnT_id {Γ : Ctx G13sig} (a : TOb) (u : Term G13sig Γ (ob a)) :
    pathOnT (𝟙 a) u = u := by
  rcases a with (a | a) | _ <;> rfl

/-- The twin's entity category inside `Fr(G)/E_e`. -/
def Gf : TOb ⥤ cat13.Presented where
  obj a := ⟨(Quotient.functor (homRel Ee13)).obj ⟨[ob a]⟩, ⟨ob a, rfl⟩⟩
  map f := ObjectProperty.homMk ((Quotient.functor (homRel Ee13)).map (sgl f))
  map_id a := by
    apply ObjectProperty.hom_ext
    change (Quotient.functor (homRel Ee13)).map (sgl (𝟙 a)) = (Quotient.functor (homRel Ee13)).map (𝟙 _)
    apply CategoryTheory.Quotient.sound
    intro s x
    cases x with
    | zero => rw [sgl, pathOnT_id]; exact .refl _
    | succ y => cases y
  map_comp f g := by
    apply ObjectProperty.hom_ext
    change (Quotient.functor (homRel Ee13)).map (sgl (f ≫ g)) =
      (Quotient.functor (homRel Ee13)).map (sgl f) ≫ (Quotient.functor (homRel Ee13)).map (sgl g)
    rw [← Functor.map_comp]
    apply CategoryTheory.Quotient.sound
    intro s x
    cases x with
    | zero =>
      show Provable Ee13 (pathOnT (f ≫ g) (.var .zero))
        ((pathOnT g (.var .zero)).subst (CtxHom.single (pathOnT f (.var .zero))))
      rw [pathOnT_subst, var_single]; exact (pathOnT_comp f g _).symm
    | succ y => cases y

instance : Gf.Faithful where
  map_injective {a b f g} h := by
    have h2 : (Quotient.functor (homRel Ee13)).map (sgl f) =
        (Quotient.functor (homRel Ee13)).map (sgl g) := congrArg (fun φ => φ.hom) h
    rw [Quotient.functor_map_eq_iff] at h2
    have h3 : Provable Ee13 (pathOnT f (.var .zero)) (pathOnT g (.var .zero)) := h2 Var.zero
    rw [← back_ev_path f, ← back_ev_path g]
    unfold ev
    rw [Interp.eval_eq_of_provable (I_sat a) h3]

instance : Gf.Full where
  map_surjective {a b} φ := by
    obtain ⟨φ⟩ := φ
    induction φ using Quot.inductionOn with
    | h σ =>
      refine ⟨back (ev (σ Var.zero)), ?_⟩
      apply ObjectProperty.hom_ext
      change (Quotient.functor (homRel Ee13)).map (sgl _) = (Quotient.functor (homRel Ee13)).map σ
      apply CategoryTheory.Quotient.sound
      intro s x
      cases x with
      | zero =>
        show Provable Ee13 (pathOnT (back (ev (σ Var.zero))) (.var .zero)) (σ Var.zero)
        rw [pathTo_back]; exact nf _
      | succ y => cases y

instance : Gf.EssSurj where
  mem_essImage X := by
    obtain ⟨⟨⟨Γ⟩⟩, a, h⟩ := X
    change Γ = [a] at h
    subst h
    cases a
    · exact ⟨Ext.old SOb.emp, ⟨Iso.refl _⟩⟩
    · exact ⟨Ext.old SOb.dept, ⟨Iso.refl _⟩⟩
    · exact ⟨Ext.new, ⟨Iso.refl _⟩⟩

instance : Gf.IsEquivalence where


/-! ### The points side -/

/-- Attribute values read off `w`. -/
def attVal {a : TOb} (w : AlgDB.Tests.Ex.T.Raw a) :
    (att : Att13) → (a ⟶ obj (sig13.src att)) → stdCar (sig13.tgt att)
  | .sal, f => w (.old .emp) f SAtt.sal
  | .last, f => w (.old .emp) f SAtt.last
  | .name, f => w (.old .dept) f SAtt.name

/-- Carriers of `J`. -/
def Jcar (a : TOb) : sig13.tilde.Srt → Type
  | .inl e => a ⟶ obj e
  | .inr τ => stdCar τ

/-- The model of `Υ̃` with paths out of `a` as entities and `w` as attribute values. -/
def J (a : TOb) (w : AlgDB.Tests.Ex.T.Raw a) : Interp sig13.tilde where
  car := Jcar a
  op
    | .inl ⟨_, _, e⟩, ρ => (ρ Var.zero : a ⟶ _) ≫ edgeHom e
    | .inr (.inl att), ρ => attVal w att (ρ Var.zero)
    | .inr (.inr f), ρ => stdInterp.op f (fun _ y => ρ (Var.map Sum.inr y))

theorem eval_embS (a : TOb) (w : AlgDB.Tests.Ex.T.Raw a) {Γ : Ctx TypeSig} {s : TypeSig.Srt}
    (t : Term TypeSig Γ s) (ρ : Env (J a w).car (Γ.map Sum.inr)) :
    (embS sig13 t).eval (J a w) ρ = t.eval stdInterp (fun _ y => ρ (Var.map Sum.inr y)) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    show stdInterp.op f _ = stdInterp.op f _
    congr 1; funext s y
    exact (congrArg (Term.eval (J a w) ρ) (ofMap_map_var (T := sig13.tilde) Sum.inr
      (TypeSig.dom f) (fun _ y => embS sig13 (args y)) y)).trans (ih y)

theorem admin_eval (a : TOb) (w : AlgDB.Tests.Ex.T.Raw a) {Γ : Ctx sig13.tilde}
    (ρ : Env (J a w).car Γ) : (admin (Γ := Γ)).eval (J a w) ρ = "Admin" := by
  show ((((String.singleton (letterChar 26) ++ String.singleton (letterChar 3)) ++ String.singleton (letterChar 12)) ++ String.singleton (letterChar 8)) ++ String.singleton (letterChar 13)) = "Admin"
  decide +kernel


theorem J_sat (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : TOb)
    (w : (AlgDB.Tests.Ex.T.V).obj a) :
    (J a w.1).Sat (ProfPresentation.fullEqns ES T13.prof) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he) ρ
  · rcases he0 with rfl | rfl | rfl
    · show ((ρ Var.zero : a ⟶ _) ≫ edgeHom Edge13.mgr) ≫ edgeHom Edge13.mgr =
        (ρ Var.zero : a ⟶ _) ≫ edgeHom Edge13.mgr
      generalize (ρ Var.zero : a ⟶ _) = f
      rcases a with a | _
      · cases a <;> cases f <;> rfl
      · rcases f with ⟨i, p⟩; cases i <;> cases p <;> rfl
    · show ((ρ Var.zero : a ⟶ _) ≫ edgeHom Edge13.mgr) ≫ edgeHom Edge13.wrk =
        (ρ Var.zero : a ⟶ _) ≫ edgeHom Edge13.wrk
      generalize (ρ Var.zero : a ⟶ _) = f
      rcases a with a | _
      · cases a <;> cases f <;> rfl
      · rcases f with ⟨i, p⟩; cases i <;> cases p <;> rfl
    · show ((ρ Var.zero : a ⟶ _) ≫ edgeHom Edge13.sec) ≫ edgeHom Edge13.wrk =
        (ρ Var.zero : a ⟶ _)
      generalize (ρ Var.zero : a ⟶ _) = f
      rcases a with a | _
      · cases a <;> cases f <;> rfl
      · rcases f with ⟨i, p⟩; cases i <;> cases p <;> rfl
  · show (e0.lhs.translateV _).eval (J a w.1) ρ = (e0.rhs.translateV _).eval (J a w.1) ρ
    refine (congrArg (Term.eval (J a w.1) ρ) (translateV_inclSig T13.prof.sig e0.lhs)).trans
      (Eq.trans ?_ (congrArg (Term.eval (J a w.1) ρ) (translateV_inclSig T13.prof.sig e0.rhs)).symm)
    exact (eval_embS a w.1 e0.lhs ρ).trans ((hM e0 he0 _).trans (eval_embS a w.1 e0.rhs ρ).symm)
  · rcases he with rfl | rfl | rfl
    · have h : @LE.le ℤ _
          (w.1 (Ext.old .emp) ((ρ Var.zero : a ⟶ Ext.old SOb.emp) ≫ inclT.map SHom.idE) SAtt.sal)
          (w.1 (Ext.old .emp) ((ρ Var.zero : a ⟶ Ext.old SOb.emp) ≫ inclT.map SHom.mgr) SAtt.sal) :=
        w.2 (Ext.old .emp) (ρ Var.zero)
      have e : (ρ Var.zero : a ⟶ Ext.old SOb.emp) ≫ inclT.map SHom.idE = ρ Var.zero :=
        Category.comp_id _
      have h' : @LE.le ℤ _ (w.1 (Ext.old .emp) (ρ Var.zero) SAtt.sal)
          (w.1 (Ext.old .emp) ((ρ Var.zero : a ⟶ Ext.old SOb.emp) ≫ inclT.map SHom.mgr) SAtt.sal) :=
        Eq.mp (congrArg (fun x => @LE.le ℤ _ (w.1 (Ext.old .emp) x SAtt.sal)
          (w.1 (Ext.old .emp) ((ρ Var.zero : a ⟶ Ext.old SOb.emp) ≫ inclT.map SHom.mgr) SAtt.sal)) e) h
      exact @decide_eq_true _ (Int.decLe _ _) h'
    · rcases a with a | _
      · exact PEmpty.elim (ρ Var.zero)
      · have h : @LE.le ℤ _ (w.1 (Ext.old .emp) ((ρ Var.zero : Ext.new ⟶ Ext.new) ≫ pf) SAtt.sal)
            (w.1 (Ext.old .emp) ((ρ Var.zero : Ext.new ⟶ Ext.new) ≫ (pg ≫ psec)) SAtt.sal) :=
          (w.2 Ext.new (ρ Var.zero)).1
        exact @decide_eq_true _ (Int.decLe _ _) h
    · rcases a with a | _
      · exact PEmpty.elim (ρ Var.zero)
      · have h : @Eq String (w.1 (Ext.old .dept) ((ρ Var.zero : Ext.new ⟶ Ext.new) ≫ (pf ≫ pwrk))
            SAtt.name) "Admin" := (w.2 Ext.new (ρ Var.zero)).2
        exact h.trans (admin_eval _ _ _).symm


/-- The observable equations of Example 5.13 as named equations. -/
def eqEmp : Equation sig13.tilde := ⟨[.inl .emp], .inr TSort.bool,
      leT (at13 .sal (.var .zero)) (at13 .sal (fkT .mgr (.var .zero))), topT⟩
def eqQR1 : Equation sig13.tilde := ⟨[.inl .qr], .inr TSort.bool,
      leT (at13 .sal (fkT .f (.var .zero))) (at13 .sal (fkT .sec (fkT .g (.var .zero)))), topT⟩
def eqQR2 : Equation sig13.tilde := ⟨[.inl .qr], .inr TSort.str,
      at13 .name (fkT .wrk (fkT .f (.var .zero))), admin⟩

/-- Restrict a `J`-environment on `Γ.map inr` to a `Σ`-environment. -/
def envBack {a : TOb} {w : AlgDB.Tests.Ex.T.Raw a} {Γ : Ctx TypeSig}
    (ρ : Env (J a w).car (Γ.map Sum.inr)) : Env stdInterp.car Γ :=
  fun _ y => ρ (Var.map Sum.inr y)

/-- `J` descended to `Cxt_Υ̃/E_tot`. -/
abbrev Jd (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : TOb)
    (w : (AlgDB.Tests.Ex.T.V).obj a) : CxtE (ProfPresentation.fullEqns ES T13.prof) ⥤ Type :=
  (J a w.1).descend (J_sat ES hM a w)

theorem back_nat (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : TOb)
    (w : (AlgDB.Tests.Ex.T.V).obj a) {Γ Δ : Ctx TypeSig} (τ0 : CtxHom Γ Δ)
    (ρ : Env (J a w.1).car (Γ.map Sum.inr)) :
    envBack ((Jd ES hM a w).map ((ProfPresentation.sigIncl ES T13.prof).map
      ((Quotient.functor (homRel ES)).map (show (⟨Γ⟩ : Cxt TypeSig) ⟶ ⟨Δ⟩ from τ0))) ρ) =
    (stdInterp.descend hM).map
      ((Quotient.functor (homRel ES)).map (show (⟨Γ⟩ : Cxt TypeSig) ⟶ ⟨Δ⟩ from τ0)) (envBack ρ) := by
  funext s y
  show ((CtxHom.translate (Signature.Hom.toKHom T13.prof.sig.inclSig) τ0) (Var.map Sum.inr y)).eval
    (J a w.1) ρ = (τ0 y).eval stdInterp (envBack ρ)
  exact (congrArg (Term.eval (J a w.1) ρ) (ofMap_map_var (T := sig13.tilde) Sum.inr Δ _ y)).trans
    ((congrArg (Term.eval (J a w.1) ρ) (translateV_inclSig T13.prof.sig (τ0 y))).trans
      (eval_embS a w.1 (τ0 y) ρ))

/-- `w ↦ η_w`: evaluate a generalized element at the generic row. -/
def etaOf (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : TOb)
    (w : (AlgDB.Tests.Ex.T.V).obj a) :
    (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM where
  app Γ := TypeCat.ofHom fun φ =>
    envBack ((Jd ES hM a w).map φ (Env.single (car := (J a w.1).car) (idOb a)))
  naturality := by
    rintro ⟨Γ⟩ ⟨Δ⟩ τ
    induction τ using Quot.inductionOn with
    | h τ0 =>
      ext φ
      change envBack ((Jd ES hM a w).map (φ ≫ (ProfPresentation.sigIncl ES T13.prof).map
        ((Quotient.functor (homRel ES)).map τ0)) _) = _
      exact (congrArg envBack (ConcreteCategory.congr_hom ((Jd ES hM a w).map_comp φ _) _)).trans
        (back_nat ES hM a w τ0 _)

/-! ### The inverse: a generalized element is determined by its values on generators -/

/-- A context morphism `x : a ⊢ Γ` as a generalized element of the profunctor. -/
def cl (ES : Set (Equation TypeSig)) (a : TOb) {Γ : Ctx TypeSig}
    (φ : CtxHom (S := sig13.tilde) [Sum.inl (ob a)] (Γ.map Sum.inr)) :
    ((T13.prof.prof ES).obj (op (Gf.obj a))).obj ((Quotient.functor (homRel ES)).obj ⟨Γ⟩) :=
  (Quotient.functor (homRel (ProfPresentation.fullEqns ES T13.prof))).map
    (X := ⟨[Sum.inl (ob a)]⟩) (Y := ⟨Γ.map Sum.inr⟩) φ

/-- The projection onto a variable, as a morphism of `Cxt_Σ`. -/
def prj {Γ : Ctx TypeSig} {τ : TypeSig.Srt} (y : Var Γ τ) : (⟨Γ⟩ : Cxt TypeSig) ⟶ ⟨[τ]⟩ :=
  CtxHom.single (Term.var y)

/-- The value of `η` on a single term `x : a ⊢ t : τ`. -/
def val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : TOb}
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) {τ : TypeSig.Srt}
    (t : Term sig13.tilde [(Sum.inl (ob a) : sig13.tilde.Srt)] (Sum.inr τ)) : stdInterp.car τ :=
  (η.app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (cl ES a (Γ := [τ]) (CtxHom.single t)))
    Var.zero

theorem proj_val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : TOb}
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) {Γ : Ctx TypeSig}
    (φ : CtxHom (S := sig13.tilde) [Sum.inl (ob a)] (Γ.map Sum.inr)) {τ : TypeSig.Srt}
    (y : Var Γ τ) :
    (η.app ((Quotient.functor (homRel ES)).obj ⟨Γ⟩) (cl ES a φ)) y =
      val η (φ (Var.map Sum.inr y)) := by
  have h := ConcreteCategory.congr_hom
    (η.naturality ((Quotient.functor (homRel ES)).map (prj y))) (cl ES a φ)
  have e : ((T13.prof.prof ES).obj (op (Gf.obj a))).map
      ((Quotient.functor (homRel ES)).map (prj y)) (cl ES a φ) =
      cl ES a (Γ := [τ]) (CtxHom.single (φ (Var.map Sum.inr y))) := by
    show cl ES a φ ≫ (Quotient.functor _).map
      (CtxHom.translate (Signature.Hom.toKHom T13.prof.sig.inclSig) (prj y)) = _
    unfold cl
    refine (Functor.map_comp _ _ _).symm.trans ?_
    congr 1
    funext s x
    cases x with
    | zero =>
      exact congrArg (fun u => Term.subst u φ) (translateV_inclSig T13.prof.sig (Term.var y))
    | succ z => cases z
  have h2 : η.app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
      (cl ES a (Γ := [τ]) (CtxHom.single (φ (Var.map Sum.inr y)))) =
      (stdInterp.descend hM).map ((Quotient.functor (homRel ES)).map (prj y))
        (η.app _ (cl ES a φ)) := by
    rw [← e]; exact h
  exact (congrFun (congrFun h2 τ) Var.zero).symm

theorem prov_val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : TOb}
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) {τ : TypeSig.Srt}
    {t t' : Term sig13.tilde [(Sum.inl (ob a) : sig13.tilde.Srt)] (Sum.inr τ)}
    (h : Provable (ProfPresentation.fullEqns ES T13.prof) t t') : val η t = val η t' := by
  have e : cl ES a (Γ := [τ]) (CtxHom.single t) = cl ES a (Γ := [τ]) (CtxHom.single t') :=
    by
      unfold cl
      apply CategoryTheory.Quotient.sound
      intro s x
      cases x with
      | zero => exact h
      | succ z => cases z
  unfold val; rw [e]

theorem op_val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : TOb}
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) (f : TypeSig.Sym)
    (args : CtxHom (S := sig13.tilde) [Sum.inl (ob a)] ((TypeSig.dom f).map Sum.inr)) :
    val η (Term.app (S := sig13.tilde) (Sum.inr (Sum.inr f)) args) =
      stdInterp.op f (fun _ y => val η (args (Var.map Sum.inr y))) := by
  let σf : (⟨TypeSig.dom f⟩ : Cxt TypeSig) ⟶ ⟨[TypeSig.cod f]⟩ :=
    CtxHom.single (Term.app f (fun _ z => Term.var z))
  have h := ConcreteCategory.congr_hom
    (η.naturality ((Quotient.functor (homRel ES)).map σf)) (cl ES a args)
  have e : ((T13.prof.prof ES).obj (op (Gf.obj a))).map
      ((Quotient.functor (homRel ES)).map σf) (cl ES a args) =
      cl ES a (Γ := [TypeSig.cod f])
        (CtxHom.single (Term.app (S := sig13.tilde) (Sum.inr (Sum.inr f)) args)) := by
    show cl ES a args ≫ (Quotient.functor _).map
      (CtxHom.translate (Signature.Hom.toKHom T13.prof.sig.inclSig) σf) = _
    unfold cl
    refine (Functor.map_comp _ _ _).symm.trans ?_
    congr 1
    funext s x
    cases x with
    | zero =>
      refine (congrArg (fun u => Term.subst u args)
        (translateV_inclSig T13.prof.sig (Term.app f (fun _ z => Term.var z)))).trans ?_
      have hk : CtxHom.ofMap (T := sig13.tilde) Sum.inr (TypeSig.dom f)
          (fun _ y => embS sig13 (Term.var y)) = fun _ z => Term.var z :=
        ofMap_eq_of (T := sig13.tilde) Sum.inr (TypeSig.dom f) _ (fun _ z => Term.var z)
          (fun _ y => rfl)
      show Term.subst (Term.app (S := sig13.tilde) (Sum.inr (Sum.inr f))
        (CtxHom.ofMap (T := sig13.tilde) Sum.inr (TypeSig.dom f)
          (fun _ y => embS sig13 (Term.var y)))) args = _
      rw [hk]
      rfl
    | succ z => cases z
  have h2 : η.app ((Quotient.functor (homRel ES)).obj ⟨[TypeSig.cod f]⟩)
      (cl ES a (Γ := [TypeSig.cod f])
        (CtxHom.single (Term.app (S := sig13.tilde) (Sum.inr (Sum.inr f)) args))) =
      (stdInterp.descend hM).map ((Quotient.functor (homRel ES)).map σf)
        (η.app _ (cl ES a args)) := by
    rw [← e]; exact h
  refine (congrFun (congrFun h2 _) Var.zero).trans ?_
  show stdInterp.op f (fun _ z => (η.app _ (cl ES a args)) z) = _
  congr 1
  funext s y
  exact proj_val η args y

theorem eval_embG (a : TOb) (w : AlgDB.Tests.Ex.T.Raw a) {Γ : Ctx G13sig} {s : G13sig.Srt} (u : Term G13sig Γ s)
    (ρ : Env (J a w).car (Γ.map Sum.inl)) :
    (embG sig13 u).eval (J a w) ρ = u.eval (I a) (fun _ y => ρ (Var.map Sum.inl y)) := by
  induction u with
  | var x => rfl
  | app f args ih =>
    rcases f with ⟨x, y, e⟩
    show (Term.eval (J a w) ρ (CtxHom.ofMap (T := sig13.tilde) Sum.inl (G13sig.dom ⟨x, y, e⟩)
      (fun _ z => embG sig13 (args z)) Var.zero) : a ⟶ obj x) ≫ edgeHom e =
      ((args Var.zero).eval (I a) (fun _ y => ρ (Var.map Sum.inl y)) : a ⟶ obj x) ≫ edgeHom e
    exact congrArg (· ≫ edgeHom e) ((congrArg (Term.eval (J a w) ρ)
      (ofMap_map_var (T := sig13.tilde) Sum.inl (G13sig.dom ⟨x, y, e⟩) _ Var.zero)).trans (ih Var.zero))

/-- The generator `x.p.att`. -/
def gen (a : TOb) (att : Att13) (f : a ⟶ obj (sig13.src att)) :
    Term sig13.tilde [(Sum.inl (ob a) : sig13.tilde.Srt)] (Sum.inr (sig13.tgt att)) :=
  Term.app (S := sig13.tilde) (Sum.inr (Sum.inl att))
    (Term.args1 (embG sig13 (pathTo f (Term.var Var.zero : Term G13sig [ob a] (ob a)))))

/-- `η ↦ w`: read the observations off `η` at the generators. -/
def chi {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : TOb}
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    AlgDB.Tests.Ex.T.Raw a := fun d p att =>
  match d, p, att with
  | .old .emp, p, .sal => val η (gen a .sal p)
  | .old .emp, p, .last => val η (gen a .last p)
  | .old .dept, p, .name => val η (gen a .name p)
  | .new, _, att => PEmpty.elim att

/-- The statement of `stmt_all`, trivial on entity sorts. -/
def Stmt {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : TOb}
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    (s : sig13.tilde.Srt) → Term sig13.tilde [(Sum.inl (ob a) : sig13.tilde.Srt)] s → Prop
  | .inl _, _ => True
  | .inr _, t => val η t = t.eval (J a (chi η)) (Env.single (car := (J a (chi η)).car) (s := Sum.inl (ob a)) (idOb a))

theorem stmt_all {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : TOb}
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) {s : sig13.tilde.Srt}
    (t : Term sig13.tilde [(Sum.inl (ob a) : sig13.tilde.Srt)] s) : Stmt η s t := by
  induction t with
  | var x =>
    cases x with
    | zero => trivial
    | succ z => cases z
  | app f args ih =>
    rcases f with ⟨x, y, e⟩ | att | f
    · trivial
    · show val η (Term.app _ args) = attVal (chi η) att
        ((args Var.zero).eval (J a (chi η)) (Env.single (car := (J a (chi η)).car) (s := Sum.inl (ob a)) (idOb a)))
      obtain ⟨u, hu⟩ := pure_inl sig13 (Γ := [ob a]) (args Var.zero) (sig13.src att) rfl
      have hu' : embG sig13 u = args Var.zero := eq_of_heq hu
      have hp : Provable (ProfPresentation.fullEqns ES T13.prof) (embG sig13 u)
          (embG sig13 (pathTo (ev u) (Term.var Var.zero : Term G13sig [ob a] (ob a)))) := by
        have := Provable.translateV (ProfPresentation.inclGraph_resp ES T13.prof) (nf u).symm
        exact (congrArg₂ (Provable (ProfPresentation.fullEqns ES T13.prof))
          (translateV_inclGraph T13.prof.sig u) (translateV_inclGraph T13.prof.sig _)).mp this
      have h1 : val η (Term.app (S := sig13.tilde) (Sum.inr (Sum.inl att)) args) =
          val η (gen a att (ev u)) := by
        apply prov_val
        apply Provable.congr
        intro s z
        cases z with
        | zero =>
          exact (congrArg (fun t => Provable (ProfPresentation.fullEqns ES T13.prof) t
            (embG sig13 (pathTo (ev u) (Term.var Var.zero : Term G13sig [ob a] (ob a))))) hu').mp hp
        | succ z => cases z
      have h2 : ∀ (att' : Att13) (f : a ⟶ obj (sig13.src att')),
          val η (gen a att' f) = attVal (chi η) att' f := by
        intro att' f; cases att' <;> rfl
      have h3 : ev u = (args Var.zero).eval (J a (chi η))
          (Env.single (car := (J a (chi η)).car) (s := Sum.inl (ob a)) (idOb a)) := by
        rw [← hu']
        refine Eq.trans ?_ (eval_embG a (chi η) u _).symm
        unfold ev
        congr 1
        funext s z
        cases z with
        | zero => rfl
        | succ z => cases z
      exact h1.trans ((h2 att (ev u)).trans (congrArg (attVal (chi η) att) h3))
    · show val η (Term.app _ args) = stdInterp.op f (fun _ y =>
        (args (Var.map Sum.inr y)).eval (J a (chi η))
          (Env.single (car := (J a (chi η)).car) (s := Sum.inl (ob a)) (idOb a)))
      refine (op_val η f args).trans ?_
      congr 1
      funext s y
      exact ih (Var.map Sum.inr y)

theorem chi_Q {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : TOb}
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    ∀ (d : TOb) (p : a ⟶ d), AlgDB.Tests.Ex.T.Q d (AlgDB.Tests.Ex.T.shift p (chi η))
  | .old .dept, _ => trivial
  | .old .emp, p => by
    let σ : CtxHom (S := sig13.tilde) [Sum.inl (ob a)] [Sum.inl Ent13.emp] :=
      CtxHom.single (embG sig13 (pathOnT p (Term.var Var.zero : Term G13sig [ob a] (ob a))))
    have hp : Provable (ProfPresentation.fullEqns ES T13.prof) (eqEmp.lhs.subst σ)
        (eqEmp.rhs.subst σ) := .subst (.ax eqEmp (Or.inr (Or.inl rfl))) σ
    have h4 := ((stmt_all η (eqEmp.lhs.subst σ)).symm.trans
      ((prov_val η hp).trans (stmt_all η (eqEmp.rhs.subst σ))))
    have h5 := (Term.eval_subst _ eqEmp.lhs σ _).symm.trans
      (h4.trans (Term.eval_subst _ eqEmp.rhs σ _))
    clear h4
    revert h5
    rcases a with a | _
    · cases a <;> cases p <;> exact fun h4 => @of_decide_eq_true _ (Int.decLe _ _) h4
    · rcases p with ⟨i, p'⟩
      cases i <;> cases p' <;> exact fun h4 => @of_decide_eq_true _ (Int.decLe _ _) h4
  | .new, p => by
    rcases a with a | _
    · exact PEmpty.elim p
    · have hp1 : Provable (ProfPresentation.fullEqns ES T13.prof) eqQR1.lhs eqQR1.rhs :=
        .ax eqQR1 (Or.inr (Or.inr (Or.inl rfl)))
      have hp2 : Provable (ProfPresentation.fullEqns ES T13.prof) eqQR2.lhs eqQR2.rhs :=
        .ax eqQR2 (Or.inr (Or.inr (Or.inr rfl)))
      have h1 := (stmt_all η eqQR1.lhs).symm.trans ((prov_val η hp1).trans (stmt_all η eqQR1.rhs))
      have h2 := (stmt_all η eqQR2.lhs).symm.trans ((prov_val η hp2).trans (stmt_all η eqQR2.rhs))
      exact ⟨@of_decide_eq_true _ (Int.decLe _ _) h1, h2.trans (admin_eval _ _ _)⟩

/-- `η ↦ w` as a point of the twin. -/
def toPts {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : TOb}
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    (AlgDB.Tests.Ex.T.V).obj a :=
  ⟨chi η, chi_Q η⟩

theorem eta_chi (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : TOb)
    (η : (T13.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    etaOf ES hM a (toPts η) = η := by
  ext ⟨⟨Γ⟩⟩ φ
  induction φ using Quot.inductionOn with
  | h φ0 =>
    funext s y
    exact (stmt_all η (φ0 (Var.map Sum.inr y))).symm.trans (proj_val η φ0 y).symm

theorem chi_eta (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : TOb)
    (w : (AlgDB.Tests.Ex.T.V).obj a) : toPts (etaOf ES hM a w) = w := by
  apply Subtype.ext
  funext d p att
  rcases a with a | _ <;> rcases d with d | _
  · cases a <;> cases d <;> cases att <;> cases p <;> rfl
  · exact PEmpty.elim p
  · rcases p with ⟨i, p'⟩; cases d <;> cases att <;> cases i <;> cases p' <;> rfl
  · exact PEmpty.elim att

/-- Precomposition with `f` is a homomorphism `J (shift f w) → J w`. -/
def hShift {a b : TOb} (f : a ⟶ b) (w : AlgDB.Tests.Ex.T.Raw a) :
    Interp.Hom (J b (AlgDB.Tests.Ex.T.shift f w)) (J a w) where
  app
    | .inl _, g => f ≫ g
    | .inr _, x => x
  comm
    | .inl ⟨_, _, _⟩, _ => (Category.assoc _ _ _).symm
    | .inr (.inl att), _ => by cases att <;> rfl
    | .inr (.inr _), _ => rfl

theorem eta_nat (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) {a b : TOb} (f : a ⟶ b)
    (w : (AlgDB.Tests.Ex.T.V).obj a) :
    etaOf ES hM b ((AlgDB.Tests.Ex.T.V).map f w) =
      (T13.prof.prof ES).map (Gf.map f).op ≫ etaOf ES hM a w := by
  ext ⟨⟨Γ⟩⟩ φ
  induction φ using Quot.inductionOn with
  | h φ0 =>
    funext s y
    show (φ0 (Var.map Sum.inr y)).eval (J b (AlgDB.Tests.Ex.T.shift f w.1))
        (Env.single (car := (J b (AlgDB.Tests.Ex.T.shift f w.1)).car) (s := Sum.inl (ob b)) (idOb b)) =
      ((φ0 (Var.map Sum.inr y)).subst (CtxHom.translate
        (Signature.Hom.toKHom T13.prof.sig.inclGraph) (sgl f))).eval (J a w.1)
          (Env.single (car := (J a w.1).car) (s := Sum.inl (ob a)) (idOb a))
    refine Eq.trans ?_ (Term.eval_subst (J a w.1) (φ0 (Var.map Sum.inr y))
      (CtxHom.translate (Signature.Hom.toKHom T13.prof.sig.inclGraph) (sgl f)) _).symm
    refine (Term.eval_hom (hShift f w.1) (φ0 (Var.map Sum.inr y)) _).trans ?_
    congr 1
    funext s' z
    cases z with
    | zero =>
      rcases a with a | _ <;> rcases b with b | _
      · cases a <;> cases b <;> cases f <;> rfl
      · exact PEmpty.elim f
      · rcases f with ⟨i, p⟩; cases b <;> cases i <;> cases p <;> rfl
      · rfl
    | succ z => cases z

/-- The points iso. -/
def ptsIso (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) :
    AlgDB.Tests.Ex.T.V ≅ Gf ⋙ (T13.prof.prof ES).rightOp ⋙
      yoneda.obj (stdInterp.descend hM) :=
  NatIso.ofComponents
    (fun a => Equiv.toIso
      { toFun := etaOf ES hM a
        invFun := toPts
        left_inv := chi_eta ES hM a
        right_inv := eta_chi ES hM a })
    (fun {a b} f => by
      ext w
      exact eta_nat ES hM f w)



/-- The twin bridge. -/
theorem T13_iso_twin_aux (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) :
    Nonempty (TwinBridge T13 ES stdInterp hM AlgDB.Tests.Ex.T) := by
  let R := (T13.prof.prof ES).rightOp ⋙ yoneda.obj (stdInterp.descend hM)
  let e : TOb ≌ T13.cat.Presented := Gf.asEquivalence
  exact ⟨{ ent := e.symm,
            pts := Functor.isoWhiskerLeft e.inverse (ptsIso ES hM) ≪≫ (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight e.counitIso R ≪≫ Functor.leftUnitor R }⟩

end E5_13_T13twin

/-- **Example 5.13**: `T` is bridged to the semantic twin `AlgDB.Tests.Ex.T`. Fig. 2 erratum: needs
`hM : stdInterp.Sat ES`, e.g. `TypeEqs_strict_paper`; `Admin` is the string `"Admin"` only under the
strict reading of `dot`/`letter`. -/
theorem T13_iso_twin (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) :
    Nonempty (TwinBridge T13 ES stdInterp hM AlgDB.Tests.Ex.T) :=
  E5_13_T13twin.T13_iso_twin_aux ES hM

/-! ### Example 5.14: the schema `R` and the mapping `F : R → T` -/

/-- Attributes of `R`. -/
inductive Att14 | diff | empLast | deptName

/-- The vertex `A` of `R`. -/
inductive Vtx14 | A

instance : Quiver.{0} Vtx14 := ⟨fun _ _ => PEmpty.{1}⟩

/-- **Example 5.14**: `R` has one entity `A`, three attributes, no equations. -/
def R14 : SchemaPres TypeSig where
  cat :=
    { V := Vtx14
      quiver := inferInstance
      eqns := ∅
      unary := fun _ h => h.elim }
  prof :=
    { sig :=
        { Att := Att14
          src := fun _ => Vtx14.A
          tgt := fun | .diff => TSort.int | .empLast | .deptName => TSort.str }
      eqns := ∅
      isProf := fun _ h => h.elim }

/-- Graph part of `F`: `A ↦ QR`. -/
def kg14 : KHom (Signature.ofQuiver R14.cat.V) G13sig where
  onSrt := fun _ => .qr
  onSym := fun e => e.2.2.elim

/-- Attribute images: `diff` goes to `g.sec.sal − f.sal`; `emp_last` goes to `f.last`; `dept_name` goes to `g.name`. -/
def α14 (att : Att14) :
    Term T13.sig [Sum.inl (kg14.onSrt (R14.prof.sig.src att))] (Sum.inr (R14.prof.sig.tgt att)) :=
  match att with
  | .diff => subT (at13 .sal (fkT .sec (fkT .g (.var .zero)))) (at13 .sal (fkT .f (.var .zero)))
  | .empLast => at13 .last (fkT .f (.var .zero))
  | .deptName => at13 .name (fkT .g (.var .zero))

theorem F14_respG : kg14.Resp R14.cat.eqns T13.cat.eqns :=
  fun _ h => absurd h (Set.notMem_empty _)

theorem F14_respO (ES : Set (Equation TypeSig)) :
    ∀ e ∈ R14.prof.eqns, Provable (T13.Etot ES)
      (e.lhs.translateV (SchemaPres.buildKT (P := R14) (Q := T13) kg14 α14)) (e.rhs.translateV (SchemaPres.buildKT (P := R14) (Q := T13) kg14 α14)) :=
  fun _ h => h.elim

/-- **Example 5.14**: `F : R → T`. -/
def F14 (ES : Set (Equation TypeSig)) : SchemaMapping (R14.schema ES) (T13.schema ES) :=
  (SchemaPres.PresMor.build kg14 α14 F14_respG (F14_respO ES)).toMapping

/-- `F` sends `A` to `QR`. -/
theorem F14_ent (ES : Set (Equation TypeSig)) :
    (F14 ES).E.obj (R14.entObj Vtx14.A) = T13.entObj .qr := rfl

/-- `F(diff) = g.sec.sal − f.sal` (the class of the image term). Fig. 2 erratum: `−` is
`add(·, neg ·)`; the literal Fig. 2 equations do not constrain it consistently. -/
theorem F14_diff (ES : Set (Equation TypeSig)) :
    (((F14 ES).O.app (op (R14.entObj Vtx14.A))).app
        ((Quotient.functor (homRel ES)).obj ⟨[TSort.int]⟩))
      (SchemaPres.obsClass (ES := ES) (P := R14) Vtx14.A TSort.int
        (SchemaPres.attGen (P := R14) Att14.diff)) =
    SchemaPres.obsClass (ES := ES) (P := T13) .qr TSort.int (α14 Att14.diff) := by
  unfold F14
  exact SchemaPres.build_att (ES := ES) (P := R14) (Q := T13) kg14 α14 F14_respG (F14_respO ES) Att14.diff

/-- `F(emp_last) = f.last`. -/
theorem F14_empLast (ES : Set (Equation TypeSig)) :
    (((F14 ES).O.app (op (R14.entObj Vtx14.A))).app
        ((Quotient.functor (homRel ES)).obj ⟨[TSort.str]⟩))
      (SchemaPres.obsClass (ES := ES) (P := R14) Vtx14.A TSort.str
        (SchemaPres.attGen (P := R14) Att14.empLast)) =
    SchemaPres.obsClass (ES := ES) (P := T13) .qr TSort.str (α14 Att14.empLast) := by
  unfold F14
  exact SchemaPres.build_att (ES := ES) (P := R14) (Q := T13) kg14 α14 F14_respG (F14_respO ES) Att14.empLast

/-- `F(dept_name) = g.name`. -/
theorem F14_deptName (ES : Set (Equation TypeSig)) :
    (((F14 ES).O.app (op (R14.entObj Vtx14.A))).app
        ((Quotient.functor (homRel ES)).obj ⟨[TSort.str]⟩))
      (SchemaPres.obsClass (ES := ES) (P := R14) Vtx14.A TSort.str
        (SchemaPres.attGen (P := R14) Att14.deptName)) =
    SchemaPres.obsClass (ES := ES) (P := T13) .qr TSort.str (α14 Att14.deptName) := by
  unfold F14
  exact SchemaPres.build_att (ES := ES) (P := R14) (Q := T13) kg14 α14 F14_respG (F14_respO ES) Att14.deptName

namespace R14Twin

theorem term_var {Γ : Ctx (Signature.ofQuiver R14.cat.V)} {s : (Signature.ofQuiver R14.cat.V).Srt}
    (t : Term (Signature.ofQuiver R14.cat.V) Γ s) : ∃ x : Var Γ s, t = Term.var x := by
  induction t with
  | var x => exact ⟨x, rfl⟩
  | app f args ih => exact f.2.2.elim

def Gf : Discrete PUnit.{1} ⥤ R14.cat.Presented where
  obj _ := R14.entObj Vtx14.A
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := (Category.comp_id _).symm

instance : Gf.Faithful where
  map_injective {a b f g} _ := Subsingleton.elim _ _

instance : Gf.Full where
  map_surjective {a b} φ := by
    refine ⟨eqToHom (by cases a; cases b; rfl), ?_⟩
    obtain ⟨φ⟩ := φ
    induction φ using Quot.inductionOn with
    | h σ =>
      apply ObjectProperty.hom_ext
      have e : σ = 𝟙 (⟨[Vtx14.A]⟩ : Cxt (Signature.ofQuiver R14.cat.V)) := by
        funext s x
        cases x with
        | zero =>
          obtain ⟨x, hx⟩ := term_var (σ Var.zero)
          cases x with
          | zero => exact hx
          | succ y => cases y
        | succ y => cases y
      subst e
      rfl


instance : Gf.EssSurj where
  mem_essImage X := by
    obtain ⟨⟨⟨Γ⟩⟩, a, h⟩ := X
    change Γ = [a] at h
    subst h
    cases a
    exact ⟨⟨⟨⟩⟩, ⟨Iso.refl _⟩⟩

instance : Gf.IsEquivalence where

abbrev c0 : Discrete PUnit.{1} := ⟨⟨⟩⟩
abbrev RawR := AlgDB.Tests.Ex.R.Raw c0

def attVal (w : RawR) : (att : Att14) → stdCar (R14.prof.sig.tgt att)
  | .diff => w c0 (𝟙 c0) AlgDB.Tests.Ex.RAtt.diff
  | .empLast => w c0 (𝟙 c0) AlgDB.Tests.Ex.RAtt.empLast
  | .deptName => w c0 (𝟙 c0) AlgDB.Tests.Ex.RAtt.deptName

def Jcar : R14.sig.Srt → Type
  | .inl _ => PUnit
  | .inr τ => stdCar τ

def J (w : RawR) : Interp R14.sig where
  car := Jcar
  op
    | .inl ⟨_, _, e⟩, _ => e.elim
    | .inr (.inl att), _ => attVal w att
    | .inr (.inr f), ρ => stdInterp.op f (fun _ y => ρ (Var.map Sum.inr y))

theorem eval_embS (w : RawR) {Γ : Ctx TypeSig} {s : TypeSig.Srt}
    (t : Term TypeSig Γ s) (ρ : Env (J w).car (Γ.map Sum.inr)) :
    (embS R14.prof.sig t).eval (J w) ρ = t.eval stdInterp (fun _ y => ρ (Var.map Sum.inr y)) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    show stdInterp.op f _ = stdInterp.op f _
    congr 1; funext s y
    exact (congrArg (Term.eval (J w) ρ) (ofMap_map_var (T := R14.prof.sig.tilde) Sum.inr
      (TypeSig.dom f) (fun _ y => embS R14.prof.sig (args y)) y)).trans (ih y)

theorem J_sat (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES)
    (w : (AlgDB.Tests.Ex.R.V).obj c0) : (J w.1).Sat (ProfPresentation.fullEqns ES R14.prof) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he) ρ
  · exact absurd he0 (Set.notMem_empty _)
  · show (e0.lhs.translateV _).eval (J w.1) ρ = (e0.rhs.translateV _).eval (J w.1) ρ
    refine (congrArg (Term.eval (J w.1) ρ) (translateV_inclSig R14.prof.sig e0.lhs)).trans
      (Eq.trans ?_ (congrArg (Term.eval (J w.1) ρ) (translateV_inclSig R14.prof.sig e0.rhs)).symm)
    exact (eval_embS w.1 e0.lhs ρ).trans ((hM e0 he0 _).trans (eval_embS w.1 e0.rhs ρ).symm)
  · exact absurd he (Set.notMem_empty _)

/-- Restrict a `J`-environment. -/
def envBack {w : RawR} {Γ : Ctx TypeSig}
    (ρ : Env (J w).car (Γ.map Sum.inr)) : Env stdInterp.car Γ :=
  fun _ y => ρ (Var.map Sum.inr y)

/-- `J` descended to `Cxt_Υ̃/E_tot`. -/
abbrev Jd (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) 
    (w : (AlgDB.Tests.Ex.R.V).obj c0) : CxtE (ProfPresentation.fullEqns ES R14.prof) ⥤ Type :=
  (J w.1).descend (J_sat ES hM w)

theorem back_nat (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) 
    (w : (AlgDB.Tests.Ex.R.V).obj c0) {Γ Δ : Ctx TypeSig} (τ0 : CtxHom Γ Δ)
    (ρ : Env (J w.1).car (Γ.map Sum.inr)) :
    envBack ((Jd ES hM w).map ((ProfPresentation.sigIncl ES R14.prof).map
      ((Quotient.functor (homRel ES)).map (show (⟨Γ⟩ : Cxt TypeSig) ⟶ ⟨Δ⟩ from τ0))) ρ) =
    (stdInterp.descend hM).map
      ((Quotient.functor (homRel ES)).map (show (⟨Γ⟩ : Cxt TypeSig) ⟶ ⟨Δ⟩ from τ0)) (envBack ρ) := by
  funext s y
  show ((CtxHom.translate (Signature.Hom.toKHom R14.prof.sig.inclSig) τ0) (Var.map Sum.inr y)).eval
    (J w.1) ρ = (τ0 y).eval stdInterp (envBack ρ)
  exact (congrArg (Term.eval (J w.1) ρ) (ofMap_map_var (T := R14.prof.sig.tilde) Sum.inr Δ _ y)).trans
    ((congrArg (Term.eval (J w.1) ρ) (translateV_inclSig R14.prof.sig (τ0 y))).trans
      (eval_embS w.1 (τ0 y) ρ))

/-- `w ↦ η_w`: evaluate a generalized element at the generic row. -/
def etaOf (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) 
    (w : (AlgDB.Tests.Ex.R.V).obj c0) :
    (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM where
  app Γ := TypeCat.ofHom fun φ =>
    envBack ((Jd ES hM w).map φ (Env.single (car := (J w.1).car) (s := Sum.inl Vtx14.A) PUnit.unit))
  naturality := by
    rintro ⟨Γ⟩ ⟨Δ⟩ τ
    induction τ using Quot.inductionOn with
    | h τ0 =>
      ext φ
      change envBack ((Jd ES hM w).map (φ ≫ (ProfPresentation.sigIncl ES R14.prof).map
        ((Quotient.functor (homRel ES)).map τ0)) _) = _
      exact (congrArg envBack (ConcreteCategory.congr_hom ((Jd ES hM w).map_comp φ _) _)).trans
        (back_nat ES hM w τ0 _)

/-! ### The inverse: a generalized element is determined by its values on generators -/

/-- A context morphism `x : a ⊢ Γ` as a generalized element of the profunctor. -/
def cl (ES : Set (Equation TypeSig)) {Γ : Ctx TypeSig}
    (φ : CtxHom (S := R14.prof.sig.tilde) [Sum.inl Vtx14.A] (Γ.map Sum.inr)) :
    ((R14.prof.prof ES).obj (op (R14.entObj Vtx14.A))).obj ((Quotient.functor (homRel ES)).obj ⟨Γ⟩) :=
  (Quotient.functor (homRel (ProfPresentation.fullEqns ES R14.prof))).map
    (X := ⟨[Sum.inl Vtx14.A]⟩) (Y := ⟨Γ.map Sum.inr⟩) φ

/-- The projection onto a variable, as a morphism of `Cxt_Σ`. -/
def prj {Γ : Ctx TypeSig} {τ : TypeSig.Srt} (y : Var Γ τ) : (⟨Γ⟩ : Cxt TypeSig) ⟶ ⟨[τ]⟩ :=
  CtxHom.single (Term.var y)

/-- The value of `η` on a single term `x : a ⊢ t : τ`. -/
def val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} 
    (η : (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM) {τ : TypeSig.Srt}
    (t : Term R14.prof.sig.tilde [(Sum.inl Vtx14.A : R14.prof.sig.tilde.Srt)] (Sum.inr τ)) : stdInterp.car τ :=
  (η.app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (cl ES (Γ := [τ]) (CtxHom.single t)))
    Var.zero

theorem proj_val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} 
    (η : (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM) {Γ : Ctx TypeSig}
    (φ : CtxHom (S := R14.prof.sig.tilde) [Sum.inl Vtx14.A] (Γ.map Sum.inr)) {τ : TypeSig.Srt}
    (y : Var Γ τ) :
    (η.app ((Quotient.functor (homRel ES)).obj ⟨Γ⟩) (cl ES φ)) y =
      val η (φ (Var.map Sum.inr y)) := by
  have h := ConcreteCategory.congr_hom
    (η.naturality ((Quotient.functor (homRel ES)).map (prj y))) (cl ES φ)
  have e : ((R14.prof.prof ES).obj (op (R14.entObj Vtx14.A))).map
      ((Quotient.functor (homRel ES)).map (prj y)) (cl ES φ) =
      cl ES (Γ := [τ]) (CtxHom.single (φ (Var.map Sum.inr y))) := by
    show cl ES φ ≫ (Quotient.functor _).map
      (CtxHom.translate (Signature.Hom.toKHom R14.prof.sig.inclSig) (prj y)) = _
    unfold cl
    refine (Functor.map_comp _ _ _).symm.trans ?_
    congr 1
    funext s x
    cases x with
    | zero =>
      exact congrArg (fun u => Term.subst u φ) (translateV_inclSig R14.prof.sig (Term.var y))
    | succ z => cases z
  have h2 : η.app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
      (cl ES (Γ := [τ]) (CtxHom.single (φ (Var.map Sum.inr y)))) =
      (stdInterp.descend hM).map ((Quotient.functor (homRel ES)).map (prj y))
        (η.app _ (cl ES φ)) := by
    rw [← e]; exact h
  exact (congrFun (congrFun h2 τ) Var.zero).symm

theorem prov_val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} 
    (η : (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM) {τ : TypeSig.Srt}
    {t t' : Term R14.prof.sig.tilde [(Sum.inl Vtx14.A : R14.prof.sig.tilde.Srt)] (Sum.inr τ)}
    (h : Provable (ProfPresentation.fullEqns ES R14.prof) t t') : val η t = val η t' := by
  have e : cl ES (Γ := [τ]) (CtxHom.single t) = cl ES (Γ := [τ]) (CtxHom.single t') :=
    by
      unfold cl
      apply CategoryTheory.Quotient.sound
      intro s x
      cases x with
      | zero => exact h
      | succ z => cases z
  unfold val; rw [e]

theorem op_val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} 
    (η : (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM) (f : TypeSig.Sym)
    (args : CtxHom (S := R14.prof.sig.tilde) [Sum.inl Vtx14.A] ((TypeSig.dom f).map Sum.inr)) :
    val η (Term.app (S := R14.prof.sig.tilde) (Sum.inr (Sum.inr f)) args) =
      stdInterp.op f (fun _ y => val η (args (Var.map Sum.inr y))) := by
  let σf : (⟨TypeSig.dom f⟩ : Cxt TypeSig) ⟶ ⟨[TypeSig.cod f]⟩ :=
    CtxHom.single (Term.app f (fun _ z => Term.var z))
  have h := ConcreteCategory.congr_hom
    (η.naturality ((Quotient.functor (homRel ES)).map σf)) (cl ES args)
  have e : ((R14.prof.prof ES).obj (op (R14.entObj Vtx14.A))).map
      ((Quotient.functor (homRel ES)).map σf) (cl ES args) =
      cl ES (Γ := [TypeSig.cod f])
        (CtxHom.single (Term.app (S := R14.prof.sig.tilde) (Sum.inr (Sum.inr f)) args)) := by
    show cl ES args ≫ (Quotient.functor _).map
      (CtxHom.translate (Signature.Hom.toKHom R14.prof.sig.inclSig) σf) = _
    unfold cl
    refine (Functor.map_comp _ _ _).symm.trans ?_
    congr 1
    funext s x
    cases x with
    | zero =>
      refine (congrArg (fun u => Term.subst u args)
        (translateV_inclSig R14.prof.sig (Term.app f (fun _ z => Term.var z)))).trans ?_
      have hk : CtxHom.ofMap (T := R14.prof.sig.tilde) Sum.inr (TypeSig.dom f)
          (fun _ y => embS R14.prof.sig (Term.var y)) = fun _ z => Term.var z :=
        ofMap_eq_of (T := R14.prof.sig.tilde) Sum.inr (TypeSig.dom f) _ (fun _ z => Term.var z)
          (fun _ y => rfl)
      show Term.subst (Term.app (S := R14.prof.sig.tilde) (Sum.inr (Sum.inr f))
        (CtxHom.ofMap (T := R14.prof.sig.tilde) Sum.inr (TypeSig.dom f)
          (fun _ y => embS R14.prof.sig (Term.var y)))) args = _
      rw [hk]
      rfl
    | succ z => cases z
  have h2 : η.app ((Quotient.functor (homRel ES)).obj ⟨[TypeSig.cod f]⟩)
      (cl ES (Γ := [TypeSig.cod f])
        (CtxHom.single (Term.app (S := R14.prof.sig.tilde) (Sum.inr (Sum.inr f)) args))) =
      (stdInterp.descend hM).map ((Quotient.functor (homRel ES)).map σf)
        (η.app _ (cl ES args)) := by
    rw [← e]; exact h
  refine (congrFun (congrFun h2 _) Var.zero).trans ?_
  show stdInterp.op f (fun _ z => (η.app _ (cl ES args)) z) = _
  congr 1
  funext s y
  exact proj_val η args y


/-- `η ↦ w`: read the observations off `η` at the generators. -/
def chi {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES}
    (η : (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM) : RawR :=
  fun _ _ att =>
  match att with
  | .diff => val η (SchemaPres.attGen (P := R14) Att14.diff)
  | .empLast => val η (SchemaPres.attGen (P := R14) Att14.empLast)
  | .deptName => val η (SchemaPres.attGen (P := R14) Att14.deptName)

theorem term_inl' {Γ : Ctx R14.sig} {s : R14.sig.Srt} (t : Term R14.sig Γ s)
    (h : s = Sum.inl Vtx14.A) : ∃ x : Var Γ s, t = Term.var x := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | app f args =>
    rcases f with ⟨x, y, e⟩ | att | f
    · exact e.elim
    · exact nomatch h
    · exact nomatch h

theorem term_inl {t : Term R14.sig [Sum.inl Vtx14.A] (Sum.inl Vtx14.A)} :
    t = Term.var Var.zero := by
  obtain ⟨x, hx⟩ := term_inl' t rfl
  cases x with
  | zero => exact hx
  | succ y => cases y

/-- The statement of `stmt_all`, trivial on entity sorts. -/
def Stmt {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES}
    (η : (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM) :
    (s : R14.sig.Srt) → Term R14.sig [Sum.inl Vtx14.A] s → Prop
  | .inl _, _ => True
  | .inr _, t => val η t = t.eval (J (chi η)) (Env.single (car := (J (chi η)).car) (s := Sum.inl Vtx14.A) PUnit.unit)

theorem stmt_all {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES}
    (η : (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM) {s : R14.sig.Srt}
    (t : Term R14.sig [Sum.inl Vtx14.A] s) : Stmt η s t := by
  induction t with
  | var x =>
    cases x with
    | zero => trivial
    | succ z => cases z
  | app f args ih =>
    rcases f with ⟨x, y, e⟩ | att | f
    · trivial
    · show val η (Term.app _ args) = attVal (chi η) att
      have ha : args = Term.args1 (Term.var Var.zero) := by
        funext s z
        cases z with
        | zero => exact term_inl
        | succ z => cases z
      rw [ha]
      cases att <;> rfl
    · show val η (Term.app _ args) = stdInterp.op f (fun _ y =>
        (args (Var.map Sum.inr y)).eval (J (chi η))
          (Env.single (car := (J (chi η)).car) (s := Sum.inl Vtx14.A) PUnit.unit))
      refine (op_val η f args).trans ?_
      congr 1
      funext s y
      exact ih (Var.map Sum.inr y)

def toPts {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES}
    (η : (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM) :
    (AlgDB.Tests.Ex.R.V).obj c0 :=
  ⟨chi η, fun _ _ => trivial⟩

theorem eta_chi (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES)
    (η : (R14.prof.prof ES).obj (op (R14.entObj Vtx14.A)) ⟶ stdInterp.descend hM) :
    etaOf ES hM (toPts η) = η := by
  ext ⟨⟨Γ⟩⟩ φ
  induction φ using Quot.inductionOn with
  | h φ0 =>
    funext s y
    exact (stmt_all η (φ0 (Var.map Sum.inr y))).symm.trans (proj_val η φ0 y).symm

theorem chi_eta (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES)
    (w : (AlgDB.Tests.Ex.R.V).obj c0) : toPts (etaOf ES hM w) = w := by
  apply Subtype.ext
  funext d p att
  rcases d with ⟨⟨⟩⟩
  obtain rfl : p = 𝟙 c0 := Subsingleton.elim _ _
  cases att <;> rfl

def ptsIso (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) :
    AlgDB.Tests.Ex.R.V ≅ Gf ⋙ (R14.prof.prof ES).rightOp ⋙
      yoneda.obj (stdInterp.descend hM) :=
  NatIso.ofComponents
    (fun a => Equiv.toIso
      { toFun := etaOf ES hM
        invFun := toPts
        left_inv := chi_eta ES hM
        right_inv := eta_chi ES hM })
    (fun {a b} f => by
      rcases a with ⟨⟨⟩⟩
      rcases b with ⟨⟨⟩⟩
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      ext w
      simp)

end R14Twin


open R14Twin in
/-- **Example 5.14**: `R` is bridged to the semantic twin `AlgDB.Tests.Ex.R` (all triples). -/
theorem R14_iso_twin (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) :
    Nonempty (TwinBridge R14 ES stdInterp hM AlgDB.Tests.Ex.R) := by
  let φ := ptsIso ES hM
  let R := (R14.prof.prof ES).rightOp ⋙ yoneda.obj (stdInterp.descend hM)
  let e : Discrete PUnit.{1} ≌ R14.cat.Presented := Gf.asEquivalence
  exact ⟨{ ent := e.symm,
            pts := Functor.isoWhiskerLeft e.inverse φ ≪≫ (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight e.counitIso R ≪≫ Functor.leftUnitor R }⟩


end E513

end AlgDB.Syntax
