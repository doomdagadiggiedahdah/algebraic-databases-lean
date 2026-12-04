import AlgDB.Pres.TypeSide
import AlgDB.Pres.Schema
import AlgDB.Paper.E5_8

/-!
# [PRES] presented schemas vs. their semantic twins; Example 5.8 rebuilt from Fig. 3

Paper, Example 5.8 with Fig. 3, l.2520-2635 (paraphrased; `ref/paper.txt`). The entity category S_e is the
free category on the graph Emp ⇄ Dept with arrows mgr, wrk and sec, modulo the equations mgr.mgr = mgr,
mgr.wrk = wrk and sec.wrk = id. The attributes are sal : Emp → Int, last : Emp → Str and name : Dept → Str, and one
observable equation says that every employee's salary is at most that of their manager.

The worked examples use semantic twins (`AlgDB.Tests.Pres C`, `Tests/Presented.lean`): a
hand-written entity category `C` and, per entity, the set `T.V c` of observation tuples satisfying
the observable equations. A presented schema `P` has the same data once a model `M` of the typeside
is fixed: its entities `Fr(G)/E_e`, and for each entity `a` the set of algebra maps
`S_o(a, -) ⟶ M`, i.e. the `M`-valued points of `κ[attributes]/E_o` (`TwinBridge.pts`).

The schemas themselves cannot be isomorphic: the twin's typeside is the semantic `Ty` (all
functions), the presented one is `Cxt_Σ/E_Σ`. So the bridge is an equivalence of entity
categories plus an isomorphism of the point functors over it.

* `TwinBridge P ES M hM T`.
* `E58` : Fig. 3 as a `SchemaPres TypeSig` (path equations `E_e`, observation equation `E_o`).
* (c) `presented_iso_twin` : for any typeside equations `ES` that `(ℤ, Bool, String)` satisfies,
  `E58` is bridged to the twin `AlgDB.Tests.Ex.S`. **Caveat**: `ES = TypeEqs` (Fig. 2 literally) is
  not such a set (`TypeSide.stdInterp_not_sat`), so with the paper's own typeside the statement is
  vacuous; `TypeEqs \ {cancelAx}` is (`TypeSide.stdInterp_sat_drop_cancel`).
-/

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

/-- A bridge between a presented schema (with a model `M` of its typeside) and a semantic twin. -/
structure TwinBridge {S : Signature.{0}} (P : SchemaPres S) (ES : Set (Equation S)) (M : Interp S)
    (hM : M.Sat ES) {C : Type} [SmallCategory C] (T : AlgDB.Tests.Pres C) where
  /-- entity categories agree -/
  ent : (P.schema ES).E ≌ C
  /-- observation tuples agree: the twin's `V` is the presented schema's `M`-points -/
  pts : ent.functor ⋙ T.V ≅ (P.prof.prof ES).rightOp ⋙ yoneda.obj (M.descend hM)

namespace E58

open TypeSide

/-- Entities of Fig. 3. -/
inductive Ent58 | emp | dept

/-- Foreign keys of Fig. 3. -/
inductive Edge58 : Ent58 → Ent58 → Type
  | mgr : Edge58 .emp .emp
  | wrk : Edge58 .emp .dept
  | sec : Edge58 .dept .emp

instance : Quiver.{0} Ent58 := ⟨Edge58⟩

/-- The graph signature `G_Ξ`. -/
abbrev G := Signature.ofQuiver Ent58

/-- Apply a foreign key to a path term. -/
def fk {Γ : Ctx G} {a b : Ent58} (e : a ⟶ b) (t : Term G Γ a) : Term G Γ b :=
  Term.app (S := G) ⟨a, b, e⟩ (Term.args1 t)

/-- The path equations `E_e` of Fig. 3, in diagrammatic order `x.p` = `p(x)`. -/
def Ee : Set (Equation G) :=
  { ⟨[.emp], .emp, fk Edge58.mgr (fk Edge58.mgr (.var .zero)), fk Edge58.mgr (.var .zero)⟩,
    ⟨[.emp], .dept, fk Edge58.wrk (fk Edge58.mgr (.var .zero)), fk Edge58.wrk (.var .zero)⟩,
    ⟨[.dept], .dept, fk Edge58.wrk (fk Edge58.sec (.var .zero)), .var .zero⟩ }

theorem Ee_unary : Equation.SetIsUnary Ee := by
  rintro e (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- `(G_Ξ, E_e)`. -/
def cat58 : CatPresentationSyn.{0} := ⟨Ent58, Ee, Ee_unary⟩

/-- Attributes of Fig. 3. -/
inductive Att58 | sal | last | name

/-- The profunctor signature `Υ_Ξ`. -/
def sig58 : ProfSig Ent58 TypeSig where
  Att := Att58
  src | .sal | .last => .emp | .name => .dept
  tgt | .sal => TSort.int | .last | .name => TSort.str

/-- `x : Emp ⊢ (x.sal ≤ x.mgr.sal) = ⊤` over `Υ̃`. -/
def obsEq : Equation sig58.tilde :=
  let x : Term sig58.tilde [.inl .emp] (.inl .emp) := .var .zero
  let mgrX : Term sig58.tilde [.inl .emp] (.inl .emp) :=
    Term.app (S := sig58.tilde) (.inl ⟨.emp, .emp, Edge58.mgr⟩) (Term.args1 x)
  let sal (t : Term sig58.tilde [.inl .emp] (.inl .emp)) :
      Term sig58.tilde [.inl .emp] (.inr TSort.int) :=
    Term.app (S := sig58.tilde) (.inr (.inl Att58.sal)) (Term.args1 t)
  ⟨[.inl .emp], .inr TSort.bool,
    Term.app (S := sig58.tilde) (.inr (.inr TSym.le)) (Term.args2 (sal x) (sal mgrX)),
    Term.app (S := sig58.tilde) (.inr (.inr TSym.top)) Term.args0⟩

/-- `E_o`. -/
def Eo : Set (Equation sig58.tilde) := {obsEq}

theorem Eo_isProf : sig58.IsProfEquations Eo := by
  rintro e (rfl)
  exact ⟨⟨.emp, rfl⟩, ⟨TSort.bool, rfl⟩⟩

end E58

open E58 in
/-- Example 5.8 from Fig. 3: the presentation `(Ξ, E_e, E_o)` over `TypeSig`. -/
def E58 : SchemaPres TypeSide.TypeSig := ⟨cat58, ⟨sig58, Eo, Eo_isProf⟩⟩

namespace E58Twin

open E58 AlgDB.Tests.Ex TypeSide

/-- Entities of the twin as sorts of `G`. -/
def ob : SOb → Ent58 | .emp => .emp | .dept => .dept

/-- Sorts of `G` as entities of the twin. -/
def obj : Ent58 → SOb | .emp => .emp | .dept => .dept

/-- An edge as a twin morphism. -/
def edgeHom : {a b : Ent58} → Edge58 a b → (obj a ⟶ obj b)
  | _, _, .mgr => SHom.mgr | _, _, .wrk => SHom.wrk | _, _, .sec => SHom.sec

/-- Path evaluation from base `c`: the representable interpretation of `G`. -/
def I (c : SOb) : Interp G where
  car s := c ⟶ obj s
  op f ρ := ρ Var.zero ≫ edgeHom f.2.2

theorem eval_fk (c : SOb) {Γ : Ctx G} {a b : Ent58} (e : Edge58 a b) (t : Term G Γ a)
    (ρ : Env (I c).car Γ) : (fk e t).eval (I c) ρ = t.eval (I c) ρ ≫ edgeHom e := rfl

theorem I_sat (c : SOb) : (I c).Sat Ee := by
  rintro e (rfl | rfl | rfl) ρ
  · show (ρ Var.zero ≫ edgeHom Edge58.mgr) ≫ edgeHom Edge58.mgr = ρ Var.zero ≫ edgeHom Edge58.mgr
    generalize ρ Var.zero = f; cases c <;> cases f <;> rfl
  · show (ρ Var.zero ≫ edgeHom Edge58.mgr) ≫ edgeHom Edge58.wrk = ρ Var.zero ≫ edgeHom Edge58.wrk
    generalize ρ Var.zero = f; cases c <;> cases f <;> rfl
  · show (ρ Var.zero ≫ edgeHom Edge58.sec) ≫ edgeHom Edge58.wrk = ρ Var.zero
    generalize ρ Var.zero = f; cases c <;> cases f <;> rfl

theorem fk_subst {Γ Θ : Ctx G} {a b : Ent58} (e : Edge58 a b) (t : Term G Θ a)
    (σ : CtxHom Γ Θ) : (fk e t).subst σ = fk e (t.subst σ) := by
  unfold fk; simp only [Term.subst]; congr 1; funext s x; cases x with
  | zero => rfl
  | succ y => cases y

theorem fk_congr {Γ : Ctx G} {a b : Ent58} (e : Edge58 a b) {t t' : Term G Γ a}
    (h : Provable Ee t t') : Provable Ee (fk e t) (fk e t') := by
  refine Provable.congr _ fun s x => ?_
  cases x with
  | zero => exact h
  | succ y => cases y

theorem var_single {Γ : Ctx G} {a : Ent58} (u : Term G Γ a) :
    (Term.var Var.zero : Term G [a] a).subst (CtxHom.single u) = u := rfl

theorem axI {Γ : Ctx G} {a b : Ent58} {l r : Term G [a] b} {u : Term G Γ a}
    (he : (⟨[a], b, l, r⟩ : Equation G) ∈ Ee) :
    Provable Ee (l.subst (CtxHom.single u)) (r.subst (CtxHom.single u)) :=
  (Provable.ax _ he).subst (CtxHom.single u)

theorem ax1 {Γ : Ctx G} (u : Term G Γ .emp) :
    Provable Ee (fk Edge58.mgr (fk Edge58.mgr u)) (fk Edge58.mgr u) := by
  have h := axI (u := u) (Or.inl rfl)
  simpa only [fk_subst, var_single] using h

theorem ax2 {Γ : Ctx G} (u : Term G Γ .emp) :
    Provable Ee (fk Edge58.wrk (fk Edge58.mgr u)) (fk Edge58.wrk u) := by
  have h := axI (u := u) (Or.inr (Or.inl rfl))
  simpa only [fk_subst, var_single] using h

theorem ax3 {Γ : Ctx G} (u : Term G Γ .dept) :
    Provable Ee (fk Edge58.wrk (fk Edge58.sec u)) u := by
  have h := axI (u := u) (Or.inr (Or.inr rfl))
  simpa only [fk_subst, var_single] using h

/-- The path term of a normal form, applied to `u`. -/
def pathOn {Γ : Ctx G} : {a b : SOb} → (a ⟶ b) → Term G Γ (ob a) → Term G Γ (ob b)
  | _, _, .idE, u => u
  | _, _, .mgr, u => fk Edge58.mgr u
  | _, _, .ws, u => fk Edge58.sec (fk Edge58.wrk u)
  | _, _, .wsm, u => fk Edge58.mgr (fk Edge58.sec (fk Edge58.wrk u))
  | _, _, .wrk, u => fk Edge58.wrk u
  | _, _, .sec, u => fk Edge58.sec u
  | _, _, .secm, u => fk Edge58.mgr (fk Edge58.sec u)
  | _, _, .idD, u => u

theorem pathOn_subst {Γ Θ : Ctx G} {a b : SOb} (f : a ⟶ b) (u : Term G Θ (ob a))
    (σ : CtxHom Γ Θ) : (pathOn f u).subst σ = pathOn f (u.subst σ) := by
  cases f <;> first
    | rfl
    | exact fk_subst _ _ _
    | exact (fk_subst _ _ _).trans (congrArg (fk _) (fk_subst _ _ _))
    | exact (fk_subst _ _ _).trans
        (congrArg (fk _) ((fk_subst _ _ _).trans (congrArg (fk _) (fk_subst _ _ _))))

theorem stepMgr {Γ : Ctx G} {a : SOb} (f : a ⟶ .emp) (u : Term G Γ (ob a)) :
    Provable Ee (fk Edge58.mgr (pathOn f u)) (pathOn (f ≫ SHom.mgr) u) := by
  cases f
  · exact .refl _
  · exact ax1 _
  · exact .refl _
  · exact ax1 _
  · exact .refl _
  · exact ax1 _

theorem stepWrk {Γ : Ctx G} {a : SOb} (f : a ⟶ .emp) (u : Term G Γ (ob a)) :
    Provable Ee (fk Edge58.wrk (pathOn f u)) (pathOn (f ≫ SHom.wrk) u) := by
  cases f
  · exact .refl _
  · exact ax2 _
  · exact ax3 _
  · exact (ax2 _).trans (ax3 _)
  · exact ax3 _
  · exact (ax2 _).trans (ax3 _)

theorem stepSec {Γ : Ctx G} {a : SOb} (f : a ⟶ .dept) (u : Term G Γ (ob a)) :
    Provable Ee (fk Edge58.sec (pathOn f u)) (pathOn (f ≫ SHom.sec) u) := by
  cases f <;> exact .refl _

theorem pathOn_comp {Γ : Ctx G} {a b c : SOb} (f : a ⟶ b) (g : b ⟶ c) (u : Term G Γ (ob a)) :
    Provable Ee (pathOn g (pathOn f u)) (pathOn (f ≫ g) u) := by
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


def idOb : (a : SOb) → a ⟶ obj (ob a) | .emp => SHom.idE | .dept => SHom.idD

def back {a : SOb} : {b : SOb} → (a ⟶ obj (ob b)) → (a ⟶ b) | .emp, f => f | .dept, f => f

/-- Evaluate a path term `x : a ⊢ t : s` to its normal form. -/
def ev {a : SOb} {s : G.Srt} (t : Term G [ob a] s) : a ⟶ obj s :=
  t.eval (I a) (Env.single (idOb a))

theorem back_ev_path {a b : SOb} (f : a ⟶ b) : back (ev (pathOn f (.var .zero))) = f := by
  cases f <;> rfl

def pathTo {Γ : Ctx G} {a : SOb} : {s : G.Srt} → (a ⟶ obj s) → Term G Γ (ob a) → Term G Γ s
  | .emp, f, u => pathOn f u
  | .dept, f, u => pathOn f u

theorem pathTo_back {Γ : Ctx G} {a b : SOb} (f : a ⟶ obj (ob b)) (u : Term G Γ (ob a)) :
    pathOn (back f) u = pathTo f u := by
  cases b <;> rfl

theorem fk_args {Γ : Ctx G} {a b : Ent58} (e : Edge58 a b) (args : CtxHom Γ [a]) :
    fk e (args Var.zero) = Term.app (S := G) ⟨a, b, e⟩ args := by
  unfold fk; congr 1; funext s x; cases x with
  | zero => rfl
  | succ y => cases y

theorem nf {a : SOb} {s : G.Srt} (t : Term G [ob a] s) :
    Provable Ee (pathTo (ev t) (.var .zero)) t := by
  induction t with
  | var x =>
    cases x with
    | zero => cases a <;> exact .refl _
    | succ y => cases y
  | app f args ih =>
    rcases f with ⟨a', b', e⟩
    cases e
    · exact (fk_args Edge58.mgr args) ▸ ((stepMgr _ _).symm.trans (fk_congr _ (ih Var.zero)))
    · exact (fk_args Edge58.wrk args) ▸ ((stepWrk _ _).symm.trans (fk_congr _ (ih Var.zero)))
    · exact (fk_args Edge58.sec args) ▸ ((stepSec _ _).symm.trans (fk_congr _ (ih Var.zero)))

/-- The path of a normal form as a morphism of `Cxt_G`. -/
def sgl {a b : SOb} (f : a ⟶ b) : (⟨[ob a]⟩ : Cxt G) ⟶ ⟨[ob b]⟩ :=
  CtxHom.single (pathOn f (.var .zero))

/-- The twin's entity category inside `Fr(G)/E_e`. -/
def Gf : SOb ⥤ cat58.Presented where
  obj a := ⟨(Quotient.functor (homRel Ee)).obj ⟨[ob a]⟩, ⟨ob a, rfl⟩⟩
  map f := ObjectProperty.homMk ((Quotient.functor (homRel Ee)).map (sgl f))
  map_id a := by
    apply ObjectProperty.hom_ext
    change (Quotient.functor (homRel Ee)).map (sgl (𝟙 a)) = (Quotient.functor (homRel Ee)).map (𝟙 _)
    apply CategoryTheory.Quotient.sound
    intro s x
    cases x with
    | zero => cases a <;> exact .refl _
    | succ y => cases y
  map_comp f g := by
    apply ObjectProperty.hom_ext
    change (Quotient.functor (homRel Ee)).map (sgl (f ≫ g)) =
      (Quotient.functor (homRel Ee)).map (sgl f) ≫ (Quotient.functor (homRel Ee)).map (sgl g)
    rw [← Functor.map_comp]
    apply CategoryTheory.Quotient.sound
    intro s x
    cases x with
    | zero =>
      show Provable Ee (pathOn (f ≫ g) (.var .zero))
        ((pathOn g (.var .zero)).subst (CtxHom.single (pathOn f (.var .zero))))
      rw [pathOn_subst, var_single]; exact (pathOn_comp f g _).symm
    | succ y => cases y

instance : Gf.Faithful where
  map_injective {a b f g} h := by
    have h2 : (Quotient.functor (homRel Ee)).map (sgl f) =
        (Quotient.functor (homRel Ee)).map (sgl g) := congrArg (fun φ => φ.hom) h
    rw [Quotient.functor_map_eq_iff] at h2
    have h3 : Provable Ee (pathOn f (.var .zero)) (pathOn g (.var .zero)) := h2 Var.zero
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
      change (Quotient.functor (homRel Ee)).map (sgl _) = (Quotient.functor (homRel Ee)).map σ
      apply CategoryTheory.Quotient.sound
      intro s x
      cases x with
      | zero =>
        show Provable Ee (pathOn (back (ev (σ Var.zero))) (.var .zero)) (σ Var.zero)
        rw [pathTo_back]; exact nf _
      | succ y => cases y

instance : Gf.EssSurj where
  mem_essImage X := by
    obtain ⟨⟨⟨Γ⟩⟩, a, h⟩ := X
    change Γ = [a] at h
    subst h
    cases a
    · exact ⟨SOb.emp, ⟨Iso.refl _⟩⟩
    · exact ⟨SOb.dept, ⟨Iso.refl _⟩⟩

instance : Gf.IsEquivalence where

/-! ### The points side: the model `J w` of `Υ̃` built from observations `w` -/

/-- Attribute values read off `w`. -/
def attVal {a : SOb} (w : AlgDB.Tests.Ex.S.Raw a) :
    (att : Att58) → (a ⟶ obj (sig58.src att)) → stdCar (sig58.tgt att)
  | .sal, f => w .emp f SAtt.sal
  | .last, f => w .emp f SAtt.last
  | .name, f => w .dept f SAtt.name

/-- Carriers of `J`. -/
def Jcar (a : SOb) : sig58.tilde.Srt → Type
  | .inl e => a ⟶ obj e
  | .inr τ => stdCar τ

/-- The model of `Υ̃` with paths out of `a` as entities and `w` as attribute values. -/
def J (a : SOb) (w : AlgDB.Tests.Ex.S.Raw a) : Interp sig58.tilde where
  car := Jcar a
  op
    | .inl ⟨_, _, e⟩, ρ => (ρ Var.zero : a ⟶ _) ≫ edgeHom e
    | .inr (.inl att), ρ => attVal w att (ρ Var.zero)
    | .inr (.inr f), ρ => stdInterp.op f (fun _ y => ρ (Var.map Sum.inr y))

theorem eval_embS (a : SOb) (w : AlgDB.Tests.Ex.S.Raw a) {Γ : Ctx TypeSig} {s : TypeSig.Srt}
    (t : Term TypeSig Γ s) (ρ : Env (J a w).car (Γ.map Sum.inr)) :
    (embS sig58 t).eval (J a w) ρ = t.eval stdInterp (fun _ y => ρ (Var.map Sum.inr y)) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    show stdInterp.op f _ = stdInterp.op f _
    congr 1; funext s y
    exact (congrArg (Term.eval (J a w) ρ) (ofMap_map_var (T := sig58.tilde) Sum.inr
      (TypeSig.dom f) (fun _ y => embS sig58 (args y)) y)).trans (ih y)

theorem J_sat (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : SOb)
    (w : (AlgDB.Tests.Ex.S.V).obj a) : (J a w.1).Sat (ProfPresentation.fullEqns ES E58.prof) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he) ρ
  · rcases he0 with rfl | rfl | rfl
    · show ((ρ Var.zero : a ⟶ _) ≫ edgeHom Edge58.mgr) ≫ edgeHom Edge58.mgr =
        (ρ Var.zero : a ⟶ _) ≫ edgeHom Edge58.mgr
      generalize (ρ Var.zero : a ⟶ _) = f; cases a <;> cases f <;> rfl
    · show ((ρ Var.zero : a ⟶ _) ≫ edgeHom Edge58.mgr) ≫ edgeHom Edge58.wrk =
        (ρ Var.zero : a ⟶ _) ≫ edgeHom Edge58.wrk
      generalize (ρ Var.zero : a ⟶ _) = f; cases a <;> cases f <;> rfl
    · show ((ρ Var.zero : a ⟶ _) ≫ edgeHom Edge58.sec) ≫ edgeHom Edge58.wrk =
        (ρ Var.zero : a ⟶ _)
      generalize (ρ Var.zero : a ⟶ _) = f; cases a <;> cases f <;> rfl
  · show (e0.lhs.translateV _).eval (J a w.1) ρ = (e0.rhs.translateV _).eval (J a w.1) ρ
    refine (congrArg (Term.eval (J a w.1) ρ) (translateV_inclSig E58.prof.sig e0.lhs)).trans
      (Eq.trans ?_ (congrArg (Term.eval (J a w.1) ρ) (translateV_inclSig E58.prof.sig e0.rhs)).symm)
    exact (eval_embS a w.1 e0.lhs ρ).trans ((hM e0 he0 _).trans (eval_embS a w.1 e0.rhs ρ).symm)
  · rcases he with rfl
    have h : @LE.le ℤ _ (w.1 .emp ((ρ Var.zero : a ⟶ SOb.emp) ≫ SHom.idE) SAtt.sal)
        (w.1 .emp ((ρ Var.zero : a ⟶ SOb.emp) ≫ SHom.mgr) SAtt.sal) := w.2 SOb.emp _
    have e : (ρ Var.zero : a ⟶ SOb.emp) ≫ SHom.idE = ρ Var.zero := Category.comp_id _
    rw [e] at h
    have h2 := @decide_eq_true _ (Int.decLe _ _) h
    exact h2

/-- Restrict a `J`-environment on `Γ.map inr` to a `Σ`-environment. -/
def envBack {a : SOb} {w : AlgDB.Tests.Ex.S.Raw a} {Γ : Ctx TypeSig}
    (ρ : Env (J a w).car (Γ.map Sum.inr)) : Env stdInterp.car Γ :=
  fun _ y => ρ (Var.map Sum.inr y)

/-- `J` descended to `Cxt_Υ̃/E_tot`. -/
abbrev Jd (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : SOb)
    (w : (AlgDB.Tests.Ex.S.V).obj a) : CxtE (ProfPresentation.fullEqns ES E58.prof) ⥤ Type :=
  (J a w.1).descend (J_sat ES hM a w)

theorem back_nat (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : SOb)
    (w : (AlgDB.Tests.Ex.S.V).obj a) {Γ Δ : Ctx TypeSig} (τ0 : CtxHom Γ Δ)
    (ρ : Env (J a w.1).car (Γ.map Sum.inr)) :
    envBack ((Jd ES hM a w).map ((ProfPresentation.sigIncl ES E58.prof).map
      ((Quotient.functor (homRel ES)).map (show (⟨Γ⟩ : Cxt TypeSig) ⟶ ⟨Δ⟩ from τ0))) ρ) =
    (stdInterp.descend hM).map
      ((Quotient.functor (homRel ES)).map (show (⟨Γ⟩ : Cxt TypeSig) ⟶ ⟨Δ⟩ from τ0)) (envBack ρ) := by
  funext s y
  show ((CtxHom.translate (Signature.Hom.toKHom E58.prof.sig.inclSig) τ0) (Var.map Sum.inr y)).eval
    (J a w.1) ρ = (τ0 y).eval stdInterp (envBack ρ)
  exact (congrArg (Term.eval (J a w.1) ρ) (ofMap_map_var (T := sig58.tilde) Sum.inr Δ _ y)).trans
    ((congrArg (Term.eval (J a w.1) ρ) (translateV_inclSig E58.prof.sig (τ0 y))).trans
      (eval_embS a w.1 (τ0 y) ρ))

/-- `w ↦ η_w`: evaluate a generalized element at the generic row. -/
def etaOf (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : SOb)
    (w : (AlgDB.Tests.Ex.S.V).obj a) :
    (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM where
  app Γ := TypeCat.ofHom fun φ =>
    envBack ((Jd ES hM a w).map φ (Env.single (car := (J a w.1).car) (idOb a)))
  naturality := by
    rintro ⟨Γ⟩ ⟨Δ⟩ τ
    induction τ using Quot.inductionOn with
    | h τ0 =>
      ext φ
      change envBack ((Jd ES hM a w).map (φ ≫ (ProfPresentation.sigIncl ES E58.prof).map
        ((Quotient.functor (homRel ES)).map τ0)) _) = _
      exact (congrArg envBack (ConcreteCategory.congr_hom ((Jd ES hM a w).map_comp φ _) _)).trans
        (back_nat ES hM a w τ0 _)

/-! ### The inverse: a generalized element is determined by its values on generators -/

/-- A context morphism `x : a ⊢ Γ` as a generalized element of the profunctor. -/
def cl (ES : Set (Equation TypeSig)) (a : SOb) {Γ : Ctx TypeSig}
    (φ : CtxHom (S := sig58.tilde) [Sum.inl (ob a)] (Γ.map Sum.inr)) :
    ((E58.prof.prof ES).obj (op (Gf.obj a))).obj ((Quotient.functor (homRel ES)).obj ⟨Γ⟩) :=
  (Quotient.functor (homRel (ProfPresentation.fullEqns ES E58.prof))).map
    (X := ⟨[Sum.inl (ob a)]⟩) (Y := ⟨Γ.map Sum.inr⟩) φ

/-- The projection onto a variable, as a morphism of `Cxt_Σ`. -/
def prj {Γ : Ctx TypeSig} {τ : TypeSig.Srt} (y : Var Γ τ) : (⟨Γ⟩ : Cxt TypeSig) ⟶ ⟨[τ]⟩ :=
  CtxHom.single (Term.var y)

/-- The value of `η` on a single term `x : a ⊢ t : τ`. -/
def val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : SOb}
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) {τ : TypeSig.Srt}
    (t : Term sig58.tilde [(Sum.inl (ob a) : sig58.tilde.Srt)] (Sum.inr τ)) : stdInterp.car τ :=
  (η.app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (cl ES a (Γ := [τ]) (CtxHom.single t)))
    Var.zero

theorem proj_val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : SOb}
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) {Γ : Ctx TypeSig}
    (φ : CtxHom (S := sig58.tilde) [Sum.inl (ob a)] (Γ.map Sum.inr)) {τ : TypeSig.Srt}
    (y : Var Γ τ) :
    (η.app ((Quotient.functor (homRel ES)).obj ⟨Γ⟩) (cl ES a φ)) y =
      val η (φ (Var.map Sum.inr y)) := by
  have h := ConcreteCategory.congr_hom
    (η.naturality ((Quotient.functor (homRel ES)).map (prj y))) (cl ES a φ)
  have e : ((E58.prof.prof ES).obj (op (Gf.obj a))).map
      ((Quotient.functor (homRel ES)).map (prj y)) (cl ES a φ) =
      cl ES a (Γ := [τ]) (CtxHom.single (φ (Var.map Sum.inr y))) := by
    show cl ES a φ ≫ (Quotient.functor _).map
      (CtxHom.translate (Signature.Hom.toKHom E58.prof.sig.inclSig) (prj y)) = _
    unfold cl
    refine (Functor.map_comp _ _ _).symm.trans ?_
    congr 1
    funext s x
    cases x with
    | zero =>
      exact congrArg (fun u => Term.subst u φ) (translateV_inclSig E58.prof.sig (Term.var y))
    | succ z => cases z
  have h2 : η.app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
      (cl ES a (Γ := [τ]) (CtxHom.single (φ (Var.map Sum.inr y)))) =
      (stdInterp.descend hM).map ((Quotient.functor (homRel ES)).map (prj y))
        (η.app _ (cl ES a φ)) := by
    rw [← e]; exact h
  exact (congrFun (congrFun h2 τ) Var.zero).symm

theorem prov_val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : SOb}
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) {τ : TypeSig.Srt}
    {t t' : Term sig58.tilde [(Sum.inl (ob a) : sig58.tilde.Srt)] (Sum.inr τ)}
    (h : Provable (ProfPresentation.fullEqns ES E58.prof) t t') : val η t = val η t' := by
  have e : cl ES a (Γ := [τ]) (CtxHom.single t) = cl ES a (Γ := [τ]) (CtxHom.single t') :=
    by
      unfold cl
      apply CategoryTheory.Quotient.sound
      intro s x
      cases x with
      | zero => exact h
      | succ z => cases z
  unfold val; rw [e]

theorem op_val {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : SOb}
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) (f : TypeSig.Sym)
    (args : CtxHom (S := sig58.tilde) [Sum.inl (ob a)] ((TypeSig.dom f).map Sum.inr)) :
    val η (Term.app (S := sig58.tilde) (Sum.inr (Sum.inr f)) args) =
      stdInterp.op f (fun _ y => val η (args (Var.map Sum.inr y))) := by
  let σf : (⟨TypeSig.dom f⟩ : Cxt TypeSig) ⟶ ⟨[TypeSig.cod f]⟩ :=
    CtxHom.single (Term.app f (fun _ z => Term.var z))
  have h := ConcreteCategory.congr_hom
    (η.naturality ((Quotient.functor (homRel ES)).map σf)) (cl ES a args)
  have e : ((E58.prof.prof ES).obj (op (Gf.obj a))).map
      ((Quotient.functor (homRel ES)).map σf) (cl ES a args) =
      cl ES a (Γ := [TypeSig.cod f])
        (CtxHom.single (Term.app (S := sig58.tilde) (Sum.inr (Sum.inr f)) args)) := by
    show cl ES a args ≫ (Quotient.functor _).map
      (CtxHom.translate (Signature.Hom.toKHom E58.prof.sig.inclSig) σf) = _
    unfold cl
    refine (Functor.map_comp _ _ _).symm.trans ?_
    congr 1
    funext s x
    cases x with
    | zero =>
      refine (congrArg (fun u => Term.subst u args)
        (translateV_inclSig E58.prof.sig (Term.app f (fun _ z => Term.var z)))).trans ?_
      have hk : CtxHom.ofMap (T := sig58.tilde) Sum.inr (TypeSig.dom f)
          (fun _ y => embS sig58 (Term.var y)) = fun _ z => Term.var z :=
        ofMap_eq_of (T := sig58.tilde) Sum.inr (TypeSig.dom f) _ (fun _ z => Term.var z)
          (fun _ y => rfl)
      show Term.subst (Term.app (S := sig58.tilde) (Sum.inr (Sum.inr f))
        (CtxHom.ofMap (T := sig58.tilde) Sum.inr (TypeSig.dom f)
          (fun _ y => embS sig58 (Term.var y)))) args = _
      rw [hk]
      rfl
    | succ z => cases z
  have h2 : η.app ((Quotient.functor (homRel ES)).obj ⟨[TypeSig.cod f]⟩)
      (cl ES a (Γ := [TypeSig.cod f])
        (CtxHom.single (Term.app (S := sig58.tilde) (Sum.inr (Sum.inr f)) args))) =
      (stdInterp.descend hM).map ((Quotient.functor (homRel ES)).map σf)
        (η.app _ (cl ES a args)) := by
    rw [← e]; exact h
  refine (congrFun (congrFun h2 _) Var.zero).trans ?_
  show stdInterp.op f (fun _ z => (η.app _ (cl ES a args)) z) = _
  congr 1
  funext s y
  exact proj_val η args y

theorem eval_embG (a : SOb) (w : AlgDB.Tests.Ex.S.Raw a) {Γ : Ctx G} {s : G.Srt} (u : Term G Γ s)
    (ρ : Env (J a w).car (Γ.map Sum.inl)) :
    (embG sig58 u).eval (J a w) ρ = u.eval (I a) (fun _ y => ρ (Var.map Sum.inl y)) := by
  induction u with
  | var x => rfl
  | app f args ih =>
    rcases f with ⟨x, y, e⟩
    show (Term.eval (J a w) ρ (CtxHom.ofMap (T := sig58.tilde) Sum.inl (G.dom ⟨x, y, e⟩)
      (fun _ z => embG sig58 (args z)) Var.zero) : a ⟶ obj x) ≫ edgeHom e =
      ((args Var.zero).eval (I a) (fun _ y => ρ (Var.map Sum.inl y)) : a ⟶ obj x) ≫ edgeHom e
    exact congrArg (· ≫ edgeHom e) ((congrArg (Term.eval (J a w) ρ)
      (ofMap_map_var (T := sig58.tilde) Sum.inl (G.dom ⟨x, y, e⟩) _ Var.zero)).trans (ih Var.zero))

/-- The generator `x.p.att`. -/
def gen (a : SOb) (att : Att58) (f : a ⟶ obj (sig58.src att)) :
    Term sig58.tilde [(Sum.inl (ob a) : sig58.tilde.Srt)] (Sum.inr (sig58.tgt att)) :=
  Term.app (S := sig58.tilde) (Sum.inr (Sum.inl att))
    (Term.args1 (embG sig58 (pathTo f (Term.var Var.zero : Term G [ob a] (ob a)))))

/-- `η ↦ w`: read the observations off `η` at the generators. -/
def chi {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : SOb}
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    AlgDB.Tests.Ex.S.Raw a := fun d p att =>
  match d, p, att with
  | .emp, p, .sal => val η (gen a .sal p)
  | .emp, p, .last => val η (gen a .last p)
  | .dept, p, .name => val η (gen a .name p)

/-- The statement of `stmt_all`, trivial on entity sorts. -/
def Stmt {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : SOb}
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    (s : sig58.tilde.Srt) → Term sig58.tilde [(Sum.inl (ob a) : sig58.tilde.Srt)] s → Prop
  | .inl _, _ => True
  | .inr _, t => val η t = t.eval (J a (chi η)) (Env.single (car := (J a (chi η)).car) (s := Sum.inl (ob a)) (idOb a))

theorem stmt_all {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : SOb}
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) {s : sig58.tilde.Srt}
    (t : Term sig58.tilde [(Sum.inl (ob a) : sig58.tilde.Srt)] s) : Stmt η s t := by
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
      obtain ⟨u, hu⟩ := pure_inl sig58 (Γ := [ob a]) (args Var.zero) (sig58.src att) rfl
      have hu' : embG sig58 u = args Var.zero := eq_of_heq hu
      have hp : Provable (ProfPresentation.fullEqns ES E58.prof) (embG sig58 u)
          (embG sig58 (pathTo (ev u) (Term.var Var.zero : Term G [ob a] (ob a)))) := by
        have := Provable.translateV (ProfPresentation.inclGraph_resp ES E58.prof) (nf u).symm
        exact (congrArg₂ (Provable (ProfPresentation.fullEqns ES E58.prof))
          (translateV_inclGraph E58.prof.sig u) (translateV_inclGraph E58.prof.sig _)).mp this
      have h1 : val η (Term.app (S := sig58.tilde) (Sum.inr (Sum.inl att)) args) =
          val η (gen a att (ev u)) := by
        apply prov_val
        apply Provable.congr
        intro s z
        cases z with
        | zero =>
          exact (congrArg (fun t => Provable (ProfPresentation.fullEqns ES E58.prof) t
            (embG sig58 (pathTo (ev u) (Term.var Var.zero : Term G [ob a] (ob a))))) hu').mp hp
        | succ z => cases z
      have h2 : ∀ (att' : Att58) (f : a ⟶ obj (sig58.src att')),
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

theorem chi_Q {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : SOb}
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    ∀ (d : SOb) (p : a ⟶ d), AlgDB.Tests.Ex.S.Q d (AlgDB.Tests.Ex.S.shift p (chi η))
  | .dept, _ => trivial
  | .emp, p => by
    let σ : CtxHom (S := sig58.tilde) [Sum.inl (ob a)] [Sum.inl Ent58.emp] :=
      CtxHom.single (embG sig58 (pathOn p (Term.var Var.zero : Term G [ob a] (ob a))))
    have hp : Provable (ProfPresentation.fullEqns ES E58.prof) (obsEq.lhs.subst σ)
        (obsEq.rhs.subst σ) := .subst (.ax obsEq (Or.inr rfl)) σ
    have h4 := ((stmt_all η (obsEq.lhs.subst σ)).symm.trans
      ((prov_val η hp).trans (stmt_all η (obsEq.rhs.subst σ))))
    have h5 := (Term.eval_subst _ obsEq.lhs σ _).symm.trans
      (h4.trans (Term.eval_subst _ obsEq.rhs σ _))
    clear h4
    revert h5
    cases a <;> cases p <;> exact fun h4 => @of_decide_eq_true _ (Int.decLe _ _) h4

/-- `η ↦ w` as a point of the twin. -/
def toPts {ES : Set (Equation TypeSig)} {hM : stdInterp.Sat ES} {a : SOb}
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    (AlgDB.Tests.Ex.S.V).obj a :=
  ⟨chi η, chi_Q η⟩

theorem eta_chi (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : SOb)
    (η : (E58.prof.prof ES).obj (op (Gf.obj a)) ⟶ stdInterp.descend hM) :
    etaOf ES hM a (toPts η) = η := by
  ext ⟨⟨Γ⟩⟩ φ
  induction φ using Quot.inductionOn with
  | h φ0 =>
    funext s y
    exact (stmt_all η (φ0 (Var.map Sum.inr y))).symm.trans (proj_val η φ0 y).symm

theorem chi_eta (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) (a : SOb)
    (w : (AlgDB.Tests.Ex.S.V).obj a) : toPts (etaOf ES hM a w) = w := by
  apply Subtype.ext
  funext d p att
  cases a <;> cases d <;> cases att <;> cases p <;> rfl

/-- Precomposition with `f` is a homomorphism `J (shift f w) → J w`. -/
def hShift {a b : SOb} (f : a ⟶ b) (w : AlgDB.Tests.Ex.S.Raw a) :
    Interp.Hom (J b (AlgDB.Tests.Ex.S.shift f w)) (J a w) where
  app
    | .inl _, g => f ≫ g
    | .inr _, x => x
  comm
    | .inl ⟨_, _, _⟩, _ => (Category.assoc _ _ _).symm
    | .inr (.inl att), _ => by cases att <;> rfl
    | .inr (.inr _), _ => rfl

theorem eta_nat (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) {a b : SOb} (f : a ⟶ b)
    (w : (AlgDB.Tests.Ex.S.V).obj a) :
    etaOf ES hM b ((AlgDB.Tests.Ex.S.V).map f w) =
      (E58.prof.prof ES).map (Gf.map f).op ≫ etaOf ES hM a w := by
  ext ⟨⟨Γ⟩⟩ φ
  induction φ using Quot.inductionOn with
  | h φ0 =>
    funext s y
    show (φ0 (Var.map Sum.inr y)).eval (J b (AlgDB.Tests.Ex.S.shift f w.1))
        (Env.single (car := (J b (AlgDB.Tests.Ex.S.shift f w.1)).car) (s := Sum.inl (ob b)) (idOb b)) =
      ((φ0 (Var.map Sum.inr y)).subst (CtxHom.translate
        (Signature.Hom.toKHom E58.prof.sig.inclGraph) (sgl f))).eval (J a w.1)
          (Env.single (car := (J a w.1).car) (s := Sum.inl (ob a)) (idOb a))
    refine Eq.trans ?_ (Term.eval_subst (J a w.1) (φ0 (Var.map Sum.inr y))
      (CtxHom.translate (Signature.Hom.toKHom E58.prof.sig.inclGraph) (sgl f)) _).symm
    refine (Term.eval_hom (hShift f w.1) (φ0 (Var.map Sum.inr y)) _).trans ?_
    congr 1
    funext s' z
    cases z with
    | zero => cases a <;> cases b <;> cases f <;> rfl
    | succ z => cases z

/-- The points iso. -/
def ptsIso (ES : Set (Equation TypeSig)) (hM : stdInterp.Sat ES) :
    AlgDB.Tests.Ex.S.V ≅ Gf ⋙ (E58.prof.prof ES).rightOp ⋙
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

end E58Twin

/-- The points iso over the twin's entities (the remaining sub-lemma). -/
theorem E58Twin.ptsTwin (ES : Set (Equation TypeSide.TypeSig)) (hM : TypeSide.stdInterp.Sat ES) :
    Nonempty (AlgDB.Tests.Ex.S.V ≅ E58Twin.Gf ⋙ (E58.prof.prof ES).rightOp ⋙
      yoneda.obj (TypeSide.stdInterp.descend hM)) :=
  ⟨E58Twin.ptsIso ES hM⟩

/-- (c) Example 5.8: the presented schema matches its semantic twin `Tests.Ex.S`, for any typeside
equations satisfied by `(ℤ, Bool, String)` (see the module doc for why not `TypeEqs` itself). -/
theorem presented_iso_twin (ES : Set (Equation TypeSide.TypeSig))
    (hM : TypeSide.stdInterp.Sat ES) :
    Nonempty (TwinBridge E58 ES TypeSide.stdInterp hM AlgDB.Tests.Ex.S) := by
  obtain ⟨φ⟩ := E58Twin.ptsTwin ES hM
  let R := (E58.prof.prof ES).rightOp ⋙ yoneda.obj (TypeSide.stdInterp.descend hM)
  let e : AlgDB.Tests.Ex.SOb ≌ E58.cat.Presented := E58Twin.Gf.asEquivalence
  exact ⟨{ ent := e.symm,
            pts := Functor.isoWhiskerLeft e.inverse φ ≪≫ (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight e.counitIso R ≪≫ Functor.leftUnitor R }⟩

end AlgDB.Syntax
