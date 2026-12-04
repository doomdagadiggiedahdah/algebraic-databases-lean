import AlgDB.Paper.S9_4
import AlgDB.Paper.E9_3
import AlgDB.Paper.E6_17
import AlgDB.Tests.Examples
import AlgDB.Paper.E5_13_paper

/-!
# E9.5: the query bimodule of Example 9.3, and `Γ_Q(J)`

`ref/paper.txt` lines 5617-5686 (§9.5):

Section 9.5 (paper lines 5617-5686) in brief. The schema R has one entity, written ∗, with attributes emp_last, dept_name : ∗ → Str and diff : ∗ → Int taken from Q_a. The bimodule M is fixed by the frozen instance M_o = ⟨e : Emp, d : Dept⟩/Q_w together with the morphism M_r from the return context ⟨emp_last, dept_name, diff⟩ into M_o, which sends emp_last ↦ e.last, dept_name ↦ d.name and diff ↦ d.sec.sal − e.sal. R is isomorphic to the schema of Example 5.14, and M_o is the frozen instance of Example 6.16.
Let J be the instance of Example 6.3. Then Γ_Q(J)(∗) = S-Inst(M_o, J) has three elements (Example 6.17), the type algebra (Γ_Q J)_t equals J_t by (38), and the attribute values are read off through M_r by (49). The resulting table has three rows, (1: Noether, HR, 100), (2: Euclid, HR, 150) and (3: Euclid, Admin, 0). Row 1 is the transform ⟨Q_f⟩ → J with e ≔ e2 and d ≔ d1; composing it with Q_r and simplifying gives that row.

## [PRES] part (the paper's own presentation)

* `result_schema_twin`: R (`Q93.resultSchema`) is bridged to the twin of Example 5.14
  (`Tests.Ex.R`), via `TwinBridge` (`Pres/Twin.lean`).
* `frozen_rows`: `M_o = Q93.frozenInst` has the 6 + 2 entity rows of Fig. 5 (E6.16).
  `Q93.frozen` is, by definition, the presentation (28) of E6.16.
* GAP: the table itself cannot be stated at the [PRES] layer. There is no [PRES] form of J
  (Example 6.3 exists only as a semantic twin). Also, the literal typeside `TypeEqs` of Fig. 2
  is inconsistent (`TypeSide.TypeEqs_inconsistent`), so `J_t` is not a model of it.

## Semantic twin

* `M93 : R ⇸ S` is built from P8.24's pair: `M_o = I` (the twin of E6.16) and
  `M_r(o) = retRow ≫ o`.
  - `retRow ξ` is the return tuple `(emp_last, dept_name, diff)`, i.e.
    `(e.last, d.name, d.sec.sal − e.sal)`, evaluated at the null-space point `ξ` of `I`.
  - This is M_r, given by Q_r, read through the twin's type algebra `Ty(INull, -)`.
* `E9_5_rows`: `(Γ_Q J)(∗) = S-Inst(M_o, J)`, by `rfl` (37).
* `E9_5_card`: it has 3 elements (E6.17).
* `E9_5_table`: the table.
* `E9_5_first_row`: the row of `[e ≔ e2, d ≔ d1]`.
* PAPER TYPO: the paper's worked first row writes `d1.sec.sal − e1.sal`; the query gives
  `d1.sec.sal − e2.sal` (= 300 − 200 = 100, as in the table).
-/

namespace AlgDB.Paper.E9_5

open CategoryTheory Opposite AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Paper.E9_3
open AlgDB.Tests AlgDB.Tests.Ex AlgDB.Paper.E6_16

/-! ### [PRES] -/

/-! Helpers for `result_schema_twin`: `R ≅ R14` as presentations, then transport. -/

namespace ResTwin

open AlgDB.Syntax.TypeSide AlgDB.Syntax.E513

abbrev RA : SchemaPres TypeSig := Q93.resultSchema
abbrev RB : SchemaPres TypeSig := R14

theorem khom_ext {S T : Signature} {F G : KHom S T} (h : F.onSrt = G.onSrt)
    (h2 : ∀ f, HEq (F.onSym f) (G.onSym f)) : F = G := by
  cases F; cases G; cases h; congr; funext f; exact eq_of_heq (h2 f)

def srtF : RA.sig.Srt → RB.sig.Srt
  | .inl _ => .inl Vtx14.A
  | .inr τ => .inr τ

def srtG : RB.sig.Srt → RA.sig.Srt
  | .inl _ => .inl .star
  | .inr τ => .inr τ

def tsF : (f : TSym) →
    Term RB.sig (((TypeSig.dom f).map Sum.inr).map srtF) (.inr (TypeSig.cod f)) := by
  intro f; cases f <;> exact Term.app (S := RB.sig) (.inr (.inr _))
        (fun _ y => .var y)

def tsG : (f : TSym) →
    Term RA.sig (((TypeSig.dom f).map Sum.inr).map srtG) (.inr (TypeSig.cod f)) := by
  intro f; cases f <;> exact Term.app (S := RA.sig) (.inr (.inr _))
        (fun _ y => .var y)

def F : KHom RA.sig RB.sig where
  onSrt := srtF
  onSym
    | .inl ⟨_, _, e⟩ => nomatch e
    | .inr (.inl ⟨_, .zero⟩) => Term.app (S := RB.sig) (.inr (.inl Att14.empLast))
        (fun _ y => .var y)
    | .inr (.inl ⟨_, .succ .zero⟩) =>
      Term.app (S := RB.sig) (.inr (.inl Att14.deptName))
        (fun _ y => .var y)
    | .inr (.inl ⟨_, .succ (.succ .zero)⟩) =>
      Term.app (S := RB.sig) (.inr (.inl Att14.diff))
        (fun _ y => .var y)
    | .inr (.inr f) => tsF f

def G : KHom RB.sig RA.sig where
  onSrt := srtG
  onSym
    | .inl ⟨_, _, e⟩ => nomatch e
    | .inr (.inl Att14.empLast) =>
      Term.app (S := RA.sig) (.inr (.inl ⟨_, E9_3.empLast⟩))
        (fun _ y => .var y)
    | .inr (.inl Att14.deptName) =>
      Term.app (S := RA.sig) (.inr (.inl ⟨_, E9_3.deptName⟩))
        (fun _ y => .var y)
    | .inr (.inl Att14.diff) => Term.app (S := RA.sig) (.inr (.inl ⟨_, E9_3.diff⟩))
        (fun _ y => .var y)
    | .inr (.inr f) => tsG f

/-- close `HEq (app f a) (app f b)` argumentwise on unary/binary symbols -/
macro "appTac" : tactic => `(tactic|
  (refine heq_of_eq (congrArg (Term.app _) (funext fun _ => funext fun v => ?_))
   rcases v with _ | _ | v <;> first | rfl | nomatch v))

theorem FG : F.comp G = KHom.id RA.sig := by
  refine khom_ext (funext fun s => ?_) fun f => ?_
  · rcases s with ⟨⟩ | τ <;> rfl
  · rcases f with ⟨_, _, e⟩ | ⟨_, y⟩ | f
    · cases e
    · rcases y with _ | _ | _ | y
      · appTac
      · appTac
      · appTac
      · nomatch y
    · cases f <;> appTac

theorem GF : G.comp F = KHom.id RB.sig := by
  refine khom_ext (funext fun s => ?_) fun f => ?_
  · rcases s with ⟨⟩ | τ <;> rfl
  · rcases f with ⟨_, _, e⟩ | a | f
    · cases e
    · cases a <;> appTac
    · cases f <;> appTac

abbrev iA : KHom TypeSig RA.sig := Signature.Hom.toKHom RA.prof.sig.inclSig
abbrev iB : KHom TypeSig RB.sig := Signature.Hom.toKHom RB.prof.sig.inclSig

theorem symF (f : TSym) : (iA.comp F).onSym f = iB.onSym f := by
  cases f <;>
  exact congrArg (Term.app _) (funext fun _ => funext fun v => by
    rcases v with _ | _ | v <;> first | rfl | nomatch v)

theorem symG (f : TSym) : (iB.comp G).onSym f = iA.onSym f := by
  cases f <;>
  exact congrArg (Term.app _) (funext fun _ => funext fun v => by
    rcases v with _ | _ | v <;> first | rfl | nomatch v)

theorem trF {Γ : Ctx TypeSig} {Δ : Ctx RB.sig} (ρ : ∀ ⦃s⦄, Var Γ s → Term RB.sig Δ (.inr s))
    {s : TypeSig.Srt} (t : Term TypeSig Γ s) :
    t.translate (iA.comp F) ρ = t.translate iB ρ := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show ((iA.comp F).onSym f).subst _ = (iB.onSym f).subst _
    exact (congrArg (fun X => Term.subst X _) (symF f)).trans
      (congrArg _ (congrArg _ (funext fun _ => funext fun y => ih y)))

theorem trG {Γ : Ctx TypeSig} {Δ : Ctx RA.sig} (ρ : ∀ ⦃s⦄, Var Γ s → Term RA.sig Δ (.inr s))
    {s : TypeSig.Srt} (t : Term TypeSig Γ s) :
    t.translate (iB.comp G) ρ = t.translate iA ρ := by
  induction t with
  | var x => rfl
  | app f a ih =>
    show ((iB.comp G).onSym f).subst _ = (iA.onSym f).subst _
    exact (congrArg (fun X => Term.subst X _) (symG f)).trans
      (congrArg _ (congrArg _ (funext fun _ => funext fun y => ih y)))

variable (ES : Set (Equation TypeSig))

theorem respF : F.Resp (RA.Etot ES) (RB.Etot ES) := by
  rintro _ ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he0)
  · exact he0.elim
  · have hax : Provable (RB.Etot ES) (e0.lhs.translateV iB) (e0.rhs.translateV iB) :=
      Provable.ax (e0.translateK iB) (Or.inl (Or.inr ⟨e0, he0, rfl⟩))
    have key : ∀ t : Term TypeSig e0.ctx e0.srt, (t.translateV iA).translateV F =
        (t.translateV iB).subst (CtxHom.ofMap iB.onSrt e0.ctx
          (fun _ y => .var (Var.map F.onSrt (Var.map iA.onSrt y)))) := by
      intro t
      unfold Term.translateV
      rw [KHom.translate_translate]
      exact (trF _ t).trans (Term.translate_eq_subst _ _ t)
    show Provable _ ((e0.lhs.translateV iA).translateV F) ((e0.rhs.translateV iA).translateV F)
    rw [key, key]
    exact hax.subst _
  · exact he0.elim

theorem respG : G.Resp (RB.Etot ES) (RA.Etot ES) := by
  rintro _ ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he0)
  · exact he0.elim
  · have hax : Provable (RA.Etot ES) (e0.lhs.translateV iA) (e0.rhs.translateV iA) :=
      Provable.ax (e0.translateK iA) (Or.inl (Or.inr ⟨e0, he0, rfl⟩))
    have key : ∀ t : Term TypeSig e0.ctx e0.srt, (t.translateV iB).translateV G =
        (t.translateV iA).subst (CtxHom.ofMap iA.onSrt e0.ctx
          (fun _ y => .var (Var.map G.onSrt (Var.map iB.onSrt y)))) := by
      intro t
      unfold Term.translateV
      rw [KHom.translate_translate]
      exact (trG _ t).trans (Term.translate_eq_subst _ _ t)
    show Provable _ ((e0.lhs.translateV iB).translateV G) ((e0.rhs.translateV iB).translateV G)
    rw [key, key]
    exact hax.subst _
  · exact he0.elim

abbrev PT : APr.{0} := ⟨TypeSig, ES⟩
abbrev PA : APr.{0} := ⟨RA.sig, RA.Etot ES⟩
abbrev PB : APr.{0} := ⟨RB.sig, RB.Etot ES⟩
abbrev Fh : PA ES ⟶ PB ES := ⟨F, respF ES⟩
abbrev Gh : PB ES ⟶ PA ES := ⟨G, respG ES⟩
abbrev iAh : PT ES ⟶ PA ES := ⟨iA, ProfPresentation.inclSig_resp ES RA.prof⟩
abbrev iBh : PT ES ⟶ PB ES := ⟨iB, ProfPresentation.inclSig_resp ES RB.prof⟩

theorem KAF : iA.comp F = iB := khom_ext rfl fun f => heq_of_eq (symF f)

theorem hsig : cxtMap (iAh ES) ⋙ cxtMap (Fh ES) = cxtMap (iBh ES) :=
  (cxtMap_comp _ _).symm.trans (congrArg cxtMap (PresHom.ext KAF))

def eqv : CxtE (RA.Etot ES) ≌ CxtE (RB.Etot ES) :=
  CategoryTheory.Equivalence.mk (cxtMap (Fh ES)) (cxtMap (Gh ES))
    (eqToIso ((cxtMap_id (PA ES)).symm.trans
      ((congrArg cxtMap (PresHom.ext FG : Fh ES ≫ Gh ES = 𝟙 _)).symm.trans (cxtMap_comp _ _))))
    (eqToIso (((cxtMap_comp _ _).symm.trans
      (congrArg cxtMap (PresHom.ext GF : Gh ES ≫ Fh ES = 𝟙 _))).trans (cxtMap_id (PB ES))))

def coyoIso {C D : Type*} [Category C] [Category D] {Φ : C ⥤ D} (hΦ : Φ.FullyFaithful)
    (X : C) : coyoneda.obj (op X) ≅ Φ ⋙ coyoneda.obj (op (Φ.obj X)) :=
  NatIso.ofComponents (fun _ => hΦ.homEquiv.toIso) fun f => by
    ext g; simp

def profIso :
    (RA.prof.prof ES).obj (op (RA.entObj ResNode.star)) ≅
      (RB.prof.prof ES).obj (op (R14.entObj Vtx14.A)) :=
  Functor.isoWhiskerLeft (ProfPresentation.sigIncl ES RA.prof)
      (coyoIso (eqv ES).fullyFaithfulFunctor _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso (hsig ES)) _

theorem term_var {Γ : Ctx (Signature.ofQuiver RA.cat.V)} {s : (Signature.ofQuiver RA.cat.V).Srt}
    (t : Term (Signature.ofQuiver RA.cat.V) Γ s) : ∃ x : Var Γ s, t = Term.var x := by
  induction t with
  | var x => exact ⟨x, rfl⟩
  | app f args ih => exact f.2.2.elim

def GfA : Discrete PUnit.{1} ⥤ RA.cat.Presented where
  obj _ := RA.entObj ResNode.star
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := (Category.comp_id _).symm

instance : GfA.Faithful where
  map_injective _ := Subsingleton.elim _ _

instance : GfA.Full where
  map_surjective {a b} φ := by
    refine ⟨eqToHom (by cases a; cases b; rfl), ?_⟩
    obtain ⟨φ⟩ := φ
    induction φ using Quot.inductionOn with
    | h σ =>
      apply ObjectProperty.hom_ext
      have e : σ = 𝟙 (⟨[ResNode.star]⟩ : Cxt (Signature.ofQuiver RA.cat.V)) := by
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

instance : GfA.EssSurj where
  mem_essImage X := by
    obtain ⟨⟨⟨Γ⟩⟩, a, h⟩ := X
    change Γ = [a] at h
    subst h
    cases a
    exact ⟨⟨⟨⟩⟩, ⟨Iso.refl _⟩⟩

instance : GfA.IsEquivalence where

variable (hM : stdInterp.Sat ES)

def ptsA : AlgDB.Tests.Ex.R.V ≅ GfA ⋙ (RA.prof.prof ES).rightOp ⋙
    yoneda.obj (stdInterp.descend hM) :=
  R14Twin.ptsIso ES hM ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Discrete.natIso fun _ => (profIso ES).op) _ ≪≫
    Functor.associator _ _ _

end ResTwin

/-- **9.5.** Schema R is isomorphic to the schema of Example 5.14 (for any typeside
equations satisfied by `(ℤ, Bool, String)`; see `Pres/Twin.lean` on `TypeEqs`). -/
theorem result_schema_twin (ES : Set (Equation TypeSide.TypeSig))
    (hM : TypeSide.stdInterp.Sat ES) :
    Nonempty (TwinBridge Q93.resultSchema ES TypeSide.stdInterp hM Tests.Ex.R) := by
  let R := (ResTwin.RA.prof.prof ES).rightOp ⋙ yoneda.obj (TypeSide.stdInterp.descend hM)
  let e : Discrete PUnit.{1} ≌ ResTwin.RA.cat.Presented := ResTwin.GfA.asEquivalence
  exact ⟨{ ent := e.symm,
            pts := Functor.isoWhiskerLeft e.inverse (ResTwin.ptsA ES hM) ≪≫
              (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight e.counitIso R ≪≫ Functor.leftUnitor R }⟩

/-! ### Frozen instance: a model of `Σ + Q_f` with the rows of Fig. 5

`Frozen.M` interprets `Emp` as `Fin 6` and `Dept` as `Fin 2` (the foreign keys of E6.16), so
evaluation separates the classes; `Frozen.good` rewrites every ground term to one of the six
(resp. two) normal forms `nfE`/`nfD`. -/

namespace Frozen

open AlgDB.Syntax.TypeSide

abbrev Sg := E58.sig.withConsts Qf

def car : E58.sig.Srt → Type
  | .inl .emp => Fin 6
  | .inl .dept => Fin 2
  | .inr _ => PUnit

def cst : (c : Σ s, Var Qf s) → car c.1
  | ⟨_, .zero⟩ => (0 : Fin 6)
  | ⟨_, .succ .zero⟩ => (1 : Fin 2)

def unitAt (t : TSort) : car (.inr t) := PUnit.unit

def op : (f : Sg.Sym) → Env car (Sg.dom f) → car (Sg.cod f)
  | .inl (.inl ⟨.emp, .emp, Edge58.mgr⟩), ρ => E6_16.imgr (ρ .zero)
  | .inl (.inl ⟨.emp, .dept, Edge58.wrk⟩), ρ => E6_16.iwrk (ρ .zero)
  | .inl (.inl ⟨.dept, .emp, Edge58.sec⟩), ρ => E6_16.isec (ρ .zero)
  | .inl (.inr (.inl _)), _ => unitAt _
  | .inl (.inr (.inr _)), _ => unitAt _
  | .inr c, _ => cst c

def M : Interp Sg := ⟨car, op⟩

theorem mm (x : Fin 6) : E6_16.imgr (E6_16.imgr x) = E6_16.imgr x := by revert x; decide
theorem wm (x : Fin 6) : E6_16.iwrk (E6_16.imgr x) = E6_16.iwrk x := by revert x; decide
theorem ws (x : Fin 2) : E6_16.iwrk (E6_16.isec x) = x := by revert x; decide

theorem sat (ES : Set (Equation TypeSig)) :
    M.Sat (AlgPresentation.fullEqns (E58.Etot ES) Q93.frozen) := by
  rintro _ (⟨e0, he0, rfl⟩ | ⟨e1, he1, h1, rfl⟩) ρ
  · rcases he0 with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | he
    · rcases he with rfl | rfl | rfl
      · show E6_16.imgr (E6_16.imgr (ρ .zero)) = E6_16.imgr (ρ .zero)
        exact mm _
      · show E6_16.iwrk (E6_16.imgr (ρ .zero)) = E6_16.iwrk (ρ .zero)
        exact wm _
      · show E6_16.iwrk (E6_16.isec (ρ .zero)) = ρ .zero
        exact ws _
    · exact Subsingleton.elim (α := PUnit) _ _
    · rcases he with rfl; exact Subsingleton.elim (α := PUnit) _ _
  · rcases he1 with rfl | rfl <;> exact Subsingleton.elim (α := PUnit) _ _

abbrev F (ES : Set (Equation TypeSig)) :=
  AlgPresentation.fullEqns (E58.Etot ES) Q93.frozen

/-- foreign key on ground terms of `Σ + Q_f` -/
def gk {a b : Ent58} (e : Edge58 a b) (t : GroundTerm Sg (.inl a)) : GroundTerm Sg (.inl b) :=
  Term.app (S := Sg) (.inl (.inl ⟨a, b, e⟩)) (Term.args1 t)

def ce : GroundTerm Sg (.inl .emp) :=
  Term.app (S := Sg) (.inr ⟨_, .zero⟩) (fun _ y => nomatch y)
def cd : GroundTerm Sg (.inl .dept) :=
  Term.app (S := Sg) (.inr ⟨_, .succ .zero⟩) (fun _ y => nomatch y)

theorem appE_eq {a b : Ent58} (e : Edge58 a b)
    {x y : ∀ ⦃s⦄, Var (Sg.dom (.inl (.inl ⟨a, b, e⟩))) s → GroundTerm Sg s}
    (h : x .zero = y .zero) :
    Term.app (S := Sg) (.inl (.inl ⟨a, b, e⟩)) x = Term.app (S := Sg) _ y :=
  congrArg _ (funext fun _ => funext fun v => by
    cases v with
    | zero => exact h
    | succ v => nomatch v)

variable (ES : Set (Equation TypeSig))

theorem stepMM (u : GroundTerm Sg (.inl .emp)) :
    Provable (F ES) (gk .mgr (gk .mgr u)) (gk .mgr u) := by
  have h := (Provable.ax (E := F ES) _ (Or.inl ⟨_, Or.inl (Or.inl ⟨_,
    Set.mem_insert _ _, rfl⟩), rfl⟩)).subst (CtxHom.single u)
  refine (congrArg₂ (Provable (F ES)) ?_ ?_).mp h
  · exact appE_eq _ (appE_eq _ rfl)
  · exact appE_eq _ rfl

theorem stepWM (u : GroundTerm Sg (.inl .emp)) :
    Provable (F ES) (gk .wrk (gk .mgr u)) (gk .wrk u) := by
  have h := (Provable.ax (E := F ES) _ (Or.inl ⟨_, Or.inl (Or.inl ⟨_,
    Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩), rfl⟩)).subst (CtxHom.single u)
  refine (congrArg₂ (Provable (F ES)) ?_ ?_).mp h
  · exact appE_eq _ (appE_eq _ rfl)
  · exact appE_eq _ rfl

theorem stepWS (u : GroundTerm Sg (.inl .dept)) :
    Provable (F ES) (gk .wrk (gk .sec u)) u := by
  have h := (Provable.ax (E := F ES) _ (Or.inl ⟨_, Or.inl (Or.inl ⟨_,
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl), rfl⟩), rfl⟩)).subst (CtxHom.single u)
  refine (congrArg₂ (Provable (F ES)) ?_ ?_).mp h
  · exact appE_eq _ (appE_eq _ rfl)
  · rfl

/-- normal forms: the rows of Fig. 5 -/
def nfE : Fin 6 → GroundTerm Sg (.inl .emp) :=
  ![ce, gk .mgr ce, gk .sec (gk .wrk ce), gk .mgr (gk .sec (gk .wrk ce)), gk .sec cd,
    gk .mgr (gk .sec cd)]

def nfD : Fin 2 → GroundTerm Sg (.inl .dept) := ![gk .wrk ce, cd]

def ev {s : E58.sig.Srt} (g : GroundTerm Sg s) : M.car s := g.eval M (fun _ x => by cases x)

def Good : (s : E58.sig.Srt) → GroundTerm Sg s → Prop
  | .inl .emp, g => Provable (F ES) g (nfE (ev g))
  | .inl .dept, g => Provable (F ES) g (nfD (ev g))
  | .inr _, _ => True

theorem cong1 {a b : Ent58} (e : Edge58 a b)
    {x : ∀ ⦃s⦄, Var (Sg.dom (.inl (.inl ⟨a, b, e⟩))) s → GroundTerm Sg s}
    {u : GroundTerm Sg (.inl a)} (h : Provable (F ES) (x .zero) u) :
    Provable (F ES) (Term.app (S := Sg) (.inl (.inl ⟨a, b, e⟩)) x) (gk e u) :=
  Provable.congr _ fun _ v => by
    cases v with
    | zero => exact h
    | succ v => nomatch v

theorem mgrStep (i : Fin 6) :
    Provable (F ES) (gk .mgr (nfE i)) (nfE (E6_16.imgr i)) := by
  fin_cases i
  · exact .refl _
  · exact stepMM ES _
  · exact .refl _
  · exact stepMM ES _
  · exact .refl _
  · exact stepMM ES _

theorem wrkStep (i : Fin 6) :
    Provable (F ES) (gk .wrk (nfE i)) (nfD (E6_16.iwrk i)) := by
  fin_cases i
  · exact .refl _
  · exact stepWM ES _
  · exact stepWS ES _
  · exact (stepWM ES _).trans (stepWS ES _)
  · exact stepWS ES _
  · exact (stepWM ES _).trans (stepWS ES _)

theorem secStep (i : Fin 2) :
    Provable (F ES) (gk .sec (nfD i)) (nfE (E6_16.isec i)) := by
  fin_cases i <;> exact .refl _

theorem good {s : E58.sig.Srt} (g : GroundTerm Sg s) : Good ES s g := by
  refine Term.rec (S := Sg) (Γ := []) (motive := fun s g => Good ES s g) ?_ ?_ g
  · intro _ x; cases x
  intro f a ih
  · 
    rcases f with ((⟨_, _, e⟩ | att | tf) | ⟨_, x⟩)
    · cases e
      · exact (cong1 ES Edge58.mgr (ih .zero)).trans (mgrStep ES _)
      · exact (cong1 ES Edge58.wrk (ih .zero)).trans (wrkStep ES _)
      · exact (cong1 ES Edge58.sec (ih .zero)).trans (secStep ES _)
    · cases att <;> trivial
    · trivial
    · rcases x with _ | _ | x
      · exact Provable.congr _ fun _ v => nomatch v
      · exact Provable.congr _ fun _ v => nomatch v
      · nomatch x

theorem tf {s : E58.sig.Srt} (g : GroundTerm Sg s) :
    (Term.fromConst (S := E58.sig) (Γ := Qf) g).toConst = g :=
  Term.toConst_fromConst g

theorem sat' : M.Sat (F ES) := sat ES

def eqvE : Quot (fun t t' : Term E58.sig Qf (.inl .emp) =>
    Provable (F ES) t.toConst t'.toConst) ≃ Fin 6 where
  toFun := Quot.lift (fun t => ev t.toConst) fun _ _ h => Interp.eval_eq_of_provable (sat' ES) h _
  invFun i := Quot.mk _ (nfE i).fromConst
  left_inv := Quot.ind fun t => Quot.sound <|
    (congrArg (fun g => Provable (F ES) g t.toConst) (tf _)).mpr (good ES t.toConst).symm
  right_inv i := (congrArg ev (tf (nfE i))).trans (by fin_cases i <;> rfl)

def eqvD : Quot (fun t t' : Term E58.sig Qf (.inl .dept) =>
    Provable (F ES) t.toConst t'.toConst) ≃ Fin 2 where
  toFun := Quot.lift (fun t => ev t.toConst) fun _ _ h => Interp.eval_eq_of_provable (sat' ES) h _
  invFun i := Quot.mk _ (nfD i).fromConst
  left_inv := Quot.ind fun t => Quot.sound <|
    (congrArg (fun g => Provable (F ES) g t.toConst) (tf _)).mpr (good ES t.toConst).symm
  right_inv i := (congrArg ev (tf (nfD i))).trans (by fin_cases i <;> rfl)

end Frozen

/-- **9.5.** The frozen instance M_o is the Example 6.16 instance: it has six `Emp`
rows `e, e.mgr, e.wrk.sec, e.wrk.sec.mgr, d.sec, d.sec.mgr` and two `Dept` rows
`e.wrk, d` of Fig. 5. -/
theorem frozen_rows (ES : Set (Equation TypeSide.TypeSig)) :
    Nat.card ((Q93.frozenInst ES).obj.obj (E58.sortObj ES (.inl .emp))) = 6 ∧
      Nat.card ((Q93.frozenInst ES).obj.obj (E58.sortObj ES (.inl .dept))) = 2 := by
  constructor
  · rw [← Nat.card_fin 6]
    exact Nat.card_congr
      ((AlgPresentation.quotAlg_sort_equiv _ Q93.frozen (.inl .emp)).some.trans (Frozen.eqvE ES))
  · rw [← Nat.card_fin 2]
    exact Nat.card_congr
      ((AlgPresentation.quotAlg_sort_equiv _ Q93.frozen (.inl .dept)).some.trans (Frozen.eqvD ES))

/-! ### Semantic twin -/

/-- The return tuple `(e.last, d.name, d.sec.sal − e.sal)` of `I` at the null-space point `ξ`
(rows: `e` = 0, `d` = 1, `d.sec` = `isec 1`). -/
def retRow (c : Discrete PUnit) (ξ : INull) : R.V.obj c :=
  ⟨fun _ _ a => match a with
    | .diff => @HSub.hSub ℤ ℤ ℤ _ (ival .emp .sal (rowE (isec 1)) ξ) (ival .emp .sal (rowE 0) ξ)
    | .empLast => (ival .emp .last (rowE 0) ξ : String)
    | .deptName => (ival .dept .name (rowD 1) ξ : String),
   fun _ _ => trivial⟩

/-- `M_r : R_o ⇒ (M_o)_t`, `o ↦ retRow ≫ o` (`M_r` given by `Q_r`). -/
def Mr93 : R.schema.O ⟶ (Functor.const _).obj I ⋙ deltaBangPsh S.schema where
  app c :=
    { app := fun _ => TypeCat.ofHom fun o => TypeCat.ofHom (retRow c.unop) ≫ o
      naturality := fun _ _ _ => rfl }
  naturality := fun _ _ _ => rfl

/-- **9.5.** The query bimodule `M : R ⇸ S` (twin), from the pair `(M_o, M_r) = (I, Mr93)`. -/
noncomputable def M93 : Bimodule R.schema S.schema :=
  StrictPair.toBimodule ⟨(Functor.const _).obj I, Mr93⟩

/-- The single entity `∗` of R. -/
abbrev star : R.schema.Collage := .ent ⟨⟨⟩⟩

/-- **9.5, (37).** `(Γ_Q J)(∗) = S-Inst(M_o, J)`. -/
theorem E9_5_rows : (M93.Gamma.obj J).obj.obj star = (I ⟶ J) := rfl

/-- **9.5.** The set has three elements (Example 6.17). -/
theorem E9_5_card : Nat.card ((M93.Gamma.obj J).obj.obj star) = 3 :=
  E6_17.E6_17_transforms

/-- The value of the attribute `a` on a row of `Γ_Q(J)`, read in `J_t` through (38). -/
noncomputable def col (a : RAtt) (row : (M93.Gamma.obj J).obj.obj star) :
    J.obj.obj (.ty (R.srt (c := ⟨⟨⟩⟩) a)) :=
  (M93.gammaTypeIso.hom.app J).app _
    ((M93.Gamma.obj J).obj.map (R.schema.attr (R.obs (𝟙 _) a)) row)

/-- A row's columns are `tri` (Example 7.10) of its generator assignment `(ε, δ)`: the type
component of `h` is precomposition with its null map, and `HomCond` moves each value to `J`. -/
theorem col_tri (h : I ⟶ J) :
    (col .empLast h, col .deptName h, col .diff h) = tri (E6_17.Hom.equiv h).1 := by
  obtain ⟨τ, hτ⟩ := Pres.exists_injective_int INull
  have hc := Pres.homCond_of h hτ
  have ht := fun t f => Pres.tyC_eq h hτ (t := t) f
  have he : Pres.entC h = E6_17.Hom.mkNat (E6_17.Hom.equiv h).1 := E6_17.Hom.eta _
  have h4 : (Pres.entC h).app .emp (4 : Fin 6) = jsec (E6_17.Hom.equiv h).1.2 := by
    rw [he]; rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply jfun_inj <;> funext ξ
  · exact (congrFun (ht _ _) ξ).trans (hc .emp .last (0 : Fin 6) ξ).symm
  · exact (congrFun (ht _ _) ξ).trans (hc .dept .name (1 : Fin 2) ξ).symm
  · refine (congrFun (ht _ _) ξ).trans ?_
    show @HSub.hSub ℤ ℤ ℤ _ (ival .emp .sal (4 : Fin 6) _) (ival .emp .sal (0 : Fin 6) _) = _
    rw [← hc .emp .sal (4 : Fin 6) ξ, ← hc .emp .sal (0 : Fin 6) ξ, h4]
    rfl

theorem tri10 : tri (1, 0) =
    (cst (t := .str) "Noether", cst (t := .str) "HR", cst (t := .int) (100 : ℤ)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply jfun_inj <;> funext ξ <;> rfl

/-- **9.5.** The table `Γ_Q(J)`. -/
theorem E9_5_table :
    Set.range (fun row => (col .empLast row, col .deptName row, col .diff row)) =
      {(cst (t := .str) "Noether", cst (t := .str) "HR", cst (t := .int) (100 : ℤ)),
       (cst (t := .str) "Euclid", cst (t := .str) "HR", cst (t := .int) (150 : ℤ)),
       (cst (t := .str) "Euclid", cst (t := .str) "Admin", cst (t := .int) (0 : ℤ))} := by
  have t2 : tri (5, 0) =
      (cst (t := .str) "Euclid", cst (t := .str) "HR", cst (t := .int) (150 : ℤ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply jfun_inj <;> funext ξ <;> rfl
  have t3 : tri (5, 1) =
      (cst (t := .str) "Euclid", cst (t := .str) "Admin", cst (t := .int) (0 : ℤ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply jfun_inj <;> funext ξ <;> rfl
  have hf : (fun row : I ⟶ J => (col .empLast row, col .deptName row, col .diff row)) =
      tri ∘ Subtype.val ∘ E6_17.Hom.equiv := funext col_tri
  refine (congrArg Set.range hf).trans ?_
  rw [Set.range_comp, Set.range_comp, E6_17.Hom.equiv.surjective.range_eq, Set.image_univ,
    Subtype.range_coe_subtype, E6_17.E6_17_valid]
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, t2, tri10, t3]
  exact Set.insert_comm _ _ _

/-- **9.5.** The first row is the transform ⟨Q_f⟩ → J with e ≔ e2, d ≔ d1
(rows of `J`: `e2` = 1, `d1` = 0). -/
theorem E9_5_first_row (h : I ⟶ J) (hh : (E6_17.Hom.equiv h).1 = (1, 0)) :
    (col .empLast h, col .deptName h, col .diff h) =
      (cst (t := .str) "Noether", cst (t := .str) "HR", cst (t := .int) (100 : ℤ)) := by
  rw [col_tri, hh, tri10]

end AlgDB.Paper.E9_5
