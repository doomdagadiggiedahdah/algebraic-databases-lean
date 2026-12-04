import AlgDB.Paper.R9_7
import AlgDB.Paper.S9_4
import AlgDB.Paper.E9_3

/-!
# R9.7 (query form): entity-only queries are finite on finite instances

Paper `ref/paper.txt` 5719-5724 (Remark 9.7), summary: to make Γ_Q(J) finite for finite J,
require that Q_f mention only entities, no types. This also gives domain independence [1]: no
type's elements need enumerating to evaluate the query.

**Reading of "J finite" (chosen).** We assume only that every *entity* set `J(ent c)` is finite;
the type sets `J(ty t)` are not constrained. Reason: an instance of an S-schema has type sets
that contain the whole type algebra (e.g. all integers and strings), which is infinite for any
non-trivial typeside, so "J finite" can only sensibly mean that its entities (the tables) are
finite; this also matches the paper's "domain independence" comment (no need to enumerate type
elements). The conclusion is finiteness of the result table, i.e. of the rows of Γ_Q(J) at the
entity sort ∗ of the result schema R (the result's type sets are not claimed finite).

**Not formalised.** The domain-independence sentence: the paper gives only an informal gloss
(no definition or theorem), so only the finiteness guarantee is stated. Blind review
(lead R3, 2026-12-01): FAITHFUL for the finiteness clause.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

variable {S : Signature.{u}} {P : SchemaPres S}

/-- Only entities, no types, appear in `Q_f` (Remark 9.7). -/
def Query.EntityOnly (Q : Query P) : Prop := ∀ s ∈ Q.Qf, ∃ a, s = Sum.inl a

/-! ### Helpers for `Query.R9_7` -/

/-- A map out of the presented instance `⟨X⟩` is determined by the images of the generators. -/
theorem SchemaPres.instSem_hom_injective (P : SchemaPres S) (ES : Set (Equation S))
    (X : AlgPresentation P.sig) (I : Instance (P.schema ES)) :
    ∃ φ : (P.instSem ES X ⟶ I) → (∀ ⦃s : P.sig.Srt⦄, Var X.ctx s → I.obj.obj (P.sortObj ES s)),
      Function.Injective φ := by
  obtain ⟨e, he⟩ := P.R6_7_paper_closed ES
  let A0 := AlgPresentation.quotAlg (P.Etot ES) X
  obtain ⟨i⟩ := he A0
  let iA : e.functor.obj A0 ≅ P.instSem ES X := ObjectProperty.isoMk _ i
  let B := e.inverse.obj I
  obtain ⟨iB⟩ := he B
  let e1 : (P.instSem ES X ⟶ I) ≃ (A0 ⟶ B) :=
    ({ toFun := fun f => iA.hom ≫ f
       invFun := fun g => iA.inv ≫ g
       left_inv := fun f => by simp
       right_inv := fun g => by simp } : (P.instSem ES X ⟶ I) ≃ (e.functor.obj A0 ⟶ I)).trans
      (e.toAdjunction.homEquiv _ _)
  let e2 : (A0 ⟶ B) → B.obj.obj (AlgPresentation.genObj (P.Etot ES) X) :=
    fun f => f.hom.app _ (AlgPresentation.gen (P.Etot ES) X)
  have e2inj : Function.Injective e2 := by
    intro f g h
    obtain ⟨q, hq, hsurj⟩ := AlgPresentation.exists_quotMap (E := P.Etot ES) (P := X)
    have hsol : ∀ a : B.obj.obj (AlgPresentation.genObj (P.Etot ES) (AlgPresentation.free X.ctx)),
        a ∈ (AlgPresentation.free X.ctx).solSet (P.Etot ES) B :=
      fun a e he => False.elim he
    obtain ⟨f0, _, hu⟩ := AlgPresentation.universal (P.Etot ES) (AlgPresentation.free X.ctx) B _
      (hsol (f.hom.app _ (q.hom.app _ (AlgPresentation.gen (P.Etot ES) (AlgPresentation.free X.ctx)))))
    have h1 : q ≫ f = q ≫ g := by
      have a1 := hu (q ≫ f) rfl
      refine a1.trans (hu (q ≫ g) ?_).symm
      show g.hom.app _ (q.hom.app _ _) = f.hom.app _ (q.hom.app _ _)
      exact (congrArg (g.hom.app _) hq).trans (h.symm.trans (congrArg (f.hom.app _) hq.symm))
    apply ObjectProperty.hom_ext
    ext Θ x
    obtain ⟨y, rfl⟩ := hsurj Θ x
    exact congrFun (congrArg (fun k => k.hom.app Θ) h1) y
  have e3 := P.algPt_aux ES B X.ctx
  let e4 : ∀ s : P.sig.Srt, B.obj.obj ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩) ≃
      I.obj.obj (P.sortObj ES s) := fun s =>
    (Equiv.cast (congrArg B.obj.obj (P.collageObj_sortObj_aux ES s)).symm).trans
      (((iB.symm.app (P.sortObj ES s)) ≪≫
        (((IsInstance (P.schema ES)).ι.mapIso (e.counitIso.app I)).app (P.sortObj ES s))).toEquiv)
  refine ⟨fun f s v => e4 s (e3 (e2 (e1 f)) v), fun f g h => ?_⟩
  apply e1.injective
  apply e2inj
  apply e3.injective
  funext s v
  exact (e4 s).injective (congrFun (congrFun h s) v)

/-- Finiteness of the choice of generator images when every sort in `Γ` has a finite value set. -/
theorem finite_gen_choice {α : Type u} (T : α → Type*) :
    ∀ (Γ : List α), (∀ s ∈ Γ, Finite (T s)) → Finite (∀ ⦃s : α⦄, Var Γ s → T s)
  | [], _ => by
      have : Subsingleton (∀ ⦃s : α⦄, Var ([] : List α) s → T s) :=
        ⟨fun f g => by funext s v; cases v⟩
      exact Finite.of_subsingleton
  | t :: Γ, h => by
      have := h t (List.mem_cons_self ..)
      have := finite_gen_choice T Γ (fun s hs => h s (List.mem_cons_of_mem _ hs))
      refine Finite.of_injective
        (fun (f : ∀ ⦃s : α⦄, Var (t :: Γ) s → T s) =>
          ((f Var.zero, fun s v => f (Var.succ v)) :
            T t × (∀ ⦃s : α⦄, Var Γ s → T s))) ?_
      intro f g hfg
      have h1 := congrArg Prod.fst hfg
      have h2 := congrArg Prod.snd hfg
      funext s v
      cases v with
      | zero => exact h1
      | succ v => exact congrFun (congrFun h2 s) v

variable (Q : Query P) (ES : Set (Equation S))

/-- **Remark 9.7.** For an entity-only query, `Γ_Q(J)` has finitely many rows whenever all
entity sets of `J` are finite. -/
theorem Query.R9_7 (hQ : Q.EntityOnly) (J : Instance (P.schema ES))
    (hJ : ∀ c : (P.schema ES).E, Finite (J.obj.obj (.ent c))) :
    Finite (((Q.eval ES).obj J).obj.obj (Q.resultSchema.sortObj ES (.inl ResNode.star))) := by
  obtain ⟨e, -⟩ := Q.eval_table ES J
  have hfin : Finite (Q.frozenInst ES ⟶ J) := by
    obtain ⟨φ, hφ⟩ := P.instSem_hom_injective ES Q.frozen J
    have := finite_gen_choice (fun s => J.obj.obj (P.sortObj ES s)) Q.frozen.ctx
      (fun s hs => by
        obtain ⟨a, rfl⟩ := hQ s hs
        exact hJ (P.entObj a))
    exact Finite.of_injective φ hφ
  exact Finite.of_equiv _ e.symm

/-- Vacuity: the query of Example 9.3 has only entity variables in `Q_f = (e : Emp, d : Dept)`. -/
example : Query.EntityOnly AlgDB.Paper.E9_3.Q93 := by
  intro s hs
  have hs : s ∈ AlgDB.Paper.E9_3.Qf := hs
  rcases List.mem_cons.1 hs with rfl | hs
  · exact ⟨_, rfl⟩
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨_, rfl⟩
    · exact absurd hs (List.not_mem_nil)

end AlgDB.Syntax
