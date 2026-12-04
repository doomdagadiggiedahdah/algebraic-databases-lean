import AlgDB.Pres.Schema
import AlgDB.Pres.R6_7_close
import AlgDB.Paper.R6_11a

/-!
# [PRES] instance presentations (Def 6.13, Example 6.14, Remark 6.7)

An instance presentation on a presented schema `S = Fr(Ξ)/E_Ξ` is a context `Γ` over `Ξ̃` (the
generators, each with a sort in `(G_Ξ)₀ ⊔ S_Σ`) with equations `E_Γ` in `Γ`; the presented
instance is the algebra `κ[Γ]/E_Γ` over `Cxt_Ξ̃/Etot` (D4.32, `AlgPresentation.quotAlg`)
restricted along the collage `Ŝ ⥤ Cxt_Ξ̃/Etot` (Remark 6.7).

* `SchemaPres.instSem ES P X : Instance (P.schema ES)` for `X : AlgPresentation P.sig`.
* (b) `freeInst_single_iso` : `⟨(x : s)⟩ ≅ y(s)` (Example 6.14); `freeInst_hom_equiv` : with no
  equations the presented instance is free on its generators; `instSem_alg` : under Remark 6.7
  the presented instance is the presented algebra, so `AlgPresentation.universal` /
  `exists_quotMap` give its quotient-of-free description.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

namespace SchemaPres

variable {S : Signature.{u}} (ES : Set (Equation S)) (P : SchemaPres S)

/-- The type side of a presented instance preserves finite products. -/
theorem instSem_isInstance (X : AlgPresentation P.sig) :
    IsInstance (P.schema ES) (P.collageIncl ES ⋙ (AlgPresentation.quotAlg (P.Etot ES) X).obj) := by
  have h1 : PreservesFiniteProducts (P.ιTy ES) := CxtE.mapK_preservesFiniteProducts _ _
  have h2 : PreservesFiniteProducts (AlgPresentation.quotAlg (P.Etot ES) X).obj :=
    (AlgPresentation.quotAlg (P.Etot ES) X).property
  exact (inferInstance :
    PreservesFiniteProducts (P.ιTy ES ⋙ (AlgPresentation.quotAlg (P.Etot ES) X).obj))

/-- The instance presented by generators and equations `X = (Γ, E_Γ)` over `Ξ̃` (Def 6.13). -/
def instSem (X : AlgPresentation P.sig) : Instance (P.schema ES) :=
  ⟨P.collageIncl ES ⋙ (AlgPresentation.quotAlg (P.Etot ES) X).obj, P.instSem_isInstance ES X⟩

/-- The free instance on generators `Γ` (no equations). -/
abbrev freeInst (Γ : Ctx P.sig) : Instance (P.schema ES) :=
  P.instSem ES (AlgPresentation.free Γ)

theorem collageObj_sortObj_aux (s : P.sig.Srt) :
    P.collageObj ES (P.sortObj ES s) = (Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩ := by
  cases s <;> rfl

noncomputable def Aq_aux (B : Alg (CxtE (P.Etot ES))) : Alg (Cxt P.sig) :=
  haveI := Q_preservesFiniteProducts (P.Etot ES)
  haveI : PreservesFiniteProducts B.obj := B.property
  ⟨(Quotient.functor (homRel (P.Etot ES))) ⋙ B.obj,
    (inferInstance : PreservesFiniteProducts ((Quotient.functor (homRel (P.Etot ES))) ⋙ B.obj))⟩

/-- for an algebra `B`, `B(Γ)` is the product of the `B([s])` -/
noncomputable def algPt_aux (B : Alg (CxtE (P.Etot ES))) (Γ : Ctx P.sig) :
    B.obj.obj (AlgPresentation.genObj (P.Etot ES) (AlgPresentation.free Γ)) ≃
      Env (fun s => B.obj.obj ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩)) Γ :=
  Equiv.ofBijective (eComp (Aq_aux ES P B) Γ)
    (eComp_bij (Aq_aux ES P B) Γ)

theorem freeInst_hom_equiv_aux (Γ : Ctx P.sig) (I : Instance (P.schema ES)) :
    Nonempty ((P.freeInst ES Γ ⟶ I) ≃
      ∀ ⦃s : P.sig.Srt⦄, Var Γ s → I.obj.obj (P.sortObj ES s)) := by
  obtain ⟨e, he⟩ := P.R6_7_paper_closed ES
  let A0 := AlgPresentation.quotAlg (P.Etot ES) (AlgPresentation.free Γ)
  obtain ⟨i⟩ := he A0
  let iA : e.functor.obj A0 ≅ P.freeInst ES Γ := ObjectProperty.isoMk _ i
  let B := e.inverse.obj I
  obtain ⟨iB⟩ := he B
  have e1 : (P.freeInst ES Γ ⟶ I) ≃ (A0 ⟶ B) :=
    ({ toFun := fun f => iA.hom ≫ f
       invFun := fun g => iA.inv ≫ g
       left_inv := fun f => by simp
       right_inv := fun g => by simp } : (P.freeInst ES Γ ⟶ I) ≃ (e.functor.obj A0 ⟶ I)).trans
      (e.toAdjunction.homEquiv _ _)
  have hsol : ∀ a : B.obj.obj (AlgPresentation.genObj (P.Etot ES) (AlgPresentation.free Γ)),
      a ∈ (AlgPresentation.free Γ).solSet (P.Etot ES) B :=
    fun a e he => False.elim he
  have e2 : (A0 ⟶ B) ≃
      B.obj.obj (AlgPresentation.genObj (P.Etot ES) (AlgPresentation.free Γ)) :=
    Equiv.ofBijective
      (fun f => f.hom.app _ (AlgPresentation.gen (P.Etot ES) (AlgPresentation.free Γ)))
      ⟨fun f g h => by
        obtain ⟨f0, _, hu⟩ := AlgPresentation.universal (P.Etot ES) (AlgPresentation.free Γ) B _ (hsol _)
        exact (hu f rfl).trans (hu g h.symm).symm,
       fun a => by
        obtain ⟨f0, hf, _⟩ := AlgPresentation.universal (P.Etot ES) (AlgPresentation.free Γ) B a (hsol a)
        exact ⟨f0, hf⟩⟩
  have e3 := algPt_aux ES P B Γ
  have e4 : ∀ s : P.sig.Srt, B.obj.obj ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩) ≃
      I.obj.obj (P.sortObj ES s) := fun s =>
    (Equiv.cast (congrArg B.obj.obj (P.collageObj_sortObj_aux ES s)).symm).trans
      (((iB.symm.app (P.sortObj ES s)) ≪≫
        (((IsInstance (P.schema ES)).ι.mapIso (e.counitIso.app I)).app (P.sortObj ES s))).toEquiv)
  refine ⟨e1.trans (e2.trans (e3.trans
    { toFun := fun f s v => e4 s (f v)
      invFun := fun g s v => (e4 s).symm (g v)
      left_inv := fun f => by funext s v; simp
      right_inv := fun g => by funext s v; simp }))⟩

theorem freeInst_single_iso_aux (s : P.sig.Srt) :
    Nonempty (P.freeInst ES [s] ≅ (yInst (P.schema ES)).obj (op (P.sortObj ES s))) := by
  obtain ⟨ff⟩ := P.collageIncl_fullyFaithful ES
  obtain ⟨φ⟩ := AlgPresentation.quotAlg_empty (P.Etot ES) [s]
  have key : ∀ c : (P.schema ES).Collage,
      P.collageIncl ES ⋙ coyoneda.obj (op ((P.collageIncl ES).obj c)) ≅ coyoneda.obj (op c) :=
    fun c => NatIso.ofComponents (fun X => (ff.homEquiv (X := c) (Y := X)).symm.toIso) (by
      intro X Y f
      ext g
      exact ff.homEquiv.injective (by simp))
  refine ⟨ObjectProperty.isoMk _ ?_⟩
  refine Functor.isoWhiskerLeft (P.collageIncl ES) ((IsAlg (CxtE (P.Etot ES))).ι.mapIso φ) ≪≫ ?_
  cases s with
  | inl a => exact key (P.sortObj ES (Sum.inl a))
  | inr τ => exact key (P.sortObj ES (Sum.inr τ))

/-- (b) Example 6.14: the instance on one generator `x : s` is representable, `y(s)`. -/
theorem freeInst_single_iso (s : P.sig.Srt) :
    Nonempty (P.freeInst ES [s] ≅ (yInst (P.schema ES)).obj (op (P.sortObj ES s))) := by
  exact P.freeInst_single_iso_aux ES s

/-- (b) The instance presented by `(Γ, ∅)` is free on its generators: a map out of it is a choice
of an element of sort `s` for each generator `x : s`. -/
theorem freeInst_hom_equiv (Γ : Ctx P.sig) (I : Instance (P.schema ES)) :
    Nonempty ((P.freeInst ES Γ ⟶ I) ≃
      ∀ ⦃s : P.sig.Srt⦄, Var Γ s → I.obj.obj (P.sortObj ES s)) := by
  exact P.freeInst_hom_equiv_aux ES Γ I

/-- (b) Under the equivalence of Remark 6.7 the presented instance is the presented algebra. -/
theorem instSem_alg (X : AlgPresentation P.sig) :
    ∃ e : Alg (CxtE (P.Etot ES)) ≌ Instance (P.schema ES),
      Nonempty (e.functor.obj (AlgPresentation.quotAlg (P.Etot ES) X) ≅ P.instSem ES X) := by
  obtain ⟨e, he⟩ := P.R6_7_paper_closed ES
  obtain ⟨i⟩ := he (AlgPresentation.quotAlg (P.Etot ES) X)
  exact ⟨e, ⟨ObjectProperty.isoMk _ i⟩⟩

end SchemaPres

end AlgDB.Syntax
