import AlgDB.Syntax.Equation
import AlgDB.Defs.Instance

/-!
# Definition 4.26 (the free algebra `κ[Γ]` on a context)

Paper, Def 4.26, paraphrased: for a context Γ ∈ Set^{SΣ} (an SΣ-indexed set regarded as a context) and a presented algebraic theory 𝒯 = Cxt_Σ/E, the free 𝒯-algebra on Γ, written κ[Γ] : 𝒯 → Set, sends Θ to the set of ≈_E-equivalence classes of context morphisms Γ → Θ, with functoriality given by composition of context morphisms.
(`ref/paper.txt`, lines 2171-2174, 2240-2241)

Project deviation: contexts are finite (`Ctx S = List S.Srt`), so `κ[Γ]` is the representable
`y(Γ) = 𝒯(Γ, -)` (`AlgDB.yAlg`). The elements of sort `s` (paper Remark 4.27) are the
`≈_E`-classes of terms `Γ ⊢ t : s`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Opposite

variable {S : Signature.{u}}

/-- The free `Cxt_Σ/E`-algebra `κ[Γ]` on a finite context `Γ` (paper Def 4.26). -/
def freeAlg (E : Set (Equation S)) (Γ : Ctx S) : Alg (CxtE E) :=
  (yAlg (CxtE E)).obj (op ((Quotient.functor (homRel E)).obj ⟨Γ⟩))

/-- `κ[Γ](Θ) = (Cxt_Σ/E)(Γ, Θ)`. -/
theorem freeAlg_obj (E : Set (Equation S)) (Γ : Ctx S) (Θ : CxtE E) :
    (freeAlg E Γ).obj.obj Θ = ((Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ Θ) := by
  -- hint: `rfl`
  rfl

/-- Elements of `κ[Γ]` of sort `s` are `≈_E`-classes of terms `Γ ⊢ t : s` (paper Remark 4.27). -/
theorem freeAlg_sort_equiv (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt) :
    Nonempty ((freeAlg E Γ).obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩) ≃
      Quot (fun t t' : Term S Γ s => Provable E t t')) := by
  -- hint: a hom `⟨Γ⟩ ⟶ ⟨[s]⟩` in `Quotient` is a `Quot` of `CtxHom Γ [s] ≃ Term S Γ s`
  let ofT : Term S Γ s → CtxHom Γ [s] := fun t s' x =>
    match s', x with
    | _, .zero => t
    | _, .succ y => nomatch y
  have ofT_zero : ∀ σ : CtxHom Γ [s], ofT (σ Var.zero) = σ := by
    intro σ; funext s' x
    match s', x with
    | _, .zero => rfl
    | _, .succ y => exact nomatch y
  refine ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩
  · exact Quot.lift (fun σ : CtxHom Γ [s] => Quot.mk _ (σ Var.zero)) (fun a b h => by
      have h' : homRel E a b := (HomRel.compClosure_iff_self (homRel E) _ _).1 h
      exact Quot.sound (h' Var.zero))
  · exact Quot.lift (fun t : Term S Γ s => (Quot.mk _ (ofT t) :
      (Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ (Quotient.functor (homRel E)).obj ⟨[s]⟩))
      (fun a b h => by
        apply Quot.sound
        apply HomRel.CompClosure.of
        intro s' x
        match s', x with
        | _, .zero => exact h
        | _, .succ y => exact nomatch y)
  · intro q
    induction q using Quot.inductionOn with
    | _ σ => exact congrArg (Quot.mk _) (ofT_zero σ)
  · intro q
    induction q using Quot.inductionOn with
    | _ t => rfl

end AlgDB.Syntax
