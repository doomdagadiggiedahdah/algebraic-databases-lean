import AlgDB.Pres.Algebra

/-!
# Errata B.3 over the real objects (paper Appendix B.3, `ref/paper.txt` l.6179-6184)

The paper's assignment `Hom (Γ,E') (Γ'',E'') ↦ (κ[Γ]/E' → κ[Γ'']/E'')` of Definition 4.32 is not
faithful: with `P` the theory of one sort `p` and one symbol `f : (p) → p` (no equations),
`(x : p; ∅)`, `(y : p; f(y) = y)`, the substitutions `[x := y]`, `[x := f(y)]` are different
morphisms of `AlgPres` with the same image in `𝒯-Alg`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits

namespace AlgPresentation

variable {S : Signature.{u}} (E : Set (Equation S)) {P P' : AlgPresentation S}

/-- The point of `κ[Γ']/E''` (an `P.ctx`-tuple of ground terms of `Σ + Γ'`) given by a morphism. -/
def Hom.pt (σ : Hom E P P') : (quotAlg E P').obj.obj (genObj E P) :=
  (Quotient.functor (homRel (fullEqns E P'))).map
    (show (⟨[]⟩ : Cxt (S.withConsts P'.ctx)) ⟶ ⟨P.ctx⟩ from fun _ y => (σ.1 y).toConst)

theorem Hom.pt_mem (σ : Hom E P P') : σ.pt E ∈ P.solSet E (quotAlg E P') := by
  intro e he
  have hc : e.ctx = P.ctx := P.inCtx e he
  have key : ∀ (w : Term S P.ctx e.srt),
      (quotAlg E P').obj.map ((Quotient.functor (homRel E)).map (singleTo w)) (σ.pt E) =
        (Quotient.functor (homRel (fullEqns E P'))).map
          (show (⟨[]⟩ : Cxt (S.withConsts P'.ctx)) ⟶ ⟨[e.srt]⟩ from
            fun _ x => match x with | .zero => (w.subst σ.1).toConst) := by
    intro w
    show Quot.mk _ _ = Quot.mk _ _
    congr 1
    funext s' x
    match s', x with
    | _, .zero => exact (Term.toConst_subst w σ.1).symm
  show (quotAlg E P').obj.map _ (σ.pt E) = (quotAlg E P').obj.map _ (σ.pt E)
  unfold eqnHoms
  dsimp only
  rw [key, key]
  refine CategoryTheory.Quotient.sound _ (fun s' x => ?_)
  match s', x with
  | _, .zero => exact σ.2 e he hc

/-- The map `κ[Γ]/E' → κ[Γ']/E''` induced by a morphism of presentations (Def 4.32). -/
noncomputable def Hom.induced (σ : Hom E P P') : quotAlg E P ⟶ quotAlg E P' :=
  toAlgHom (quotAlg E P') (σ.pt E) (σ.pt_mem E)


theorem toAlgHom_congr {E : Set (Equation S)} {P : AlgPresentation S} (A : Alg (CxtE E))
    {a b : A.obj.obj (genObj E P)} (h : a = b) (ha : a ∈ P.solSet E A) (hb : b ∈ P.solSet E A) :
    toAlgHom A a ha = toAlgHom A b hb := by
  subst h; rfl

end AlgPresentation

namespace EB3

/-- The paper's theory `P`: one sort, one unary symbol `f : (p) → p`. -/
def sig : Signature.{0} where
  Srt := Unit
  Sym := Unit
  dom _ := [()]
  cod _ := ()

/-- `y : p ⊢ f(y)`. -/
def fy : Term sig [()] () := Term.app () (fun _ _ => Term.var .zero)

/-- `(x : p, ∅)`. -/
def P0 : AlgPresentation sig := ⟨[()], ∅, fun _ h => absurd h (Set.notMem_empty _)⟩

/-- `(y : p, f(y) = y)`. -/
def P1 : AlgPresentation sig :=
  ⟨[()], {⟨[()], (), fy, Term.var .zero⟩}, fun e he => by rw [Set.mem_singleton_iff.1 he]; rfl⟩

/-- `F = [x := y]`. -/
def F : AlgPresentation.Hom (∅ : Set (Equation sig)) P0 P1 :=
  ⟨fun _ _ => Term.var .zero, fun e he => absurd he (Set.notMem_empty _)⟩

/-- `G = [x := f(y)]`. -/
def G : AlgPresentation.Hom (∅ : Set (Equation sig)) P0 P1 :=
  ⟨fun _ _ => fy, fun e he => absurd he (Set.notMem_empty _)⟩

/-- **Errata B.3**: `F ≠ G` while their images in `𝒯-Alg` are equal. -/
theorem errataB3 : F ≠ G ∧ F.induced ∅ = G.induced ∅ := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg (fun σ : AlgPresentation.Hom (∅ : Set (Equation sig)) P0 P1 =>
      σ.1 (s := ()) Var.zero) h
    exact absurd this (by simp [F, G, fy])
  · have hpt : F.pt ∅ = G.pt ∅ := by
      refine CategoryTheory.Quotient.sound _ (fun s' x => ?_)
      match s', x with
      | _, .zero =>
        have hax := Provable.ax (E := AlgPresentation.fullEqns (∅ : Set (Equation sig)) P1)
          (Equation.toConst (Γ := P1.ctx) ⟨[()], (), fy, Term.var .zero⟩ rfl)
          (Or.inr ⟨_, rfl, rfl, rfl⟩)
        exact hax.symm
    exact AlgPresentation.toAlgHom_congr _ hpt _ _

end EB3
end AlgDB.Syntax
