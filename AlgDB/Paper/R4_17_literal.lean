import AlgDB.Syntax.Equation
import AlgDB.Paper.R4_17
import AlgDB.Paper.D4_10_paper

/-!
# Remark 4.17, printed literally (ERRATUM)

4.16 (literal form, summary): ≈_E is the least equivalence relation on terms over Σ closed under: (1) equations Γ ⊢ t = t′ of E give Γ ⊢ t ≈_E t′; (2) congruence, i.e. for f : (s₁, …, sₙ) → s′ and Γ ⊢ (tᵢ ≈_E t′ᵢ) : sᵢ for each i, Γ ⊢ f(t₁, …, tₙ) ≈ f(t′₁, …, t′ₙ) : s′; (3) substitution along a context morphism [x⃗ ≔ u⃗] : Γ → Θ: from Θ ⊢ (t ≈_E t′) : s get Γ ⊢ t[x⃗ ≔ u⃗] ≈_E t′[x⃗ ≔ u⃗] : s.
4.17 (remark, summary): condition 3 of Def 4.16 is claimed equivalent to the pair (3a) weakening: (Θ, Ψ) ⊢ (t ≈_E t′) : s′ implies (Θ, x : s, Ψ) ⊢ (t ≈_E t′) : s′; (3b) substitution: from (Θ, x : s, Ψ) ⊢ (t ≈_E t′) : s′ and a term Γ ⊢ u : s get (Θ, Γ, Ψ) ⊢ t[x := u] ≈_E t′[x := u] : s′.
(`ref/paper.txt`, lines 2056-2069)

The printed claim that (1, 2, 3) and (1, 2, 3a, 3b) characterise the same relation is FALSE
(there is no contraction of repeated variables): see `literal_subst_closed_iff_false`.
-/

universe u

namespace AlgDB.Syntax

variable {S : Signature.{u}}

/-- `R` satisfies the printed clauses of 4.16/4.17 with 3 replaced by 3a and 3b:
equivalence relation (reflexive, symmetric and transitive, in each context and sort), 1, 2, 3a, 3b. -/
structure LiteralClosed (E : Set (Equation S))
    (R : ∀ ⦃Γ : Ctx S⦄ ⦃s : S.Srt⦄, Term S Γ s → Term S Γ s → Prop) : Prop where
  /-- Reflexivity of the equivalence relation. -/
  refl : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s), R t t
  /-- Symmetry of the equivalence relation. -/
  symm : ∀ {Γ : Ctx S} {s : S.Srt} {t t' : Term S Γ s}, R t t' → R t' t
  /-- Transitivity of the equivalence relation. -/
  trans : ∀ {Γ : Ctx S} {s : S.Srt} {t t' t'' : Term S Γ s}, R t t' → R t' t'' → R t t''
  /-- 1. if Γ ⊢ t = t′ is an equation of E, then Γ ⊢ t ≈_E t′ -/
  ax : ∀ e : Equation S, e ∈ E → R e.lhs e.rhs
  /-- 2. if f : (s₁,…,sₙ) → s′ and Γ ⊢ tᵢ ≈_E t′ᵢ : sᵢ for all i, then
  Γ ⊢ f(t₁,…,tₙ) ≈ f(t′₁,…,t′ₙ) : s′ -/
  congr : ∀ {Γ : Ctx S} (f : S.Sym) {a b : CtxHom Γ (S.dom f)},
    (∀ ⦃s : S.Srt⦄ (x : Var (S.dom f) s), R (a x) (b x)) → R (.app f a) (.app f b)
  /-- 3a. if (Θ, Ψ) ⊢ t ≈_E t′ : s′ then (Θ, x : s, Ψ) ⊢ t ≈_E t′ : s′, for any sort s
  (the same terms, viewed in the larger context via the weakening renaming). -/
  weak : ∀ (Θ Ψ : Ctx S) (s s' : S.Srt) (t t' : Term S (Θ ++ Ψ) s'),
    R t t' → R (t.subst (weakHom Θ Ψ s)) (t'.subst (weakHom Θ Ψ s))
  /-- 3b. if (Θ, x : s, Ψ) ⊢ t ≈_E t′ : s′ and Γ ⊢ u : s is a term (Γ a SEPARATE context),
  then (Θ, Γ, Ψ) ⊢ t[x := u] ≈_E t′[x := u] : s′. -/
  subst : ∀ (Θ Ψ Γ : Ctx S) (s s' : S.Srt) (u : Term S Γ s) (t t' : Term S (Θ ++ s :: Ψ) s'),
    R t t' → R (t.substAt u) (t'.substAt u)

/-- `≈_E` as the smallest relation satisfying the printed conditions (1, 2, 3a, 3b):
the intersection of all `LiteralClosed` relations. -/
def LiteralEquiv (E : Set (Equation S)) {Γ : Ctx S} {s : S.Srt} (t t' : Term S Γ s) : Prop :=
  ∀ R : (∀ ⦃Γ : Ctx S⦄ ⦃s : S.Srt⦄, Term S Γ s → Term S Γ s → Prop),
    LiteralClosed E R → R t t'

/-- The printed claim: Def 4.16's `≈_E` (with condition 3) coincides with the smallest
relation satisfying 1, 2, 3a, 3b. -/
def PrintedIff : Prop :=
  ∀ (S : Signature.{0}) (E : Set (Equation S)) (Γ : Ctx S) (s : S.Srt) (t t' : Term S Γ s),
    Provable E t t' ↔ LiteralEquiv E t t'

/-! ### The counterexample: one sort, two binary symbols, no constants -/

/-- one sort `()`, symbols `g = false`, `h = true`, both `(s, s) → s`. -/
def cxSig : Signature.{0} where
  Srt := Unit
  Sym := Bool
  dom _ := [(), ()]
  cod _ := ()

/-- `g(x, y)` / `h(x, y)` in context `x : s, y : s` -/
def cxTerm (b : Bool) : Term cxSig [(), ()] () := .app b (fun _ x => .var x)

/-- `E = { x : s, y : s ⊢ g(x, y) = h(x, y) }` -/
def cxE : Set (Equation cxSig) := {⟨[(), ()], (), cxTerm false, cxTerm true⟩}

/-- `g(x, x)` / `h(x, x)` in context `x : s` -/
def cxDiag (b : Bool) : Term cxSig [()] () := .app b (fun _ _ => .var .zero)

theorem cx_provable : Provable cxE (cxDiag false) (cxDiag true) := by
  have h : Provable cxE (cxTerm false) (cxTerm true) :=
    Provable.ax (E := cxE) (⟨[(), ()], (), cxTerm false, cxTerm true⟩ : Equation cxSig) rfl
  have := Provable.subst h (Γ := [()]) (fun _ _ => .var .zero)
  exact this

/-- No ground terms (no constants). -/
theorem cx_noGround : ∀ {s : cxSig.Srt}, Term cxSig [] s → False
  | _, .var x => nomatch x
  | _, .app f a => cx_noGround (a (Var.zero : Var [(), ()] ()))

/-- Invariant: equal, or the context has at least two variables. -/
def cxInv : ∀ ⦃Γ : Ctx cxSig⦄ ⦃s : cxSig.Srt⦄, Term cxSig Γ s → Term cxSig Γ s → Prop :=
  fun ⦃Γ⦄ ⦃_⦄ t t' => t = t' ∨ 2 ≤ Γ.length

theorem cxInv_closed : LiteralClosed cxE cxInv where
  refl t := Or.inl rfl
  symm {Γ s t t'} h := by
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  trans {Γ s t t' t''} h h' := by
    rcases h with h | h
    · subst h; exact h'
    · exact Or.inr h
  ax e he := by
    right
    have : e = ⟨[(), ()], (), cxTerm false, cxTerm true⟩ := he
    subst this; exact Nat.le_refl _
  congr {Γ} f a b h := by
    by_cases hl : 2 ≤ Γ.length
    · exact Or.inr hl
    · left
      congr 1
      funext s x
      exact ((h x).resolve_right hl)
  weak Θ Ψ s s' t t' h := by
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · right; simp only [List.length_append, List.length_cons] at h ⊢; omega
  subst Θ Ψ Γ s s' u t t' h := by
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · right
      cases Γ with
      | nil => exact (cx_noGround u).elim
      | cons g Γ =>
        simp only [List.length_append, List.length_cons] at h ⊢; omega

/-- The printed equivalence fails: `(x : s) ⊢ g(x,x) ≈ h(x,x)` is provable (condition 3 with
the contraction `[x, y ≔ x, x]`) but is not in the least relation satisfying 1, 2, 3a, 3b. -/
theorem literal_subst_closed_iff_false : ¬ PrintedIff := by
  intro h
  have := (h cxSig cxE [()] () _ _).1 cx_provable cxInv cxInv_closed
  rcases this with h | h
  · unfold cxDiag at h
    cases h
  · exact absurd h (by decide)

/-- The paper's literal 3b follows from 3a plus the repaired 3b of `R4_17.lean`
(`u` in `Θ, Ψ`), via `subst_closed_iff` (the closed-under-all-substitutions form). -/
theorem literal_of_repaired
    (R : ∀ ⦃Γ : Ctx S⦄ ⦃s : S.Srt⦄, Term S Γ s → Term S Γ s → Prop)
    (h3a : ∀ (Θ Ψ : Ctx S) (s s' : S.Srt) (t t' : Term S (Θ ++ Ψ) s'),
      R t t' → R (t.subst (weakHom Θ Ψ s)) (t'.subst (weakHom Θ Ψ s)))
    (h3b : ∀ (Θ Ψ : Ctx S) (s s' : S.Srt) (u : Term S (Θ ++ Ψ) s) (t t' : Term S (Θ ++ s :: Ψ) s'),
      R t t' → R (t.subst (singleHom u)) (t'.subst (singleHom u)))
    (Θ Ψ Γ : Ctx S) (s s' : S.Srt) (u : Term S Γ s) (t t' : Term S (Θ ++ s :: Ψ) s') :
    R t t' → R (t.substAt u) (t'.substAt u) := by
  intro h
  rw [Term.substAt_eq_subst, Term.substAt_eq_subst]
  exact (subst_closed_iff R).2 ⟨h3a, h3b⟩ _ _ _ _ t t' h

end AlgDB.Syntax
