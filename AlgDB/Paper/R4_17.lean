import AlgDB.Syntax.Term

/-!
# Remark 4.17 (substitution = weakening + single substitution)

**Remark 4.17.** Condition 3 of Definition 4.16 is equivalent to two conditions. (3a) If (Θ, Ψ) ⊢ (𝑡 ≈_E 𝑡′) : 𝑠′, then (Θ, 𝑥 : 𝑠, Ψ) ⊢ (𝑡 ≈_E 𝑡′) : 𝑠′ for any sort 𝑠′. (3b) If (Θ, 𝑥 : 𝑠, Ψ) ⊢ (𝑡 ≈_E 𝑡′) : 𝑠′ and Γ ⊢ 𝑢 : 𝑠 is a term, then (Θ, Γ, Ψ) ⊢ 𝑡[𝑥 := 𝑢] ≈_E 𝑡′[𝑥 := 𝑢] : 𝑠′.
(`ref/paper.txt`, lines 2065-2069)

de Bruijn reading. 3a inserts a fresh variable `x : s` between `Θ` and `Ψ` (`weakHom`). In 3b
we take `u` in the *remaining* context `(Θ, Ψ)` (`singleHom`): with the paper's literal 3b
(`u` in a separate `Γ`, spliced in) a general substitution would need contraction of repeated
variables, which named contexts get for free and de Bruijn contexts do not. Condition 3 itself
is stated for an arbitrary relation `R` on terms (as in `Provable.subst`).
-/

universe u

namespace AlgDB.Syntax

variable {S : Signature.{u}}

/-- Weakening `(Θ, x : s, Ψ) → (Θ, Ψ)`: every variable of `(Θ, Ψ)` goes to itself. -/
def weakHom (Θ Ψ : Ctx S) (s : S.Srt) : CtxHom (Θ ++ s :: Ψ) (Θ ++ Ψ) := fun _ x =>
  match Var.split Θ x with
  | .inl y => .var (y.inl (s :: Ψ))
  | .inr z => .var ((Var.succ z).inr Θ)

/-- Single substitution `[x := u] : (Θ, Ψ) → (Θ, x : s, Ψ)` for `Θ, Ψ ⊢ u : s`. -/
def singleHom {Θ Ψ : Ctx S} {s : S.Srt} (u : Term S (Θ ++ Ψ) s) :
    CtxHom (Θ ++ Ψ) (Θ ++ s :: Ψ) := fun _ x =>
  match Var.split Θ x with
  | .inl y => .var (y.inl Ψ)
  | .inr z =>
    match z with
    | .zero => u
    | .succ w => .var (w.inr Θ)

section Helpers

variable (R : ∀ ⦃Γ : Ctx S⦄ ⦃s : S.Srt⦄, Term S Γ s → Term S Γ s → Prop)

theorem zero_heq' {α : Type u} {Γ₁ Γ₂ : List α} (e : Γ₁ = Γ₂) {t : α} :
    HEq (Var.zero : Var (t :: Γ₁) t) (Var.zero : Var (t :: Γ₂) t) := by
  subst e; rfl

theorem succ_heq' {α : Type u} {Γ₁ Γ₂ : List α} (e : Γ₁ = Γ₂) {t s : α} {y₁ : Var Γ₁ s}
    {y₂ : Var Γ₂ s} (hy : HEq y₁ y₂) :
    HEq (Var.succ y₁ : Var (t :: Γ₁) s) (Var.succ y₂ : Var (t :: Γ₂) s) := by
  subst e; rw [eq_of_heq hy]

theorem inl_nil_heq {α : Type u} : ∀ {Γ : List α} {s : α} (y : Var Γ s), HEq (y.inl []) y
  | _, _, .zero => zero_heq' (List.append_nil _)
  | _, _, .succ y => succ_heq' (List.append_nil _) (inl_nil_heq y)

/-- Transport of a relation along a context equality, with the cast given by a substitution. -/
theorem R_transport {Γ₁ Γ₂ : Ctx S} (h : Γ₁ = Γ₂) (φ : CtxHom Γ₁ Γ₂)
    (hφ : ∀ ⦃s : S.Srt⦄ (y : Var Γ₂ s), ∃ z : Var Γ₁ s, φ y = .var z ∧ HEq z y)
    {s : S.Srt} (u u' : Term S Γ₁ s) (v v' : Term S Γ₂ s) (hu : u = v.subst φ)
    (hu' : u' = v'.subst φ) (hR : R u u') : R v v' := by
  subst h
  have : φ = CtxHom.id _ := by
    funext s y
    obtain ⟨z, hz, hh⟩ := hφ y
    rw [hz, eq_of_heq hh]; rfl
  rw [this, Term.subst_id] at hu hu'
  rw [hu, hu'] at hR
  exact hR

/-- Renaming `Γ → Γ ++ Θ'` as a substitution out of `Γ ++ Θ'`. -/
def inlHom (Γ Θ' : Ctx S) : CtxHom (Γ ++ Θ') Γ := fun _ y => .var (y.inl Θ')

/-- Renaming `Θ → Γ ++ Θ` as a substitution out of `Γ ++ Θ`. -/
def inrHom (Γ Θ : Ctx S) : CtxHom (Γ ++ Θ) Θ := fun _ y => .var (y.inr Γ)

/-- Tail of a substitution. -/
def tailHom {Γ : Ctx S} {s0 : S.Srt} {Θ : Ctx S} (σ : CtxHom Γ (s0 :: Θ)) : CtxHom Γ Θ :=
  fun _ w => σ w.succ

/-- Gluing: `Γ ++ []`-valued substitution from `σ : Γ → Θ`. -/
def nu (Γ Θ : Ctx S) (σ : CtxHom Γ Θ) : CtxHom (Γ ++ []) (Γ ++ Θ) := fun _ x =>
  match Var.split Γ x with
  | .inl y => .var (y.inl [])
  | .inr z => (σ z).subst (inlHom Γ [])

theorem nu_inl (Γ Θ : Ctx S) (σ : CtxHom Γ Θ) {s : S.Srt} (y : Var Γ s) :
    nu Γ Θ σ (y.inl Θ) = .var (y.inl []) := by
  simp only [nu, Var.split_inl]

theorem nu_inr (Γ Θ : Ctx S) (σ : CtxHom Γ Θ) {s : S.Srt} (z : Var Θ s) :
    nu Γ Θ σ (z.inr Γ) = (σ z).subst (inlHom Γ []) := by
  simp only [nu, Var.split_inr]

theorem nu_nil (Γ : Ctx S) (σ : CtxHom Γ []) : nu Γ [] σ = CtxHom.id (Γ ++ []) := by
  funext s x
  refine Var.append_induction (P := fun x => nu Γ [] σ x = Term.var x) ?_ ?_ x
  · intro y; exact nu_inl Γ [] σ y
  · intro z; exact nomatch z

theorem step1 (h3a : ∀ (Θ Ψ : Ctx S) (s s' : S.Srt) (t t' : Term S (Θ ++ Ψ) s'),
      R t t' → R (t.subst (weakHom Θ Ψ s)) (t'.subst (weakHom Θ Ψ s))) :
    ∀ (Γ Θ : Ctx S) {s : S.Srt} (t t' : Term S Θ s), R t t' →
      R (t.subst (inrHom Γ Θ))
        (t'.subst (inrHom Γ Θ))
  | [], Θ, s, t, t', h => by
    show R (t.subst (CtxHom.id Θ)) (t'.subst (CtxHom.id Θ))
    rw [Term.subst_id, Term.subst_id]; exact h
  | g :: Γ, Θ, s, t, t', h => by
    have h1 := h3a [] (Γ ++ Θ) g s _ _ (step1 h3a Γ Θ t t' h)
    have e : ∀ v : Term S Θ s, (v.subst (inrHom Γ Θ)).subst
        (weakHom [] (Γ ++ Θ) g) = v.subst (inrHom (g :: Γ) Θ) := by
      intro v
      rw [Term.subst_subst]
      rfl
    rw [e, e] at h1
    exact h1

theorem strip (h3b : ∀ (Θ Ψ : Ctx S) (s s' : S.Srt) (u : Term S (Θ ++ Ψ) s)
      (t t' : Term S (Θ ++ s :: Ψ) s'),
        R t t' → R (t.subst (singleHom u)) (t'.subst (singleHom u))) :
    ∀ (Θ Γ : Ctx S) (σ : CtxHom Γ Θ) {s : S.Srt} (t t' : Term S (Γ ++ Θ) s), R t t' →
      R (t.subst (nu Γ Θ σ)) (t'.subst (nu Γ Θ σ))
  | [], Γ, σ, s, t, t', h => by
    rw [nu_nil, Term.subst_id, Term.subst_id]; exact h
  | s0 :: Θ, Γ, σ, s, t, t', h => by
    let u : Term S (Γ ++ Θ) s0 := (σ .zero).subst (inlHom Γ Θ)
    have h1 := h3b Γ Θ s0 s u t t' h
    have h2 := strip h3b Θ Γ (tailHom σ) _ _ h1
    have e : ∀ v : Term S (Γ ++ s0 :: Θ) s,
        (v.subst (singleHom u)).subst (nu Γ Θ (tailHom σ)) =
          v.subst (nu Γ (s0 :: Θ) σ) := by
      intro v
      rw [Term.subst_subst]
      congr 1
      funext s' x
      refine Var.append_induction
        (P := fun x => ((singleHom u) x).subst (nu Γ Θ (tailHom σ)) =
          nu Γ (s0 :: Θ) σ x) ?_ ?_ x
      · intro y
        have : singleHom u (y.inl (s0 :: Θ)) = Term.var (y.inl Θ) := by
          simp only [singleHom, Var.split_inl]
        rw [this, Term.subst_var, nu_inl, nu_inl]
      · intro z
        cases z with
        | zero =>
          have : singleHom u (Var.zero.inr Γ) = u := by
            simp only [singleHom, Var.split_inr]
          rw [this, nu_inr]
          show Term.subst ((σ .zero).subst _) _ = _
          rw [Term.subst_subst]
          congr 1
          funext s'' y
          show (nu Γ Θ _ (y.inl Θ)) = _
          rw [nu_inl]
          rfl
        | succ w =>
          have : singleHom u ((Var.succ w).inr Γ) = Term.var (w.inr Γ) := by
            simp only [singleHom, Var.split_inr]
          rw [this, Term.subst_var, nu_inr]
          exact (nu_inr Γ (s0 :: Θ) σ (Var.succ w)) ▸ rfl
    rw [e, e] at h2
    exact h2

end Helpers

/-- Paper Remark 4.17: a relation on terms is closed under substitution along all context
morphisms iff it is closed under weakening (3a) and single substitution (3b). -/
theorem subst_closed_iff (R : ∀ ⦃Γ : Ctx S⦄ ⦃s : S.Srt⦄, Term S Γ s → Term S Γ s → Prop) :
    (∀ (Γ Θ : Ctx S) (s : S.Srt) (σ : CtxHom Γ Θ) (t t' : Term S Θ s),
        R t t' → R (t.subst σ) (t'.subst σ)) ↔
      ((∀ (Θ Ψ : Ctx S) (s s' : S.Srt) (t t' : Term S (Θ ++ Ψ) s'),
          R t t' → R (t.subst (weakHom Θ Ψ s)) (t'.subst (weakHom Θ Ψ s))) ∧
        (∀ (Θ Ψ : Ctx S) (s s' : S.Srt) (u : Term S (Θ ++ Ψ) s) (t t' : Term S (Θ ++ s :: Ψ) s'),
          R t t' → R (t.subst (singleHom u)) (t'.subst (singleHom u)))) := by
  -- hint: (→) is immediate. (←): given `σ : Γ → Θ`, first prepend the variables of `Γ` to `t`
  -- (3a with `Θ := []`, induction on `Γ`), giving a term in `Γ ++ Θ`; then remove the variables
  -- of `Θ` one at a time (3b with prefix `Γ`, `u :=` the weakened `σ x`), induction on `Θ`.
  -- Show the composite substitution agrees with `σ` variablewise; `Term.subst_subst` + `funext`.
  constructor
  · intro h
    exact ⟨fun Θ Ψ s s' t t' hR => h _ _ _ _ t t' hR, fun Θ Ψ s s' u t t' hR => h _ _ _ _ t t' hR⟩
  · rintro ⟨h3a, h3b⟩ Γ Θ s σ t t' hR
    have s1 := step1 R h3a Γ Θ t t' hR
    have s2 := strip R h3b Θ Γ σ _ _ s1
    have e : ∀ v : Term S Θ s,
        (v.subst (inrHom Γ Θ)).subst (nu Γ Θ σ) =
          (v.subst σ).subst (inlHom Γ []) := by
      intro v
      rw [Term.subst_subst, Term.subst_subst]
      congr 1
      funext s' y
      show nu Γ Θ σ (y.inr Γ) = _
      rw [nu_inr]
      rfl
    rw [e, e] at s2
    exact R_transport R (List.append_nil Γ) _ (fun _ y => ⟨y.inl [], rfl, inl_nil_heq y⟩) _ _ _ _
      rfl rfl s2

end AlgDB.Syntax
