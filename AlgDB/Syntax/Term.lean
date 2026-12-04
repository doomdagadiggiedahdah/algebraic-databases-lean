import AlgDB.Syntax.Signature
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Contexts, terms, substitution, and the category `Cxt_Σ` (paper Def 4.6–4.13, Remark 4.14)

* **Contexts (Def 4.6).** A finite context is a list of sorts, `Ctx S := List S.Srt`;
  concatenation is `List.append`. Variables are de Bruijn positions: `Var Γ s` is a position in
  `Γ` holding the sort `s` (paper's `(x : s) ∈ Γ`). Variable names are dropped, so the paper's
  "rename to avoid clashes" is automatic. Only finite contexts are defined here (the paper's
  infinite-context extension is not needed for the `[SYN]` rows).
* **Terms (Def 4.8).** `Term S Γ s` is `Γ ⊢ t : s`: a variable, or `f(t₁, …, tₙ)`, where the
  arguments are given as a function on the positions of `dom f` (one term per input sort).
* **Context morphisms (Def 4.11).** `CtxHom Γ Θ`: one term `Γ ⊢ tᵢ : sᵢ` per variable of `Θ`.
* **Substitution (Def 4.10).** Only simultaneous substitution `t[x⃗ ≔ u⃗]` along a context
  morphism is defined; single-variable substitution is the special case of a morphism that is a
  variable everywhere else.
* **`Cxt_Σ` (Def 4.13).** Objects are finite contexts, `Γ ⟶ Θ` is `CtxHom Γ Θ`, composition is
  substitution: `σ ≫ τ = [yᵢ ≔ τᵢ[x⃗ ≔ σ]]` (paper's `τ ∘ σ`).
* **Finite products (Remark 4.14).** The product of `Γ` and `Δ` is `Γ ++ Δ` with the two
  renaming projections; the empty context is terminal.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits

/-- A variable of sort `s` in a context `Γ`: a position of `Γ` holding `s`. -/
inductive Var {α : Type u} : List α → α → Type u
  /-- the first variable -/
  | zero {s : α} {Γ : List α} : Var (s :: Γ) s
  /-- a later variable -/
  | succ {s t : α} {Γ : List α} : Var Γ s → Var (t :: Γ) s

namespace Var

variable {α : Type u} {s : α}

/-- A variable of `Γ` as a variable of `Γ ++ Δ`. -/
def inl : {Γ : List α} → (Δ : List α) → Var Γ s → Var (Γ ++ Δ) s
  | _, _, .zero => .zero
  | _, Δ, .succ x => .succ (inl Δ x)

/-- A variable of `Δ` as a variable of `Γ ++ Δ`. -/
def inr : (Γ : List α) → {Δ : List α} → Var Δ s → Var (Γ ++ Δ) s
  | [], _, x => x
  | _ :: Γ, _, x => .succ (inr Γ x)

/-- Split a variable of `Γ ++ Δ` into a variable of `Γ` or of `Δ`. -/
def split : (Γ : List α) → {Δ : List α} → Var (Γ ++ Δ) s → Var Γ s ⊕ Var Δ s
  | [], _, x => .inr x
  | _ :: _, _, .zero => .inl .zero
  | _ :: Γ, _, .succ x => (split Γ x).map .succ id

theorem split_inl {Γ : List α} (Δ : List α) (x : Var Γ s) : split Γ (inl Δ x) = .inl x := by
  induction x with
  | zero => rfl
  | succ x ih => simp [inl, split, ih]

theorem split_inr (Γ : List α) {Δ : List α} (y : Var Δ s) : split Γ (inr Γ y) = .inr y := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih => simp [inr, split, ih]

/-- Every variable of `Γ ++ Δ` comes from `Γ` or from `Δ`. -/
theorem append_induction {Γ Δ : List α} {P : Var (Γ ++ Δ) s → Prop}
    (hl : ∀ y, P (inl Δ y)) (hr : ∀ y, P (inr Γ y)) (x : Var (Γ ++ Δ) s) : P x := by
  induction Γ with
  | nil => exact hr x
  | cons t Γ ih =>
    cases x with
    | zero => exact hl .zero
    | succ x => exact ih (P := fun x => P (.succ x)) (fun y => hl (.succ y)) (fun y => hr y) x

end Var

variable {S : Signature.{u}}

variable (S) in
/-- A finite context over `Σ` (paper Def 4.6), as the list of its sorts. -/
abbrev Ctx := List S.Srt

variable (S) in
/-- Terms in context `Γ ⊢ t : s` (paper Def 4.8). -/
inductive Term (Γ : Ctx S) : S.Srt → Type u
  /-- `(x : s) ∈ Γ ⟹ Γ ⊢ x : s` -/
  | var {s : S.Srt} (x : Var Γ s) : Term Γ s
  /-- `f : (s₁, …, sₙ) → s'` and `Γ ⊢ tᵢ : sᵢ` `⟹ Γ ⊢ f(t₁, …, tₙ) : s'` -/
  | app (f : S.Sym) (args : ∀ ⦃s : S.Srt⦄, Var (S.dom f) s → Term Γ s) : Term Γ (S.cod f)

variable (S) in
/-- Ground terms `∅ ⊢ t : s` (paper Def 4.8). -/
abbrev GroundTerm (s : S.Srt) := Term S [] s

/-- A context morphism `[x⃗ ≔ t⃗] : Γ → Θ` (paper Def 4.11): a term `Γ ⊢ tᵢ : sᵢ` for each
variable `xᵢ : sᵢ` of `Θ`. -/
def CtxHom (Γ Θ : Ctx S) : Type u := ∀ ⦃s : S.Srt⦄, Var Θ s → Term S Γ s

/-- Simultaneous substitution `Γ ⊢ t[x⃗ ≔ σ] : s` for `Θ ⊢ t : s` and `σ : Γ → Θ`
(paper Def 4.10). -/
def Term.subst {Γ Θ : Ctx S} {s : S.Srt} (t : Term S Θ s) (σ : CtxHom Γ Θ) : Term S Γ s :=
  match t with
  | .var x => σ x
  | .app f a => .app f (fun _ x => (a x).subst σ)

namespace CtxHom

/-- The identity context morphism `[x⃗ ≔ x⃗] : Γ → Γ`. -/
def id (Γ : Ctx S) : CtxHom Γ Γ := fun _ x => .var x

/-- Composition by substitution (paper Def 4.11): for `σ : Γ → Θ`, `τ : Θ → Ψ`,
`σ.comp τ = [yᵢ ≔ τᵢ[x⃗ ≔ σ]] : Γ → Ψ` (the paper's `τ ∘ σ`). -/
def comp {Γ Θ Ψ : Ctx S} (σ : CtxHom Γ Θ) (τ : CtxHom Θ Ψ) : CtxHom Γ Ψ :=
  fun _ y => (τ y).subst σ

end CtxHom

@[simp] theorem Term.subst_var {Γ Θ : Ctx S} {s : S.Srt} (x : Var Θ s) (σ : CtxHom Γ Θ) :
    (Term.var x).subst σ = σ x := by
  rw [Term.subst]

/-- Substitution is unital: `t[x⃗ ≔ x⃗] = t`. -/
theorem Term.subst_id {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : t.subst (CtxHom.id Γ) = t := by
  induction t with
  | var x => rfl
  | app f a ih =>
    rw [Term.subst]; congr 1; funext s x; exact ih x

/-- Substitution is associative: `t[y⃗ ≔ τ][x⃗ ≔ σ] = t[y⃗ ≔ τ[x⃗ ≔ σ]]`. -/
theorem Term.subst_subst {Γ Θ Ψ : Ctx S} {s : S.Srt} (t : Term S Ψ s) (τ : CtxHom Θ Ψ)
    (σ : CtxHom Γ Θ) : (t.subst τ).subst σ = t.subst (σ.comp τ) := by
  induction t with
  | var x => rfl
  | app f a ih =>
    rw [Term.subst, Term.subst, Term.subst]; congr 1; funext s x; exact ih x

variable (S) in
/-- Objects of `Cxt_Σ`: finite contexts (a wrapper, so `List` gets no category instance). -/
structure Cxt where
  /-- the underlying context -/
  ctx : Ctx S

/-- The category `Cxt_Σ` of finite contexts and context morphisms (paper Def 4.13). -/
instance Cxt.category : SmallCategory (Cxt S) where
  Hom Γ Θ := CtxHom Γ.ctx Θ.ctx
  id Γ := CtxHom.id Γ.ctx
  comp σ τ := CtxHom.comp σ τ
  id_comp τ := funext fun _ => funext fun y => Term.subst_id (τ y)
  comp_id _ := rfl
  assoc ρ σ τ := funext fun _ => funext fun z => (Term.subst_subst (τ z) σ ρ).symm

namespace Cxt

/-- First projection `Γ, Δ → Γ`: `[xᵢ ≔ xᵢ]`. -/
def fst (Γ Δ : Cxt S) : (⟨Γ.ctx ++ Δ.ctx⟩ : Cxt S) ⟶ Γ := fun _ x => .var (x.inl Δ.ctx)

/-- Second projection `Γ, Δ → Δ`: `[yⱼ ≔ yⱼ]`. -/
def snd (Γ Δ : Cxt S) : (⟨Γ.ctx ++ Δ.ctx⟩ : Cxt S) ⟶ Δ := fun _ y => .var (y.inr Γ.ctx)

/-- The concatenation `Γ, Δ` with its two projections (paper Remark 4.14). -/
def concatFan (Γ Δ : Cxt S) : BinaryFan Γ Δ := BinaryFan.mk (fst Γ Δ) (snd Γ Δ)

theorem comp_fst_apply {W Γ Δ : Cxt S} (m : W ⟶ (⟨Γ.ctx ++ Δ.ctx⟩ : Cxt S)) {s : S.Srt}
    (y : Var Γ.ctx s) : (m ≫ fst Γ Δ) y = m (y.inl Δ.ctx) :=
  Term.subst_var (S := S) _ m

theorem comp_snd_apply {W Γ Δ : Cxt S} (m : W ⟶ (⟨Γ.ctx ++ Δ.ctx⟩ : Cxt S)) {s : S.Srt}
    (y : Var Δ.ctx s) : (m ≫ snd Γ Δ) y = m (y.inr Γ.ctx) :=
  Term.subst_var (S := S) _ m

/-- Pairing `⟨f, g⟩ : W → Γ, Δ`. -/
def lift {W Γ Δ : Cxt S} (f : W ⟶ Γ) (g : W ⟶ Δ) : W ⟶ (⟨Γ.ctx ++ Δ.ctx⟩ : Cxt S) :=
  fun _ x => Sum.elim (fun y => f y) (fun y => g y) (Var.split Γ.ctx x)

theorem lift_fst {W Γ Δ : Cxt S} (f : W ⟶ Γ) (g : W ⟶ Δ) : lift f g ≫ fst Γ Δ = f :=
  funext fun _ => funext fun y => by
    rw [comp_fst_apply]
    show Sum.elim _ _ (Var.split Γ.ctx (y.inl Δ.ctx)) = f y
    rw [Var.split_inl]; rfl

theorem lift_snd {W Γ Δ : Cxt S} (f : W ⟶ Γ) (g : W ⟶ Δ) : lift f g ≫ snd Γ Δ = g :=
  funext fun _ => funext fun y => by
    rw [comp_snd_apply]
    show Sum.elim _ _ (Var.split Γ.ctx (y.inr Γ.ctx)) = g y
    rw [Var.split_inr]; rfl

/-- Two morphisms into `Γ, Δ` agreeing after both projections agree up to a componentwise
relation `R` (used with `R = Eq` here and with `≈_E` for `Cxt_Σ/E`). -/
theorem ext_append {W Γ Δ : Cxt S} (R : ∀ ⦃s⦄, Term S W.ctx s → Term S W.ctx s → Prop)
    (m m' : W ⟶ (⟨Γ.ctx ++ Δ.ctx⟩ : Cxt S))
    (h₁ : ∀ ⦃s⦄ (y : Var Γ.ctx s), R ((m ≫ fst Γ Δ) y) ((m' ≫ fst Γ Δ) y))
    (h₂ : ∀ ⦃s⦄ (y : Var Δ.ctx s), R ((m ≫ snd Γ Δ) y) ((m' ≫ snd Γ Δ) y))
    ⦃s : S.Srt⦄ (x : Var (Γ.ctx ++ Δ.ctx) s) : R (m x) (m' x) :=
  Var.append_induction (P := fun x => R (m x) (m' x))
    (fun y => by have := h₁ y; rwa [comp_fst_apply, comp_fst_apply] at this)
    (fun y => by have := h₂ y; rwa [comp_snd_apply, comp_snd_apply] at this) x

/-- Concatenation is a binary product in `Cxt_Σ` (paper Remark 4.14). -/
def concatIsLimit (Γ Δ : Cxt S) : IsLimit (concatFan Γ Δ) :=
  BinaryFan.IsLimit.mk _ lift lift_fst lift_snd fun f g m h₁ h₂ =>
    funext fun _ => funext fun x =>
      ext_append (fun _ a b => a = b) m (lift f g)
        (fun _ y => by
          show (m ≫ fst Γ Δ) y = (lift f g ≫ fst Γ Δ) y
          rw [lift_fst]; exact congrFun (congrFun h₁ _) y)
        (fun _ y => by
          show (m ≫ snd Γ Δ) y = (lift f g ≫ snd Γ Δ) y
          rw [lift_snd]; exact congrFun (congrFun h₂ _) y) x

/-- The unique morphism into the empty context. -/
def toNil (W : Cxt S) : W ⟶ (⟨[]⟩ : Cxt S) := fun _ x => nomatch x

theorem toNil_unique {W : Cxt S} (m m' : W ⟶ (⟨[]⟩ : Cxt S)) : m = m' :=
  funext fun _ => funext fun x => nomatch x

/-- The empty context is terminal in `Cxt_Σ`. -/
def nilIsTerminal : IsTerminal (⟨[]⟩ : Cxt S) :=
  IsTerminal.ofUniqueHom toNil fun _ _ => toNil_unique _ _

/-- `Cxt_Σ` has finite products (paper Remark 4.14). -/
theorem hasFiniteProducts : HasFiniteProducts (Cxt S) := by
  have : ∀ {Γ Δ : Cxt S}, HasLimit (pair Γ Δ) := fun {Γ Δ} =>
    HasLimit.mk ⟨concatFan Γ Δ, concatIsLimit Γ Δ⟩
  have := hasBinaryProducts_of_hasLimit_pair (Cxt S)
  have := nilIsTerminal (S := S).hasTerminal
  exact hasFiniteProducts_of_has_binary_and_terminal

end Cxt

end AlgDB.Syntax
