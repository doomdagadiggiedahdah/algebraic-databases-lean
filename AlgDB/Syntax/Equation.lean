import AlgDB.Syntax.Term
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Equations, the congruence `≈_E`, and `Cxt_Σ/E` (paper Def 4.16, Def 4.18)

* `Equation S` : `Γ ⊢ t = t' : s` with `Γ` finite (Def 4.16).
* `Provable E` : `≈_E`, the smallest equivalence relation on terms containing `E` (1), closed
  under function symbols (2) and under substitution along context morphisms (3). As an
  inductive `Prop` it is "smallest" by construction.
* `homRel E` : `≈_E` lifted pointwise to context morphisms; `CxtE E := Cxt_Σ/E` is Mathlib's
  `CategoryTheory.Quotient` by it (Def 4.18).
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits

variable {S : Signature.{u}}

variable (S) in
/-- An equation `Γ ⊢ lhs = rhs : srt` over `Σ` (paper Def 4.16). -/
structure Equation where
  /-- the (finite) context -/
  ctx : Ctx S
  /-- the common sort -/
  srt : S.Srt
  /-- left-hand side -/
  lhs : Term S ctx srt
  /-- right-hand side -/
  rhs : Term S ctx srt

/-- `Γ ⊢ t ≈_E t' : s` (paper Def 4.16). -/
inductive Provable (E : Set (Equation S)) : {Γ : Ctx S} → {s : S.Srt} →
    Term S Γ s → Term S Γ s → Prop
  | refl {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : Provable E t t
  | symm {Γ : Ctx S} {s : S.Srt} {t t' : Term S Γ s} : Provable E t t' → Provable E t' t
  | trans {Γ : Ctx S} {s : S.Srt} {t t' t'' : Term S Γ s} :
      Provable E t t' → Provable E t' t'' → Provable E t t''
  /-- (1) the equations of `E` -/
  | ax (e : Equation S) (he : e ∈ E) : Provable E e.lhs e.rhs
  /-- (2) congruence for function symbols -/
  | congr {Γ : Ctx S} (f : S.Sym) {a b : CtxHom Γ (S.dom f)}
      (h : ∀ ⦃s : S.Srt⦄ (x : Var (S.dom f) s), Provable E (a x) (b x)) :
      Provable E (.app f a) (.app f b)
  /-- (3) closure under substitution along a context morphism `Γ → Θ` -/
  | subst {Γ Θ : Ctx S} {s : S.Srt} {t t' : Term S Θ s} (h : Provable E t t')
      (σ : CtxHom Γ Θ) : Provable E (t.subst σ) (t'.subst σ)

/-- Substituting provably equal morphisms into a term gives provably equal terms. -/
theorem Provable.subst_right {E : Set (Equation S)} {Γ Θ : Ctx S} {s : S.Srt}
    (t : Term S Θ s) {σ τ : CtxHom Γ Θ}
    (h : ∀ ⦃s : S.Srt⦄ (x : Var Θ s), Provable E (σ x) (τ x)) :
    Provable E (t.subst σ) (t.subst τ) := by
  induction t with
  | var x => rw [Term.subst_var, Term.subst_var]; exact h x
  | app f a ih => rw [Term.subst, Term.subst]; exact .congr f fun _ x => ih x

/-- `≈_E` on context morphisms: componentwise. -/
def homRel (E : Set (Equation S)) : HomRel (Cxt S) :=
  fun _ _ σ τ => ∀ ⦃s : S.Srt⦄ (x : Var _ s), Provable E (σ x) (τ x)

/-- `≈_E` is a congruence on `Cxt_Σ` ("well defined because `≈_E` is preserved under
substitution", paper Def 4.18). -/
instance homRel_congruence (E : Set (Equation S)) : Congruence (homRel E) where
  comp_left f _ _ h := fun _ z => Provable.subst (h z) f
  comp_right g h := fun _ z => Provable.subst_right (g z) h
  equivalence :=
    ⟨fun _ _ _ => .refl _, fun h _ x => .symm (h x), fun h h' _ x => .trans (h x) (h' x)⟩

/-- The algebraic theory `Cxt_Σ/E` (paper Def 4.18). -/
abbrev CxtE (E : Set (Equation S)) := CategoryTheory.Quotient (homRel E)

/-- `Cxt_Σ/E` has finite products (it is an algebraic theory, paper Def 4.18). -/
theorem CxtE.hasFiniteProducts (E : Set (Equation S)) : HasFiniteProducts (CxtE E) := by
  let Q := Quotient.functor (homRel E)
  have hQ : ∀ {X Y : Cxt S} (f f' : X ⟶ Y), Q.map f = Q.map f' ↔ homRel E f f' :=
    fun f f' => Quotient.functor_map_eq_iff _ f f'
  -- binary products: `Q` of the concatenation fan
  have : ∀ {X Y : CxtE E}, HasLimit (pair X Y) := fun {X Y} => by
    let Γ := X.as; let Δ := Y.as
    refine HasLimit.mk ⟨BinaryFan.mk (P := Q.obj ⟨Γ.ctx ++ Δ.ctx⟩) (Q.map (Cxt.fst Γ Δ))
      (Q.map (Cxt.snd Γ Δ)), BinaryFan.IsLimit.mk _
      (fun f g => Q.map (Cxt.lift (Quot.out f) (Quot.out g))) ?_ ?_ ?_⟩
    · intro W f g
      show Q.map _ ≫ Q.map _ = f
      rw [← Q.map_comp, Cxt.lift_fst]; exact Quot.out_eq f
    · intro W f g
      show Q.map _ ≫ Q.map _ = g
      rw [← Q.map_comp, Cxt.lift_snd]; exact Quot.out_eq g
    · intro W f g m h₁ h₂
      obtain ⟨m, rfl⟩ : ∃ m₀, Q.map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
      have k₁ : Q.map (m ≫ Cxt.fst Γ Δ) = Q.map (Cxt.lift (Quot.out f) (Quot.out g) ≫
          Cxt.fst Γ Δ) := by
        rw [Cxt.lift_fst, Q.map_comp]; exact h₁.trans (Quot.out_eq f).symm
      have k₂ : Q.map (m ≫ Cxt.snd Γ Δ) = Q.map (Cxt.lift (Quot.out f) (Quot.out g) ≫
          Cxt.snd Γ Δ) := by
        rw [Cxt.lift_snd, Q.map_comp]; exact h₂.trans (Quot.out_eq g).symm
      exact (hQ _ _).2 (Cxt.ext_append _ _ _ ((hQ _ _).1 k₁) ((hQ _ _).1 k₂))
  have := hasBinaryProducts_of_hasLimit_pair (CxtE E)
  -- terminal object: `Q` of the empty context
  have : HasTerminal (CxtE E) :=
    (IsTerminal.ofUniqueHom (X := Q.obj ⟨[]⟩) (fun W => Q.map (Cxt.toNil W.as))
      fun W m => by
        obtain ⟨m, rfl⟩ : ∃ m₀, Q.map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
        rw [Cxt.toNil_unique m (Cxt.toNil W.as)]).hasTerminal
  exact hasFiniteProducts_of_has_binary_and_terminal

end AlgDB.Syntax
