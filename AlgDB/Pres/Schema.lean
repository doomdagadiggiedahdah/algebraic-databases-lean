import AlgDB.Pres.Algebra
import AlgDB.Paper.D4_46
import AlgDB.Defs.Instance

/-!
# [PRES] schema presentations (Def 5.6, Remark 6.7)

Paper, Definition 5.6, l.2549-2563 (paraphrased; `ref/paper.txt`). A schema signature Ξ = (G_Ξ, Υ_Ξ) is a
graph G_Ξ with a profunctor signature Υ_Ξ from G_Ξ to the signature of Type. A schema presentation (Ξ, E_Ξ) adds
equations E_Ξ = (E_e, E_o): E_e are unary equations over G_Ξ, presenting the entity category S_e, and E_o are
profunctor equations over Υ_Ξ, presenting an algebraic profunctor S_e ⇸ Type. Ξ̃ denotes the associated algebraic
signature, where Type ≅ Cxt_Σ/E_Σ.

So a schema presentation is a category presentation `(G, E_e)` (D4.41, `CatPresentationSyn`)
with profunctor data `(Υ, E_o)` on it (D4.46, `ProfPresentation`); the presented schema has
entity category `Fr(G)/E_e` and observables `κ[Υ]/E_o` (D4.46, `ProfPresentation.prof`).

* `SchemaPres S` ; `SchemaPres.schema ES : Schema (Cxt_Σ/E_Σ)`.
* `SchemaPres.collageIncl : Ŝ ⥤ Cxt_Ξ̃/Etot` (Remark 6.7), `Etot = E_e ∪ E_Σ ∪ E_o`.
* (b) `obs_equiv` : observables on `A` of type `τ` are `≈_Etot`-classes of terms
  `(x : A) ⊢ t : τ`; `ent_hom_equiv` : arrows `A → B` are `≈_{E_e}`-classes of paths;
  `collageIncl_fullyFaithful` (conservativity); Remark 6.7 (`S-Inst ≃ Cxt_Ξ̃/Etot-Alg`) is `R6_7_paper_closed` in R6_7_close.lean.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

/-- A schema presentation `(Ξ, E_e, E_o)` over the signature `Σ` of the typeside (Def 5.6). -/
structure SchemaPres (S : Signature.{u}) where
  /-- `(G_Ξ, E_e)` : the entity category presentation -/
  cat : CatPresentationSyn.{u}
  /-- `(Υ_Ξ, E_o)` : the observables presentation -/
  prof : ProfPresentation cat S

/-! ### No terms of an entity sort in a type-only context -/

theorem var_map_inr {G S : Type u} : ∀ (Γ : List S) {s : G ⊕ S},
    Var (Γ.map (Sum.inr : S → G ⊕ S)) s → ∃ τ, s = .inr τ
  | [], _, x => nomatch x
  | _ :: _, _, .zero => ⟨_, rfl⟩
  | _ :: Γ, _, .succ x => var_map_inr Γ x

theorem Term.sort_inr {G : Type u} [Quiver.{u} G] {S : Signature.{u}} (Q : ProfSig G S)
    {Γ : Ctx Q.tilde} (hΓ : ∀ ⦃s⦄, Var Γ s → ∃ τ, s = .inr τ) :
    ∀ {s} (t : Term Q.tilde Γ s), ∃ τ, s = .inr τ
  | _, .var x => hΓ x
  | _, .app (Sum.inl e) us => by
      obtain ⟨τ, h⟩ := Term.sort_inr Q hΓ (us (Var.zero : Var [Sum.inl e.1] (Sum.inl e.1)))
      exact absurd h (by simp)
  | _, .app (Sum.inr (Sum.inl att)) us => ⟨_, rfl⟩
  | _, .app (Sum.inr (Sum.inr f)) us => ⟨_, rfl⟩

namespace SchemaPres

variable {S : Signature.{u}} (ES : Set (Equation S)) (P : SchemaPres S)

/-- The entities `(G_Ξ)₀`. -/
abbrev V : Type u := P.cat.V

/-- The signature `Ξ̃` (Def 5.6, Def 4.45). -/
abbrev sig : Signature.{u} := P.prof.sig.tilde

/-- All equations of the presented schema over `Ξ̃`: `E_e ∪ E_Σ ∪ E_o` (D4.46). -/
abbrev Etot : Set (Equation P.sig) := P.prof.fullEqns ES

/-- The entity category `S_e = Fr(G_Ξ)/E_e` (Def 4.41). -/
abbrev Ent : Type u := P.cat.Presented

/-- `Type = Cxt_Σ/E_Σ ⥤ Cxt_Ξ̃/Etot`. -/
abbrev ιTy : CxtE ES ⥤ CxtE (P.Etot ES) := P.prof.sigIncl ES

/-- Entities into the theory: `A ↦ (x : A)`. -/
def entIncl : P.Ent ⥤ CxtE (P.Etot ES) := ObjectProperty.ι _ ⋙ P.prof.graphIncl ES

/-- The presented schema `Fr(Ξ)/E_Ξ` over `Type = Cxt_Σ/E_Σ` (Def 5.6). -/
def schema : Schema (CxtE ES) where
  E := P.Ent
  O := P.prof.prof ES
  alg := P.prof.prof_isAlgebraic ES

/-- The entity `A ∈ (G_Ξ)₀` as an object of `S_e`. -/
def entObj (a : P.V) : P.Ent := ⟨(Quotient.functor (homRel P.cat.eqns)).obj ⟨[a]⟩, ⟨a, rfl⟩⟩

/-- The collage object of a sort of `Ξ̃`. -/
def sortObj : P.sig.Srt → (P.schema ES).Collage
  | .inl a => .ent (P.entObj a)
  | .inr τ => .ty ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)

/-- The collage into the theory, on objects. -/
def collageObj : (P.schema ES).Collage → CxtE (P.Etot ES)
  | .ent c => (P.entIncl ES).obj c
  | .ty t => (P.ιTy ES).obj t

/-- The collage into the theory, on morphisms. -/
def collageMap : {X Y : (P.schema ES).Collage} → (X ⟶ Y) →
    (P.collageObj ES X ⟶ P.collageObj ES Y)
  | .ent _, .ent _, f => (P.entIncl ES).map f
  | .ent _, .ty _, o => o
  | .ty _, .ty _, g => (P.ιTy ES).map g
  | .ty _, .ent _, f => PEmpty.elim f

theorem collageMap_id (X : (P.schema ES).Collage) :
    P.collageMap ES (𝟙 X) = 𝟙 (P.collageObj ES X) := by
  cases X with
  | ent c => exact (P.entIncl ES).map_id c
  | ty t => exact (P.ιTy ES).map_id t

theorem collageMap_comp {X Y Z : (P.schema ES).Collage} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.collageMap ES (f ≫ g) = P.collageMap ES f ≫ P.collageMap ES g := by
  cases X with
  | ent a =>
    cases Y with
    | ent b =>
      cases Z with
      | ent c => exact (P.entIncl ES).map_comp f g
      | ty t => rfl
    | ty s =>
      cases Z with
      | ent c => exact PEmpty.elim g
      | ty t => rfl
  | ty s =>
    cases Y with
    | ent b => exact PEmpty.elim f
    | ty s' =>
      cases Z with
      | ent c => exact PEmpty.elim g
      | ty t => exact (P.ιTy ES).map_comp f g

/-- The collage `Ŝ` into `Cxt_Ξ̃/Etot` (Remark 6.7). -/
def collageIncl : (P.schema ES).Collage ⥤ CxtE (P.Etot ES) where
  obj := P.collageObj ES
  map := P.collageMap ES
  map_id := P.collageMap_id ES
  map_comp := P.collageMap_comp ES

/-- (b) Observables on `A` of type `τ` are `≈_Etot`-classes of terms `(x : A) ⊢ t : τ`. -/
theorem obs_equiv (a : P.V) (τ : S.Srt) :
    Nonempty (((P.schema ES).O.obj (op (P.entObj a))).obj
        ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) ≃
      Quot (fun t t' : Term P.sig [.inl a] (.inr τ) => Provable (P.Etot ES) t t')) :=
  freeAlg_sort_equiv (P.Etot ES) [.inl a] (.inr τ)

/-- (b) Arrows of the entity category are `≈_{E_e}`-classes of paths `(x : A) ⊢ p : B`. -/
theorem ent_hom_equiv (a b : P.V) :
    Nonempty ((P.entObj a ⟶ P.entObj b) ≃
      Quot (fun t t' : Term (Signature.ofQuiver P.V) [a] b => Provable P.cat.eqns t t')) := by
  obtain ⟨e⟩ := freeAlg_sort_equiv P.cat.eqns [a] b
  rw [freeAlg_obj] at e
  exact ⟨(ObjectProperty.fullyFaithfulι _).homEquiv.trans e⟩

theorem ty_ent_isEmpty (t : CxtE ES) (c : P.Ent) :
    IsEmpty ((P.ιTy ES).obj t ⟶ (P.entIncl ES).obj c) := by
  obtain ⟨⟨⟨Θ⟩⟩, a, ha⟩ := c
  obtain ⟨⟨Γ⟩⟩ := t
  change Θ = [a] at ha
  subst ha
  refine ⟨fun f => ?_⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : (⟨Γ.map Sum.inr⟩ : Cxt P.sig) ⟶ ⟨[Sum.inl a]⟩,
      (Quotient.functor (homRel (P.Etot ES))).map σ = f := ⟨Quot.out f, Quot.out_eq f⟩
  exact absurd (Term.sort_inr P.prof.sig (fun _ x => var_map_inr Γ x) (σ (Var.zero : Var [Sum.inl a] (Sum.inl a)))) (by simp)

/-- (b) Conservativity: the collage `Ŝ` is a full subcategory of `Cxt_Ξ̃/Etot`. -/
theorem collageIncl_fullyFaithful : Nonempty (P.collageIncl ES).FullyFaithful := by
  obtain ⟨⟨hnf, hnF⟩, ⟨hsf, hsF⟩⟩ := P.prof.collage_full_paper ES
  have hF : (P.collageIncl ES).Faithful := ⟨by
    rintro (a | s) (b | t) f g h
    · exact hnF.map_injective h
    · exact h
    · exact PEmpty.elim f
    · exact hsF.map_injective h⟩
  have hf : (P.collageIncl ES).Full := ⟨by
    rintro (a | s) (b | t) f
    · obtain ⟨g, hg⟩ := hnf.map_surjective f
      exact ⟨g, hg⟩
    · exact ⟨f, rfl⟩
    · exact ((SchemaPres.ty_ent_isEmpty ES P s b).false f).elim
    · obtain ⟨g, hg⟩ := hsf.map_surjective f
      exact ⟨g, hg⟩⟩
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

end SchemaPres

end AlgDB.Syntax
