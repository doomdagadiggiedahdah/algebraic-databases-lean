import AlgDB.Paper.D4_20_paper

/-!
# Definition 4.18 (presentations)

Paper, Def 4.18, paraphrased: for an algebraic signature Σ and a set E of equations over Σ, the algebraic theory Cxt_Σ/E is the quotient of Cxt_Σ by the equivalence relation ≈_E. A pair (Σ, E) is a presentation of an algebraic theory 𝒯 when 𝒯 is isomorphic to Cxt_Σ/E, and a finite presentation when both Σ and E are finite.
(`ref/paper.txt`, l.2070-2078)

Encoding: the quotient theory is `Pres.cxtTheory P` (D4.20, `CxtE` made a strict algebraic
theory); `(Σ,E)` is a `Pres` (= `APr` object). "Isomorphism" is an isomorphism in `ATh`
(`ATheory` category; `ATh_paper` is its full subcategory on strict theories, so isos agree),
as `Nonempty` since the paper only asserts existence. Not an equivalence of categories.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

/-- Paper l.2074-2075: `(Σ, E)` is a presentation of `𝒯` if there is an isomorphism
`𝒯 ≅ Cxt_Σ/E` in `ATh`. -/
def IsPresentationOf (P : APr.{u}) (𝒯 : StrictATheory.{u}) : Prop :=
  Nonempty (𝒯.toATheory ≅ (Pres.cxtTheory P).toATheory)

/-- Paper l.2076: a finite presentation: both `Σ` (sorts and function symbols) and `E` are
finite. -/
structure IsFinitePresentation (P : APr.{u}) : Prop where
  finite_srt : Finite P.sig.Srt
  finite_sym : Finite P.sig.Sym
  finite_eqns : P.eqns.Finite

/-- Paper l.2075-2076: `(Σ,E)` is a finite presentation of `𝒯`. -/
def IsFinitePresentationOf (P : APr.{u}) (𝒯 : StrictATheory.{u}) : Prop :=
  IsPresentationOf P 𝒯 ∧ IsFinitePresentation P

/-- Every presentation presents its own `Cxt_Σ/E`. -/
theorem isPresentationOf_cxtTheory (P : APr.{u}) : IsPresentationOf P (Pres.cxtTheory P) :=
  ⟨Iso.refl _⟩

/-- The empty presentation (no sorts, no symbols, no equations). -/
def D4_18_emptyPres : APr.{0} where
  sig := { Srt := PEmpty, Sym := PEmpty, dom := fun s => s.elim, cod := fun s => s.elim }
  eqns := ∅

/-- Non-vacuity (finite): the empty presentation is a finite presentation of its own theory. -/
theorem D4_18_finite_instance :
    IsFinitePresentationOf D4_18_emptyPres (Pres.cxtTheory D4_18_emptyPres) :=
  ⟨isPresentationOf_cxtTheory _, ⟨inferInstanceAs (Finite PEmpty),
    inferInstanceAs (Finite PEmpty), by show (∅ : Set _).Finite; exact Set.toFinite _⟩⟩

/-- One sort, countably many constants, no equations. -/
def D4_18_natPres : APr.{0} where
  sig := { Srt := Unit, Sym := ℕ, dom := fun _ => [], cod := fun _ => () }
  eqns := ∅

/-- Non-vacuity (not finite): a presentation of its own theory that is not finite. -/
theorem D4_18_infinite_instance :
    IsPresentationOf D4_18_natPres (Pres.cxtTheory D4_18_natPres) ∧
      ¬ IsFinitePresentation D4_18_natPres :=
  ⟨isPresentationOf_cxtTheory _, fun h => by
    have h2 : Finite ℕ := h.finite_sym
    exact not_finite ℕ⟩

end AlgDB.Syntax
