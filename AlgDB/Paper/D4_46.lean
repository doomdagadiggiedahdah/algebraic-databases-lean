import AlgDB.Paper.D4_20
import AlgDB.Paper.D4_41
import AlgDB.Paper.D4_45
import AlgDB.Paper.D3_10
import AlgDB.Paper.D4_46_aux
import AlgDB.Pres.Basic

/-!
# Definition 4.46 (the algebraic profunctor `κ[Υ]/E_Υ` presented by profunctor data)

Paper, Def 4.46, paraphrased: let (G, E_G) be a category presentation, (Σ, E_Σ) an algebraic theory presentation, Υ a profunctor signature from G to Σ, and E_Υ a set of profunctor equations. Put E_Υ̃ = E_G ∪ E_Σ ∪ E_Υ. The algebraic profunctor κ[Υ]/E_Υ : Fr(G)/E_G ⇸ Cxt_Σ/E_Σ is defined as follows: for a node a ∈ G₀ and a context Γ ∈ Cxt_Σ, the set (κ[Υ]/E_Υ)(a, Γ) is the hom-set (Cxt_Υ̃/E_Υ̃)((x : a), Γ), i.e. the set of ≈_{E_G∪E_Σ∪E_Υ}-equivalence classes of context morphisms (x : a) → Γ over Υ̃; the functorial actions are given by substitution.
(`ref/paper.txt`, lines 2392-2403)

`Fr(G)/E_G` is the paper's version (`CatPresentationSyn.Presented`, D4.41: singleton contexts of
`Cxt_G/E_G`). Both sides map into `Cxt_Υ̃/E_Υ̃` along the inclusions of D4.45 (`CxtE.mapK`,
D4.20), and `κ[Υ]/E_Υ` is the hom-profunctor of `Cxt_Υ̃/E_Υ̃` restricted along them.
The paper (line 2404) adds that the collage of the profunctor κ[Υ]/E_Υ is evidently a full
subcategory of Cxt_Υ̃/E_Υ̃, i.e. both inclusions are fully faithful
(conservativity of the presentation over (G, E_G) and (Σ, E_Σ)). This is stated as
`collage_full_paper`; it is not obvious that it holds for arbitrary `E_Υ`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory CategoryTheory.Limits Opposite

/-- Profunctor presentation data `(Υ, E_Υ)` from `(G, E_G)` to `(Σ, E_Σ)` (paper Def 4.46). -/
structure ProfPresentation (PG : CatPresentationSyn.{u}) (S : Signature.{u}) where
  /-- the profunctor signature `Υ` -/
  sig : ProfSig PG.V S
  /-- the profunctor equations `E_Υ` -/
  eqns : Set (Equation sig.tilde)
  /-- `E_Υ` is a set of profunctor equations -/
  isProf : sig.IsProfEquations eqns

namespace ProfPresentation

variable {PG : CatPresentationSyn.{u}} {S : Signature.{u}} (ES : Set (Equation S))
  (P : ProfPresentation PG S)

/-- `E_Υ̃ = E_G ∪ E_Σ ∪ E_Υ`, with `E_G`, `E_Σ` included into `Υ̃`. -/
def fullEqns : Set (Equation P.sig.tilde) :=
  Equation.translateK (Signature.Hom.toKHom P.sig.inclGraph) '' PG.eqns ∪
    Equation.translateK (Signature.Hom.toKHom P.sig.inclSig) '' ES ∪ P.eqns

theorem inclGraph_resp :
    (Signature.Hom.toKHom P.sig.inclGraph).Resp PG.eqns (fullEqns ES P) := by
  -- hint: `fun e he => Provable.ax _ (Or.inl (Or.inl ⟨e, he, rfl⟩))`
  exact fun e he =>
    Provable.ax (e.translateK (Signature.Hom.toKHom P.sig.inclGraph)) (Or.inl (Or.inl ⟨e, he, rfl⟩))

theorem inclSig_resp : (Signature.Hom.toKHom P.sig.inclSig).Resp ES (fullEqns ES P) := by
  -- hint: `fun e he => Provable.ax _ (Or.inl (Or.inr ⟨e, he, rfl⟩))`
  exact fun e he =>
    Provable.ax (e.translateK (Signature.Hom.toKHom P.sig.inclSig)) (Or.inl (Or.inr ⟨e, he, rfl⟩))

/-- `Cxt_G/E_G ⥤ Cxt_Υ̃/E_Υ̃`. -/
def graphIncl : CxtE PG.eqns ⥤ CxtE (fullEqns ES P) :=
  CxtE.mapK _ (inclGraph_resp ES P)

/-- `Cxt_Σ/E_Σ ⥤ Cxt_Υ̃/E_Υ̃`. -/
def sigIncl : CxtE ES ⥤ CxtE (fullEqns ES P) :=
  CxtE.mapK _ (inclSig_resp ES P)

/-- The presented profunctor `κ[Υ]/E_Υ : Fr(G)/E_G ⇸ Cxt_Σ/E_Σ`,
`(a, Γ) ↦ (Cxt_Υ̃/E_Υ̃)((x : a), Γ)`, functorial by substitution (paper Def 4.46). -/
def prof : PG.Presented ᵒᵖ ⥤ CxtE ES ⥤ Type u :=
  (ObjectProperty.ι _ ⋙ graphIncl ES P).op ⋙ coyoneda ⋙
    (Functor.whiskeringLeft (CxtE ES) (CxtE (fullEqns ES P)) (Type u)).obj (sigIncl ES P)

/-- `(κ[Υ]/E_Υ)(a, Γ) = (Cxt_Υ̃/E_Υ̃)((x : a), Γ)`. -/
theorem prof_obj (a : PG.Presented) (Γ : CxtE ES) :
    ((prof ES P).obj (op a)).obj Γ =
      ((graphIncl ES P).obj a.obj ⟶ (sigIncl ES P).obj Γ) := by
  -- hint: `rfl`
  rfl

/-- `κ[Υ]/E_Υ` is an algebraic profunctor (Def 3.10): each `(κ[Υ]/E_Υ)(a, -)` preserves finite
products. -/
theorem prof_isAlgebraic : IsAlgebraicProfunctor (prof ES P) := by
  intro c
  have h1 : PreservesFiniteProducts (sigIncl ES P) :=
    CxtE.mapK_preservesFiniteProducts _ _
  have h2 : PreservesFiniteProducts (coyoneda.obj (op ((graphIncl ES P).obj c.unop.obj))) :=
    inferInstance
  exact comp_preservesFiniteProducts (sigIncl ES P)
    (coyoneda.obj (op ((graphIncl ES P).obj c.unop.obj)))

/-- `Fr(G)/E_G → Cxt_Υ̃/E_Υ̃`, the node part of the collage. -/
abbrev nodeIncl : PG.Presented ⥤ CxtE (fullEqns ES P) := ObjectProperty.ι _ ⋙ graphIncl ES P

/-- Paper line 2404: the collage of `κ[Υ]/E_Υ` is a full subcategory of `Cxt_Υ̃/E_Υ̃`, i.e.
`Fr(G)/E_G → Cxt_Υ̃/E_Υ̃` and `Cxt_Σ/E_Σ → Cxt_Υ̃/E_Υ̃` are fully faithful (conservativity). -/
theorem collage_full_paper :
    ((nodeIncl ES P).Full ∧ (nodeIncl ES P).Faithful) ∧
      ((sigIncl ES P).Full ∧ (sigIncl ES P).Faithful) := by
  have hS : SigGood P.sig ES (fullEqns ES P) := by
    intro e he
    rcases he with (⟨e0, _, rfl⟩ | ⟨e0, h0, rfl⟩) | h
    · exact Or.inl ⟨e0.srt, rfl⟩
    · exact Or.inr (Or.inr ⟨e0, h0, rfl⟩)
    · obtain ⟨⟨a, ha⟩, _⟩ := P.isProf e h
      exact Or.inr (Or.inl ⟨a, ha⟩)
  have hG : GrGood P.sig PG.eqns (fullEqns ES P) := by
    intro e he
    rcases he with (⟨e0, h0, rfl⟩ | ⟨e0, _, rfl⟩) | h
    · exact Or.inr ⟨e0, h0, rfl⟩
    · exact Or.inl ⟨e0.srt, rfl⟩
    · obtain ⟨_, ⟨τ, hτ⟩⟩ := P.isProf e h
      exact Or.inl ⟨τ, hτ⟩
  haveI := grMapK_full P.sig (inclGraph_resp ES P)
  haveI := grMapK_faithful P.sig (inclGraph_resp ES P) hG
  haveI := sigMapK_full P.sig (inclSig_resp ES P)
  haveI := sigMapK_faithful P.sig (inclSig_resp ES P) hS
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · haveI : (graphIncl ES P).Full := inferInstanceAs (CxtE.mapK _ _).Full
    exact inferInstanceAs ((ObjectProperty.ι _ ⋙ graphIncl ES P).Full)
  · haveI : (graphIncl ES P).Faithful := inferInstanceAs (CxtE.mapK _ _).Faithful
    exact inferInstanceAs ((ObjectProperty.ι _ ⋙ graphIncl ES P).Faithful)
  · exact inferInstanceAs (CxtE.mapK _ _).Full
  · exact inferInstanceAs (CxtE.mapK _ _).Faithful

end ProfPresentation

end AlgDB.Syntax
