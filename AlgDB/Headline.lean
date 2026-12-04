import AlgDB.Statements
import AlgDB.Paper.T3_5ii
import AlgDB.Paper.T3_5iii
import AlgDB.Paper.P6_6
import AlgDB.Paper.C6_8
import AlgDB.Paper.X7_a
import AlgDB.Paper.P7_4b
import AlgDB.Paper.P7_12
import AlgDB.Paper.P8_6
import AlgDB.Paper.T8_10
import AlgDB.Paper.P8_11
import AlgDB.Paper.S8_25_26_paper
import AlgDB.Paper.C8_34
import AlgDB.Paper.C8_35
import AlgDB.Paper.C8_35p
import AlgDB.Paper.P8_16
import AlgDB.Paper.P8_31b_paper
import AlgDB.Paper.LB_8
import AlgDB.Paper.P4_38
import AlgDB.Double.CollageAdj
import AlgDB.Paper.R4_21b

/-!
# Headline results

A reading guide to the formalisation of *Algebraic Databases* (arXiv 1602.03501v3).
Each block restates one main result of the paper as a one-line `theorem`/`example`
whose type is written out in full and whose proof is just the existing declaration, so
the statement is visible here and the proof lives where the name points.
After each block, `#print axioms` on the original declaration is pinned with
`#guard_msgs`: the build breaks if its axiom set ever changes (allowed: `propext`,
`Classical.choice`, `Quot.sound`).

Part A: Sections 3 and 6 (algebras and instances). Part B: Section 7 (data migration
`Σ ⊣ Δ ⊣ Π`). Part C: Section 8 (bimodules). Part D: one erratum triple (8.35 right).
Part E: further structural results.

The old pilot statements (`thm_3_5_i`, `prop_7_3`, `Pi`, `Sigma`, `adjPi`, `adjSigma`, ...)
stay in `AlgDB/Statements.lean`, because many modules import them; this file sits downstream
of everything.
-/

universe u

namespace AlgDB.Headline

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-! ## Part A: algebras and instances -/

/-- Paper, Theorem 3.5 (i). The Yoneda embedding of the dual of a theory into its
algebras is dense. Lean name: `AlgDB.thm_3_5_i`. -/
theorem thm_3_5_i [HasFiniteProducts 𝒯] : (yAlg 𝒯).IsDense := AlgDB.thm_3_5_i
/-- info: 'AlgDB.thm_3_5_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.thm_3_5_i

/-- Paper, Theorem 3.5 (ii). Product-preserving functors are closed under sifted colimits
inside the functor category. Lean name: `AlgDB.isAlg_isClosedUnderColimitsOfShape_of_isSifted`. -/
theorem thm_3_5_ii (J : Type u) [SmallCategory J] [IsSifted J] :
    (IsAlg 𝒯).IsClosedUnderColimitsOfShape J :=
  AlgDB.isAlg_isClosedUnderColimitsOfShape_of_isSifted 𝒯 J
/-- info: 'AlgDB.isAlg_isClosedUnderColimitsOfShape_of_isSifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.isAlg_isClosedUnderColimitsOfShape_of_isSifted

/-- Paper, Theorem 3.5 (iii). The category of algebras of a theory has all small colimits.
Lean name: `AlgDB.alg_hasColimits`. -/
theorem thm_3_5_iii : HasColimits (Alg 𝒯) := AlgDB.alg_hasColimits 𝒯
/-- info: 'AlgDB.alg_hasColimits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.alg_hasColimits

/-- Paper, Proposition 6.6. Over a theory with finite products, the category of instances of
any schema is equivalent to the algebras of some other theory with finite products.
Lean name: `AlgDB.Paper.P6_6.prop_6_6`. -/
theorem prop_6_6 [HasFiniteProducts 𝒯] (S : Schema 𝒯) :
    ∃ (T : Type u) (_ : SmallCategory T) (_ : HasFiniteProducts T), Nonempty (Instance S ≌ Alg T) :=
  AlgDB.Paper.P6_6.prop_6_6 S
/-- info: 'AlgDB.Paper.P6_6.prop_6_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.Paper.P6_6.prop_6_6

/-- Paper, Corollary 6.8. Instances of a schema form a category with all small colimits.
Lean name: `AlgDB.instance_hasColimits`. -/
theorem cor_6_8 (S : Schema 𝒯) : HasColimits (Instance S) := AlgDB.instance_hasColimits S
/-- info: 'AlgDB.instance_hasColimits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.instance_hasColimits

/-! ## Part B: data migration, Σ ⊣ Δ ⊣ Π -/

variable {S T : Schema 𝒯}

/-- Paper, Proposition 7.3 (first half). Right Kan extension along a schema mapping sends
instances to instances. Lean name: `AlgDB.prop_7_3_ran`. -/
theorem prop_7_3_ran (F : SchemaMapping S T) (I : S.Collage ⥤ Type u) (hI : IsInstance S I) :
    IsInstance T (F.collage.ran.obj I) := AlgDB.prop_7_3_ran F I hI
/-- info: 'AlgDB.prop_7_3_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.prop_7_3_ran

/-- Paper, Proposition 7.3. Pulling back along a schema mapping has a right adjoint `Π`.
Lean name: `AlgDB.adjPi`. -/
noncomputable example (F : SchemaMapping S T) : delta F ⊣ AlgDB.Pi F := AlgDB.adjPi F
/-- info: 'AlgDB.adjPi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.adjPi

/-- Paper, Proposition 7.4. Pulling back along a schema mapping has a left adjoint `Σ`.
Lean name: `AlgDB.adjSigma`. -/
noncomputable example (F : SchemaMapping S T) : AlgDB.Sigma F ⊣ delta F := AlgDB.adjSigma F
/-- info: 'AlgDB.adjSigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.adjSigma

/-- Paper, Proposition 7.3 (formula). On instances `Π` is computed by the pointwise formula
for right Kan extension. Lean name: `AlgDB.pi_formula`. -/
theorem pi_formula (F : SchemaMapping S T) :
    Nonempty ((AlgDB.Pi F).comp (IsInstance T).ι ≅ (IsInstance S).ι.comp (piFormula F)) :=
  AlgDB.pi_formula F
/-- info: 'AlgDB.pi_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.pi_formula

/-- Paper, Proposition 7.4 (Yoneda). `Σ` sends the representable instance at an object to the
representable at its image. Lean name: `AlgDB.sigma_yInst`. -/
theorem prop_7_4_yoneda (F : SchemaMapping S T) :
    Nonempty ((yInst S).comp (AlgDB.Sigma F) ≅ F.collage.op.comp (yInst T)) :=
  AlgDB.sigma_yInst F
/-- info: 'AlgDB.sigma_yInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.sigma_yInst

/-- Paper, Proposition 7.12. The unit of `Σ ⊣ Δ` is invertible on every instance exactly when
the mapping is an isomorphism on the type side. Lean name:
`AlgDB.sigma_preserves_typeAlgebras_iff`. -/
theorem prop_7_12 (F : SchemaMapping S T) :
    (∀ I : Instance S, IsIso (unitT F I)) ↔ IsIso F.O :=
  AlgDB.sigma_preserves_typeAlgebras_iff F
/-- info: 'AlgDB.sigma_preserves_typeAlgebras_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.sigma_preserves_typeAlgebras_iff

/-! ## Part C: bimodules -/

/-- Paper, Proposition 8.6. The pushforward functor `Λ_M` of a bimodule is left adjoint to
`Γ_M`. Lean name: `AlgDB.Bimodule.lambda_adj_gamma`. -/
theorem prop_8_6 {R S : Schema 𝒯} (M : Bimodule R S) : Nonempty (M.Lambda ⊣ M.Gamma) :=
  AlgDB.Bimodule.lambda_adj_gamma M
/-- info: 'AlgDB.Bimodule.lambda_adj_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.Bimodule.lambda_adj_gamma

/-- Paper, Theorem 8.10. Four equivalent descriptions of a bimodule: as a coslice object,
as a profunctor, as a left-adjoint-type functor, and as an opposite right-adjoint-type
functor. Lean name: `AlgDB.bimodule_five_equivalent`. -/
theorem thm_8_10 (R S : Schema 𝒯) :
    Nonempty (Bimodule R S ≌ BimodCoslice R S) ∧ Nonempty (Bimodule R S ≌ ProfBimodule R S) ∧
      Nonempty (Bimodule R S ≌ LAdjType R S) ∧ Nonempty (Bimodule R S ≌ (RAdjType S R)ᵒᵖ) :=
  AlgDB.bimodule_five_equivalent R S
/-- info: 'AlgDB.bimodule_five_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.bimodule_five_equivalent

/-- Paper, Proposition 8.11. Bimodules between two schemas have all finite colimits.
Lean name: `AlgDB.bimodule_hasFiniteColimits`. -/
theorem prop_8_11 (R S : Schema 𝒯) : HasFiniteColimits (Bimodule R S) :=
  AlgDB.bimodule_hasFiniteColimits R S
/-- info: 'AlgDB.bimodule_hasFiniteColimits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.bimodule_hasFiniteColimits

/-- Paper, Proposition 8.25 (b). `Γ_N` is computed by the right closure of `N` after passing
through the evaluation equivalence of instances and bimodules out of the unit schema.
Lean name: `AlgDB.S8_25`. -/
theorem prop_8_25b [HasFiniteProducts 𝒯] {S T : Schema 𝒯} (N : Bimodule S T) :
    Nonempty (N.Gamma ≅ (evalEquiv T).inverse.comp
      ((rightClosureFunctor N (unitSchema 𝒯)).comp (evalEquiv S).functor)) :=
  AlgDB.S8_25 N
/-- info: 'AlgDB.S8_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.S8_25

/-- Paper, Corollary 8.34. For a bimodule `M`, `Λ_M` is `Σ` along its left leg followed by
`Δ` along its right leg. Lean name: `AlgDB.C8_34_lambda`. -/
theorem cor_8_34_lambda {R S : Schema 𝒯} (M : Bimodule R S) :
    Nonempty (M.Lambda ≅ (AlgDB.Sigma M.iR).comp (delta M.iS)) := AlgDB.C8_34_lambda M
/-- info: 'AlgDB.C8_34_lambda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.C8_34_lambda

/-- Paper, Corollary 8.34. Dually, `Γ_M` is `Π` along the right leg followed by `Δ` along the
left leg. Lean name: `AlgDB.C8_34_gamma`. -/
theorem cor_8_34_gamma {R S : Schema 𝒯} (M : Bimodule R S) :
    Nonempty (M.Gamma ≅ (AlgDB.Pi M.iS).comp (delta M.iR)) := AlgDB.C8_34_gamma M
/-- info: 'AlgDB.C8_34_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.C8_34_gamma

/-! ## Part D: an erratum triple, Corollary 8.35 (right) -/

/-- Paper, Corollary 8.35 (left). A comparison functor out of the left-adjoint-type
bimodules (`C8_35_L`) is an equivalence. Lean name: `AlgDB.C8_35_left`. -/
theorem cor_8_35_left (R S : Schema 𝒯) : (C8_35_L R S).ι.IsEquivalence := AlgDB.C8_35_left R S
/-- info: 'AlgDB.C8_35_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.C8_35_left

/-- FALSE as printed. Paper, Corollary 8.35 (right), literal reading (`C8_35_right_paper`).
This refutes it: there is a theory with finite products and schemas for which the literal
statement fails. Lean name: `AlgDB.C8_35p.C8_35_right_paper_false_fp`. -/
theorem cor_8_35_right_false_as_printed :
    ∃ (𝒯 : Type) (_ : SmallCategory 𝒯) (_ : HasFiniteProducts 𝒯) (S R : Schema 𝒯),
      ¬ C8_35_right_paper S R :=
  AlgDB.C8_35p.C8_35_right_paper_false_fp
/-- info: 'AlgDB.C8_35p.C8_35_right_paper_false_fp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.C8_35p.C8_35_right_paper_false_fp

/-- Repaired version of Corollary 8.35 (right): with the corrected comparison functor
(`C8_35_R`) the equivalence holds for all schemas. Lean name: `AlgDB.C8_35_right`. -/
theorem cor_8_35_right_repaired (S R : Schema 𝒯) : (C8_35_R S R).ι.IsEquivalence :=
  AlgDB.C8_35_right S R
/-- info: 'AlgDB.C8_35_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.C8_35_right

/-! ## Part E: further structural results -/

/-- Paper, Proposition 8.16, FALSE as printed (formula version `P8_16_formula`): some theory
violates it. Lean name: `AlgDB.P8_16_erratum`. -/
theorem prop_8_16_false_as_printed : ∃ (𝒯 : Type) (_ : SmallCategory 𝒯), ¬ P8_16_formula 𝒯 :=
  AlgDB.P8_16_erratum
/-- info: 'AlgDB.P8_16_erratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.P8_16_erratum

attribute [local instance] HData.dataDouble in
/-- Paper, Proposition 8.31 (b). Collages of schemas are not extensive in general: some
theory gives a counterexample. Lean name: `AlgDB.HData.P8_31_not_extensive`. -/
theorem prop_8_31b :
    ∃ (𝒯 : Type) (_ : SmallCategory 𝒯), ¬ Double.HasExtensiveCollages.{0} (Schema 𝒯) (HData 𝒯) :=
  AlgDB.HData.P8_31_not_extensive
/-- info: 'AlgDB.HData.P8_31_not_extensive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.HData.P8_31_not_extensive

/-- Paper, Lemma B.8 (strictification). Every bimodule has a strict replacement, and strict
bimodules sit as a reflective-equivalent full subcategory. Lean name:
`AlgDB.strictification_lemma`. -/
theorem lemma_B_8 (R S : Schema 𝒯) :
    (∀ M : Bimodule R S, M.strictification.IsStrict) ∧
    ∃ (F : Bimodule R S ⥤ ObjectProperty.FullSubcategory fun M : Bimodule R S => M.IsStrict)
      (_ : 𝟭 (Bimodule R S) ≅ F ⋙ ObjectProperty.ι _),
      (∀ M, (F.obj M).obj = M.strictification) ∧
      Nonempty ((ObjectProperty.ι fun M : Bimodule R S => M.IsStrict).comp F ≅
        Functor.id (ObjectProperty.FullSubcategory fun M : Bimodule R S => M.IsStrict)) ∧
      (ObjectProperty.ι fun M : Bimodule R S => M.IsStrict).IsEquivalence :=
  AlgDB.strictification_lemma R S
/-- info: 'AlgDB.strictification_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.strictification_lemma

/-- Paper, Proposition 4.38. The free category on a quiver is isomorphic (full, faithful,
bijective on objects) to the singleton-context part of its context category. Lean name:
`AlgDB.Syntax.P4_38`. -/
theorem prop_4_38 (V : Type u) [Quiver V] :
    ∃ F : Paths V ⥤ Syntax.SingletonCxt V, F.Full ∧ F.Faithful ∧ Function.Bijective F.obj :=
  AlgDB.Syntax.P4_38 (V := V)
/-- info: 'AlgDB.Syntax.P4_38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.Syntax.P4_38

/-- Paper, Proposition 2.18 (b). A pseudo double category has collages exactly when the
unit functor to its horizontal part is a right adjoint. Lean name:
`AlgDB.Double.hasCollages_iff_isRightAdjoint`. -/
theorem prop_2_18b {V : Type*} [Category V] {H : Type*} [Bicategory H]
    [Double.PseudoDoubleCat V H] : Double.HasCollages V H ↔ (Double.unitFunctor (V := V) (H := H)).IsRightAdjoint :=
  AlgDB.Double.hasCollages_iff_isRightAdjoint
/-- info: 'AlgDB.Double.hasCollages_iff_isRightAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.Double.hasCollages_iff_isRightAdjoint

/-- Appendix B.2 (erratum). The context functor of the algebraic presentations is not
faithful: two distinct morphisms have the same image. Lean name:
`AlgDB.Syntax.R4_21b_false`. -/
theorem errata_B_2 :
    ¬ ∀ ⦃P Q : Syntax.APr.{0}⦄ (F G : P ⟶ Q), Syntax.cxtMap F = Syntax.cxtMap G → F = G :=
  AlgDB.Syntax.R4_21b_false
/-- info: 'AlgDB.Syntax.R4_21b_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AlgDB.Syntax.R4_21b_false

end AlgDB.Headline
