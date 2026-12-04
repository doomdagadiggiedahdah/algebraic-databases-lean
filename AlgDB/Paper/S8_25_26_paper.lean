import AlgDB.Paper.PA_4_paper
import AlgDB.Paper.S8_25
import AlgDB.Paper.S8_26

/-!
# 8.25 and 8.26: the `▷` clauses (siblings of `S8_25.lean`, `S8_26.lean`)

`ref/paper.txt` lines 5040-5058. Here `U = unitSchema 𝒯`, and instances are identified with
`(U, S)`-bimodules through an equivalence `e S : Bimod(U, S) ≌ S-Inst` pinned down by the
evaluation clause of S8.25 (`hev`: the underlying instance of `e S J` is `J(∗)`).

Each clause says: the functor in question is naturally isomorphic to
`(e _).inverse ⋙ (N ▷ –) ⋙ (e _).functor`, where `N ▷ –` is the functor of
`rightClosure_functorial` (whose object part is `rightClosure`, PA.4).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite Bimodule

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

/-- The evaluation clause of S8.25 that pins down `e`. -/
def IsEvalEquiv [HasFiniteProducts 𝒯] (e : ∀ S : Schema 𝒯, Bimodule (unitSchema 𝒯) S ≌ Instance S) :
    Prop :=
  ∀ S : Schema 𝒯, Nonempty ((e S).functor ⋙ (IsInstance S).ι ≅
    Bimodule.forget (unitSchema 𝒯) S ⋙
      (evaluation _ _).obj (op (Schema.Collage.ent ⟨PUnit.unit⟩)) ⋙ (IsInstance S).ι)

/-- Evaluation at the unit entity, `Bimod(U, S) ⥤ S-Inst`. -/
noncomputable def evUnit [HasFiniteProducts 𝒯] (S : Schema 𝒯) : Bimodule (unitSchema 𝒯) S ⥤ Instance S :=
  Bimodule.forget (unitSchema 𝒯) S ⋙
    (evaluation _ _).obj (op (Schema.Collage.ent ⟨PUnit.unit⟩))

/-- `hev` as an isomorphism of functors into `S-Inst`. -/
noncomputable def evIso [HasFiniteProducts 𝒯]
    {e : ∀ S : Schema 𝒯, Bimodule (unitSchema 𝒯) S ≌ Instance S} (hev : IsEvalEquiv e)
    (S : Schema 𝒯) : (e S).functor ≅ evUnit S :=
  Functor.fullyFaithfulCancelRight (IsInstance S).ι (hev S).some

/-- `Γ_N ≅ (e T)⁻¹ ⋙ (N ▷ –) ⋙ e S`, the common core of S8.25 and S8.26. -/
noncomputable def gammaIsoCore [HasFiniteProducts 𝒯]
    {e : ∀ S : Schema 𝒯, Bimodule (unitSchema 𝒯) S ≌ Instance S} (hev : IsEvalEquiv e)
    {S T : Schema 𝒯} (N : Bimodule S T) :
    N.Gamma ≅ (e T).inverse ⋙ rightClosureFunctor N (unitSchema 𝒯) ⋙ (e S).functor :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (e T).counitIso.symm N.Gamma ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (e T).inverse
      (Functor.isoWhiskerRight (evIso hev T) N.Gamma ≪≫
        NatIso.ofComponents (fun B => Iso.refl _) (fun f => by rfl) ≪≫
        Functor.isoWhiskerLeft (rightClosureFunctor N (unitSchema 𝒯)) (evIso hev S).symm)

/-- **S8.25, `Γ` clause (corrected).** For `N : S ⇸ T` and a `T`-instance `I`,
`Γ_N(I) ≅ N ▷ I`. Paper (`ref/paper.txt` lines 5047-5049): "Similarly, for any `T`-instance `I`,
`Γ_N(I) ≅ J ▷ N`". The paper names no naturality; we state it in `I` (the instance variable, which
makes `Γ_N` and `N ▷ –` functors); naturality in `N` is not stated by the paper and is not
claimed here.

**Erratum.** The paper's `J ▷ N` should read `N ▷ I`. As printed it is ill-typed: `J` is an
`S`-instance not otherwise bound in that clause, and `▷` takes `N : S ⇸ T` on the left and
`P : R ⇸ T` on the right. The clause proved here is `Γ_N(I) ≅ N ▷ I`, with `▷` read by the formula
of Prop A.4 (Erratum B.9), not that of 8.16. -/
theorem gamma_iso_rightClosure [HasFiniteProducts 𝒯]
    (e : ∀ S : Schema 𝒯, Bimodule (unitSchema 𝒯) S ≌ Instance S) (hev : IsEvalEquiv e)
    {S T : Schema 𝒯} (N : Bimodule S T) :
    Nonempty (N.Gamma ≅
      (e T).inverse ⋙ rightClosureFunctor N (unitSchema 𝒯) ⋙ (e S).functor) :=
  ⟨gammaIsoCore hev N⟩

/-- **S8.26, `▷` clauses.** For `F : S → T`: `Δ_F(J) ≅ F̂ ▷ J` and `Π_F(I) ≅ F̌ ▷ I`
(`ref/paper.txt` lines 5050-5058; the paper's displayed formulas, in the instance variables `J`,
`I`). The paper names no naturality; we state it in the instance variable, which makes the
functors `Δ_F`, `Π_F`, `F̂ ▷ –`, `F̌ ▷ –` the objects compared. Naturality in `F` is not stated
by the paper and is not claimed. -/
theorem prop_8_26_rightClosure [HasFiniteProducts 𝒯]
    (e : ∀ S : Schema 𝒯, Bimodule (unitSchema 𝒯) S ≌ Instance S) (hev : IsEvalEquiv e)
    {S T : Schema 𝒯} (F : SchemaMapping S T) :
    Nonempty (delta F ≅
      (e T).inverse ⋙ rightClosureFunctor F.companion (unitSchema 𝒯) ⋙ (e S).functor) ∧
    Nonempty (Pi F ≅
      (e S).inverse ⋙ rightClosureFunctor F.conjoint (unitSchema 𝒯) ⋙ (e T).functor) :=
  ⟨⟨(SchemaMapping.gamma_companion F).some.symm ≪≫ gammaIsoCore hev F.companion⟩,
    ⟨(SchemaMapping.gamma_conjoint F).some.symm ≪≫ gammaIsoCore hev F.conjoint⟩⟩

/-- Evaluation at `∗` is an equivalence `Bimod(U, S) ≌ S-Inst`: transport the equivalence of
`instance_equiv_bimodule` along `evIso`. -/
theorem evUnit_isEquivalence [HasFiniteProducts 𝒯] (S : Schema 𝒯) : (evUnit S).IsEquivalence := by
  obtain ⟨e, hev, -⟩ := instance_equiv_bimodule (𝒯 := 𝒯)
  exact Functor.isEquivalence_of_iso (evIso hev S)

/-- The evaluation equivalence `Bimod(U, S) ≌ S-Inst`, `J ↦ J(∗)` (its functor is `evUnit S`,
recorded by `evalEquiv_isEval`). It is an equivalence because a `(U, S)`-bimodule is `J(∗)` plus
type-side data fixed up to unique iso by `α`, plus one map `y(1) → J(∗)`, and `y(1)` is initial in
`S-Inst` (an instance's type side preserves the terminal object). -/
noncomputable def evalEquiv [HasFiniteProducts 𝒯] (S : Schema 𝒯) :
    Bimodule (unitSchema 𝒯) S ≌ Instance S :=
  haveI := evUnit_isEquivalence S
  (evUnit S).asEquivalence

/-- `evalEquiv` satisfies the evaluation clause of S8.25. -/
theorem evalEquiv_isEval [HasFiniteProducts 𝒯] : IsEvalEquiv (evalEquiv (𝒯 := 𝒯)) :=
  fun _ => ⟨Iso.refl _⟩

/-- **S8.25, `Γ` clause, unconditional.** `Γ_N ≅ N ▷ –` through the evaluation equivalence
`evalEquiv` (the paper's `J ▷ N` corrected to `N ▷ I`; see `gamma_iso_rightClosure`). -/
theorem S8_25 [HasFiniteProducts 𝒯] {S T : Schema 𝒯} (N : Bimodule S T) :
    Nonempty (N.Gamma ≅
      (evalEquiv T).inverse ⋙ rightClosureFunctor N (unitSchema 𝒯) ⋙ (evalEquiv S).functor) :=
  gamma_iso_rightClosure evalEquiv evalEquiv_isEval N

/-- **S8.26, `▷` clauses, unconditional.** `Δ_F ≅ F̂ ▷ –` and `Π_F ≅ F̌ ▷ –` through the evaluation
equivalence `evalEquiv`. -/
theorem S8_26 [HasFiniteProducts 𝒯] {S T : Schema 𝒯} (F : SchemaMapping S T) :
    Nonempty (delta F ≅
      (evalEquiv T).inverse ⋙ rightClosureFunctor F.companion (unitSchema 𝒯) ⋙
        (evalEquiv S).functor) ∧
    Nonempty (Pi F ≅
      (evalEquiv S).inverse ⋙ rightClosureFunctor F.conjoint (unitSchema 𝒯) ⋙
        (evalEquiv T).functor) :=
  prop_8_26_rightClosure evalEquiv evalEquiv_isEval F

/-- **8.26, all four clauses, unconditional (paper statement).** For `F : S → T`, identifying
instances with `(U, –)`-bimodules through the evaluation equivalence `evalEquiv` of 8.25
(`ref/paper.txt` lines 5050-5058): for instances read as bimodules `I : U ⇸ R`, `J : U ⇸ S`,
tensoring and closing with the companion/conjoint of `F : R → S` realises the migration functors:
`Σ_F(I) ≅ I ⊙ F̂`, `Δ_F(J) ≅ J ⊙ F̌ ≅ F̂ ▷ J`, `Π_F(I) ≅ F̌ ▷ I`. (Paper's `R → S` is our `S → T`.) The first two conjuncts are objectwise
isos of instances; the last two are natural isos of functors, as in `S8_26`. No hypothesis beyond
the paper's; 8.25 is used only through `evalEquiv`. -/
theorem prop_8_26_paper [HasFiniteProducts 𝒯] {S T : Schema 𝒯} (F : SchemaMapping S T) :
    (∀ I : Bimodule (unitSchema 𝒯) S,
      Nonempty ((Sigma F).obj ((evalEquiv S).functor.obj I) ≅
        (evalEquiv T).functor.obj (I.comp F.companion))) ∧
    (∀ J : Bimodule (unitSchema 𝒯) T,
      Nonempty ((delta F).obj ((evalEquiv T).functor.obj J) ≅
        (evalEquiv S).functor.obj (J.comp F.conjoint))) ∧
    Nonempty (delta F ≅
      (evalEquiv T).inverse ⋙ rightClosureFunctor F.companion (unitSchema 𝒯) ⋙
        (evalEquiv S).functor) ∧
    Nonempty (Pi F ≅
      (evalEquiv S).inverse ⋙ rightClosureFunctor F.conjoint (unitSchema 𝒯) ⋙
        (evalEquiv T).functor) := by
  obtain ⟨e, hev, hΛ⟩ := instance_equiv_bimodule (𝒯 := 𝒯)
  have iso : ∀ X : Schema 𝒯, (e X).functor ≅ (evalEquiv X).functor := fun X =>
    evIso hev X ≪≫ (evIso evalEquiv_isEval X).symm
  have hΛ' : ∀ (S T : Schema 𝒯) (N : Bimodule S T) (J : Bimodule (unitSchema 𝒯) S),
      Nonempty ((evalEquiv T).functor.obj (J.comp N) ≅
        N.Lambda.obj ((evalEquiv S).functor.obj J)) := fun S T N J => by
    obtain ⟨ψ⟩ := hΛ S T N J
    exact ⟨((iso T).app _).symm ≪≫ ψ ≪≫ N.Lambda.mapIso ((iso S).app J)⟩
  obtain ⟨h1, h2⟩ := prop_8_26 evalEquiv hΛ' F
  exact ⟨h1, h2, (S8_26 F).1, (S8_26 F).2⟩

end AlgDB
