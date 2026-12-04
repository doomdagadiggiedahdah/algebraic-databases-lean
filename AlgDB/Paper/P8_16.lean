import AlgDB.Paper.PA_4_paper
import AlgDB.Bicat.Horizontal

/-!
# Proposition 8.16: 𝔻ata is right closed

`ref/paper.txt` lines 4600-4614:

Proposition 8.16: 𝔻ata is right closed, with N ▷ P := Γ_N ∘ P. Proof idea: for M : R ⇸ S, N : S ⇸ T, P : R ⇸ T, Def 2.9 asks for a natural bijection R Bimod T (M ⊙ N, P) ≅ R Bimod S (M, N ▷ P), which is the adjunction Λ_N ⊣ Γ_N applied pointwise: T-Inst^{R̃ᵒᵖ}(Λ_N ∘ M, P) ≅ S-Inst^{R̃ᵒᵖ}(M, Γ_N ∘ P).

Phase-1 encoding (D2.9, right closed: every `– ⊙ N` has a right adjoint `N ▷ –`).
* `P8_16`: in `H(𝔻ata)`, `– ⊙ N = Bicategory.postcomp (of R) N` is left adjoint to
  `N ▷ – = rightClosureFunctor N R` (A.4, `PA_4.lean`/`PA_4_paper.lean`).
* Erratum (the paper's own Erratum B.9, `ref/paper.txt` 6312-6318: the right-closure formula of
  Prop 8.16 is wrong, while the one in Prop A.4 is right and is not equivalent to it). The printed formula `N ▷ P := Γ_N ∘ P` (the whole functor `R̃ᵒᵖ → S-Inst`) is not a
  bimodule in general: a bimodule must restrict to `y_S` on types, but
  `Γ_N(P(i_T t)) ≅ Γ_N(y_T t)` need not be `y_S t`, since at an entity `s` it is
  `T-Inst(N(s), y_T t)`, which can be inhabited while `y_S(t)(s) = S̃(t, s) = ∅`.
  `P8_16_formula` states the printed claim (that `Γ_N ∘ P` restricts to `y_S` on types) and
  `P8_16_erratum` refutes it. A.4 repairs it: `N ▷ P` is `Γ_N ∘ P` on entities and `P` on types.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite Bimodule

section adjHelpers

attribute [local instance] instance_hasColimits

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S T : Schema 𝒯}

/-- `adjFwd` is natural in `P` (post-composition with `Γ_N` on entity components). -/
theorem adjFwd_right (N : Bimodule S T) (M : Bimodule R S) {P P' : Bimodule R T} (h : P ⟶ P')
    (a : BimTriple.ofBimodule.obj (M.comp N) ⟶ BimTriple.ofBimodule.obj P) :
    adjFwd N P' M (a ≫ BimTriple.ofBimodule.map h) =
      adjFwd N P M a ≫ BimTriple.ofBimodule.map (rightClosureMap N h) := by
  refine BimTriple.Hom.ext ?_ ?_
  · refine NatTrans.ext (funext fun e => ?_)
    exact lamHomEquiv_naturality_right N _ _
  · exact (Category.comp_id _).symm.trans (congrArg _ rfl)

/-- The hom-equivalence `(M ⊙ N ⟶ P) ≃ (M ⟶ N ▷ P)` of the adjunction. -/
noncomputable def adjE (N : Bimodule S T) (P : Bimodule R T) (M : Bimodule R S) :
    (M.comp N ⟶ P) ≃ (M ⟶ N ▷ P) :=
  haveI := ofB_faithful (R := R) (S := T)
  haveI := ofB_full (R := R) (S := T)
  haveI := ofB_faithful (R := R) (S := S)
  haveI := ofB_full (R := R) (S := S)
  (Functor.FullyFaithful.ofFullyFaithful (BimTriple.ofBimodule (R := R) (S := T))).homEquiv.trans
    ((adjEquiv N P M).trans
      (Functor.FullyFaithful.ofFullyFaithful (BimTriple.ofBimodule (R := R) (S := S))).homEquiv.symm)

theorem adjE_left (N : Bimodule S T) (P : Bimodule R T) {M' M : Bimodule R S} (f : M' ⟶ M)
    (g : M.comp N ⟶ P) : adjE N P M' (N.compMap f ≫ g) = f ≫ adjE N P M g := by
  haveI := ofB_faithful (R := R) (S := S)
  haveI := ofB_full (R := R) (S := S)
  apply (Functor.FullyFaithful.ofFullyFaithful (BimTriple.ofBimodule (R := R) (S := S))).homEquiv.injective
  simp only [adjE, Equiv.trans_apply, Equiv.apply_symm_apply]
  simp only [Functor.FullyFaithful.homEquiv_apply, Functor.map_comp,
    Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage]
  exact adjFwd_natural N P f _

theorem adjE_right (N : Bimodule S T) {P P' : Bimodule R T} (M : Bimodule R S)
    (g : M.comp N ⟶ P) (h : P ⟶ P') :
    adjE N P' M (g ≫ h) = adjE N P M g ≫ rightClosureMap N h := by
  haveI := ofB_faithful (R := R) (S := S)
  haveI := ofB_full (R := R) (S := S)
  apply (Functor.FullyFaithful.ofFullyFaithful (BimTriple.ofBimodule (R := R) (S := S))).homEquiv.injective
  simp only [adjE, Equiv.trans_apply, Equiv.apply_symm_apply]
  simp only [Functor.FullyFaithful.homEquiv_apply, Functor.map_comp,
    Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage]
  exact adjFwd_right N M h _

end adjHelpers

/-- **Proposition 8.16.** 𝔻ata is right closed: `– ⊙ N ⊣ N ▷ –` in `H(𝔻ata)`. -/
theorem P8_16 {𝒯 : Type u} [SmallCategory 𝒯] {R S T : Schema 𝒯} (N : Bimodule S T) :
    Nonempty (Bicategory.postcomp (HData.of R) (show HData.of S ⟶ HData.of T from N) ⊣
      (show (HData.of R ⟶ HData.of T) ⥤ (HData.of R ⟶ HData.of S) from
        rightClosureFunctor N R)) := by
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun M P => adjE N P M
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
  · intro M' M P f g
    refine (adjE N P M').injective ?_
    refine Eq.trans (Equiv.apply_symm_apply (adjE N P M') (f ≫ g)) ?_
    refine Eq.trans ?_ (adjE_left N P f ((adjE N P M).symm g)).symm
    exact congrArg (f ≫ ·) (Equiv.apply_symm_apply (adjE N P M) g).symm
  · intro M P P' f g
    exact adjE_right N M f g

/-- The printed formula of 8.16 over `𝒯`: for all `N : S ⇸ T`, `P : R ⇸ T`, the functor
`Γ_N ∘ P : R̃ᵒᵖ → S-Inst` restricts to `y_S` on types, i.e. is (the functor of) a bimodule. -/
def P8_16_formula (𝒯 : Type u) [SmallCategory 𝒯] : Prop :=
  ∀ (R S T : Schema 𝒯) (N : Bimodule S T) (P : Bimodule R T),
    Nonempty (R.ιT.op ⋙ P.M ⋙ N.Gamma ≅ S.ιT.op ⋙ yInst S)

section erratumExample

open Limits

/-- The typeside with a single type `★` and no arrows. -/
abbrev ErrT := Discrete PUnit.{1}

/-- A schema over `ErrT` with one entity and one observable `ent ⟶ ★`. -/
def errSchema : Schema ErrT where
  E := Discrete PUnit.{1}
  O := (Functor.const _).obj (coyoneda.obj (op (Discrete.mk PUnit.unit)))
  alg := fun _ => (inferInstance :
    PreservesFiniteProducts (coyoneda.obj (op (Discrete.mk PUnit.unit : ErrT))))

/-- The bimodule `N : errSchema ⇸ errSchema` constant at `y(★)`. -/
noncomputable def errN : Bimodule errSchema errSchema where
  M := (Functor.const _).obj ((yInst errSchema).obj (op (Schema.Collage.ty (Discrete.mk PUnit.unit))))
  α := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro t t' f
    obtain ⟨⟨⟨⟩⟩⟩ := t
    obtain ⟨⟨⟨⟩⟩⟩ := t'
    have h : f = 𝟙 _ := Subsingleton.elim _ _
    subst h
    simp
    rfl)

end erratumExample

/-- **Erratum to 8.16.** `N ▷ P := Γ_N ∘ P` is not a bimodule in general. -/
theorem P8_16_erratum : ∃ (𝒯 : Type) (_ : SmallCategory 𝒯), ¬ P8_16_formula 𝒯 := by
  refine ⟨ErrT, inferInstance, fun h => ?_⟩
  obtain ⟨e⟩ := h errSchema errSchema errSchema errN (Bimodule.unit errSchema)
  let x : ((errSchema.ιT.op ⋙ (Bimodule.unit errSchema).M ⋙ errN.Gamma).obj
      (op (Discrete.mk PUnit.unit))).obj.obj (Schema.Collage.ent (Discrete.mk PUnit.unit)) :=
    𝟙 _
  exact PEmpty.elim (show PEmpty from (e.hom.app (op (Discrete.mk PUnit.unit))).hom.app
    (Schema.Collage.ent (Discrete.mk PUnit.unit)) x)

end AlgDB
