import AlgDB.Paper.P8_20_defs
import AlgDB.Paper.P8_20_trFF
import AlgDB.Paper.P8_20_trES
import AlgDB.Paper.P8_20_nvFF
import AlgDB.Paper.P8_20_nvES
import AlgDB.Paper.P8_20_arrow
import AlgDB.Paper.P8_20_tuple

/-!
# P8.20: a bimodule is equivalently a tuple `(M_e, M_t, M_o, M_r)`

`ref/paper.txt` lines 4746-4760:

Proposition 8.20 (restated). The data of a bimodule M : R ⇸ S is the tuple (M_e, M_t, M_o, M_r), with M_e : R_e ⇸ S_e a profunctor, M_t : R_e ⇸ Type an algebraic profunctor, and M_o : M_e ⊗ S_o ⇒ M_t and M_r : R_o ⇒ M_t profunctor morphisms (43).

Faithful form: an equivalence of categories `Bimodule R S ≌ BimTuple R S` (weak bimodules,
Def B.5), compatible with the components of S8.19: `M_e = M_ee` (`(r, s) ↦ M(r)(s)`) and
`M_t = M_et` (`(r, t) ↦ M(r)(t)`). Definitions in `P8_20_defs`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- **Proposition 8.20.** Bimodules `R ⇸ S` are equivalent to tuples `(M_e, M_t, M_o, M_r)`,
with `M_e` and `M_t` the restrictions `M_ee`, `M_et` of S8.19. -/
theorem bimodule_equiv_tuple (R S : Schema 𝒯) :
    ∃ e : Bimodule R S ≌ BimTuple R S,
      Nonempty (e.functor ⋙ BimTuple.projMe ≅
        Bimodule.forget R S ⋙ (Functor.whiskeringLeft _ _ _).obj R.ιE.op ⋙
          (Functor.whiskeringRight _ _ _).obj (restrictE S)) ∧
      Nonempty (e.functor ⋙ BimTuple.projMt ⋙ (Functor.whiskeringRight _ _ _).obj (IsAlg 𝒯).ι ≅
        Bimodule.forget R S ⋙ (Functor.whiskeringLeft _ _ _).obj R.ιE.op ⋙
          (Functor.whiskeringRight _ _ _).obj (restrictT S)) := by
  open P8_20 Functor in
  -- step 0: LB.6
  obtain ⟨e1, ⟨h1⟩⟩ := bimodule_equiv_triple R S
  -- step 1
  have := trFun_faithful R S
  have := trFun_full R S
  have : (trFun R S).EssSurj := trFun_essSurj
  haveI : (trFun R S).IsEquivalence := { }
  let e2 := (trFun R S).asEquivalence
  let h2 : e2.functor ⋙ StructuredArrow.proj R.O (restrictTFun R S) ≅ BimTriple.projMo :=
    Iso.refl _
  -- step 2
  have := nvFun_faithful R S
  have := nvFun_full R S
  have := nvFun_essSurj R S
  haveI : (nvFun R S).IsEquivalence := { }
  let eN := (nvFun R S).asEquivalence
  obtain ⟨e3, ⟨h3⟩⟩ := structuredArrow_transport R.O eN (nvFun_P1 R S)
  -- step 3
  obtain ⟨eT, ⟨k1⟩, ⟨k2⟩⟩ := nerve_equiv_tensor R S
  let W := (whiskeringRight R.Eᵒᵖ (Alg 𝒯) (𝒯 ⥤ Type u)).obj (IsAlg 𝒯).ι
  obtain ⟨e4, ⟨h4⟩⟩ := structuredArrow_transport R.O eT
    (show eT.functor ⋙ TensorTriple.P2 R S ≅ NerveTriple.P1 R S from isoWhiskerRight k2 W)
  -- step 4
  obtain ⟨e5, ⟨k3⟩, ⟨k4⟩⟩ := arrow_equiv_tuple R S
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans e5))), ⟨?_⟩, ⟨?_⟩⟩
  · let G' := e1.functor ⋙ e2.functor
    let G := G' ⋙ e3.functor
    exact isoWhiskerLeft (G ⋙ e4.functor) k3 ≪≫
      isoWhiskerRight (isoWhiskerLeft G h4) TensorTriple.projMe ≪≫
      isoWhiskerLeft (G ⋙ StructuredArrow.proj R.O (NerveTriple.P1 R S)) k1 ≪≫
      isoWhiskerRight (isoWhiskerLeft G' h3) NerveTriple.projMe ≪≫
      isoWhiskerLeft (G' ⋙ StructuredArrow.proj R.O (restrictTFun R S)) (nvFun_projMe R S) ≪≫
      isoWhiskerRight (isoWhiskerLeft e1.functor h2) _ ≪≫
      isoWhiskerRight h1 _
  · let G' := e1.functor ⋙ e2.functor
    let G := G' ⋙ e3.functor
    exact isoWhiskerLeft (G ⋙ e4.functor) (isoWhiskerRight k4 W) ≪≫
      isoWhiskerRight (isoWhiskerLeft G h4) (TensorTriple.projMt ⋙ W) ≪≫
      isoWhiskerLeft (G ⋙ StructuredArrow.proj R.O (NerveTriple.P1 R S)) (isoWhiskerRight k2 W) ≪≫
      isoWhiskerRight (isoWhiskerLeft G' h3) (NerveTriple.P1 R S) ≪≫
      isoWhiskerLeft (G' ⋙ StructuredArrow.proj R.O (restrictTFun R S)) (nvFun_P1 R S) ≪≫
      isoWhiskerRight (isoWhiskerLeft e1.functor h2) _ ≪≫
      isoWhiskerRight h1 _

end AlgDB
