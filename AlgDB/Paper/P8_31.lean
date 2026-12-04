import AlgDB.Paper.S8_30
import AlgDB.Paper.P8_31_collage
import AlgDB.Paper.R8_15d

/-!
# Proposition 8.31: 𝔻ata has normal collages

`ref/paper.txt` lines 5233-5236:

Proposition 8.31: 𝔻ata has normal collages but not extensive ones; in particular i_R need not be fully faithful.
Proof idea: first check that 𝔻ata has collages, i.e. that the 2-cell μ of (48) has the universal property (11): for a schema X and a 2-cell φ : M ⇒ U_X into the unit bimodule, φ factors uniquely through μ.

Phase-1 encoding (D2.18: a collage of `M` is a 2-cell `μ : M ⇒ U_{Col(M)}` through which every
`φ : M ⇒ U_X` factors uniquely as `U_φ̄ ∘ μ` for a vertical `φ̄ : Col(M) → X`, eq. (11); the
collage is *normal* if `μ` is cartesian).
* `P8_31_collage`: given `φ : M ⇒ U_X` with frames `F, G`, there is a unique `φ̄` with
  `i_R ; φ̄ = F`, `i_S ; φ̄ = G` and `φ = U_φ̄ ∘ μ`. The last equation is stated on the components
  of P8.22 (which determine a cell): `(U_φ̄ ∘ μ)_e(x) = φ̄_e(x)` and
  `(U_φ̄ ∘ μ)_t(y) = φ̄_o(y)`; these are heterogeneous equalities because the frames of `φ`
  agree with `i_R ; φ̄`, `i_S ; φ̄` only propositionally.
* `P8_31_normal`: `μ` is cartesian.
* `P8_31_not_ff`: the in-particular remark: some `ĩ_R` is not fully faithful. Extensive
  collages (D2.24) are not formalised, so only this consequence is stated.
* Deferred clause: 𝔻ata does not have extensive collages (needs D2.24). Once D2.24(2)
  (`η_{i_R} : U_R ≅ î_R ⊙ ǐ_R`, i.e. `ĩ_R` fully faithful on collages) is formalised, it follows
  from `P8_31_not_ff`.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

namespace HData

open Bimodule

/-- **Proposition 8.31 (collages).** Every 2-cell `φ : M ⇒ U_X` factors uniquely through `μ`. -/
theorem P8_31_collage (M : Bimodule R S) (X : Schema 𝒯) {F : SchemaMapping R X}
    {G : SchemaMapping S X} (φ : DataCell F G M (𝟙 (of X))) :
    ∃! φbar : SchemaMapping (colSchema M) X,
      (iR M).comp φbar = F ∧ (iS M).comp φbar = G ∧
      (∀ (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s),
        HEq (((thetaE φ).app (op r)).app s x)
          (φbar.E.map (X := MCol.inl r) (Y := MCol.inr s) x)) ∧
      (∀ (r : R.E) (t : 𝒯) (y : ((Met M).obj (op r)).obj t),
        HEq (((thetaT φ).app (op r)).app t y)
          ((φbar.O.app (op (MCol.inl r))).app t y)) :=
  P8_31_collage_core φ

/-- **Proposition 8.31 (normal).** The collage cell `μ` is cartesian. -/
theorem P8_31_normal (M : Bimodule R S) : IsCartesian (mu M) :=
  mu_isIso M

end HData

namespace NotFF

open Limits

/-- Counterexample typeside: the poset `0 ≤ 1`. -/
abbrev T2 := Fin 2

/-- The schema with one entity and `O(-, t) = Hom(a, t)` for `a : Fin 2`. -/
def sch (a : Fin 2) : Schema T2 where
  E := Discrete PUnit
  O := (Functor.const _).obj (coyoneda.obj (op a))
  alg := fun _ => (inferInstance : PreservesFiniteProducts (coyoneda.obj (op a)))

/-- The mapping `R → S`, with `F_o : Hom(1, -) ⟶ Hom(0, -)` precomposition with `0 ≤ 1`. -/
def mapp : SchemaMapping (sch 1) (sch 0) where
  E := 𝟭 _
  O := { app := fun _ => coyoneda.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)).op }

end NotFF

/-- **Proposition 8.31 (remark).** `i_R` is not in general fully faithful. -/
theorem P8_31_not_ff :
    ∃ (𝒯 : Type) (_ : SmallCategory 𝒯) (R S : Schema 𝒯) (M : Bimodule R S),
      ¬ ((Bimodule.iR M).collage.Full ∧ (Bimodule.iR M).collage.Faithful) := by
  refine ⟨NotFF.T2, inferInstance, NotFF.sch 1, NotFF.sch 0, NotFF.mapp.companion, ?_⟩
  rintro ⟨hfull, -⟩
  let f : (Bimodule.iR NotFF.mapp.companion).collage.obj (Schema.Collage.ent ⟨⟨⟩⟩) ⟶
      (Bimodule.iR NotFF.mapp.companion).collage.obj (Schema.Collage.ty (0 : Fin 2)) :=
    (show ((coyoneda.obj (op (0 : Fin 2))).obj (0 : Fin 2)) from 𝟙 (0 : Fin 2))
  obtain ⟨g, -⟩ := hfull.map_surjective f
  have g' : (1 : Fin 2) ⟶ 0 := g
  exact absurd (leOfHom g') (by decide)

end AlgDB
