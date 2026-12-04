import AlgDB.Paper.C8_23
import AlgDB.Paper.X8_a

/-!
# §8.30: the 2-cell μ of a bimodule collage

Paper, Section 8.30, l.5169-5180 (paraphrased; `ref/paper.txt`). The 2-cell μ of the square (48) in 𝔻ata,
with top M : R ⇸ S, frames i_R, i_S and bottom U_{Col(M)}, is given in decomposed form (Proposition 8.22) as a
pair μ = (μ_e, μ_t). Here μ_e is the universal 2-cell for M̃_e in ℙrof (Example 2.19), and μ_t is the cartesian
square to the left of (47). Both satisfy (45), via the unit bimodule decomposition (44) and
the lax colimit's universal property (20).

Encoding. `μ` is `HData.DataCell (iR M) (iS M) M (𝟙 Col(M))`, i.e. a bimodule morphism
`M ⟶ i_R U_{Col(M)} i_S`; the data is X8.a's `isoFun`. The paper's description is
then stated about its decomposition (P8.22): `μ_e` is the universal collage cell of ℙrof, whose
component at `(r, s)` sends `x ∈ M_e(r, s)` to `x` regarded as the collage morphism
`i_R r → i_S s`; `μ_t` is the cartesian square of (47): componentwise the identity
`M_t(r, t) = Col(M)_o(i_R r, t)` (`mu_t`), bijectivity being a corollary.
`mu_eq45` follows from `P8_22` for any cell (the paper's check is non-redundant only because it
defines μ as a pair; here μ is the cell, so the two descriptions are tied by `mu_e`, `mu_t`).
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

namespace HData

open Bimodule

/-- **§8.30.** The 2-cell `μ : M ⇒ U_{Col(M)}` with frames `i_R`, `i_S` (square (48)). -/
noncomputable def mu (M : Bimodule R S) :
    DataCell (iR M) (iS M) M (𝟙 (of (colSchema M))) :=
  ⟨(isoFun M).hom, isoFun_comm M⟩

/-- `μ_e` is the universal collage 2-cell of ℙrof: `x ↦ x : i_R r → i_S s` in `Col(M)`. -/
theorem mu_e (M : Bimodule R S) (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s) :
    ((thetaE (mu M)).app (op r)).app s x =
      (show (Schema.Collage.ent (MCol.inl r) : (colSchema M).Collage) ⟶
        Schema.Collage.ent (MCol.inr s) from x) := by
  rfl

/-- `μ_t` is the cartesian square of (47): its component at `(r, t)` is the identity
`M_t(r, t) = Col(M)_o(i_R r, t)` (the lax-colimit coprojection, P2.30), so `μ_t` exhibits
`M_t` as the restriction of `Col(M)_o` along `ĩ_R`. -/
theorem mu_t (M : Bimodule R S) (r : R.E) (t : 𝒯) (y : ((Met M).obj (op r)).obj t) :
    ((thetaT (mu M)).app (op r)).app t y =
      (show ((Met (Bimodule.restrict (show Bimodule (colSchema M) (colSchema M) from
          𝟙 (of (colSchema M))) (iR M) (iS M))).obj (op r)).obj t from y) := by
  rfl

theorem mu_isIso (M : Bimodule R S) : IsIso (mu M) :=
  (Bimodule.isoMk (R := R) (S := S) (M := M)
      (N := Bimodule.restrict (Bimodule.unit (colSchema M)) (iR M) (iS M))
      (isoFun M) (isoFun_comm M)).isIso_hom

/-- Corollary of `mu_t`: `μ_t` is cartesian (componentwise bijective). -/
theorem mu_t_cartesian (M : Bimodule R S) (r : R.E) (t : 𝒯) :
    Function.Bijective (((thetaT (mu M)).app (op r)).app t) :=
  ((C8_23 (mu M)).1 (mu_isIso M)).2 r t

/-- `μ_e`, `μ_t` satisfy the equations (45). -/
theorem mu_eq45 (M : Bimodule R S) :
    Eq45a (iR M) (iS M) M (𝟙 (of (colSchema M))) (thetaE (mu M)) (thetaT (mu M)) ∧
      Eq45b (iR M) (iS M) M (𝟙 (of (colSchema M))) (thetaT (mu M)) :=
  ⟨cell_45a _, cell_45b _⟩

end HData

end AlgDB
