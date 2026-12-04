import AlgDB.Paper.S8_30

/-!
# 8.30 (double form): the collage 2-cell `μ` as a cell of 𝔻ata

Paper, Section 8.30, l.5169-5180 (paraphrased; `ref/paper.txt`). The 2-cell μ of the square (48) in 𝔻ata,
with top M, frames i_R, i_S and bottom U_{Col(M)}, is given in decomposed form (Proposition 8.22) as a pair
μ = (μe, μt).

Typed as a cell: `μ : Cell (i_R) (i_S) M (U Col(M))`.
The cell type of the `dataDouble` instance is `Cell F G M N := DataCell F G M N`, with `U_A := 𝟙 (of A)`.
Until that instance exists, this file states the typing against `DataCell` from D8_13 directly. Once it exists,
`muCell` is `mu M` read through that instance (the bridge `muCell_eq` below is `rfl`).
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

namespace HData

open Bimodule

/-- **8.30, (48).** The collage 2-cell `μ : M ⇒ U_{Col(M)}` with frames `i_R`, `i_S`, as a cell
of 𝔻ata (against `DataCell`, as the `dataDouble` instance is not yet in place). -/
noncomputable def muCell (M : Bimodule R S) :
    DataCell (iR M) (iS M) M (𝟙 (of (colSchema M))) :=
  mu M

/-- The double-form `μ` is the phase-1 `mu` (no change of data). -/
theorem muCell_eq (M : Bimodule R S) : muCell M = mu M := rfl

end HData

end AlgDB
