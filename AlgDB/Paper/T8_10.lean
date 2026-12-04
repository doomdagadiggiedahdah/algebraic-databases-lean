import AlgDB.Paper.T8_10_Coslice
import AlgDB.Paper.T8_10_LAdj
import AlgDB.Paper.T8_10_RAdj

/-!
# Theorem 8.10: five equivalent categories of bimodules

Paper, Theorem 8.10, l.4250-4263 (paraphrased; `ref/paper.txt`). For schemas R, S the following are equivalent:
(1) the category R Bimod S of bimodules R ⇸ S; (2) the category (Typeᵒᵖ/Cat)(R̃ᵒᵖ, S-Inst); (3) the profunctors
R̃ ⇸ S̃ satisfying the conditions of Remark 8.4; (4) LAdj_Type(R-Inst, S-Inst), the full subcategory of
(Typeᵒᵖ/Cat)(R-Inst, S-Inst) spanned by the left adjoint functors; (5) RAdj_Type(S-Inst, R-Inst)ᵒᵖ, opposite to the full
subcategory of (Cat/Type-Alg)(S-Inst, R-Inst) on the right adjoints.

Formalisation: "equivalent" = equivalent as categories, each of (2)-(5) to (1). Bimodules are
the weak ones of DB.5 (Erratum B.4), so the (co)slice 2-categories are taken in their weak form
(isos as data, compatible 2-cells): see `T8_10_Defs` for `BimodCoslice` (2), `LAdjType` (4) and
`RAdjType` (5). Item (3) is `ProfBimodule` of R8.4.

Proof outline: (1)≌(2) is `T8_10_Coslice`; (1)≌(3) is R8.4; (1)≌(4) goes via `(– ∘ y)` (`T8_10_LAdj`,
inverse `Λ_–` as in the paper); (1)≌(5) goes via `Γ_–` (`T8_10_RAdj`; the paper goes 4 ⇔ 5 by mates).
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- **Theorem 8.10.** For schemas `R`, `S`, the categories
(1) `R Bimod S`, (2) `(Typeᵒᵖ/Cat)(R̃ᵒᵖ, S-Inst)`, (3) profunctors `R̃ ⇸ S̃` as in Remark 8.4,
(4) `LAdj_Type(R-Inst, S-Inst)` and (5) `RAdj_Type(S-Inst, R-Inst)ᵒᵖ` are equivalent. -/
theorem bimodule_five_equivalent (R S : Schema 𝒯) :
    Nonempty (Bimodule R S ≌ BimodCoslice R S) ∧
    Nonempty (Bimodule R S ≌ ProfBimodule R S) ∧
    Nonempty (Bimodule R S ≌ LAdjType R S) ∧
    Nonempty (Bimodule R S ≌ (RAdjType S R)ᵒᵖ) :=
  ⟨T8_10_bimodule_equiv_coslice R S,
    ⟨(bimodule_equiv_prof R S).choose⟩,
    T8_10_bimodule_equiv_ladj R S,
    T8_10_bimodule_equiv_radj R S⟩

end AlgDB
