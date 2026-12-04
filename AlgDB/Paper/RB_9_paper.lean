import AlgDB.Paper.P8_16

namespace AlgDB

open CategoryTheory Opposite Bimodule

/-- **Erratum B.9** (paper.txt l.6312-6320): the A.4 closure `N ▷ P` is not isomorphic to the printed 8.16 formula `Γ_N ∘ P`. -/
theorem P8_16_nonequiv : ∃ (𝒯 : Type) (_ : SmallCategory 𝒯) (R S T : Schema 𝒯)
    (N : Bimodule S T) (P : Bimodule R T),
    ¬ Nonempty ((N ▷ P).M ≅ P.M ⋙ N.Gamma) := by
  obtain ⟨𝒯, inst, h⟩ := P8_16_erratum
  unfold P8_16_formula at h
  push Not at h
  obtain ⟨R, S, T, N, P, hnp⟩ := h
  refine ⟨𝒯, inst, R, S, T, N, P, fun ⟨e⟩ => hnp.false ?_⟩
  exact (Functor.isoWhiskerLeft R.ιT.op e).symm ≪≫ (N ▷ P).α

end AlgDB
