import AlgDB.Paper.T8_10_Defs

/-!
# Theorem 8.10, part (1) ⇔ (2): `R Bimod S ≌ (Typeᵒᵖ/Cat)(R̃ᵒᵖ, S-Inst)`

Sub-lemma of T8.10 (architect: w-arch1). The paper: "1 and 2 are equivalent by Definition 8.3".
With the weak (co)slice of `T8_10_Defs`, a `BimodCoslice R S` is a functor `H : R̃ᵒᵖ ⥤ S-Inst`
with `iso : i_Tᵒᵖ ⋙ H ≅ y ∘ i_Tᵒᵖ`, i.e. literally a `Bimodule` (`M`, `α`), and the morphism
conditions coincide. Expected proof: write the two functors field-by-field, then
`Equivalence.mk` with `Iso.refl`-based unit/counit (or show the functor is fully faithful and
essentially surjective).
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- **T8.10 (1) ⇔ (2).** [easy] -/
theorem T8_10_bimodule_equiv_coslice (R S : Schema 𝒯) :
    Nonempty (Bimodule R S ≌ BimodCoslice R S) := by
  let F : Bimodule R S ⥤ BimodCoslice R S :=
    { obj := fun M => ⟨M.M, M.α⟩
      map := fun f => CosliceHom.Hom.mk f.φ f.comm }
  let G : BimodCoslice R S ⥤ Bimodule R S :=
    { obj := fun X => ⟨X.H, X.iso⟩
      map := fun f => Bimodule.Hom.mk f.τ f.comm }
  exact ⟨CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun M => Iso.refl M) (fun f => Bimodule.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents (fun X => Iso.refl X) (fun f => CosliceHom.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)))⟩

end AlgDB
