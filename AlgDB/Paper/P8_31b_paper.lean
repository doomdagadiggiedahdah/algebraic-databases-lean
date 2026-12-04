import AlgDB.Double.DataDoubleRows
import AlgDB.Double.Extensive
import AlgDB.Paper.P8_31
import AlgDB.Paper.P8_31_double

/-!
# Proposition 8.31, part (b): 𝔻ata does not have extensive collages

`ref/paper.txt` lines 5233-5234:

Proposition 8.31. The equipment 𝔻ata has normal collages. It does not have extensive collages; in particular i_R is not in general fully faithful.

Encoding. 𝔻ata is `HData 𝒯` over the vertical category `Schema 𝒯`, with the pseudo double
category structure `HData.dataDouble` (D8.13).  Having extensive collages is Definition 2.24,
`Double.HasExtensiveCollages`.  As in `P8_31_not_ff` (the general-case remark), the typeside `𝒯` is
existentially quantified: some typeside `𝒯` gives a 𝔻ata that is not extensive.

Proof: extensive collages give (Prop 2.23) that `U_{i_R}` is cartesian, i.e. `i_R` induces
bijections on the type components; this is refuted by the `NotFF` example.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

namespace HData

open Bimodule

attribute [local instance] dataDouble

/-- **Proposition 8.31 (second sentence of the Note).** 𝔻ata does not have extensive collages
(for some typeside `𝒯`; the same `𝒯 = Fin 2` as in `P8_31_not_ff`). -/
theorem P8_31_not_extensive :
    ∃ (𝒯 : Type) (_ : SmallCategory 𝒯),
      ¬ Double.HasExtensiveCollages.{0} (Schema 𝒯) (HData 𝒯) := by
  refine ⟨NotFF.T2, inferInstance, ?_⟩
  intro h
  let M := NotFF.mapp.companion
  have hcol : Double.IsCollage (V := Schema NotFF.T2) (H := HData NotFF.T2) M (iR M) (iS M)
      (muCell M) := by
    intro Y fA fB φ
    obtain ⟨φbar, ⟨hF, hG, hφ⟩, huniq⟩ := P8_31_double M Y φ
    refine ⟨φbar, ⟨hF, hG, hφ.symm⟩, ?_⟩
    rintro ψ ⟨h₁, h₂, hψ⟩
    exact huniq ψ ⟨h₁, h₂, hψ.symm⟩
  let cM : Double.ChosenCollage (V := Schema NotFF.T2) (H := HData NotFF.T2) M :=
    { X := colSchema M, i0 := iR M, i1 := iS M, μ := muCell M, isCollage := hcol
      c0 := (data_companion_conjoint (iR M)).1.choose
      c1 := (data_companion_conjoint (iS M)).1.choose
      j0 := (data_companion_conjoint (iR M)).2.choose
      j1 := (data_companion_conjoint (iS M)).2.choose }
  have h1 := (Double.E2_23_tfae h.hasLocalInitial cM).out 1 2
  have hc : Double.IsCartesian (V := Schema NotFF.T2) (H := HData NotFF.T2)
      (Double.PseudoDoubleCat.hU (iR M)) := (h1.1 (h.cond223 M cM)).1
  have hb := ((C8_23_dataDouble (HData.hU (iR M))).1 hc).2
  obtain ⟨y, -⟩ := (hb ⟨⟨⟩⟩ (0 : Fin 2)).2
    (show ((coyoneda.obj (op (0 : Fin 2))).obj (0 : Fin 2)) from 𝟙 (0 : Fin 2))
  have y' : (1 : Fin 2) ⟶ 0 := y
  exact absurd (leOfHom y') (by decide)

end HData

end AlgDB

