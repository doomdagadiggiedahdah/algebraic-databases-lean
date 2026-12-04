import AlgDB.Double.SimplexProp

/-!
# Extensive collages (D2.24)

Paper `ref/paper.txt` lines 1144-1155.  An equipment `𝔻` has *extensive collages* if
1. it has collages and local initial objects,
2. the equivalent conditions of Proposition 2.23 hold (we use condition 1: `u_M` is an iso in
   `M Simp M`, for every proarrow `M` and every chosen collage of `M`),
3. for all proarrows `M`, `N` the functor `M Res N` is an equivalence of categories.

Encoding: `M Res N` needs chosen collages, so (2) and (3) quantify over all `ChosenCollage`
data (`HasCollages` is only a Prop).  This is choice-independent up to isomorphism.
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable (V : Type u₁) [Category.{v₁} V] (H : Type u₂) [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- **Definition 2.24** (paper lines 1144-1155): `𝔻` is an equipment with extensive collages. -/
structure HasExtensiveCollages : Prop where
  /-- `𝔻` is an equipment. -/
  isEquipment : IsEquipment V H
  /-- (1) collages. -/
  hasCollages : HasCollages V H
  /-- (1) local initial objects. -/
  hasLocalInitial : HasLocalInitial.{w} V H
  /-- (2) condition 1 of Prop 2.23 (equivalent to the others by `E2_23_tfae`). -/
  cond223 : ∀ {A₀ A₁ : V} (M : ob A₀ ⟶ ob A₁) (cM : ChosenCollage M),
    IsIso (E2_23_u hasLocalInitial cM)
  /-- (3) `M Res N` is an equivalence of categories, for all chosen collages. -/
  res_equiv : ∀ {A₀ A₁ B₀ B₁ : V} (M : ob A₀ ⟶ ob A₁) (N : ob B₀ ⟶ ob B₁)
    (cM : ChosenCollage M) (cN : ChosenCollage N), (simplexRes cM cN).IsEquivalence

end AlgDB.Double
