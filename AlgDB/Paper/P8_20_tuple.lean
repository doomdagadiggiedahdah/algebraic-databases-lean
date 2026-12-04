import AlgDB.Paper.P8_20_tensor

/-!
# P8.20, step 4: adding `M_r` (sub-lemma)

`BimTuple R S` is the comma category of `TensorTriple R S` under `R_o` along the type part:
an object of `StructuredArrow R.O (P2 R S)` is a `TensorTriple` `X` with `R_o ⟶ X.Mt ⋙ ι`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace P8_20

variable (R S : Schema 𝒯)

namespace TupleEquiv

variable {R S}

/-- `(X, Mr) ↦ ⟨X.Me, X.Mt, X.Mo, Mr⟩`. -/
noncomputable def toTuple : StructuredArrow R.O (TensorTriple.P2 R S) ⥤ BimTuple R S where
  obj X := ⟨X.right.Me, X.right.Mt, X.right.Mo, X.hom⟩
  map {X Y} f := ⟨f.right.θe, f.right.θt, f.right.comm, StructuredArrow.w f⟩
  map_id _ := BimTuple.Hom.ext rfl rfl
  map_comp _ _ := BimTuple.Hom.ext rfl rfl

/-- `⟨Me, Mt, Mo, Mr⟩ ↦ (⟨Me, Mt, Mo⟩, Mr)`. -/
noncomputable def fromTuple : BimTuple R S ⥤ StructuredArrow R.O (TensorTriple.P2 R S) where
  obj B := StructuredArrow.mk (Y := (⟨B.Me, B.Mt, B.Mo⟩ : TensorTriple R S)) B.Mr
  map {B B'} f := StructuredArrow.homMk ⟨f.θe, f.θt, f.commo⟩ f.commr
  map_id _ := StructuredArrow.hom_ext _ _ (TensorTriple.Hom.ext rfl rfl)
  map_comp _ _ := StructuredArrow.hom_ext _ _ (TensorTriple.Hom.ext rfl rfl)

end TupleEquiv

open TupleEquiv in
/-- **Sub-lemma P8_20_tuple (easy-medium).** `StructuredArrow R.O (P2 R S) ≌ BimTuple R S`,
over the `M_e` and `M_t` projections. Bookkeeping only: `(X, Mr) ↦ ⟨X.Me, X.Mt, X.Mo, Mr⟩`
and back; `StructuredArrow.homMk`, `StructuredArrow.w`. -/
theorem arrow_equiv_tuple :
    ∃ e : StructuredArrow R.O (TensorTriple.P2 R S) ≌ BimTuple R S,
      Nonempty (e.functor ⋙ BimTuple.projMe ≅
        StructuredArrow.proj R.O (TensorTriple.P2 R S) ⋙ TensorTriple.projMe) ∧
      Nonempty (e.functor ⋙ BimTuple.projMt ≅
        StructuredArrow.proj R.O (TensorTriple.P2 R S) ⋙ TensorTriple.projMt) := by
  refine ⟨CategoryTheory.Equivalence.mk toTuple fromTuple
    (NatIso.ofComponents (fun X => StructuredArrow.isoMk (Iso.refl _) (by
        show X.hom ≫ (TensorTriple.P2 R S).map (𝟙 X.right) = X.hom
        rw [CategoryTheory.Functor.map_id, Category.comp_id]))
      (fun f => StructuredArrow.hom_ext _ _ (TensorTriple.Hom.ext (by simp; rfl) (by simp; rfl))))
    (NatIso.ofComponents (fun B => Iso.refl _)
      (fun f => BimTuple.Hom.ext (by simp; rfl) (by simp; rfl))),
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp; rfl)⟩,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp; rfl)⟩⟩

end P8_20

end AlgDB
