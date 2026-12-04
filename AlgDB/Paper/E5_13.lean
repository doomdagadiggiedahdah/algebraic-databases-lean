import AlgDB.Paper.E5_8

/-!
# Example 5.13: the schema `T ⊇ S` and the inclusion `G : S → T`

Paper, Example 5.13, paraphrased: T has a new entity QR, with edges f : QR → Emp and g : QR → Dept, and observable equations q.f.sal ≤ q.g.sec.sal = ⊤ and q.f.wrk.name = Admin. This gives a schema inclusion G : S → T, which restricts to the identity on the Type side.
(`ref/paper.txt`, lines 2728-2782)

Semantic stand-in `T`, `G` in `AlgDB/Tests/Examples.lean`. Oracle check
(`oracle/cql/e5_8_13_free.cql`: free `T`-instance on one `QR` generator): `QR 1`, `Emp 6`,
`Dept 2` rows, agreeing with the hom-set sizes of `T_e` below.
-/

namespace AlgDB.Paper.E5_13

open CategoryTheory Opposite AlgDB.Tests AlgDB.Tests.Ex AlgDB.Paper.E5_8

/-- **Example 5.13** (entity category `T_e`): `QR → QR` 1, `QR → Emp` 6 (`f` then 4 paths, or `g`
then 2), `QR → Dept` 2, and `S_e` sits in `T_e` fully faithfully. -/
theorem E5_13_homs :
    Nat.card ((Ext.new : TOb) ⟶ Ext.new) = 1 ∧
    Nat.card ((Ext.new : TOb) ⟶ Ext.old SOb.emp) = 6 ∧
    Nat.card ((Ext.new : TOb) ⟶ Ext.old SOb.dept) = 2 ∧
    Nonempty inclT.FullyFaithful := by
  obtain ⟨h1, h2, h3, h4⟩ := E5_8_homs
  have hs1 : Nat.card ((Ext.new : TOb) ⟶ Ext.old SOb.emp) =
      Nat.card ((SOb.emp ⟶ SOb.emp) ⊕ (SOb.dept ⟶ SOb.emp)) := by
    refine Nat.card_congr
      { toFun := fun x => match x with
          | ⟨QGen.f, p⟩ => Sum.inl p
          | ⟨QGen.g, p⟩ => Sum.inr p
        invFun := fun x => match x with
          | Sum.inl p => ⟨QGen.f, p⟩
          | Sum.inr p => ⟨QGen.g, p⟩
        left_inv := by rintro ⟨_ | _, p⟩ <;> rfl
        right_inv := by rintro (p | p) <;> rfl }
  have hs2 : Nat.card ((Ext.new : TOb) ⟶ Ext.old SOb.dept) =
      Nat.card ((SOb.emp ⟶ SOb.dept) ⊕ (SOb.dept ⟶ SOb.dept)) := by
    refine Nat.card_congr
      { toFun := fun x => match x with
          | ⟨QGen.f, p⟩ => Sum.inl p
          | ⟨QGen.g, p⟩ => Sum.inr p
        invFun := fun x => match x with
          | Sum.inl p => ⟨QGen.f, p⟩
          | Sum.inr p => ⟨QGen.g, p⟩
        left_inv := by rintro ⟨_ | _, p⟩ <;> rfl
        right_inv := by rintro (p | p) <;> rfl }
  have f1 : Finite (SOb.emp ⟶ SOb.emp) := Nat.finite_of_card_ne_zero (by omega)
  have f2 : Finite (SOb.dept ⟶ SOb.emp) := Nat.finite_of_card_ne_zero (by omega)
  have f3 : Finite (SOb.emp ⟶ SOb.dept) := Nat.finite_of_card_ne_zero (by omega)
  have f4 : Finite (SOb.dept ⟶ SOb.dept) := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨?_, ?_, ?_, ⟨?_⟩⟩
  · exact Nat.card_unique (α := PUnit)
  · rw [hs1, Nat.card_sum]; omega
  · rw [hs2, Nat.card_sum]; omega
  · exact { preimage := fun f => f, map_preimage := fun _ => rfl, preimage_map := fun _ => rfl }

/-- **Example 5.13** (26): the two new observable equations hold of every `QR`-observation. -/
theorem E5_13_eqs (w : T.V.obj Ext.new) :
    asZ (w.1 (.old .emp) pf SAtt.sal) ≤ asZ (w.1 (.old .emp) (pg ≫ psec) SAtt.sal) ∧
      asS (w.1 (.old .dept) (pf ≫ pwrk) SAtt.name) = "Admin" := by
  exact w.2 Ext.new (𝟙 _)

/-- **Example 5.13**: `G` is the identity on the type side: observations from an old entity are the
same in `T` and `S` (there are no paths from `S`-entities to `QR`). -/
theorem E5_13_G (c : SOb) : Nonempty (T.V.obj (inclT.obj c) ≃ S.V.obj c) := by
  refine ⟨
    { toFun := fun w => ⟨fun d p a => w.1 (.old d) p a, fun d p => w.2 (.old d) p⟩
      invFun := fun v => ⟨fun d => match d with
          | .old d' => fun p a => v.1 d' p a
          | .new => fun p => p.elim, fun d p => by
        cases d with
        | old d' => exact v.2 d' p
        | new => exact p.elim⟩
      left_inv := fun w => by
        refine Subtype.ext (funext fun d => ?_)
        cases d with
        | old d' => rfl
        | new => exact funext fun p => p.elim
      right_inv := fun v => rfl }⟩

end AlgDB.Paper.E5_13
