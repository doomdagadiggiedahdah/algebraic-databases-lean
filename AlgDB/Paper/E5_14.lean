import AlgDB.Paper.E5_8

/-!
# Example 5.14: the schema `R` and the mapping `F : R → T`

Paper, Example 5.14, paraphrased: R has one entity A with attributes diff : Int, emp_last : Str and dept_name : Str, and no equations. F sends A ↦ QR, diff ↦ g.sec.sal − f.sal, emp_last ↦ f.last, and dept_name ↦ g.name.
(`ref/paper.txt`, lines 2783-2830)

Semantic stand-in `R`, `F` in `AlgDB/Tests/Examples.lean`. There is no table to count; the
instance-level consequences are tested in Example 7.10. Checkable here: `R` has no equations
(its observation space is all triples), `F` sends `A` to `QR`, and the `T`-equation
`f.sal ≤ g.sec.sal` makes the image of `diff` nonnegative.
-/

namespace AlgDB.Paper.E5_14

open CategoryTheory Opposite AlgDB.Tests AlgDB.Tests.Ex AlgDB.Paper.E5_8

/-- **Example 5.14**: `R` imposes no equations, and `F` is `A ↦ QR`. -/
theorem E5_14_R :
    Nonempty (R.V.obj ⟨⟨⟩⟩ ≃ ℤ × String × String) ∧ F.E.obj ⟨⟨⟩⟩ = Ext.new := by
  refine ⟨⟨?_⟩, rfl⟩
  exact
    { toFun := fun w => (asZ (w.1 ⟨⟨⟩⟩ (𝟙 _) .diff), asS (w.1 ⟨⟨⟩⟩ (𝟙 _) .empLast),
        asS (w.1 ⟨⟨⟩⟩ (𝟙 _) .deptName))
      invFun := fun x => ⟨fun _ _ a => match a with
        | .diff => x.1 | .empLast => x.2.1 | .deptName => x.2.2, fun _ _ => trivial⟩
      left_inv := fun w => by
        refine Subtype.ext (funext fun d => funext fun p => funext fun a => ?_)
        obtain ⟨⟨⟩⟩ := d
        rw [Subsingleton.elim p (𝟙 _)]
        cases a <;> rfl
      right_inv := fun x => rfl }

/-- **Example 5.14**: `F(diff) = g.sec.sal − f.sal` is `≥ 0` on every `QR`-observation. -/
theorem E5_14_diff (w : T.V.obj Ext.new) :
    0 ≤ asZ (w.1 (.old .emp) (pg ≫ psec) SAtt.sal) - asZ (w.1 (.old .emp) pf SAtt.sal) := by
  have h : asZ (w.1 (.old .emp) pf SAtt.sal) ≤ asZ (w.1 (.old .emp) (pg ≫ psec) SAtt.sal) :=
    (w.2 Ext.new (𝟙 _)).1
  exact sub_nonneg.2 h

end AlgDB.Paper.E5_14
