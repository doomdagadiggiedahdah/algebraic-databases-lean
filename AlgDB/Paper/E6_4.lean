import AlgDB.Paper.D6_5

/-!
# Example 6.4: the ground instance J̄

Paper, Example 6.4 (`ref/paper.txt` 2981-2983). Let S be as in Example 5.8. Another S-instance J̄ is obtained from J by removing e7 from J̄(Emp), with type algebra J̄t = J̄ ∘ iT equal to κ, the algebra of constants from Example 3.4. Both J and J̄ are used later.

Encoding. J̄ already exists as a real def in `D6_5.lean`: table data `JbardataOf m` over the
type model `MtBar` of the empty presentation (`J̄_t = κ`), and the instance `JbarOf m h`.
Erratum (see `Jbar_literal_illdefined`): in J, `e6.mgr = e7`, so "J minus e7" has no `mgr` for
`e6`; the paper leaves the repair unspecified. `m` is that repair (`e6.mgr := m`), and `h` that
the data satisfies the schema equations (`ValidRepair m`, equivalently `m ∈ {e4, e6}` by
`validRepair_iff`). The statements below are therefore about every valid repair.
-/

universe u

namespace AlgDB.Paper.E6_17_paper

open AlgDB.Syntax AlgDB.Syntax.E58 SchemaPres CategoryTheory Limits Opposite

/-- (6.4, l.2981: introduces J̄ as a second S-instance) J̄ exists: some repair of `e6.mgr` makes the
table data satisfy all equations of `S`, so `JbarOf m h` is an S-instance. -/
theorem E6_4_exists_instance : ∃ m : Fin 6, ValidRepair m :=
  ⟨3, (validRepair_iff 3).2 (Or.inl rfl)⟩

/-- (6.4, l.2981-2982: J̄ is J with e7 removed from J̄(Emp)) `J̄(Emp)` has
exactly six elements, `e1..e6`. -/
theorem E6_4_emp (m : Fin 6) (h : ValidRepair m) :
    Nonempty (((JbarOf m h).obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.emp))) ≃ Fin 6) :=
  ⟨(JbardataOf m).sortEquiv h (.inl Ent58.emp)⟩

/-- (6.4, l.2981-2982: J̄ is J with e7 removed) `J̄(Dept)` is `J(Dept)`, three departments. -/
theorem E6_4_dept (m : Fin 6) (h : ValidRepair m) :
    Nonempty (((JbarOf m h).obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.dept))) ≃ Fin 3) :=
  ⟨(JbardataOf m).sortEquiv h (.inl Ent58.dept)⟩

/-- (6.4, l.2981-2982: J̄ is J with e7 removed) the columns `wrk` and `sec`
agree with J's on `e1..e6` (and `mgr` on `e1..e5`; `e6.mgr` is the repair, see erratum). -/
theorem E6_4_same_as_J (m : Fin 6) :
    (∀ i : Fin 6, (JbardataOf m).edge (a := Ent58.emp) (b := Ent58.dept) Edge58.wrk i =
        J58data.edge (a := Ent58.emp) (b := Ent58.dept) Edge58.wrk i.castSucc) ∧
    (∀ i : Fin 3, ((JbardataOf m).edge (a := Ent58.dept) (b := Ent58.emp) Edge58.sec i).castSucc =
        J58data.edge (a := Ent58.dept) (b := Ent58.emp) Edge58.sec i) ∧
    (∀ i : Fin 6, i ≠ 5 → ((JbardataOf m).edge (a := Ent58.emp) (b := Ent58.emp) Edge58.mgr i).castSucc =
        J58data.edge (a := Ent58.emp) (b := Ent58.emp) Edge58.mgr i.castSucc) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩ <;>
    fin_cases i <;> first | rfl | exact absurd rfl hi | (simp at hi)

/-- (6.4, l.2982: the type algebra of J̄ is κ, the constants algebra of
Example 3.4) the type algebra of `J̄` is `κ = y(1)`. -/
theorem E6_4_typeAlg_kappa (m : Fin 6) (h : ValidRepair m) :
    haveI : HasFiniteProducts (CxtE ES) := CxtE.hasFiniteProducts ES
    Nonempty ((JbarOf m h).typeAlg ≅ (AlgDB.yAlg (CxtE ES)).obj (op (⊤_ (CxtE ES)))) := by
  haveI : HasFiniteProducts (CxtE ES) := CxtE.hasFiniteProducts ES
  obtain ⟨hk⟩ := AlgDB.kappa_isInitial (CxtE ES)
  obtain ⟨hI⟩ := Jbar_ground m h
  exact ⟨hI.uniqueUpToIso hk⟩

/-- (6.5, l.2984-2986: J̄ of Example 6.4 is a ground instance) -/
theorem E6_4_ground (m : Fin 6) (h : ValidRepair m) : AlgDB.IsGround (JbarOf m h) :=
  Jbar_ground m h

/-- (6.4, l.2981-2982: J̄ is J with e7 removed) at the level of the
instances: `J̄(Emp) ≃ J(Emp) ∖ {e7}` (`e7` is index 6 under `J58_emp`) and `J̄(Dept) ≃ J(Dept)`. -/
theorem E6_4_emp_dept_instance (m : Fin 6) (h : ValidRepair m) :
    Nonempty (((JbarOf m h).obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.emp))) ≃
      {x : J58.obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.emp)) // J58_emp x ≠ 6}) ∧
    Nonempty (((JbarOf m h).obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.dept))) ≃
      J58.obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.dept))) := by
  have e6 : Fin 6 ≃ {b : Fin 7 // b ≠ 6} :=
    { toFun := fun i => ⟨i.castSucc, fun hc => by
        have h7 := i.isLt
        have := congrArg Fin.val hc
        simp at this
        omega⟩
      invFun := fun x => ⟨x.1.val, by
        have h1 := x.2
        have h2 := x.1.isLt
        have h3 : x.1.val ≠ 6 := fun hc => x.2 (Fin.ext hc)
        omega⟩
      left_inv := fun i => by ext; simp
      right_inv := fun x => by
        apply Subtype.ext
        apply Fin.ext
        simp }
  exact ⟨⟨(JbardataOf m).sortEquiv h (.inl Ent58.emp) |>.trans
      (e6.trans (Equiv.subtypeEquiv (p := fun x => J58_emp x ≠ 6) (q := fun b => b ≠ 6)
        J58_emp (fun _ => Iff.rfl)).symm)⟩,
    ⟨(JbardataOf m).sortEquiv h (.inl Ent58.dept) |>.trans J58_dept.symm⟩⟩

/-- (6.4, l.2981-2982 with Ex 6.3 / Fig 4, l.2954-2980: J̄ is J with e7 removed) the attribute
columns `sal`, `last`, `name` of `J̄` agree with those of `J` on every employee other than `e7` and
on every department. The two type algebras (`κ` for `J̄`, `J_t` for `J`) are related honestly:
both values are the denotation of the same constant (`numCbar n` in `κ`, `numC n` in `J_t`;
`strCbar s`, `strC s` likewise), with the values read off Fig 4. -/
theorem E6_4_attributes_same_as_J (m : Fin 6) :
    (∀ i : Fin 6, ∃ n : ℤ, n = ![250, 200, 300, 400, 100, 150] i ∧
        (JbardataOf m).att Att58.sal i = numCbar n ∧ J58data.att Att58.sal i.castSucc = numC n) ∧
    (∀ i : Fin 6, ∃ s : String,
        s = ![ "Gauss", "Noether", "Einstein", "Turing", "Newton", "Euclid"] i ∧
        (JbardataOf m).att Att58.last i = strCbar s ∧ J58data.att Att58.last i.castSucc = strC s) ∧
    (∀ i : Fin 3, ∃ s : String, s = !["HR", "Admin", "IT"] i ∧
        (JbardataOf m).att Att58.name i = strCbar s ∧ J58data.att Att58.name i = strC s) := by
  refine ⟨fun i => ⟨_, rfl, ?_, ?_⟩, fun i => ⟨_, rfl, ?_, ?_⟩, fun i => ⟨_, rfl, ?_, ?_⟩⟩ <;>
    fin_cases i <;> rfl

/-- (6.4, l.2981-2982) cardinalities at the instance level: `|J̄(Emp)| = 6` (e1..e6),
`|J̄(Dept)| = 3`. -/
theorem E6_4_card (m : Fin 6) (h : ValidRepair m) :
    Nat.card ((JbarOf m h).obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.emp))) = 6 ∧
    Nat.card ((JbarOf m h).obj.obj ((AlgDB.Syntax.E58).sortObj ES (.inl Ent58.dept))) = 3 := by
  obtain ⟨e⟩ := E6_4_emp m h
  obtain ⟨d⟩ := E6_4_dept m h
  rw [Nat.card_congr e, Nat.card_congr d]
  simp

end AlgDB.Paper.E6_17_paper
