import AlgDB.Paper.E6_17_paper

/-!
# Figure 5 (paper lines 3125-3185): the tables of the presented instance `I`

Stated about the REAL presented instance `AlgDB.Paper.E6_17_paper.I58 = P58.instSem ES presI`
(not the semantic twin of `E6_16`).

Row indexing (task order): `Fin 6` for `Emp` = `e, e.mgr, e.wrk.sec, e.wrk.sec.mgr, d.sec, d.sec.mgr`;
`Fin 2` for `Dept` = `e.wrk, d`.  The figure lists the Emp rows in the order
`e, e.mgr, d.sec, d.sec.mgr, e.wrk.sec, e.wrk.sec.mgr`; only the order differs.

Encoding: a row is an element of `I58.obj.obj (P58.sortObj ES (.inl _))` built from the generator
elements (`genElem`) by the edge maps `mgrM / wrkM / secM`; a cell is the image of a row under
`I58.obj.map (P58.attObs α)` (attribute cells) or under the edge maps (wrk / mgr / sec cells).
Labelled terms in the figure (`e.last`, `d.sec.sal`, ...) are the type-part elements `elt presI t`
of the ground term `t` over `Σ + Γ`; `Admin` is the string constant.

Cells not stated: the figure prints "..." for cells of rows `e.wrk.sec`, `e.wrk.sec.mgr`
(`last`: last row; `mgr`, `sal`: last two rows).  They are stated here as the
pattern-completed terms (`x.last`, `x.mgr`, `x.sal`); the figure's "..." is not a claim of
distinctness, and no distinctness of the type-part labels is stated (the figure makes none).
-/

namespace AlgDB.Paper.E6_17_paper

open AlgDB.Syntax AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith AlgDB.Syntax.E58 SchemaPres AlgDB.Syntax.AlgPresentation
open CategoryTheory

/-- Carrier of `I(Emp)`. -/
abbrev F5Emp : Type := I58.obj.obj (P58.sortObj ES (.inl Ent58.emp))
/-- Carrier of `I(Dept)`. -/
abbrev F5Dept : Type := I58.obj.obj (P58.sortObj ES (.inl Ent58.dept))

/-- The generator `e : Emp`. -/
noncomputable def F5_e : F5Emp := genElem presI (s := .inl Ent58.emp) .zero
/-- The generator `d : Dept`. -/
noncomputable def F5_d : F5Dept := genElem presI (s := .inl Ent58.dept) (.succ .zero)

/-- The six named Emp rows of Fig. 5, as evaluations of the terms
`e, e.mgr, e.wrk.sec, e.wrk.sec.mgr, d.sec, d.sec.mgr`. -/
noncomputable def F5_empRow : Fin 6 → F5Emp
  | 0 => F5_e
  | 1 => mgrM presI F5_e
  | 2 => secM presI (wrkM presI F5_e)
  | 3 => mgrM presI (secM presI (wrkM presI F5_e))
  | 4 => secM presI F5_d
  | 5 => mgrM presI (secM presI F5_d)

/-- The two named Dept rows of Fig. 5: `e.wrk, d`. -/
noncomputable def F5_deptRow : Fin 2 → F5Dept
  | 0 => wrkM presI F5_e
  | 1 => F5_d

/-- The same six Emp rows as ground terms over `Σ + Γ_I` (the labels printed in the figure). -/
noncomputable def F5_empTerm : Fin 6 → Term (SigC presI) [] (.inl Ent58.emp)
  | 0 => cE
  | 1 => fkC Edge58.mgr cE
  | 2 => fkC Edge58.sec (fkC Edge58.wrk cE)
  | 3 => fkC Edge58.mgr (fkC Edge58.sec (fkC Edge58.wrk cE))
  | 4 => fkC Edge58.sec (cst (s := .inl Ent58.dept) (Var.succ Var.zero : Var presI.ctx _))
  | 5 => fkC Edge58.mgr (fkC Edge58.sec (cst (s := .inl Ent58.dept) (Var.succ Var.zero : Var presI.ctx _)))

/-- The two Dept rows as ground terms: `e.wrk, d`. -/
noncomputable def F5_deptTerm : Fin 2 → Term (SigC presI) [] (.inl Ent58.dept)
  | 0 => fkC Edge58.wrk cE
  | 1 => cst (s := .inl Ent58.dept) (Var.succ Var.zero : Var presI.ctx _)

/-- The string constant `Admin` as an element of the type part of `I`. -/
noncomputable def F5_admin : I58.obj.obj (P58.sortObj ES (.inr TSort.str)) :=
  elt presI (Term.subst (S := SigC presI) (Term.inclC presI.ctx (adminT (Γ := []))) (fun _ x => nomatch x))

/-- Attribute cell: the value of attribute `α` on a row. -/
noncomputable def F5_att (α : Att58) (r : I58.obj.obj (P58.sortObj ES (.inl (P58.prof.sig.src α)))) :
    I58.obj.obj (P58.sortObj ES (.inr (P58.prof.sig.tgt α))) :=
  I58.obj.map (P58.attObs (ES := ES) α) r

/-! ### Phase 2 helpers -/

theorem F5_att_elt (α : Att58) (t : Term (SigC presI) [] (.inl (P58.prof.sig.src α))) :
    F5_att α (elt presI t) = elt presI (attC' α t) := by
  unfold F5_att
  refine CategoryTheory.Quotient.sound _ (fun s x => ?_)
  cases x with
  | zero =>
    refine Provable.congr _ (fun s x => ?_)
    cases x with
    | zero => exact Provable.refl _
    | succ y => cases y
  | succ y => cases y

theorem F5_mgr_elt (t : Term (SigC presI) [] (.inl Ent58.emp)) :
    mgrM presI (elt presI t) = elt presI (fkC Edge58.mgr t) := edge_elt presI Edge58.mgr t
theorem F5_wrk_elt (t : Term (SigC presI) [] (.inl Ent58.emp)) :
    wrkM presI (elt presI t) = elt presI (fkC Edge58.wrk t) := edge_elt presI Edge58.wrk t
theorem F5_sec_elt (t : Term (SigC presI) [] (.inl Ent58.dept)) :
    secM presI (elt presI t) = elt presI (fkC Edge58.sec t) := edge_elt presI Edge58.sec t

theorem F5_e_eq : F5_e = elt presI cE := genElem_eq presI _
theorem F5_d_eq : F5_d = elt presI (cst (s := .inl Ent58.dept) (Var.succ Var.zero : Var presI.ctx _)) :=
  genElem_eq presI _

theorem F5_empRow_term (i : Fin 6) : F5_empRow i = elt presI (F5_empTerm i) := by
  match i with
  | 0 => simp only [F5_empRow, F5_empTerm]; exact F5_e_eq
  | 1 => simp only [F5_empRow, F5_empTerm]; erw [F5_e_eq, F5_mgr_elt]
  | 2 => simp only [F5_empRow, F5_empTerm]; erw [F5_e_eq, F5_wrk_elt, F5_sec_elt]
  | 3 => simp only [F5_empRow, F5_empTerm]; erw [F5_e_eq, F5_wrk_elt, F5_sec_elt, F5_mgr_elt]
  | 4 => simp only [F5_empRow, F5_empTerm]; erw [F5_d_eq, F5_sec_elt]
  | 5 => simp only [F5_empRow, F5_empTerm]; erw [F5_d_eq, F5_sec_elt, F5_mgr_elt]

theorem F5_deptRow_term (j : Fin 2) : F5_deptRow j = elt presI (F5_deptTerm j) := by
  match j with
  | 0 => simp only [F5_deptRow, F5_deptTerm]; erw [F5_e_eq, F5_wrk_elt]
  | 1 => simp only [F5_deptRow, F5_deptTerm]; exact F5_d_eq

/-! ### Bijectivity helpers: values of the three transforms `I → J` on the named rows -/

open AlgDB.Tests.Ex in
/-- Index values (in `Fin 7`) of the named Emp rows under a transform with generator values `p`. -/
def F5_valE (p : Fin 7 × Fin 3) : Fin 6 → Fin 7 :=
  ![p.1, jmgr p.1, jsec (jwrk p.1), jmgr (jsec (jwrk p.1)), jsec p.2, jmgr (jsec p.2)]

open AlgDB.Tests.Ex in
/-- Index values (in `Fin 3`) of the named Dept rows. -/
def F5_valD (p : Fin 7 × Fin 3) : Fin 2 → Fin 3 := ![jwrk p.1, p.2]

theorem F5_hom_emp (f : I58 ⟶ J58) (i : Fin 6) :
    J58_emp (f.hom.app _ (F5_empRow i)) = F5_valE (evalGen f) i := by
  match i with
  | 0 => rfl
  | 1 => exact hom_mgr f _
  | 2 => exact (hom_sec f _).trans (congrArg _ (hom_wrk f _))
  | 3 => exact (hom_mgr f _).trans (congrArg _ ((hom_sec f _).trans (congrArg _ (hom_wrk f _))))
  | 4 => exact hom_sec f _
  | 5 => exact (hom_mgr f _).trans (congrArg _ (hom_sec f _))

theorem F5_hom_dept (f : I58 ⟶ J58) (j : Fin 2) :
    J58_dept (f.hom.app _ (F5_deptRow j)) = F5_valD (evalGen f) j := by
  match j with
  | 0 => exact hom_wrk f _
  | 1 => rfl

theorem F5_three (p : Fin 7 × Fin 3) (hp : p = (5, 0) ∨ p = (1, 0) ∨ p = (5, 1)) :
    ∃ f : I58 ⟶ J58, evalGen f = p := by
  have : p ∈ Set.range evalGen := by rw [E6_17_paper_range]; exact hp
  exact this

theorem F5_valE_sep : ∀ i j : Fin 6, F5_valE (5, 0) i = F5_valE (5, 0) j →
    F5_valE (1, 0) i = F5_valE (1, 0) j → F5_valE (5, 1) i = F5_valE (5, 1) j → i = j := by
  decide +kernel

theorem F5_valD_sep : ∀ i j : Fin 2, F5_valD (5, 0) i = F5_valD (5, 0) j →
    F5_valD (1, 0) i = F5_valD (1, 0) j → F5_valD (5, 1) i = F5_valD (5, 1) j → i = j := by
  decide +kernel

theorem F5_valE_eq (p : Fin 7 × Fin 3) (hp : p = (5, 0) ∨ p = (1, 0) ∨ p = (5, 1)) {i j : Fin 6}
    (h : F5_empRow i = F5_empRow j) : F5_valE p i = F5_valE p j := by
  obtain ⟨f, hf⟩ := F5_three p hp
  rw [← hf, ← F5_hom_emp, ← F5_hom_emp, h]

theorem F5_valD_eq (p : Fin 7 × Fin 3) (hp : p = (5, 0) ∨ p = (1, 0) ∨ p = (5, 1)) {i j : Fin 2}
    (h : F5_deptRow i = F5_deptRow j) : F5_valD p i = F5_valD p j := by
  obtain ⟨f, hf⟩ := F5_three p hp
  rw [← hf, ← F5_hom_dept, ← F5_hom_dept, h]

theorem F5_emp_surj : Function.Surjective F5_empRow := by
  intro x
  obtain ⟨t, rfl⟩ := elt_surj presI x
  rcases (gen_good t : GoodE _) with h | h | h | h | h | h
  exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩, ⟨4, h.symm⟩, ⟨5, h.symm⟩]

theorem F5_dept_surj : Function.Surjective F5_deptRow := by
  intro x
  obtain ⟨t, rfl⟩ := elt_surj presI x
  rcases (gen_good t : GoodD _) with h | h
  exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩]

/-- **Fig. 5, Emp rows**: `I(Emp) ≃ Fin 6` with the six named terms
`e, e.mgr, e.wrk.sec, e.wrk.sec.mgr, d.sec, d.sec.mgr` (pairwise distinct, and exhaustive). -/
theorem Fig5_emp_bijective : Function.Bijective F5_empRow :=
  ⟨fun _ _ h => F5_valE_sep _ _ (F5_valE_eq _ (Or.inl rfl) h) (F5_valE_eq _ (Or.inr (Or.inl rfl)) h)
    (F5_valE_eq _ (Or.inr (Or.inr rfl)) h), F5_emp_surj⟩

/-- **Fig. 5, Dept rows**: `I(Dept) ≃ Fin 2` with the two named terms `e.wrk, d`. -/
theorem Fig5_dept_bijective : Function.Bijective F5_deptRow :=
  ⟨fun _ _ h => F5_valD_sep _ _ (F5_valD_eq _ (Or.inl rfl) h) (F5_valD_eq _ (Or.inr (Or.inl rfl)) h)
    (F5_valD_eq _ (Or.inr (Or.inr rfl)) h), F5_dept_surj⟩

/-- The named rows are the evaluations of the printed ground terms. -/
theorem Fig5_rows_are_terms :
    (∀ i, F5_empRow i = elt presI (F5_empTerm i)) ∧ (∀ j, F5_deptRow j = elt presI (F5_deptTerm j)) :=
  ⟨F5_empRow_term, F5_deptRow_term⟩

/-- **Fig. 5, Emp columns `last`, `sal`** (type part): on row `x` the cell is the labelled term
`x.last`, resp. `x.sal` (e.g. `e.mgr.last`, `d.sec.mgr.sal`). Rows `e.wrk.sec(.mgr)` print "..." in
the figure; stated with the pattern-completed labels. -/
theorem Fig5_emp_last_sal (i : Fin 6) :
    F5_att Att58.last (F5_empRow i) = elt presI (attC' Att58.last (F5_empTerm i)) ∧
    F5_att Att58.sal (F5_empRow i) = elt presI (attC' Att58.sal (F5_empTerm i)) := by
  rw [F5_empRow_term]; exact ⟨F5_att_elt _ _, F5_att_elt _ _⟩

/-- **Fig. 5, Emp column `wrk`**: `e.wrk, e.wrk, e.wrk, e.wrk, d, d` for rows
`e, e.mgr, e.wrk.sec, e.wrk.sec.mgr, d.sec, d.sec.mgr` (the figure prints `d.sec.wrk = d` for `d.sec`;
the `e.wrk.sec.mgr` cell is "..." in the figure). -/
theorem Fig5_emp_wrk :
    wrkM presI (F5_empRow 0) = F5_deptRow 0 ∧ wrkM presI (F5_empRow 1) = F5_deptRow 0 ∧
    wrkM presI (F5_empRow 2) = F5_deptRow 0 ∧ wrkM presI (F5_empRow 3) = F5_deptRow 0 ∧
    wrkM presI (F5_empRow 4) = F5_deptRow 1 ∧ wrkM presI (F5_empRow 5) = F5_deptRow 1 :=
  ⟨rfl, L_wm presI _, L_ws presI _, (L_wm presI _).trans (L_ws presI _), L_ws presI _,
    (L_wm presI _).trans (L_ws presI _)⟩

/-- **Fig. 5, Emp column `mgr`**: `e.mgr, e.mgr, e.wrk.sec.mgr, e.wrk.sec.mgr, d.sec.mgr, d.sec.mgr`
(figure: `e.mgr, e.mgr, d.sec.mgr, d.sec.mgr`, last two cells "..." = pattern-completed). -/
theorem Fig5_emp_mgr :
    mgrM presI (F5_empRow 0) = F5_empRow 1 ∧ mgrM presI (F5_empRow 1) = F5_empRow 1 ∧
    mgrM presI (F5_empRow 2) = F5_empRow 3 ∧ mgrM presI (F5_empRow 3) = F5_empRow 3 ∧
    mgrM presI (F5_empRow 4) = F5_empRow 5 ∧ mgrM presI (F5_empRow 5) = F5_empRow 5 :=
  ⟨rfl, L_mm presI _, rfl, L_mm presI _, rfl, L_mm presI _⟩

/-- **Fig. 5, Dept columns**: `name`: `d.name` on row `d`, `Admin` on row `e.wrk`;
`sec`: `e.wrk.sec` on row `e.wrk`, `d.sec` on row `d`. -/
theorem Fig5_dept_cells :
    F5_att Att58.name (F5_deptRow 0) = F5_admin ∧
    F5_att Att58.name (F5_deptRow 1) = elt presI (attC' Att58.name (F5_deptTerm 1)) ∧
    secM presI (F5_deptRow 0) = F5_empRow 2 ∧ secM presI (F5_deptRow 1) = F5_empRow 4 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [F5_deptRow_term]; erw [F5_att_elt]
    unfold F5_admin
    refine elt_eq ?_
    have h1 := ax1
    have h2 := admin_closed (X := presI) (Γ := GamI) (Γ' := []) (fun _ x => (Term.var x).toConst)
      (fun _ x => nomatch x)
    exact (congrArg (fun r => Provable (fullEqns (P58.Etot ES) presI) (attC' (X := presI) Att58.name (fkC Edge58.wrk cE)) r) h2).mp h1
  · rw [F5_deptRow_term]; exact F5_att_elt _ _

end AlgDB.Paper.E6_17_paper
