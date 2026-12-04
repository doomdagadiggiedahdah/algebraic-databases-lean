import AlgDB.Tests.Examples

/-!
# Example 5.8: the running schema `S` (Fig. 3)

Paper, Example 5.8, paraphrased: the entity category S_e is the free category on the subgraph Emp ⇄ Dept with mgr, wrk and sec, modulo mgr.mgr = mgr, mgr.wrk = wrk and sec.wrk = id, so that mgr.wrk.sec.mgr.wrk ≈ wrk. By the fourth equation sal ≤ mgr.sal = ⊤, the observable eq(d.name, Admin) is equivalent to (d.sec.sal ≤ d.sec.mgr.sal) ∧ eq(d.name, Admin).
(`ref/paper.txt`, lines 2571-2635)

Semantic stand-in `S : Pres SOb` in `AlgDB/Tests/NonTrivial.lean` (normal-form category `SOb`).
Oracle check (`oracle/cql/e5_8_13_free.cql`, CQL on the free instances over one `Emp` / one
`Dept` generator): row counts `Emp→Emp 4`, `Emp→Dept 1`, `Dept→Emp 2`, `Dept→Dept 1`
agree with the hom-set sizes below.
-/

namespace AlgDB.Paper.E5_8

open CategoryTheory Opposite AlgDB.Tests AlgDB.Tests.Ex

/-- Edges of `S_e` as morphisms of the category. -/
abbrev mgrE : (SOb.emp : SOb) ⟶ SOb.emp := SHom.mgr
@[inherit_doc mgrE] abbrev wrkE : (SOb.emp : SOb) ⟶ SOb.dept := SHom.wrk
@[inherit_doc mgrE] abbrev secE : (SOb.dept : SOb) ⟶ SOb.emp := SHom.sec
@[inherit_doc mgrE] abbrev secmE : (SOb.dept : SOb) ⟶ SOb.emp := SHom.secm

/-- Integer-valued observation. -/
abbrev asZ (x : Code.int.denote) : ℤ := x
/-- String-valued observation. -/
abbrev asS (x : Code.str.denote) : String := x

/-- **Example 5.8** (entity category): hom-set sizes of `S_e`, matching the free instances in CQL. -/
theorem E5_8_homs :
    Nat.card ((SOb.emp : SOb) ⟶ SOb.emp) = 4 ∧ Nat.card ((SOb.emp : SOb) ⟶ SOb.dept) = 1 ∧
    Nat.card ((SOb.dept : SOb) ⟶ SOb.emp) = 2 ∧ Nat.card ((SOb.dept : SOb) ⟶ SOb.dept) = 1 := by
  have e1 : ((SOb.emp : SOb) ⟶ SOb.emp) ≃ Fin 4 :=
    { toFun := fun f => match f with | SHom.idE => 0 | SHom.mgr => 1 | SHom.ws => 2 | SHom.wsm => 3
      invFun := fun i => match i with | 0 => SHom.idE | 1 => SHom.mgr | 2 => SHom.ws | 3 => SHom.wsm
      left_inv := fun f => by cases f <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have e2 : ((SOb.emp : SOb) ⟶ SOb.dept) ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => SHom.wrk
      left_inv := fun f => by cases f; rfl
      right_inv := fun i => by fin_cases i; rfl }
  have e3 : ((SOb.dept : SOb) ⟶ SOb.emp) ≃ Fin 2 :=
    { toFun := fun f => match f with | SHom.sec => 0 | SHom.secm => 1
      invFun := fun i => match i with | 0 => SHom.sec | 1 => SHom.secm
      left_inv := fun f => by cases f <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have e4 : ((SOb.dept : SOb) ⟶ SOb.dept) ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => SHom.idD
      left_inv := fun f => by cases f; rfl
      right_inv := fun i => by fin_cases i; rfl }
  simp only [Nat.card_congr e1, Nat.card_congr e2, Nat.card_congr e3, Nat.card_congr e4,
    Nat.card_eq_fintype_card, Fintype.card_fin, and_self]

/-- **Example 5.8**: `mgr.wrk.sec.mgr.wrk = wrk` in `S_e` (diagrammatic order). -/
theorem E5_8_path : mgrE ≫ wrkE ≫ secE ≫ mgrE ≫ wrkE = wrkE := by
  rfl

/-- **Example 5.8** (observables): `eq(d.name, Admin) = (d.sec.sal ≤ d.sec.mgr.sal) ∧ eq(d.name, Admin)`
as functions on the observation space of `Dept`. -/
theorem E5_8_obs (w : S.V.obj SOb.dept) :
    (asS (w.1 SOb.dept (𝟙 SOb.dept) SAtt.name) = "Admin") ↔
      (asZ (w.1 SOb.emp secE SAtt.sal) ≤ asZ (w.1 SOb.emp secmE SAtt.sal) ∧
        asS (w.1 SOb.dept (𝟙 SOb.dept) SAtt.name) = "Admin") := by
  have h : asZ (w.1 SOb.emp secE SAtt.sal) ≤ asZ (w.1 SOb.emp secmE SAtt.sal) :=
    w.2 SOb.emp secE
  exact ⟨fun hn => ⟨h, hn⟩, fun hh => hh.2⟩

end AlgDB.Paper.E5_8
