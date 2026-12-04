import AlgDB.Paper.D9_2
import AlgDB.Pres.Twin
import AlgDB.Paper.E4_9

/-!
# E9.3: an example query on the schema of Example 5.8

`ref/paper.txt` lines 5573-5591 (§9.3):

Example 9.3: over the schema S of Example 5.8, the query Q has FOR clause e : Emp, d : Dept; WHERE clause e.wrk.name = Admin together with (e.sal ≤ d.sec.sal) = ⊤; and RETURN clause emp_last := e.last, dept_name := d.name, diff := d.sec.sal − e.sal. So Q_f = (e : Emp, d : Dept), Q_w consists of the two WHERE equations, Q_a = (emp_last : Str, dept_name : Str, diff : Int), and Q_r : Q_f → Q_a is the context morphism (Def 4.11) given by RETURN.

Formalisation ([PRES] layer, the paper's own presentation). The query is on `E58`, the [PRES]
form of Fig. 3 (`Pres/Twin.lean`).
* Fig. 2 has no subtraction, so `x − y` is written `x + (−y)`.
* The string constant `Admin` is the term `A.d.m.i.n` built from the letter constants of Fig. 2
  (`TypeSide.letterChar`: indices 0-25 are `a`-`z` and 26-51 are `A`-`Z`).
* Variable names are positional, as everywhere in the [PRES] layer:
  - `Q_f = (e, d)`;
  - `Q_a = (emp_last, dept_name, diff)`.
-/

namespace AlgDB.Paper.E9_3

open AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.TypeSide

/-- Terms over `Ξ̃` for Fig. 3. -/
abbrev Tm (Γ : Ctx E58.sig) (s : E58.sig.Srt) := Term E58.sig Γ s

variable {Γ : Ctx E58.sig}

/-- Foreign key `t.f`. -/
def fkT {a b : Ent58} (f : a ⟶ b) (t : Tm Γ (.inl a)) : Tm Γ (.inl b) :=
  Term.app (S := sig58.tilde) (.inl ⟨a, b, f⟩) (Term.args1 t)

/-- `t.sal`. -/
def salT (t : Tm Γ (.inl .emp)) : Tm Γ (.inr TSort.int) :=
  Term.app (S := sig58.tilde) (.inr (.inl Att58.sal)) (Term.args1 t)

/-- `t.last`. -/
def lastT (t : Tm Γ (.inl .emp)) : Tm Γ (.inr TSort.str) :=
  Term.app (S := sig58.tilde) (.inr (.inl Att58.last)) (Term.args1 t)

/-- `t.name`. -/
def nameT (t : Tm Γ (.inl .dept)) : Tm Γ (.inr TSort.str) :=
  Term.app (S := sig58.tilde) (.inr (.inl Att58.name)) (Term.args1 t)

/-- `x ≤ y`. -/
def leT (x y : Tm Γ (.inr TSort.int)) : Tm Γ (.inr TSort.bool) :=
  Term.app (S := sig58.tilde) (.inr (.inr TSym.le)) (Term.args2 x y)

/-- `x − y`, i.e. `x + (−y)`. -/
def subT (x y : Tm Γ (.inr TSort.int)) : Tm Γ (.inr TSort.int) :=
  Term.app (S := sig58.tilde) (.inr (.inr TSym.add))
    (Term.args2 x (Term.app (S := sig58.tilde) (.inr (.inr TSym.neg)) (Term.args1 y)))

/-- `⊤`. -/
def topT : Tm Γ (.inr TSort.bool) := Term.app (S := sig58.tilde) (.inr (.inr TSym.top)) Term.args0

/-- A closed typeside term, read over `Ξ̃` along `Type ⊆ Ξ̃`. -/
def liftC {s : TSort} (t : Term TypeSig [] s) : Tm Γ (.inr s) :=
  t.translate (Signature.Hom.toKHom sig58.inclSig)
    (fun _ (x : Var ([] : Ctx TypeSig) _) => nomatch x)

/-- The string `Admin` (`A`, `d`, `m`, `i`, `n` = letters 26, 3, 12, 8, 13). -/
def adminT : Tm Γ (.inr TSort.str) :=
  liftC (dot (lit 26) (dot (lit 3) (dot (lit 12) (dot (lit 8) (lit 13)))))

theorem admin_denote :
    Term.eval stdInterp (fun _ (x : Var ([] : Ctx TypeSig) _) => nomatch x)
      (dot (lit 26) (dot (lit 3) (dot (lit 12) (dot (lit 8) (lit 13)))) :
        Term TypeSig [] TSort.str) = "Admin" := by
  rfl

/-- FOR: `Q_f = (e : Emp, d : Dept)`. -/
def Qf : Ctx E58.sig := [.inl .emp, .inl .dept]

/-- The variable `e`. -/
def e : Tm Qf (.inl .emp) := .var .zero

/-- The variable `d`. -/
def d : Tm Qf (.inl .dept) := .var (.succ .zero)

/-- `Q_f ⊢ e.wrk.name = Admin`. -/
def whereAdmin : Equation E58.sig := ⟨Qf, .inr TSort.str, nameT (fkT Edge58.wrk e), adminT⟩

/-- `Q_f ⊢ (e.sal ≤ d.sec.sal) = ⊤`. -/
def whereSal : Equation E58.sig :=
  ⟨Qf, .inr TSort.bool, leT (salT e) (salT (fkT Edge58.sec d)), topT⟩

/-- WHERE: `Q_w`, the two equations. -/
def Qw : Set (Equation E58.sig) := {whereAdmin, whereSal}

theorem Qw_inCtx : Equation.SetInCtx Qw Qf := by
  rintro _ (rfl | rfl) <;> rfl

/-- `Q_a = (emp_last : Str, dept_name : Str, diff : Int)`. -/
def Qa : Ctx TypeSig := [TSort.str, TSort.str, TSort.int]

/-- RETURN: `Q_r = [emp_last := e.last, dept_name := d.name, diff := d.sec.sal − e.sal]`. -/
def Qr : CtxHom Qf (Qa.map Sum.inr) :=
  CtxHom.cons (lastT e) <| CtxHom.cons (nameT d) <|
    CtxHom.cons (subT (salT (fkT Edge58.sec d)) (salT e)) CtxHom.nil

/-- **Example 9.3.** The query `Q` on the schema of Example 5.8. -/
def Q93 : Query E58 := ⟨Qf, Qw, Qw_inCtx, Qa, Qr⟩

/-- The return variables `emp_last`, `dept_name`, `diff`. -/
def empLast : Var Q93.Qa TSort.str := .zero
@[inherit_doc empLast] def deptName : Var Q93.Qa TSort.str := .succ .zero
@[inherit_doc empLast] def diff : Var Q93.Qa TSort.int := .succ (.succ .zero)

/-- **9.3.** The RETURN clause, column by column. -/
theorem Q93_Qr :
    Q93.Qr (Var.map Sum.inr empLast) = lastT e ∧
    Q93.Qr (Var.map Sum.inr deptName) = nameT d ∧
    Q93.Qr (Var.map Sum.inr diff) = subT (salT (fkT Edge58.sec d)) (salT e) :=
  ⟨rfl, rfl, rfl⟩

end AlgDB.Paper.E9_3
