import AlgDB.Paper.E9_5
import AlgDB.Paper.E6_18

/-!
# E9.9: an uber-query (For-Where-Keys-Return)

`ref/paper.txt` lines 5728-5800 (§9.9):

Here we describe a bimodule N : L ⇸ S, where L has entities A and A′, an arrow f : A′ → A, attributes dept_name : A → Str, diff : A → Int and last : A′ → Str, and S is the schema of (25). It is given by two instances I := N(A) and I′ := N(A′), a transform N(f) : I′ → I between them, and three terms diff, name and last of the required types in I and I′. This gives a functor L^op → S-Inst. Example 6.18 builds the two S-instances and the transform; we restate them in For-Where-Keys-Return syntax:
    A′ = FOR e′ : Emp; WHERE e′.wrk.name = Admin, e′.sal ≤ e′.wrk.sec.sal;
         KEYS f := Emp[e := e′, d := e′.wrk]; RETURN last := e′.last
    A  = FOR e : Emp, d : Dept; WHERE e.wrk.name = Admin, e.sal ≤ d.sec.sal;
         RETURN dept_name := e.wrk.name, diff := d.sec.sal − e.sal
For any S-instance J, applying Γ_N : S-Inst → L-Inst gives an L-instance. For the instance J of Example 6.3, Γ_N(J) has the A′ rows (0: last Euclid, f 3) and the A rows (1: HR, 100), (2: HR, 150), (3: Admin, 0).

PAPER ISSUES (flagged, not silently fixed):
* DIRECTION. f : A′ → A (A′ has the column f), so N : L^op → S-Inst gives N(f) : N(A) → N(A′),
  i.e. I → I′, not "I′ → I". The KEYS clause `[e := e′, d := e′.wrk]` is a context morphism
  `Γ_{A′} → Γ_A`, which also presents a transform I → I′ (Def 4.32). E6.18's corrected count
  (`E6_18_reverse`) agrees with this. Formalised: N(f) : I → I′.
* dept_name. With `WHERE e.wrk.name = Admin`, `dept_name := e.wrk.name` would be `Admin` in
  every row, but the table has HR, HR, Admin, which is `d.name` (as in E9.3/E9.5). Formalised:
  `dept_name := d.name`.
* WHERE in A′ is written `e′.sal ≤ e′.wrk.sec.sal`. As in E6.18/E9.3 it is read as
  `(e′.sal ≤ e′.wrk.sec.sal) = ⊤`.

[PRES] layer: the two component queries `QA`, `QA'` and the KEYS context morphism `keys` are given
in the paper's own syntax. Stated (sorried): `keys` respects the WHERE clauses, so it is a
morphism of presentations `⟨Γ_A⟩/W_A → ⟨Γ_{A′}⟩/W_{A′}` (`keys_hom`).
GAP: there is no [PRES] uber-query → bimodule construction. S9.4 handles only one-entity results,
and J has no [PRES] form (see E9.5). So `Γ_N(J)` is stated on the semantic twin:
* `L` is the twin of the result schema (entities `false = A′`, `true = A`, arrow `f`);
* `N0` is `I ↦ I′` (`N(A) = I` from E6.16, `N(A′) = I′` from E6.18, and `N(f)` is the KEYS
  transform `[e ≔ e′, d ≔ e′.wrk]` = `RevHom.mkNat (0, 0)`);
* `MrN` gives the RETURN terms;
* `N = StrictPair.toBimodule ⟨N0, MrN⟩` (P8.24).
-/

namespace AlgDB.Paper.E9_9

open CategoryTheory Opposite AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.TypeSide AlgDB.Paper.E9_3
open AlgDB.Tests AlgDB.Tests.Ex AlgDB.Paper.E6_16 AlgDB.Paper.E6_18

/-! ### [PRES]: the two queries and the KEYS clause -/

/-- FOR of A′: `(e′ : Emp)`. -/
def Qf' : Ctx E58.sig := [.inl .emp]

/-- The variable `e′`. -/
def e' : Tm Qf' (.inl .emp) := .var .zero

/-- `e′.wrk.name = Admin`. -/
def whereAdmin' : Equation E58.sig := ⟨Qf', .inr TSort.str, nameT (fkT Edge58.wrk e'), adminT⟩

/-- `(e′.sal ≤ e′.wrk.sec.sal) = ⊤`. -/
def whereSal' : Equation E58.sig :=
  ⟨Qf', .inr TSort.bool, leT (salT e') (salT (fkT Edge58.sec (fkT Edge58.wrk e'))), topT⟩

/-- WHERE of A′. -/
def Qw' : Set (Equation E58.sig) := {whereAdmin', whereSal'}

theorem Qw'_inCtx : Equation.SetInCtx Qw' Qf' := by
  rintro _ (rfl | rfl) <;> rfl

/-- **9.9.** `A′`: RETURN `last := e′.last`. -/
def QA' : Query E58 :=
  ⟨Qf', Qw', Qw'_inCtx, [TSort.str], CtxHom.cons (lastT e') CtxHom.nil⟩

/-- **9.9.** `A`: FOR/WHERE of E9.3; RETURN `dept_name := d.name` (paper: `e.wrk.name`, see the
module doc), `diff := d.sec.sal − e.sal`. -/
def QA : Query E58 :=
  ⟨Qf, Qw, Qw_inCtx, [TSort.str, TSort.int],
    CtxHom.cons (nameT d) <| CtxHom.cons (subT (salT (fkT Edge58.sec d)) (salT e)) CtxHom.nil⟩

/-- **9.9.** KEYS: `f := [e := e′, d := e′.wrk]`, a context morphism `Γ_{A′} → Γ_A`. -/
def keys : CtxHom Qf' Qf := CtxHom.cons e' <| CtxHom.cons (fkT Edge58.wrk e') CtxHom.nil

/-! Substitution through the term builders of E9.3. -/
section
variable {Γ Δ : Ctx E58.sig} (σ : CtxHom Δ Γ)

theorem args1_subst {a} (t : Tm Γ a) :
    (fun _ y => (Term.args1 t y).subst σ) = Term.args1 (t.subst σ) :=
  funext fun _ => funext fun y => match y with | .zero => rfl

theorem args2_subst {a b} (t : Tm Γ a) (t' : Tm Γ b) :
    (fun _ y => (Term.args2 t t' y).subst σ) = Term.args2 (t.subst σ) (t'.subst σ) :=
  funext fun _ => funext fun y => match y with | .zero => rfl | .succ .zero => rfl

theorem fkT_subst {a b : Ent58} (f : a ⟶ b) (t : Tm Γ (.inl a)) :
    (fkT f t).subst σ = fkT f (t.subst σ) :=
  congrArg (Term.app (S := sig58.tilde) _) (args1_subst σ t)

theorem salT_subst (t : Tm Γ (.inl .emp)) : (salT t).subst σ = salT (t.subst σ) :=
  congrArg (Term.app (S := sig58.tilde) _) (args1_subst σ t)

theorem nameT_subst (t : Tm Γ (.inl .dept)) : (nameT t).subst σ = nameT (t.subst σ) :=
  congrArg (Term.app (S := sig58.tilde) _) (args1_subst σ t)

theorem leT_subst (x y : Tm Γ (.inr TSort.int)) :
    (leT x y).subst σ = leT (x.subst σ) (y.subst σ) :=
  congrArg (Term.app (S := sig58.tilde) _) (args2_subst σ x y)

theorem topT_subst : (topT (Γ := Γ)).subst σ = topT :=
  congrArg (Term.app (S := sig58.tilde) _) (funext fun _ => funext fun y => nomatch y)

theorem adminT_subst : (adminT (Γ := Γ)).subst σ = adminT :=
  (KHom.subst_translate _ _ σ _).trans
    (congrArg (fun ρ => Term.translate _ ρ _) (funext fun _ => funext fun y => nomatch y))
end

/-- **9.9.** The KEYS clause respects the WHERE clauses, so it is a morphism of presentations
`⟨Γ_A⟩/W_A → ⟨Γ_{A′}⟩/W_{A′}`, i.e. a transform `N(A) → N(A′)` (Def 4.32). -/
theorem keys_hom (ES : Set (Equation TypeSig)) :
    ∃ σ : AlgPresentation.Hom (E58.Etot ES) QA.frozen QA'.frozen, σ.1 = keys := by
  refine ⟨⟨keys, ?_⟩, rfl⟩
  rintro _ (rfl | rfl) _
  · change Provable _ (whereAdmin.lhs.subst keys).toConst (whereAdmin.rhs.subst keys).toConst
    rw [show whereAdmin.lhs.subst keys = whereAdmin'.lhs from
        (nameT_subst _ _).trans (congrArg nameT (fkT_subst _ _ _)),
      show whereAdmin.rhs.subst keys = whereAdmin'.rhs from adminT_subst _]
    refine Provable.ax (whereAdmin'.toConst rfl) ?_
    exact Or.inr ⟨whereAdmin', Or.inl rfl, rfl, rfl⟩
  · change Provable _ (whereSal.lhs.subst keys).toConst (whereSal.rhs.subst keys).toConst
    rw [show whereSal.lhs.subst keys = whereSal'.lhs from
        (leT_subst _ _ _).trans (congrArg₂ leT (salT_subst _ _)
          ((salT_subst _ _).trans (congrArg salT (fkT_subst _ _ _)))),
      show whereSal.rhs.subst keys = whereSal'.rhs from topT_subst _]
    refine Provable.ax (whereSal'.toConst rfl) ?_
    exact Or.inr ⟨whereSal', Or.inr rfl, rfl, rfl⟩

/-! ### Semantic twin: `L` and `N : L ⇸ S` -/

/-- Attributes of `L` (`false = A′`, `true = A`). -/
inductive LAtt : Bool → Type
  | last : LAtt false
  | deptName : LAtt true
  | diff : LAtt true

/-- **9.9.** The twin of the result schema `L`: `A′ --f--> A`, `last : A′ → Str`,
`dept_name : A → Str`, `diff : A → Int`, no equations. -/
def L : Pres Bool where
  Att := LAtt
  srt {c} a := match c, a with | _, .last => .str | _, .deptName => .str | _, .diff => .int
  Q _ _ := True

/-- The arrow `f : A′ → A`. -/
def f : (false : Bool) ⟶ true := homOfLE (by decide)

/-- `I'Null → INull` of the KEYS transform `[e ≔ e′, d ≔ e′.wrk]` (types of `I` read in `I′`). -/
def kf (ξ : I'Null) : INull :=
  ⟨(fun i => I'val .emp .sal (RevHom.rowsE (0, 0) i) ξ,
    fun i => I'val .emp .last (RevHom.rowsE (0, 0) i) ξ, "Admin"),
    ξ.2.1, ξ.2.2.1, ξ.2.2.1, ξ.2.2.2⟩

/-- **9.9.** `N(f) : I → I′`, the transform presented by the KEYS clause. -/
def Nf : I ⟶ I' :=
  Pres.mkHom (RevHom.mkNat (0, 0)) kf (by
    rintro c a x ξ
    cases a
    · rfl
    · rfl
    · change Fin 2 at x
      fin_cases x <;> rfl)

/-- Objects of `N`: `N(A) = I`, `N(A′) = I′`. -/
def Nobj : Bool → Instance S.schema
  | true => I
  | false => I'

/-- Arrows of `N` (contravariant). -/
def Nmap : (b c : Bool) → c ≤ b → (Nobj b ⟶ Nobj c)
  | true, true, _ => 𝟙 _
  | false, false, _ => 𝟙 _
  | true, false, _ => Nf
  | false, true, h => absurd h (by decide)

/-- **9.9.** `N_o : L^op → S-Inst`. -/
def N0 : Boolᵒᵖ ⥤ Instance S.schema where
  obj X := Nobj X.unop
  map g := Nmap _ _ g.unop.le
  map_id := by rintro ⟨_ | _⟩ <;> rfl
  map_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ g h
    have hg := g.unop.le
    have hh := h.unop.le
    cases a <;> cases b <;> cases c <;>
      first
        | exact absurd hg (by decide)
        | exact absurd hh (by decide)
        | exact (Category.id_comp _).symm

/-- The RETURN row of `A` at a point `ξ` of `I`: `(d.name, d.sec.sal − e.sal)`. -/
def rowA (ξ : INull) : L.V.obj true :=
  ⟨fun _ p a => match a with
    | .last => absurd p.le (by decide)
    | .deptName => (ival .dept .name (rowD 1) ξ : String)
    | .diff => @HSub.hSub ℤ ℤ ℤ _ (ival .emp .sal (rowE (isec 1)) ξ) (ival .emp .sal (rowE 0) ξ),
   fun _ _ => trivial⟩

/-- The RETURN row of `A′` at a point `ξ` of `I′`: `last := e′.last`, and through `f` the row of
`A` at `[e ≔ e′, d ≔ e′.wrk]`. -/
def rowA' (ξ : I'Null) : L.V.obj false :=
  ⟨fun _ _ a => match a with
    | .last => (I'val .emp .last (0 : Fin 4) ξ : String)
    | .deptName => (I'val .dept .name (0 : Fin 1) ξ : String)
    | .diff => @HSub.hSub ℤ ℤ ℤ _ (I'val .emp .sal (jsec' 0) ξ) (I'val .emp .sal (0 : Fin 4) ξ),
   fun _ _ => trivial⟩

theorem rowA'_f (ξ : I'Null) : L.V.map f (rowA' ξ) = rowA (kf ξ) := by
  refine Subtype.ext (funext fun d => funext fun p => funext fun a => ?_)
  cases a
  · exact absurd p.le (by decide)
  · rfl
  · rfl

/-- **9.9.** `N_r : L_o ⇒ (N_o)_t`, the RETURN clauses. -/
def MrN : L.schema.O ⟶ N0 ⋙ deltaBangPsh S.schema where
  app
    | ⟨true⟩ =>
      { app := fun _ => TypeCat.ofHom fun o => TypeCat.ofHom rowA ≫ o
        naturality := fun _ _ _ => rfl }
    | ⟨false⟩ =>
      { app := fun _ => TypeCat.ofHom fun o => TypeCat.ofHom rowA' ≫ o
        naturality := fun _ _ _ => rfl }
  naturality := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ g
    · rfl
    · exact absurd (show (true : Bool) ≤ false from g.unop.down.down) (by decide)
    · ext t o
      change (TypeCat.ofHom rowA' ≫ L.V.map f ≫ o : I'Null ⟶ ι.obj t) =
        (TypeCat.ofHom kf ≫ TypeCat.ofHom rowA ≫ o : I'Null ⟶ ι.obj t)
      ext ξ
      exact congrArg (ConcreteCategory.hom o) (rowA'_f ξ)
    · rfl

/-- **9.9.** The uber-query bimodule `N : L ⇸ S` (twin). -/
noncomputable def N : Bimodule L.schema S.schema :=
  StrictPair.toBimodule ⟨N0, MrN⟩

/-- The value of attribute `a` on a row of `Γ_N(J)` at entity `b`, read in `J_t` (38). -/
noncomputable def col {b : Bool} (a : LAtt b) (row : (N.Gamma.obj J).obj.obj (.ent b)) :
    J.obj.obj (.ty (L.srt a)) :=
  (N.gammaTypeIso.hom.app J).app _ ((N.Gamma.obj J).obj.map (L.schema.attr (L.obs (𝟙 _) a)) row)

/-- The foreign key `f` of `Γ_N(J)`, from `A′`-rows to `A`-rows. -/
noncomputable def fk (row : (N.Gamma.obj J).obj.obj (.ent false)) :
    (N.Gamma.obj J).obj.obj (.ent true) :=
  (N.Gamma.obj J).obj.map (L.schema.ιE.map f) row

/-! Hom classification for `I' ⟶ J`: a transform is its row `e' ↦ ε`, valid iff the WHERE
clauses of `A′` hold at `ε` in `J`. Only `ε = e6` (row 5) is valid. -/
namespace JHom

def rowsE (ε : Fin 7) : Fin 4 → Fin 7 := ![ε, jmgr ε, jsec (jwrk ε), jmgr (jsec (jwrk ε))]

def rowsD (ε : Fin 7) : Fin 1 → Fin 3 := fun _ => jwrk ε

theorem rows_nat (ε : Fin 7) :
    (∀ i, rowsE ε (jmgr' i) = jmgr (rowsE ε i)) ∧
    (∀ i, rowsE ε 2 = jsec (jwrk (rowsE ε i))) ∧
    (∀ i, rowsE ε 3 = jmgr (jsec (jwrk (rowsE ε i)))) ∧
    (∀ i, rowsD ε 0 = jwrk (rowsE ε i)) ∧
    (∀ j, rowsE ε (jsec' j) = jsec (rowsD ε j)) ∧
    (∀ j, rowsE ε (jsecm' j) = jmgr (jsec (rowsD ε j))) := by
  revert ε; decide +kernel

def mkNat (ε : Fin 7) : I'E ⟶ JE where
  app
    | .emp => TypeCat.ofHom (rowsE ε)
    | .dept => TypeCat.ofHom (rowsD ε)
  naturality := by
    rintro _ _ f
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rows_nat ε
    cases f <;> ext i
    · rfl
    · exact h1 i
    · exact h2 i
    · exact h3 i
    · exact h4 i
    · exact h5 i
    · exact h6 i
    · rfl

theorem eta (h : I'E ⟶ JE) : h = mkNat (h.app .emp (0 : Fin 4)) := by
  have n := fun {a b : SOb} (f : a ⟶ b) x => NatTrans.naturality_apply h f x
  ext c i
  cases c
  · change Fin 4 at i
    fin_cases i
    · rfl
    · exact n SHom.mgr (0 : Fin 4)
    · exact n SHom.ws (0 : Fin 4)
    · exact n SHom.wsm (0 : Fin 4)
  · change Fin 1 at i
    fin_cases i
    exact n SHom.wrk (0 : Fin 4)

def Valid (ε : Fin 7) : Prop :=
  (jval .dept .name (show JE.obj SOb.dept from jwrk ε) ⟨150, le_rfl⟩ : String) = "Admin" ∧
  ∀ x : Null, @LE.le ℤ _ (jval .emp .sal (show JE.obj SOb.emp from ε) x)
      (jval .emp .sal (show JE.obj SOb.emp from jsec (jwrk ε)) x)

theorem valid_set : {ε | Valid ε} = {5} := by
  ext ε
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Valid]
  fin_cases ε <;> simp (config := {decide := true}) [jval, jwrk, jsec, Null] <;>
    first
      | rfl
      | (intro _; exact ⟨301, by omega, by omega⟩)
      | (intro h; have := congrArg String.length h; revert this; decide +kernel)

theorem cond_iff (ε : Fin 7) :
    (∃ k, S.HomCond (val := I'val) (val' := jval) (mkNat ε) k) ↔ Valid ε := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨hk .dept .name (0 : Fin 1) ⟨150, le_rfl⟩, fun x => ?_⟩
    have h0 := hk .emp .sal (0 : Fin 4) x
    have h2 := hk .emp .sal (2 : Fin 4) x
    have := (k x).2.2.2
    change jval .emp .sal ε x = (k x).1.1 0 at h0
    change jval .emp .sal (jsec (jwrk ε)) x = (k x).1.1 2 at h2
    change @LE.le ℤ _ (jval .emp .sal ε x) (jval .emp .sal (jsec (jwrk ε)) x)
    rw [h0, h2]; exact this
  · rintro ⟨hn, hs⟩
    have hJ : ∀ (i : Fin 7) (x : Null),
        @LE.le ℤ _ (jval .emp .sal i x) (jval .emp .sal (jmgr i) x) := by
      rintro i ⟨x, hx⟩; fin_cases i <;> simp [jval, jmgr]; omega
    refine ⟨fun ξ' => ⟨(fun i => jval .emp .sal (rowsE ε i) ξ',
      fun i => jval .emp .last (rowsE ε i) ξ'), hJ _ ξ', hJ _ ξ', hs ξ'⟩, ?_⟩
    rintro c a x ξ'
    cases a
    · rfl
    · rfl
    · exact hn

/-- Homs `I' ⟶ J` are the valid rows `e' ↦ ε`. -/
noncomputable def equiv : (I' ⟶ J) ≃ {ε // Valid ε} :=
  (Pres.homEquiv (E' := JE) (X' := Null) (val' := jval)
    (Pres.exists_injective_int I'Null).choose_spec Hom.separated).trans
  { toFun h := ⟨h.1.app .emp (0 : Fin 4), (cond_iff _).1 (eta h.1 ▸ h.2)⟩
    invFun ε := ⟨mkNat ε.1, (cond_iff _).2 ε.2⟩
    left_inv h := Subtype.ext (eta h.1).symm
    right_inv _ := rfl }

theorem gen_eq (h : I' ⟶ J) : @Eq (Fin 7) ((Pres.entC h).app .emp (0 : Fin 4)) 5 := by
  have := (equiv h).2
  rw [← Set.mem_ofPred_eq (p := Valid), valid_set] at this
  exact this

end JHom

/-- The `A`-columns of a row are the last two entries of `tri` (E9.5) of its assignment. -/
theorem col_pair (h : I ⟶ J) :
    (col .deptName h, col .diff h) = (tri (E6_17.Hom.equiv h).1).2 := by
  obtain ⟨τ, hτ⟩ := Pres.exists_injective_int INull
  have hc := Pres.homCond_of h hτ
  have ht := fun t f => Pres.tyC_eq h hτ (t := t) f
  have he : Pres.entC h = E6_17.Hom.mkNat (E6_17.Hom.equiv h).1 := E6_17.Hom.eta _
  have h4 : (Pres.entC h).app .emp (4 : Fin 6) = jsec (E6_17.Hom.equiv h).1.2 := by
    rw [he]; rfl
  refine Prod.ext ?_ ?_ <;> apply jfun_inj <;> funext ξ
  · exact (congrFun (ht _ _) ξ).trans (hc .dept .name (1 : Fin 2) ξ).symm
  · refine (congrFun (ht _ _) ξ).trans ?_
    show @HSub.hSub ℤ ℤ ℤ _ (ival .emp .sal (4 : Fin 6) _) (ival .emp .sal (0 : Fin 6) _) = _
    rw [← hc .emp .sal (4 : Fin 6) ξ, ← hc .emp .sal (0 : Fin 6) ξ, h4]
    rfl

theorem table_A_aux :
    Set.range ((fun p => (tri p).2) ∘ Subtype.val ∘ E6_17.Hom.equiv) =
      {(cst (t := .str) "HR", cst (t := .int) (100 : ℤ)),
       (cst (t := .str) "HR", cst (t := .int) (150 : ℤ)),
       (cst (t := .str) "Admin", cst (t := .int) (0 : ℤ))} := by
  have t2 : (tri (5, 0)).2 = (cst (t := .str) "HR", cst (t := .int) (150 : ℤ)) := by
    refine Prod.ext ?_ ?_ <;> apply jfun_inj <;> funext ξ <;> rfl
  have t3 : (tri (5, 1)).2 = (cst (t := .str) "Admin", cst (t := .int) (0 : ℤ)) := by
    refine Prod.ext ?_ ?_ <;> apply jfun_inj <;> funext ξ <;> rfl
  have t1 : (tri (1, 0)).2 = (cst (t := .str) "HR", cst (t := .int) (100 : ℤ)) := by
    refine Prod.ext ?_ ?_ <;> apply jfun_inj <;> funext ξ <;> rfl
  rw [Set.range_comp, Set.range_comp, E6_17.Hom.equiv.surjective.range_eq, Set.image_univ,
    Subtype.range_coe_subtype, E6_17.E6_17_valid]
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, t2, t3, t1]
  exact Set.insert_comm _ _ _

/-- **9.9.** `Γ_N(J)(A′)` has one row and `Γ_N(J)(A)` has three. -/
theorem E9_9_card :
    Nat.card ((N.Gamma.obj J).obj.obj (.ent false)) = 1 ∧
      Nat.card ((N.Gamma.obj J).obj.obj (.ent true)) = 3 := by
  refine ⟨?_, E6_17.E6_17_transforms⟩
  change Nat.card (I' ⟶ J) = 1
  rw [Nat.card_congr JHom.equiv]
  change Nat.card ({ε | JHom.Valid ε} : Set _) = 1
  rw [JHom.valid_set, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- **9.9.** The table of `A`. -/
theorem E9_9_table_A :
    Set.range (fun row => (col .deptName row, col .diff row)) =
      {(cst (t := .str) "HR", cst (t := .int) (100 : ℤ)),
       (cst (t := .str) "HR", cst (t := .int) (150 : ℤ)),
       (cst (t := .str) "Admin", cst (t := .int) (0 : ℤ))} :=
  (congrArg Set.range (funext col_pair)).trans table_A_aux

/-- **9.9.** The table of `A′`: its row has `last = Euclid`, and `f` points to the `A`-row
`(Admin, 0)` (row 3). -/
theorem E9_9_table_A' (row : (N.Gamma.obj J).obj.obj (.ent false)) :
    col .last row = cst (t := .str) "Euclid" ∧
      (col .deptName (fk row), col .diff (fk row)) =
        (cst (t := .str) "Admin", cst (t := .int) (0 : ℤ)) := by
  have h5 := JHom.gen_eq row
  constructor
  · obtain ⟨τ, hτ⟩ := Pres.exists_injective_int I'Null
    have hc := Pres.homCond_of (row : I' ⟶ J) hτ
    have ht := fun t f => Pres.tyC_eq (row : I' ⟶ J) hτ (t := t) f
    apply jfun_inj; funext ξ
    refine (congrFun (ht _ _) ξ).trans ((hc .emp .last (0 : Fin 4) ξ).symm.trans ?_)
    rw [h5]; rfl
  · have hg : (E6_17.Hom.equiv (Nf ≫ row : I ⟶ J)).1 = (5, 1) := by
      have he := JHom.eta (Pres.entC (row : I' ⟶ J))
      change ((Pres.entC row).app .emp (0 : Fin 4), (Pres.entC row).app .dept (0 : Fin 1)) = _
      rw [he, h5]
      rfl
    refine (col_pair (Nf ≫ row : I ⟶ J)).trans ?_
    rw [hg]
    refine Prod.ext ?_ ?_ <;> apply jfun_inj <;> funext ξ <;> rfl

end AlgDB.Paper.E9_9
