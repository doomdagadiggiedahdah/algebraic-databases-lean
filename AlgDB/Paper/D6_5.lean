import AlgDB.Defs.Instance
import AlgDB.Paper.E6_17_paper
import AlgDB.Paper.E3_4b

/-!
# Definition 6.5: ground instances

`ref/paper.txt` line 2984:

Paper, Def 6.5, summary: an instance is ground when its Type-algebra is the initial one (I_t = κ). J of Example 6.3 is not ground; J̄ of Example 6.4 is.

`IsGround` is the definition. The two claims of the last sentence are stated below as
`J58_not_ground` (J = `J58` of Example 6.3) and `Jbar_ground` (J̄ = `Jbar` of Example 6.4,
defined here since it had no Lean object). Statements are as printed in the paper.
-/

universe u

namespace AlgDB

open CategoryTheory Limits

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- The type-algebra `I_t = I ∘ i_T` of an instance, as an object of `𝒯-Alg`. -/
def Instance.typeAlg {S : Schema 𝒯} (I : Instance S) : Alg 𝒯 :=
  ⟨(restrictT S).obj I, I.property⟩

/-- A ground instance: its type-algebra `I_t` is initial in `𝒯-Alg` (paper Def 6.5). -/
def IsGround {S : Schema 𝒯} (I : Instance S) : Prop :=
  Nonempty (IsInitial I.typeAlg)

end AlgDB

namespace AlgDB.Paper.E6_17_paper

open AlgDB.Syntax AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith AlgDB.Syntax.E58 SchemaPres
open CategoryTheory CategoryTheory.Limits

/-- `J̄_t = κ` (Example 6.4): the empty presentation (no generators, no equations) over `TypeSig`. -/
def Jbar_pres : AlgPresentation TypeSig where
  ctx := []
  eqns := ∅
  inCtx := by intro e he; exact absurd he (Set.notMem_empty _)

/-- The model of `ES` presenting `J̄_t = κ`. -/
noncomputable abbrev MtBar : InterpE ES := presModel ES Jbar_pres

/-- The numeral `n` of `J̄_t`. -/
noncomputable def numCbar (n : ℤ) : MtBar.obj.car TSort.int :=
  presElem ES Jbar_pres (Term.inclC Jbar_pres.ctx (num n))

/-- The string constant `s` of `J̄_t`. -/
noncomputable def strCbar (s : String) : MtBar.obj.car TSort.str :=
  presElem ES Jbar_pres (Term.inclC Jbar_pres.ctx (strT (word s)))

/-- `wrk` on `J̄(Emp) = Fin 6` (Fig. 4 with `e7` removed). -/
def jwrkBar : Fin 6 → Fin 3 := ![2, 1, 0, 1, 2, 1]
/-- `mgr` on `J̄(Emp)`, parametrised by the repair `m` for `e6`: J's `mgr` on `e1..e5`, and
`e6 ↦ m` (in `J`, `e6.mgr = e7`, which Example 6.4 deletes; see `Jbar_literal_illdefined`). -/
def jmgrBar (m : Fin 6) : Fin 6 → Fin 6 := ![0, 3, 2, 3, 0, m]
/-- `sec` : `J̄(Dept) → J̄(Emp)` (unchanged: `d1 ↦ e3, d2 ↦ e6, d3 ↦ e5`). -/
def jsecBar : Fin 3 → Fin 6 := ![2, 5, 4]

/-- Erratum (`ref/paper.txt` 2981-2983 + Fig. 4): J̄ equals J with the equation e7 dropped
is ill-defined, since `e6.mgr = e7` in `J`: no `mgr` column on `J(Emp) ∖ {e7}` agrees with J's. -/
theorem Jbar_literal_illdefined :
    ¬ ∃ f : Fin 6 → Fin 6, ∀ i : Fin 6, (f i).castSucc = AlgDB.Tests.Ex.jmgr i.castSucc := by
  rintro ⟨f, hf⟩
  have h := congrArg Fin.val (hf 5)
  have h1 : ((f 5).castSucc : Fin 7).val = (f 5).val := rfl
  have h2 : (AlgDB.Tests.Ex.jmgr (Fin.castSucc (5 : Fin 6))).val = 6 := by decide
  have h3 := (f 5).isLt
  omega

/-- **Example 6.4** table data, with `e6.mgr := m` the (unspecified) repair of the dangling manager. -/
noncomputable def JbardataOf (m : Fin 6) : (AlgDB.Syntax.E58).TableData ES MtBar where
  ent := fun a => match a with | Ent58.emp => Fin 6 | Ent58.dept => Fin 3
  edge := fun {a b} e => match a, b, e with
    | _, _, Edge58.mgr => fun x => jmgrBar m x
    | _, _, Edge58.wrk => fun x => jwrkBar x
    | _, _, Edge58.sec => fun x => jsecBar x
  att := fun α => match α with
    | Att58.sal => fun i => (![numCbar 250, numCbar 200, numCbar 300, numCbar 400, numCbar 100,
        numCbar 150] i)
    | Att58.last => fun i =>
        (![strCbar "Gauss", strCbar "Noether", strCbar "Einstein", strCbar "Turing",
          strCbar "Newton", strCbar "Euclid"] i)
    | Att58.name => fun i => (![strCbar "HR", strCbar "Admin", strCbar "IT"] i)

/-- (helper, copy of `row_le` for `J̄_t`) -/
theorem rowBar_le (t u : GroundTerm (TypeSig.withConsts Jbar_pres.ctx) TSort.int)
    (x y : MtBar.obj.car TSort.int) (hx : x = presElem ES Jbar_pres t) (hy : y = presElem ES Jbar_pres u)
    (h : presElem ES Jbar_pres
      (Term.app (S := TypeSig.withConsts Jbar_pres.ctx) (.inl TSym.le) (Term.args2 t u)) =
      presElem ES Jbar_pres (Term.inclC Jbar_pres.ctx (top : Term TypeSig [] TSort.bool))) :
    MtBar.obj.op TSym.le (env2 x y) = MtBar.obj.op TSym.top (fun _ v => nomatch v) := by
  subst hx hy
  have h1 : MtBar.obj.op TSym.le (env2 (presElem ES Jbar_pres t) (presElem ES Jbar_pres u)) =
      presElem ES Jbar_pres (Term.app (S := TypeSig.withConsts Jbar_pres.ctx) (.inl TSym.le) (Term.args2 t u)) := by
    rw [← op_presElem ES Jbar_pres TSym.le (Term.args2 t u)]
    congr 1
    funext s v; cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v
  have h2 : MtBar.obj.op TSym.top (fun _ v => nomatch v) =
      presElem ES Jbar_pres (Term.inclC Jbar_pres.ctx (top : Term TypeSig [] TSort.bool)) := by
    have h2' := op_presElem ES Jbar_pres TSym.top (fun _ v => nomatch v)
    refine (congrArg (MtBar.obj.op TSym.top) (funext fun s => funext fun v => nomatch v)).trans (h2'.trans ?_)
    congr 2
    funext s v; cases v
  rw [h1, h2]
  exact h

/-- (helper) numerals `a ≤ b` give `(a ≤ b) = ⊤` in `J̄_t`. -/
theorem rowBar_num (a b : ℤ) (h : a ≤ b) :
    MtBar.obj.op TSym.le (env2 (numCbar a) (numCbar b)) = MtBar.obj.op TSym.top (fun _ v => nomatch v) := by
  refine rowBar_le _ _ _ _ rfl rfl ?_
  have := Provable.inclC (E := ES) Jbar_pres.ctx (F := AlgPresentation.fullEqns ES Jbar_pres)
    (fun e he => Or.inl ⟨e, he, rfl⟩) (le_num_top (ES := ES) (Γ := []) Set.Subset.rfl h)
  rw [inclC_le] at this
  exact presElem_congr ES Jbar_pres this

/-- A repair `m` is valid iff the table data satisfies all schema equations (the paper's own
constraint: path equations, `ES`, salary at most manager salary). -/
def ValidRepair (m : Fin 6) : Prop := (JbardataOf m).interp.Sat ((AlgDB.Syntax.E58).Etot ES)

/-- (helper) salary row inequalities for the valid repairs. -/
theorem salary_key (m : Fin 6) (hm : m = 3 ∨ m = 5) (i : Fin 6) :
    MtBar.obj.op TSym.le (env2 ((JbardataOf m).att Att58.sal i)
      ((JbardataOf m).att Att58.sal (jmgrBar m i))) = MtBar.obj.op TSym.top (fun _ v => nomatch v) := by
  rcases hm with rfl | rfl <;> fin_cases i
  · exact rowBar_num 250 250 (by norm_num)
  · exact rowBar_num 200 400 (by norm_num)
  · exact rowBar_num 300 300 (by norm_num)
  · exact rowBar_num 400 400 (by norm_num)
  · exact rowBar_num 100 250 (by norm_num)
  · exact rowBar_num 150 400 (by norm_num)
  · exact rowBar_num 250 250 (by norm_num)
  · exact rowBar_num 200 400 (by norm_num)
  · exact rowBar_num 300 300 (by norm_num)
  · exact rowBar_num 400 400 (by norm_num)
  · exact rowBar_num 100 250 (by norm_num)
  · exact rowBar_num 150 150 (by norm_num)

/-- The valid repairs are exactly `e6.mgr ∈ {e4, e6}` (salary 400 resp. 150 ≥ 150). -/
theorem validRepair_iff (m : Fin 6) : ValidRepair m ↔ m = 3 ∨ m = 5 := by
  constructor
  · intro h
    have h1 := h _ (Or.inl (Or.inl ⟨_, Or.inl rfl, rfl⟩))
      (fun s v => match v with | .zero => (5 : Fin 6) | .succ v => nomatch v)
    have h2 := h _ (Or.inl (Or.inl ⟨_, Or.inr (Or.inl rfl), rfl⟩))
      (fun s v => match v with | .zero => (5 : Fin 6) | .succ v => nomatch v)
    change jmgrBar m (jmgrBar m 5) = jmgrBar m 5 at h1
    change jwrkBar (jmgrBar m 5) = jwrkBar 5 at h2
    revert h1 h2
    fin_cases m <;> decide
  · intro hm
    have key := salary_key m hm
    rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | he) ρ
    · rcases he0 with rfl | rfl | rfl
      · show jmgrBar m (jmgrBar m (ρ Var.zero)) = jmgrBar m (ρ Var.zero)
        have H : ∀ i : Fin 6, jmgrBar m (jmgrBar m i) = jmgrBar m i := by
          rcases hm with rfl | rfl <;> decide
        exact H _
      · show jwrkBar (jmgrBar m (ρ Var.zero)) = jwrkBar (ρ Var.zero)
        have H : ∀ i : Fin 6, jwrkBar (jmgrBar m i) = jwrkBar i := by
          rcases hm with rfl | rfl <;> decide
        exact H _
      · show jwrkBar (jsecBar (ρ Var.zero)) = ρ Var.zero
        have H : ∀ i : Fin 3, jwrkBar (jsecBar i) = i := by decide
        exact H _
    · show (e0.lhs.translateV _).eval (JbardataOf m).interp ρ = (e0.rhs.translateV _).eval (JbardataOf m).interp ρ
      refine (congrArg (Term.eval (JbardataOf m).interp ρ) (translateV_inclSig _ e0.lhs)).trans
        (Eq.trans ?_ (congrArg (Term.eval (JbardataOf m).interp ρ) (translateV_inclSig _ e0.rhs)).symm)
      exact (eval_embS_T (JbardataOf m) e0.lhs ρ).trans ((MtBar.property e0 he0 _).trans (eval_embS_T (JbardataOf m) e0.rhs ρ).symm)
    · rcases he with rfl
      show MtBar.obj.op TSym.le _ = MtBar.obj.op TSym.top _
      refine Eq.trans (congrArg _ ?_) (Eq.trans (key (ρ Var.zero)) (congrArg _ ?_))
      · funext s v; cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => cases v
      · funext s v; cases v


/-- **Example 6.4**: an instance `J̄` for each valid repair. -/
noncomputable def JbarOf (m : Fin 6) (h : ValidRepair m) : Instance ((AlgDB.Syntax.E58).schema ES) :=
  (JbardataOf m).toInstance h

/-- (helper) the algebra of the standard model of the corrected typeside. -/
noncomputable abbrev Astd : Alg (CxtE ES) := (FE ES).obj ⟨stdInterp, stdInterp_sat_strict_paper⟩

/-- (helper) `x ↦ N` is a point of the standard algebra solving `150 ≤ x = ⊤` once `150 ≤ N`. -/
theorem vN_mem_solSet (N : ℤ) (hN : 150 ≤ N) :
    (vN N : Astd.obj.obj (AlgPresentation.genObj ES Jpres)) ∈ Jpres.solSet ES Astd := by
  intro e he
  have he' : e = ⟨[TSort.int], TSort.bool, le (num 150) (.var .zero), top⟩ := he
  subst he'
  refine (SchemaPres.FE_obj_map ES ⟨stdInterp, stdInterp_sat_strict_paper⟩ _ (vN N)).trans
    (Eq.trans ?_ (SchemaPres.FE_obj_map ES ⟨stdInterp, stdInterp_sat_strict_paper⟩ _ (vN N)).symm)
  funext s x
  cases x with
  | zero =>
    show evB (vN N) (le (num 150) (.var .zero) : Term TypeSig Jpres.ctx TSort.bool) =
        evB (vN N) (top : Term TypeSig Jpres.ctx TSort.bool)
    rw [ev_le, eval_num]
    show decide ((150:ℤ) ≤ N) = true
    simpa using hN
  | succ v => cases v

/-- Paper Def 6.5 (`ref/paper.txt` 2984-2985): J from Example 6.3 is not a ground instance. -/
theorem J58_not_ground : ¬ AlgDB.IsGround J58 := by
  rintro ⟨hI⟩
  obtain ⟨tp⟩ := J58_typePart
  obtain ⟨iF⟩ := J58_typeAlg
  let iso : ((restrictT ((AlgDB.Syntax.E58).schema ES)).obj J58) ≅
      (AlgPresentation.quotAlg ES Jpres).obj :=
    (Functor.isoWhiskerLeft ((AlgDB.Syntax.E58).schema ES).ιT (J58data.iso J58_sat)) ≪≫ tp ≪≫
      ((IsAlg (CxtE ES)).ι.mapIso iF)
  have hQ : IsInitial (AlgPresentation.quotAlg ES Jpres) :=
    IsInitial.ofIso hI (ObjectProperty.isoMk _ iso)
  obtain ⟨f1, h1⟩ := (AlgPresentation.universal ES Jpres Astd _ (vN_mem_solSet 150 (by norm_num))).exists
  obtain ⟨f2, h2⟩ := (AlgPresentation.universal ES Jpres Astd _ (vN_mem_solSet 200 (by norm_num))).exists
  have h := hQ.hom_ext f1 f2
  rw [← h] at h2
  have h3 := h1.symm.trans h2
  have h4 := congrFun (congrFun h3 TSort.int) Var.zero
  exact absurd (show ((150 : ℤ)) = 200 from h4) (by norm_num)

/-- Paper Def 6.5 (`ref/paper.txt` 2985): J̄ from Example 6.4 is a ground instance. -/
theorem Jbar_ground : ∀ m (h : ValidRepair m), AlgDB.IsGround (JbarOf m h) := by
  intro m h
  have hT : HasFiniteProducts (CxtE ES) := CxtE.hasFiniteProducts ES
  let Q := Quotient.functor (homRel ES)
  have hterm : IsTerminal (Q.obj (⟨[]⟩ : Cxt TypeSig)) :=
    IsTerminal.ofUniqueHom (fun W => Q.map (Cxt.toNil W.as))
      fun W m => by
        obtain ⟨m, rfl⟩ : ∃ m₀, Q.map m₀ = m := ⟨Quot.out m, Quot.out_eq m⟩
        rw [Cxt.toNil_unique m (Cxt.toNil W.as)]
  -- `κ[∅] = κ` is initial
  have hκ : Nonempty (IsInitial (AlgDB.Syntax.freeAlg ES ([] : Ctx TypeSig))) := by
    obtain ⟨hi⟩ := AlgDB.kappa_isInitial (CxtE ES)
    refine ⟨IsInitial.ofIso hi ?_⟩
    exact (yAlg (CxtE ES)).mapIso
      (Iso.op (hterm.uniqueUpToIso terminalIsTerminal)).symm |>.symm
  obtain ⟨hκ⟩ := hκ
  obtain ⟨iQ⟩ := AlgPresentation.quotAlg_empty ES ([] : Ctx TypeSig)
  have iF : (FE ES).obj MtBar ≅ AlgPresentation.quotAlg ES Jbar_pres :=
    (FE ES).objObjPreimageIso (AlgPresentation.quotAlg ES Jbar_pres)
  obtain ⟨tp⟩ := (JbardataOf m).type_part h
  let iso : ((restrictT ((AlgDB.Syntax.E58).schema ES)).obj (JbarOf m h)) ≅
      (freeAlg ES ([] : Ctx TypeSig)).obj :=
    (Functor.isoWhiskerLeft ((AlgDB.Syntax.E58).schema ES).ιT ((JbardataOf m).iso h)) ≪≫ tp ≪≫
      ((IsAlg (CxtE ES)).ι.mapIso iF) ≪≫ ((IsAlg (CxtE ES)).ι.mapIso iQ)
  exact ⟨IsInitial.ofIso hκ (ObjectProperty.isoMk _ iso).symm⟩

end AlgDB.Paper.E6_17_paper
