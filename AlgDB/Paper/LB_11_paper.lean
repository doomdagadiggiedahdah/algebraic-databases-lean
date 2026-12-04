import AlgDB.Pres.Bimodule
import AlgDB.Paper.L8_7

/-!
# Lemma B.11: composites of finitely presented bimodules need not be finitely presentable

Lemma B.11. There are finite bimodule presentations (Ω, E) and (Ω′, E′) of composable bimodules κ[Ω]/E and κ[Ω′]/E′ such that the composite κ[Ω]/E ⊙ κ[Ω′]/E′ admits no finite presentation.
(`ref/paper.txt`, lines 6322-6326)

Encoding.  The outer ∃ ranges over the typeside `(S, ES)` (the paper's proof picks the empty one),
three schema presentations `P P' P''` and two bimodule presentations.  Finiteness (not further
restricted for the typeside) means: the schema presentations have finitely many generator nodes,
edges, entity/observable equations and attributes; a bimodule presentation has finitely many
`Ω_e`, `Ω_o` generators and finitely many equations.  The no-finite-presentation claim quantifies over
all finite `BimodPres P P''` over the same schema presentations, up to iso of weak bimodules.
-/

universe u

namespace AlgDB.Syntax.LB_11

open CategoryTheory

/-- A schema presentation is finite: finitely many nodes, edges, attributes and equations. -/
def LB11_FiniteSchemaPres {S : Signature.{u}} (P : SchemaPres S) : Prop :=
  Finite P.cat.V ∧ (∀ a b : P.cat.V, Finite (a ⟶ b)) ∧ P.cat.eqns.Finite ∧
    Finite P.prof.sig.Att ∧ P.prof.eqns.Finite

/-- A bimodule presentation is finite: finitely many generators `Ω_e`, `Ω_o` and equations. -/
def LB11_FiniteBimodPres {S : Signature.{u}} {P P' : SchemaPres S} (B : BimodPres P P') : Prop :=
  Finite B.sig.Ωe.Att ∧ Finite B.sig.Ωo.Att ∧ B.eqns.Finite

/-! ### The witness: empty typeside, `P = P'' = 1`, `P' = ℕ` (one loop) -/

/-- one vertex, no edges -/
structure LB11_V0 : Type u where

/-- one vertex, one loop -/
structure LB11_V1 : Type u where

instance LB11_q0 : Quiver.{u} LB11_V0.{u} := ⟨fun _ _ => PEmpty.{u+1}⟩

/-- the single loop of `P'` -/
inductive LB11_E1 : LB11_V1.{u} → LB11_V1.{u} → Type u
  | loop : LB11_E1 ⟨⟩ ⟨⟩

instance LB11_q1 : Quiver.{u} LB11_V1.{u} := ⟨LB11_E1⟩

instance LB11_V0_sub : Subsingleton LB11_V0.{u} := ⟨fun _ _ => rfl⟩
instance LB11_V1_sub : Subsingleton LB11_V1.{u} := ⟨fun _ _ => rfl⟩
instance LB11_E1_sub (a b : LB11_V1.{u}) : Subsingleton (LB11_E1 a b) :=
  ⟨fun x y => by cases x; cases y; rfl⟩

/-- the empty typeside signature -/
def LB11_S : Signature.{u} := ⟨PEmpty.{u+1}, PEmpty.{u+1}, (fun f => nomatch f), (fun f => nomatch f)⟩

/-- `1` -/
def LB11_cat0 : CatPresentationSyn.{u} := ⟨LB11_V0.{u}, ∅, fun _ h => by simp at h⟩

/-- `ℕ` -/
def LB11_cat1 : CatPresentationSyn.{u} := ⟨LB11_V1.{u}, ∅, fun _ h => by simp at h⟩

/-- schema presentation `1` -/
def LB11_P0 : SchemaPres LB11_S.{u} :=
  ⟨LB11_cat0, ⟨⟨PEmpty.{u+1}, (fun a => nomatch a), (fun a => nomatch a)⟩, ∅, fun _ h => by simp at h⟩⟩

/-- schema presentation `ℕ` -/
def LB11_P1 : SchemaPres LB11_S.{u} :=
  ⟨LB11_cat1, ⟨⟨PEmpty.{u+1}, (fun a => nomatch a), (fun a => nomatch a)⟩, ∅, fun _ h => by simp at h⟩⟩

/-- `B : 1 ⇸ ℕ`, one generator `w`. -/
def LB11_B : BimodPres LB11_P0.{u} LB11_P1.{u} :=
  ⟨⟨⟨PUnit.{u+1}, (fun _ => ⟨⟩), (fun _ => ⟨⟩)⟩, ⟨PEmpty.{u+1}, (fun a => nomatch a), (fun a => nomatch a)⟩⟩, ∅,
    fun _ h => by simp at h⟩

/-- `B' : ℕ ⇸ 1`, one generator `n`. -/
def LB11_B' : BimodPres LB11_P1.{u} LB11_P0.{u} :=
  ⟨⟨⟨PUnit.{u+1}, (fun _ => ⟨⟩), (fun _ => ⟨⟩)⟩, ⟨PEmpty.{u+1}, (fun a => nomatch a), (fun a => nomatch a)⟩⟩, ∅,
    fun _ h => by simp at h⟩

theorem LB11_fin0 : LB11_FiniteSchemaPres LB11_P0.{u} := by
  refine ⟨?_, fun _ _ => ?_, Set.finite_empty, ?_, Set.finite_empty⟩
  · exact (inferInstance : Finite LB11_V0.{u})
  · exact (inferInstance : Finite PEmpty.{u+1})
  · exact (inferInstance : Finite PEmpty.{u+1})

theorem LB11_fin1 : LB11_FiniteSchemaPres LB11_P1.{u} := by
  refine ⟨?_, fun a b => ?_, Set.finite_empty, ?_, Set.finite_empty⟩
  · exact (inferInstance : Finite LB11_V1.{u})
  · exact @Finite.of_subsingleton _ (LB11_E1_sub a b)
  · exact (inferInstance : Finite PEmpty.{u+1})

theorem LB11_finB : LB11_FiniteBimodPres LB11_B.{u} :=
  ⟨(inferInstance : Finite PUnit.{u+1}), (inferInstance : Finite PEmpty.{u+1}), Set.finite_empty⟩

theorem LB11_finB' : LB11_FiniteBimodPres LB11_B'.{u} :=
  ⟨(inferInstance : Finite PUnit.{u+1}), (inferInstance : Finite PEmpty.{u+1}), Set.finite_empty⟩

/-! ### Invariant: a finite `B'' : 1 ⇸ 1` has a finite carrier at `(*, *)` -/

section Fin

variable (B'' : BimodPres LB11_P0.{u} LB11_P0.{u})

theorem LB11_termP (s : B''.sig.tilde.Srt)
    (t : Term B''.sig.tilde [Sum.inl (⟨⟩ : LB11_V0)] s) (a : LB11_V0.{u}) (h : s = .inl a) :
    HEq t (Term.var Var.zero : Term B''.sig.tilde [Sum.inl (⟨⟩ : LB11_V0)] (.inl ⟨⟩)) := by
  cases t with
  | var x =>
    cases x with
    | zero => exact HEq.rfl
    | succ y => exact nomatch y
  | app f args =>
    rcases f with ⟨_, _, e⟩ | ⟨_, _, e⟩ | f | att | att | ω | ω
    · exact nomatch e
    · cases h
    · exact nomatch f
    · exact nomatch att
    · exact nomatch att
    · cases h
    · cases h

/-- the term `ω(x)` -/
def LB11_g (ω : B''.sig.Ωe.Att) :
    Term B''.sig.tilde [Sum.inl (⟨⟩ : LB11_V0)] (.inr (.inl ⟨⟩)) :=
  Term.app (S := B''.sig.tilde) (.inr (.inr (.inr (.inr (.inr (.inl ω)))))) (fun _ x => Term.var x)

theorem LB11_termE (s : B''.sig.tilde.Srt)
    (t : Term B''.sig.tilde [Sum.inl (⟨⟩ : LB11_V0)] s) (h : s = .inr (.inl ⟨⟩)) :
    ∃ ω, HEq t (LB11_g B'' ω) := by
  cases t with
  | var x =>
    cases x with
    | zero => cases h
    | succ y => exact nomatch y
  | app f args =>
    rcases f with ⟨_, _, e⟩ | ⟨_, _, e⟩ | f | att | att | ω | ω
    · exact nomatch e
    · exact nomatch e
    · exact nomatch f
    · exact nomatch att
    · exact nomatch att
    · refine ⟨ω, ?_⟩
      obtain rfl : args = (fun _ x => Term.var x) := by
        funext s x
        cases x with
        | zero => exact eq_of_heq (LB11_termP B'' _ _ ⟨⟩ rfl)
        | succ y => exact nomatch y
      exact HEq.rfl
    · cases h

theorem LB11_carrier_finite (hB : LB11_FiniteBimodPres B'') :
    Finite ((((B''.M ∅).obj (Opposite.op (LB11_P0.sortObj ∅ (.inl ⟨⟩)))).obj.obj
      (LB11_P0.sortObj ∅ (.inl ⟨⟩)))) := by
  haveI : Finite B''.sig.Ωe.Att := hB.1
  have hT : Finite (Term B''.sig.tilde [Sum.inl (⟨⟩ : LB11_V0)] (.inr (.inl ⟨⟩))) :=
    Finite.of_surjective (LB11_g B'') (fun t => by
      obtain ⟨ω, h⟩ := LB11_termE B'' _ t rfl
      exact ⟨ω, (eq_of_heq h).symm⟩)
  obtain ⟨e⟩ := B''.M_equiv ∅ ⟨⟩ (.inl ⟨⟩)
  have hQ : Finite (Quot (fun t t' : Term B''.sig.tilde [Sum.inl (⟨⟩ : LB11_V0)] (.inr (.inl ⟨⟩)) =>
      Provable (B''.Etot ∅) t t')) :=
    @Finite.of_surjective _ _ hT (Quot.mk _) (fun q => Quot.exists_rep q)
  exact @Finite.of_equiv _ _ hQ e.symm

end Fin

/-! ### `B'(*', *'')` is infinite: the classes `n(fᵏ x)` are distinct -/

section Inf

/-- a one-element argument tuple -/
def LB11_args1 {S : Signature.{u}} {Γ : Ctx S} {a : S.Srt} (t : Term S Γ a) :
    ∀ ⦃s : S.Srt⦄, Var [a] s → Term S Γ s
  | _, .zero => t

/-- `fᵏ(x)` -/
def LB11_fk : ℕ → Term LB11_B'.{u}.sig.tilde [Sum.inl (⟨⟩ : LB11_V1)] (.inl ⟨⟩)
  | 0 => Term.var Var.zero
  | k + 1 => Term.app (S := LB11_B'.{u}.sig.tilde) (.inl ⟨⟨⟩, ⟨⟩, LB11_E1.loop⟩)
      (LB11_args1 (LB11_fk k))

/-- `n(fᵏ(x))` -/
def LB11_nk (k : ℕ) : Term LB11_B'.{u}.sig.tilde [Sum.inl (⟨⟩ : LB11_V1)] (.inr (.inl ⟨⟩)) :=
  Term.app (S := LB11_B'.{u}.sig.tilde) (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟩))))))
    (LB11_args1 (LB11_fk k))

/-- the model counting loops -/
def LB11_model : Interp LB11_B'.{u}.sig.tilde where
  car _ := ULift.{u} ℕ
  op f ρ := match f with
    | .inl _ => ⟨(ρ Var.zero).down + 1⟩
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => ρ Var.zero
    | _ => ⟨0⟩

theorem LB11_Etot_empty (e : Equation LB11_B'.{u}.sig.tilde) : e ∉ LB11_B'.Etot ∅ := by
  intro h
  rcases h with (⟨e0, h0, -⟩ | ⟨e0, h0, -⟩) | h0
  · rcases h0 with (⟨e1, h1, -⟩ | ⟨e1, h1, -⟩) | h1 <;>
      · change _ ∈ (∅ : Set _) at h1; simp at h1
  · rcases h0 with (⟨e1, h1, -⟩ | ⟨e1, h1, -⟩) | h1 <;>
      · change _ ∈ (∅ : Set _) at h1; simp at h1
  · change _ ∈ (∅ : Set _) at h0; simp at h0

theorem LB11_model_sat : LB11_model.Sat (LB11_B'.{u}.Etot ∅) :=
  fun e he => absurd he (LB11_Etot_empty e)

/-- the evaluation environment `x ↦ 0` -/
def LB11_ρ : Env LB11_model.{u}.car [Sum.inl (⟨⟩ : LB11_V1)] := Env.single (⟨0⟩ : ULift ℕ)

theorem LB11_eval_fk (k : ℕ) : (LB11_fk.{u} k).eval LB11_model LB11_ρ = (⟨k⟩ : ULift ℕ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (⟨((LB11_fk.{u} k).eval LB11_model LB11_ρ).down + 1⟩ : ULift ℕ) = ⟨k + 1⟩
    rw [ih]

theorem LB11_eval_nk (k : ℕ) : (LB11_nk.{u} k).eval LB11_model LB11_ρ = (⟨k⟩ : ULift ℕ) :=
  LB11_eval_fk k

theorem LB11_carrier_infinite :
    Infinite ((((LB11_B'.{u}.M ∅).obj (Opposite.op (LB11_P1.sortObj ∅ (.inl ⟨⟩)))).obj.obj
      (LB11_P0.sortObj ∅ (.inl ⟨⟩)))) := by
  obtain ⟨e⟩ := LB11_B'.{u}.M_equiv ∅ ⟨⟩ (.inl ⟨⟩)
  let val : Quot (fun t t' : Term LB11_B'.{u}.sig.tilde [Sum.inl (⟨⟩ : LB11_V1)]
      (.inr (.inl ⟨⟩)) => Provable (LB11_B'.Etot ∅) t t') → ULift ℕ :=
    Quot.lift (fun t => t.eval LB11_model LB11_ρ)
      (fun _ _ h => Interp.eval_eq_of_provable LB11_model_sat h LB11_ρ)
  refine Infinite.of_injective (fun k => e.symm (Quot.mk _ (LB11_nk k))) (fun a b hab => ?_)
  have := congrArg val (e.symm.injective hab)
  simp only [val, LB11_eval_nk] at this
  exact congrArg ULift.down this

end Inf

/-! ### `B(*)` retracts onto the representable `y(*')`

`F : Ω̃_B → Ξ̃'` sends `w(x) ↦ x` and is the identity on `Ξ̃'`, so `Cxt(F) ∘ ιR = id`; it gives
`r : B(*) → y(*')`, and the element `w(x)` gives `s : y(*') → B(*)` with `s ≫ r = 𝟙`. -/

section Retract

open Opposite

/-- `F` on sorts -/
def LB11_Fsrt : LB11_B.{u}.sig.tilde.Srt → LB11_P1.{u}.sig.Srt
  | .inl _ => .inl ⟨⟩
  | .inr x => x

/-- `F : Ω̃_B → Ξ̃'` in `ASig*` -/
def LB11_F : KHom LB11_B.{u}.sig.tilde LB11_P1.{u}.sig where
  onSrt := LB11_Fsrt
  onSym f := match f with
    | .inl ⟨_, _, e⟩ => nomatch e
    | .inr (.inl ⟨a, b, e⟩) => Term.app (S := LB11_P1.sig) (.inl ⟨a, b, e⟩) (fun _ x => Term.var x)
    | .inr (.inr (.inl f)) => nomatch f
    | .inr (.inr (.inr (.inl att))) => nomatch att
    | .inr (.inr (.inr (.inr (.inl att)))) => nomatch att
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => Term.var Var.zero
    | .inr (.inr (.inr (.inr (.inr (.inr ω))))) => nomatch ω

theorem LB11_EtotB_empty (e : Equation LB11_B.{u}.sig.tilde) : e ∉ LB11_B.Etot ∅ := by
  intro h
  rcases h with (⟨e0, h0, -⟩ | ⟨e0, h0, -⟩) | h0
  · rcases h0 with (⟨e1, h1, -⟩ | ⟨e1, h1, -⟩) | h1 <;>
      · change _ ∈ (∅ : Set _) at h1; simp at h1
  · rcases h0 with (⟨e1, h1, -⟩ | ⟨e1, h1, -⟩) | h1 <;>
      · change _ ∈ (∅ : Set _) at h1; simp at h1
  · change _ ∈ (∅ : Set _) at h0; simp at h0

theorem LB11_F_resp : LB11_F.{u}.Resp (LB11_B.Etot ∅) (LB11_P1.Etot ∅) :=
  fun e he => absurd he (LB11_EtotB_empty e)

theorem LB11_KHom_ext {S T : Signature.{u}} {F G : KHom S T} (h1 : F.onSrt = G.onSrt)
    (h2 : ∀ f, HEq (F.onSym f) (G.onSym f)) : F = G := by
  cases F with | mk o1 s1 => cases G with | mk o2 s2 =>
  cases h1
  congr
  funext f
  exact eq_of_heq (h2 f)

theorem LB11_comp_id :
    (Signature.Hom.toKHom LB11_B.{u}.sig.inclR).comp LB11_F = KHom.id LB11_P1.{u}.sig := by
  refine LB11_KHom_ext ?_ ?_
  · funext s
    rcases s with a | τ
    · rfl
    · exact nomatch τ
  · intro f
    rcases f with ⟨a, b, e⟩ | att | f
    · cases e
      apply heq_of_eq
      show Term.app _ _ = Term.app _ _
      refine congrArg (Term.app _) ?_
      funext s x
      cases x with
      | zero => rfl
      | succ y => exact nomatch y
    · exact nomatch att
    · exact nomatch f

/-- `Ξ̃'` as an object of `APr` -/
abbrev LB11_X2 : APr.{u} := ⟨LB11_P1.{u}.sig, LB11_P1.Etot ∅⟩
/-- `Ω̃_B` as an object of `APr` -/
abbrev LB11_C : APr.{u} := ⟨LB11_B.{u}.sig.tilde, LB11_B.Etot ∅⟩

/-- `G = Cxt(F)` -/
abbrev LB11_G : CxtE (LB11_B.{u}.Etot ∅) ⥤ CxtE (LB11_P1.{u}.Etot ∅) := CxtE.mapK _ LB11_F_resp

theorem LB11_hG : LB11_B.{u}.ιR ∅ ⋙ LB11_G = 𝟭 _ := by
  let g2 : LB11_X2.{u} ⟶ LB11_C := ⟨_, LB11_B.respects_R ∅⟩
  let Fk : LB11_C.{u} ⟶ LB11_X2 := ⟨_, LB11_F_resp⟩
  have hc : g2 ≫ Fk = 𝟙 _ := PresHom.ext LB11_comp_id
  have h := cxtMap_comp g2 Fk
  rw [hc, cxtMap_id] at h
  exact h.symm

/-- the entity `*` of `1` -/
abbrev LB11_e0 : (LB11_P0.{u}.schema ∅).Collage := LB11_P0.sortObj ∅ (.inl ⟨⟩)
/-- the entity `*'` of `ℕ` -/
abbrev LB11_e1 : (LB11_P1.{u}.schema ∅).Collage := LB11_P1.sortObj ∅ (.inl ⟨⟩)

/-- `I = B(*)` -/
abbrev LB11_I : Instance (LB11_P1.{u}.schema ∅) := (LB11_B.{u}.M ∅).obj (op LB11_e0)

/-- `y(*')` -/
abbrev LB11_Y : Instance (LB11_P1.{u}.schema ∅) := (yInst (LB11_P1.{u}.schema ∅)).obj (op LB11_e1)

/-- `ci` fully faithful -/
noncomputable def LB11_ff : (LB11_P1.{u}.collageIncl ∅).FullyFaithful :=
  (LB11_P1.collageIncl_fullyFaithful ∅).some

/-- the components of `r` -/
noncomputable def LB11_rapp (c : (LB11_P1.{u}.schema ∅).Collage) :
    LB11_I.{u}.obj.obj c → LB11_Y.{u}.obj.obj c := fun φ =>
  LB11_ff.preimage ((LB11_G.map φ ≫ eqToHom (Functor.congr_obj LB11_hG _) :
    (LB11_P1.collageIncl ∅).obj LB11_e1 ⟶ (LB11_P1.collageIncl ∅).obj c))

theorem LB11_eqh {C : Type*} [Category C] {A Y Y' Z Z' : C} (ψ : A ⟶ Y) (e1 : Y ⟶ Z)
    (x : Z ⟶ Z') (e2 : Z' ⟶ Y') (e3 : Y' ⟶ Z') (h : e2 ≫ e3 = 𝟙 _) :
    (ψ ≫ e1 ≫ x ≫ e2) ≫ e3 = (ψ ≫ e1) ≫ x := by
  simp only [Category.assoc, h, Category.comp_id]

/-- `r` as a natural transformation -/
noncomputable def LB11_rnat : LB11_I.{u}.obj ⟶ LB11_Y.{u}.obj where
  app c := TypeCat.ofHom (LB11_rapp c)
  naturality c c' m := by
    ext φ
    change LB11_rapp c' (φ ≫ (LB11_B.ιR ∅).map ((LB11_P1.collageIncl ∅).map m)) =
      LB11_rapp c φ ≫ m
    apply LB11_ff.map_injective
    simp only [LB11_rapp]
    rw [CategoryTheory.Functor.map_comp, LB11_ff.map_preimage, LB11_ff.map_preimage]
    have hc : LB11_G.map (φ ≫ (LB11_B.ιR ∅).map ((LB11_P1.collageIncl ∅).map m)) =
        LB11_G.map φ ≫ LB11_G.map ((LB11_B.ιR ∅).map ((LB11_P1.collageIncl ∅).map m)) :=
      LB11_G.map_comp _ _
    rw [hc]
    have h := Functor.congr_hom LB11_hG.{u} ((LB11_P1.collageIncl ∅).map m)
    simp only [Functor.comp_map, Functor.id_map] at h
    rw [h]
    refine LB11_eqh _ _ _ _ _ ?_
    simp

/-- `r : B(*) ⟶ y(*')` -/
noncomputable def LB11_r : LB11_I.{u} ⟶ LB11_Y.{u} :=
  (IsInstance (LB11_P1.{u}.schema ∅)).fullyFaithfulι.preimage LB11_rnat

/-- the element `w(x) ∈ B(*)(*')` -/
def LB11_wx : LB11_I.{u}.obj.obj LB11_e1 :=
  (CategoryTheory.Quotient.functor _).map
    (LB11_args1 (Term.app (S := LB11_B.{u}.sig.tilde) (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟩))))))
      (fun _ x => Term.var x)) :
      (⟨[Sum.inl ⟨⟩]⟩ : Cxt LB11_B.{u}.sig.tilde) ⟶ ⟨[Sum.inr (Sum.inl ⟨⟩)]⟩)

/-- `s : y(*') ⟶ B(*)` -/
noncomputable def LB11_s : LB11_Y.{u} ⟶ LB11_I.{u} :=
  (IsInstance (LB11_P1.{u}.schema ∅)).fullyFaithfulι.preimage (coyonedaEquiv.symm LB11_wx)

theorem LB11_r_wx : LB11_rapp.{u} LB11_e1 LB11_wx = 𝟙 _ := by
  apply LB11_ff.map_injective
  simp only [LB11_rapp, Functor.FullyFaithful.map_preimage, Functor.map_id]
  have hw : LB11_G.{u}.map LB11_wx = 𝟙 _ := by
    change (CategoryTheory.Quotient.functor _).map _ = (CategoryTheory.Quotient.functor _).map _
    congr 1
    funext s x
    cases x with
    | zero => rfl
    | succ y => exact nomatch y
  rw [hw, CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  rfl

theorem LB11_sr : LB11_s.{u} ≫ LB11_r = 𝟙 _ := by
  apply (IsInstance (LB11_P1.{u}.schema ∅)).fullyFaithfulι.map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  change coyonedaEquiv.symm LB11_wx ≫ LB11_rnat = 𝟙 LB11_Y.{u}.obj
  apply coyonedaEquiv.injective
  rw [coyonedaEquiv_comp, Equiv.apply_symm_apply]
  exact LB11_r_wx

end Retract

/-! ### Assembly -/

section Assembly

open Opposite

theorem LB11_inj {𝒯 : Type u} [SmallCategory 𝒯] {R : Schema 𝒯} {A A' : Instance R}
    (f : A ⟶ A') (g : A' ⟶ A) (hfg : f ≫ g = 𝟙 A) (c : R.Collage) :
    Function.Injective (((IsInstance R).ι.map f).app c) := by
  have key : ∀ a, ((IsInstance R).ι.map g).app c (((IsInstance R).ι.map f).app c a) = a := by
    intro a
    rw [← types_comp_apply (((IsInstance R).ι.map f).app c) (((IsInstance R).ι.map g).app c),
      ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, hfg,
      CategoryTheory.Functor.map_id]
    rfl
  intro a b h
  rw [← key a, ← key b, h]

theorem LB11_main (B'' : BimodPres LB11_P0.{u} LB11_P0.{u}) (hB : LB11_FiniteBimodPres B'')
    (e : (B''.bimodule ∅) ≅ Bimodule.comp (LB11_B.bimodule ∅) (LB11_B'.bimodule ∅)) : False := by
  have hfin := LB11_carrier_finite B'' hB
  have hinf := LB11_carrier_infinite.{u}
  let N := LB11_B'.{u}.bimodule ∅
  haveI := N.isIso_lambdaUnit
  -- `B'(*') ↪ Λ(y *')`
  have i1 := LB11_inj (N.lambdaUnit.app (op LB11_e1)) (inv (N.lambdaUnit.app (op LB11_e1)))
    (IsIso.hom_inv_id _) LB11_e0
  -- `Λ(y *') ↪ Λ(B(*))`
  have i2 := LB11_inj (N.Lambda.map LB11_s) (N.Lambda.map LB11_r)
    (by rw [← CategoryTheory.Functor.map_comp, LB11_sr, CategoryTheory.Functor.map_id]) LB11_e0
  -- `comp(*) ↪ B''(*)`
  have hinv : e.inv.φ ≫ e.hom.φ = 𝟙 _ := congrArg Bimodule.Hom.φ e.inv_hom_id
  have i3 := LB11_inj (e.inv.φ.app (op LB11_e0)) (e.hom.φ.app (op LB11_e0))
    (by rw [← NatTrans.comp_app, hinv]; rfl) LB11_e0
  have hI := @Infinite.of_injective _ _ hinf
    (fun a => ((IsInstance _).ι.map (e.inv.φ.app (op LB11_e0))).app LB11_e0
      (((IsInstance _).ι.map (N.Lambda.map LB11_s)).app LB11_e0
        (((IsInstance _).ι.map (N.lambdaUnit.app (op LB11_e1))).app LB11_e0 a)))
    (i3.comp (i2.comp i1))
  exact @not_finite _ hI hfin

end Assembly

/-- **Lemma B.11.** -/
theorem LB_11 :
    ∃ (S : Signature.{u}) (ES : Set (Equation S)) (P P' P'' : SchemaPres S)
      (B : BimodPres P P') (B' : BimodPres P' P''),
      LB11_FiniteSchemaPres P ∧ LB11_FiniteSchemaPres P' ∧ LB11_FiniteSchemaPres P'' ∧
      LB11_FiniteBimodPres B ∧ LB11_FiniteBimodPres B' ∧
      ¬ ∃ B'' : BimodPres P P'', LB11_FiniteBimodPres B'' ∧
        Nonempty ((B''.bimodule ES) ≅ Bimodule.comp (B.bimodule ES) (B'.bimodule ES)) :=
  ⟨LB11_S, ∅, LB11_P0, LB11_P1, LB11_P0, LB11_B, LB11_B', LB11_fin0, LB11_fin1, LB11_fin0,
    LB11_finB, LB11_finB', fun ⟨B'', hB, ⟨e⟩⟩ => LB11_main B'' hB e⟩

end AlgDB.Syntax.LB_11
