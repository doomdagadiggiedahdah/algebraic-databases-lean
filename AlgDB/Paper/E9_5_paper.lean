import AlgDB.Paper.S9_4
import AlgDB.Paper.E9_3
import AlgDB.Paper.E6_17_paper
import AlgDB.Paper.E5_13_paper
import AlgDB.Paper.E9_5

/-!
# Example 9.5, faithful statements (DRAFT: statements only, proofs `sorry`)

`ref/paper.txt` l.5615 onward: the query `Q = Q93` of Example 9.3 on the schema `S` of Example 5.8.

All typeside statements are over the corrected typeside `ES := E6_17_paper.ES`
(`TypeEqs_strict_paper`): Fig. 2 literally is inconsistent (`TypeSide.TypeEqs_inconsistent`,
`⊤ ≈ ⊥`, see `ERRATA.md`), so over it every statement would be trivial. No hypothesis
such as `stdInterp.Sat ES` is needed: the statements are presentation-level, and `J`, `I` are the
presented instances `J58`, `I58` of `E6_17_paper` (`J` is table data over the presented `J_t`).

## (a) the result schema R is isomorphic to Example 5.14's, and M_o is the instance of 6.16

* `E9_5_paper_schema_iso`: an isomorphism of presented schemas `Q93.resultSchema ≅ R14`:
  mutually inverse signature morphisms respecting the (total) equations and the typeside part.
* `E9_5_paper_schema_iso_sem`: the same as an isomorphism `Q93.resultSchema.schema ES ≅ R14.schema ES`
  in the category of schemas.
* `E9_5_paper_frozen_pres`: the presentation `⟨Q_f⟩/Q_w` of `Q93` is the presentation (28) of 6.16 up to typeside equations (amendment 1)
  (`presI`); `E9_5_paper_frozen_iso`: hence `M_o = Q93.frozenInst ≅ I58` as `S`-instances.

## (b) the table

`E9_5_paper_table`: `Γ_Q(J) = Q93.eval J58` has exactly three rows, and the columns
`(emp_last, dept_name, diff)` (read through `M_r`, i.e. `gammaTypeIso` at the attribute arrows) are
the printed `(Noether, HR, 100)`, `(Euclid, HR, 150)`, `(Euclid, Admin, 0)`.

PAPER TYPO: the paper's worked first row says "`d1.sec.sal - e1.sal`"; the transform `[e ≔ e2, d ≔ d1]`
gives `Q_r(diff) = d1.sec.sal − e2.sal = 300 − 200 = 100` (the table is right, the prose has `e1`
for `e2`). Not stated as a separate refutation.
-/

universe u

namespace AlgDB.Paper.E9_5_paper

open CategoryTheory Opposite AlgDB.Syntax AlgDB.Syntax.E58 AlgDB.Syntax.E513
  AlgDB.Paper.E9_3 AlgDB.Paper.E6_17_paper

/-- **9.5 (a).** `R` is isomorphic to the schema of Example 5.14, as presented schemas: inverse
signature morphisms over `TypeSig`, respecting the equations, compatible with the typeside
inclusion. -/
theorem E9_5_paper_schema_iso :
    ∃ (F : KHom Q93.resultSchema.sig R14.sig) (G : KHom R14.sig Q93.resultSchema.sig),
      F.comp G = KHom.id _ ∧ G.comp F = KHom.id _ ∧
      F.Resp (Q93.resultSchema.Etot ES) (R14.Etot ES) ∧
      G.Resp (R14.Etot ES) (Q93.resultSchema.Etot ES) ∧
      (Signature.Hom.toKHom Q93.resultSchema.prof.sig.inclSig).comp F =
        Signature.Hom.toKHom R14.prof.sig.inclSig ∧
      (Signature.Hom.toKHom R14.prof.sig.inclSig).comp G =
        Signature.Hom.toKHom Q93.resultSchema.prof.sig.inclSig := by
  open AlgDB.Paper.E9_5.ResTwin in
  exact ⟨F, G, FG, GF, respF ES, respG ES, KAF,
    khom_ext rfl fun f => heq_of_eq (symG f)⟩



/-! ### Helpers for `frozen_iso` (the two `Admin` terms are provably equal in `ES`) -/

open AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith in
theorem E9_5p_dot_eps {Γ : Ctx TypeSig} (a : Term TypeSig Γ TSort.str) :
    Provable ES (dot a eps) a :=
  have hE : TypeEqs_strict_paper ⊆ ES := Set.Subset.rfl
  ax_inst (e := eqn [TSort.str] TSort.str (dot v0 eps) v0) memB (t1 a) (by sbA) (by sbA)

open AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith in
theorem E9_5p_admin_ts :
    Provable ES (dot (lit 26) (dot (lit 3) (dot (lit 12) (dot (lit 8) (lit 13)))) :
      Term TypeSig [] TSort.str) (strT (word "Admin")) := by
  refine cong_dot (Provable.refl _) (cong_dot (Provable.refl _) (cong_dot (Provable.refl _)
    (cong_dot (Provable.refl _) ?_)))
  exact (E9_5p_dot_eps _).symm

open AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith in
theorem E9_5p_admin_prov {Γ : Ctx P58.sig} :
    Provable (P58.Etot ES) (E9_3.adminT (Γ := Γ)) (E6_17_paper.adminT (Γ := Γ)) := by
  have h := Provable.translate (ProfPresentation.inclSig_resp ES P58.prof)
    (Γ := ([] : Ctx TypeSig)) (Δ := Γ) (fun _ x => by cases x) E9_5p_admin_ts
  have key : ∀ A B : Term P58.sig Γ (.inr TSort.str), A = E9_3.adminT (Γ := Γ) → B = E6_17_paper.adminT (Γ := Γ) →
      Provable (P58.Etot ES) A B → Provable (P58.Etot ES) (E9_3.adminT (Γ := Γ)) (E6_17_paper.adminT (Γ := Γ)) := by
    rintro A B rfl rfl h; exact h
  refine key _ _ rfl ?_ h
  refine (Term.translate_eq_subst _ _ _).trans ?_
  refine Eq.trans (congrArg (fun r => Term.subst r _) (translateV_inclSig (P := P58.prof.sig) _)) ?_
  unfold E6_17_paper.adminT
  congr 1
  funext s x
  cases x


section PresIso

open AlgPresentation in
/-- The generic point of `P2` solves the equations of `P1` when each of them is provable. -/
theorem E9_5p_sol {S : Signature.{0}} (E : Set (Equation S)) (Γ : Ctx S)
    (E1 E2 : Set (Equation S)) (i1 : ∀ e ∈ E1, e.ctx = Γ) (i2 : ∀ e ∈ E2, e.ctx = Γ)
    (H : ∀ e ∈ E1, ∀ h : e.ctx = Γ,
      Provable (fullEqns E (⟨Γ, E2, i2⟩ : AlgPresentation S)) (e.toConst h).lhs (e.toConst h).rhs) :
    gen E (⟨Γ, E2, i2⟩ : AlgPresentation S) ∈
      solSet E (⟨Γ, E1, i1⟩ : AlgPresentation S) (quotAlg E (⟨Γ, E2, i2⟩ : AlgPresentation S)) := by
  intro e he
  have hc : e.ctx = Γ := i1 e he
  have hax := H e he hc
  refine CategoryTheory.Quotient.sound _ (fun s' x => ?_)
  match s', x with
  | _, .zero =>
    exact (congrArg₂ (fun x y => Provable (fullEqns E (⟨Γ, E2, i2⟩ : AlgPresentation S)) x y)
      (Term.toConst_eq _) (Term.toConst_eq _)).mp hax

open AlgPresentation in
theorem E9_5p_alg_iso {S : Signature.{0}} (E : Set (Equation S)) (Γ : Ctx S)
    (E1 E2 : Set (Equation S)) (i1 : ∀ e ∈ E1, e.ctx = Γ) (i2 : ∀ e ∈ E2, e.ctx = Γ)
    (H12 : ∀ e ∈ E1, ∀ h : e.ctx = Γ,
      Provable (fullEqns E (⟨Γ, E2, i2⟩ : AlgPresentation S)) (e.toConst h).lhs (e.toConst h).rhs)
    (H21 : ∀ e ∈ E2, ∀ h : e.ctx = Γ,
      Provable (fullEqns E (⟨Γ, E1, i1⟩ : AlgPresentation S)) (e.toConst h).lhs (e.toConst h).rhs) :
    Nonempty (quotAlg E (⟨Γ, E1, i1⟩ : AlgPresentation S) ≅
      quotAlg E (⟨Γ, E2, i2⟩ : AlgPresentation S)) := by
  let P1 : AlgPresentation S := ⟨Γ, E1, i1⟩
  let P2 : AlgPresentation S := ⟨Γ, E2, i2⟩
  have s12 := E9_5p_sol E Γ E1 E2 i1 i2 H12
  have s21 := E9_5p_sol E Γ E2 E1 i2 i1 H21
  let f : quotAlg E P1 ⟶ quotAlg E P2 := toAlgHom (quotAlg E P2) (gen E P2) s12
  let g : quotAlg E P2 ⟶ quotAlg E P1 := toAlgHom (quotAlg E P1) (gen E P1) s21
  have hf : f.hom.app (genObj E P1) (gen E P1) = gen E P2 := toA_gen _ _ s12
  have hg : g.hom.app (genObj E P2) (gen E P2) = gen E P1 := toA_gen _ _ s21
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · have u := (universal (E := E) (P := P1) (quotAlg E P1) (gen E P1) (gen_mem_solSet E P1)).unique
      (y₁ := f ≫ g) (y₂ := 𝟙 _) ?_ rfl
    · exact u
    · show g.hom.app _ (f.hom.app _ (gen E P1)) = gen E P1
      rw [hf, hg]
  · have u := (universal (E := E) (P := P2) (quotAlg E P2) (gen E P2) (gen_mem_solSet E P2)).unique
      (y₁ := g ≫ f) (y₂ := 𝟙 _) ?_ rfl
    · exact u
    · show f.hom.app _ (g.hom.app _ (gen E P2)) = gen E P2
      rw [hg, hf]

end PresIso

theorem E9_5p_prov_toConst {X : AlgPresentation P58.sig} {s : P58.sig.Srt}
    {t t' : Term P58.sig X.ctx s} (h : Provable (P58.Etot ES) t t') :
    Provable (AlgPresentation.fullEqns (P58.Etot ES) X) t.toConst t'.toConst := by
  rw [Term.toConst_eq, Term.toConst_eq]
  exact (Provable.inclC X.ctx (fun e he => Or.inl ⟨e, he, rfl⟩) h).subst _

theorem E9_5p_H12 : ∀ e ∈ Q93.Qw, ∀ h : e.ctx = presI.ctx,
    Provable (AlgPresentation.fullEqns (P58.Etot ES) presI) (e.toConst h).lhs (e.toConst h).rhs := by
  rintro e (rfl | rfl) h
  · have hax : Provable (AlgPresentation.fullEqns (P58.Etot ES) presI) _ _ :=
      Provable.ax (E := AlgPresentation.fullEqns (P58.Etot ES) presI) _
        (Or.inr ⟨_, Or.inl rfl, rfl, rfl⟩)
    refine Provable.trans ?_ (Provable.symm
      (E9_5p_prov_toConst (X := presI) (E9_5p_admin_prov (Γ := presI.ctx))))
    exact hax
  · exact Provable.ax (E := AlgPresentation.fullEqns (P58.Etot ES) presI) _
        (Or.inr ⟨_, Or.inr rfl, rfl, rfl⟩)

theorem E9_5p_H21 : ∀ e ∈ E6_17_paper.EI, ∀ h : e.ctx = Q93.frozen.ctx,
    Provable (AlgPresentation.fullEqns (P58.Etot ES) Q93.frozen) (e.toConst h).lhs (e.toConst h).rhs := by
  rintro e (rfl | rfl) h
  · have hax : Provable (AlgPresentation.fullEqns (P58.Etot ES) Q93.frozen) _ _ :=
      Provable.ax (E := AlgPresentation.fullEqns (P58.Etot ES) Q93.frozen) _
        (Or.inr ⟨_, Or.inl rfl, rfl, rfl⟩)
    refine Provable.trans ?_
      (E9_5p_prov_toConst (X := Q93.frozen) (E9_5p_admin_prov (Γ := Q93.frozen.ctx)))
    exact hax
  · exact Provable.ax (E := AlgPresentation.fullEqns (P58.Etot ES) Q93.frozen) _
        (Or.inr ⟨_, Or.inr rfl, rfl, rfl⟩)


/-! ### `frozen_pres` is false: a size count separates the two `Admin` terms -/

/-- Sum of the entries of an `ℕ`-valued environment. -/
def E9_5p_sumEnv : (l : List P58.sig.Srt) → Env (fun _ => ℕ) l → ℕ
  | [], _ => 0
  | _ :: l, e => e Var.zero + E9_5p_sumEnv l (fun _ x => e x.succ)

/-- The interpretation computing the number of nodes of a term. -/
def E9_5p_sizeI : Interp P58.sig := ⟨fun _ => ℕ, fun f env => 1 + E9_5p_sumEnv (P58.sig.dom f) env⟩

/-- The node count of the right-hand side of an equation. -/
def E9_5p_rhsSize (e : Equation P58.sig) : ℕ := e.rhs.eval E9_5p_sizeI (fun _ _ => (0 : ℕ))

theorem E9_5p_sizes_differ : ∀ e ∈ E6_17_paper.EI, E9_5p_rhsSize e ≠ E9_5p_rhsSize whereAdmin := by
  rintro e (rfl | rfl) <;> decide

theorem E9_5p_frozen_pres_false : Q93.frozen ≠ presI := by
  intro h
  have hE : Q93.Qw = E6_17_paper.EI := congrArg AlgPresentation.eqns h
  have hm : whereAdmin ∈ E6_17_paper.EI := hE ▸ (Or.inl rfl : whereAdmin ∈ Q93.Qw)
  rcases hm with hm | hm
  · exact E9_5p_sizes_differ _ (Or.inl rfl) (by rw [hm])
  · exact E9_5p_sizes_differ _ (Or.inr rfl) (by rw [hm])

/-- **9.5 (a).** "`M_o` is the instance from Example 6.16": the presentation `⟨Q_f⟩/Q_w` of
`Q93` is the presentation `(Γ_I, E_I)` of 6.16 (28), up to the typeside equations: same context,
and each presentation's equations are provable from the other's (over `P58.Etot ES`).
AMENDMENT 1 (lead-U): the locked form `Q93.frozen = presI` is false as a Lean equality
(`E9_5p_frozen_pres_false`): the string `Admin` is encoded as `E9_3.adminT` (ending in `lit 13`) in
`Q93` and as `E6_17_paper.adminT` (ending in `dot (lit 13) eps`) in `presI`; the two are equal
only modulo the monoid law `dot x eps = x`. -/
theorem E9_5_paper_frozen_pres :
    Q93.frozen.ctx = presI.ctx ∧
    (∀ e ∈ Q93.Qw, ∀ h : e.ctx = presI.ctx,
      Provable (AlgPresentation.fullEqns (P58.Etot ES) presI) (e.toConst h).lhs (e.toConst h).rhs) ∧
    (∀ e ∈ E6_17_paper.EI, ∀ h : e.ctx = Q93.frozen.ctx,
      Provable (AlgPresentation.fullEqns (P58.Etot ES) Q93.frozen) (e.toConst h).lhs (e.toConst h).rhs) :=
  ⟨by first | rfl | decide, E9_5p_H12, E9_5p_H21⟩

section E9_5p_Phi

open SchemaPres

theorem E9_5p_ext {𝒯 : Type*} [SmallCategory 𝒯] {A B : Schema 𝒯} (F G : SchemaMapping A B)
    (hE : F.E = G.E)
    (hO : ∀ a t x, (F.O.app a).app t x =
      (B.O.map (eqToHom (Functor.congr_obj hE a.unop)).op).app t ((G.O.app a).app t x)) :
    F = G := by
  obtain ⟨E, O⟩ := F
  obtain ⟨E', O'⟩ := G
  cases hE
  congr 1
  ext a t x
  have := hO a t x
  simpa using this

theorem E9_5p_eqIso_inv {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G) (X : C) :
    ∃ h', (eqToIso h).inv.app X = eqToHom h' := by subst h; exact ⟨rfl, rfl⟩

theorem E9_5p_eqIso_hom {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G) (X : C) :
    ∃ h', (eqToIso h).hom.app X = eqToHom h' := by subst h; exact ⟨rfl, rfl⟩

theorem E9_5p_eqh_map {C D : Type*} [Category C] [Category D] (K : C ⥤ D) {X Y : C} {p : X ⟶ Y}
    (hp : ∃ h, p = eqToHom h) : ∃ h, K.map p = eqToHom h := by
  obtain ⟨h, rfl⟩ := hp; exact ⟨_, eqToHom_map K h⟩

theorem E9_5p_sandwich {C : Type*} [Category C] {X0 X1 X2 X Y Y2 Y1 : C}
    (p1 : X0 ⟶ X1) (p2 : X1 ⟶ X2) (a : X2 = X) (x : X ⟶ Y) (b : Y = Y2) (q2 : Y2 ⟶ Y1)
    (q1 : Y1 ⟶ Y) (c : X0 = X) (h1 : ∃ h, p1 = eqToHom h) (h2 : ∃ h, p2 = eqToHom h)
    (h3 : ∃ h, q2 = eqToHom h) (h4 : ∃ h, q1 = eqToHom h) :
    p1 ≫ (p2 ≫ ((eqToHom a ≫ x ≫ eqToHom b) ≫ q2)) ≫ q1 = eqToHom c ≫ x := by
  obtain ⟨e1, rfl⟩ := h1; obtain ⟨e2, rfl⟩ := h2; obtain ⟨e3, rfl⟩ := h3; obtain ⟨e4, rfl⟩ := h4
  subst e1 e2 a b e3; simp

theorem E9_5p_core {C C' : Type*} [Category C] [Category C'] (K1 : C ⥤ C') (K2 : C' ⥤ C)
    (hK : K1 ⋙ K2 = 𝟭 C) {X Y X0 : C} {X1 Y1 : C'} (x : X ⟶ Y) (p1 : X0 ⟶ K2.obj X1)
    (p2 : X1 ⟶ K1.obj X) (q2 : K1.obj Y ⟶ Y1) (q1 : K2.obj Y1 ⟶ Y) (r : X0 ⟶ X)
    (h1 : ∃ h, p1 = eqToHom h) (h2 : ∃ h, p2 = eqToHom h) (h3 : ∃ h, q2 = eqToHom h)
    (h4 : ∃ h, q1 = eqToHom h) (hr : ∃ h, r = eqToHom h) :
    p1 ≫ K2.map (p2 ≫ K1.map x ≫ q2) ≫ q1 = r ≫ x := by
  have hx := Functor.congr_hom hK x
  simp only [Functor.comp_map] at hx
  rw [Functor.map_comp, Functor.map_comp, hx]
  obtain ⟨_, rfl⟩ := hr
  obtain ⟨e1, rfl⟩ := h1; obtain ⟨e4, rfl⟩ := h4
  rw [E9_5p_eqh_map K2 h2 |>.choose_spec, E9_5p_eqh_map K2 h3 |>.choose_spec]
  simp

theorem E9_5p_toMapping_comp_id {S : Signature} {ES : Set (Equation S)} {P Q : SchemaPres S}
    (m1 : PresMor ES P Q) (m2 : PresMor ES Q P)
    (hG : m1.KG ≫ m2.KG = 𝟙 _) (hT : m1.KT ≫ m2.KT = 𝟙 _) :
    m1.toMapping.comp m2.toMapping = SchemaMapping.id _ := by
  have hG' : cxtMap m1.KG ⋙ cxtMap m2.KG = 𝟭 _ := by rw [← cxtMap_comp, hG, cxtMap_id]
  have hT' : cxtMap m1.KT ⋙ cxtMap m2.KT = 𝟭 _ := by rw [← cxtMap_comp, hT, cxtMap_id]
  have hE : m1.entMap ⋙ m2.entMap = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
    · exact ObjectProperty.FullSubcategory.ext (Functor.congr_obj hG' X.obj)
    · apply (ObjectProperty.ι _).map_injective
      simp only [Functor.map_comp, eqToHom_map, Functor.id_map]
      exact Functor.congr_hom hG' f.hom
  refine E9_5p_ext _ _ hE ?_
  intro a t x
  obtain ⟨a⟩ := a
  change (eqToIso m2.eqL).inv.app (m1.entMap.obj a) ≫ (cxtMap m2.KT).map
      ((eqToIso m1.eqL).inv.app a ≫ (cxtMap m1.KT).map x ≫ (eqToIso m1.eqM).hom.app t) ≫
      (eqToIso m2.eqM).hom.app t =
    (ObjectProperty.ι _ ⋙ P.prof.graphIncl ES).map (eqToHom (Functor.congr_obj hE a)) ≫ x
  exact E9_5p_core _ _ hT' x _ _ _ _ _ (E9_5p_eqIso_inv m2.eqL (m1.entMap.obj a))
    (E9_5p_eqIso_inv m1.eqL a) (E9_5p_eqIso_hom m1.eqM t)
    (E9_5p_eqIso_hom m2.eqM t) (by exact ⟨_, eqToHom_map _ _⟩)

open AlgDB.Paper.E9_5 in
/-- graph part of `R → R14` -/
def E9_5p_kgF : KHom (Signature.ofQuiver Q93.resultSchema.cat.V) (Signature.ofQuiver R14.cat.V) where
  onSrt := fun _ => Vtx14.A
  onSym := fun e => e.2.2.elim

/-- graph part of `R14 → R` -/
def E9_5p_kgG : KHom (Signature.ofQuiver R14.cat.V) (Signature.ofQuiver Q93.resultSchema.cat.V) where
  onSrt := fun _ => ResNode.star
  onSym := fun e => e.2.2.elim

/-- `R → R14` as a presentation morphism (graph part trivial, `Ξ̃` part `ResTwin.F`). -/
def E9_5p_mF : PresMor ES Q93.resultSchema R14 where
  KG := ⟨E9_5p_kgF, fun _ h => absurd h (Set.notMem_empty _)⟩
  KT := E9_5.ResTwin.Fh ES
  comm_g := PresHom.ext (E9_5.ResTwin.khom_ext (funext fun s => rfl) fun f => f.2.2.elim)
  comm_s := PresHom.ext E9_5.ResTwin.KAF

theorem E9_5p_KAG : E9_5.ResTwin.iB.comp E9_5.ResTwin.G = E9_5.ResTwin.iA :=
  E9_5.ResTwin.khom_ext rfl fun f => heq_of_eq (E9_5.ResTwin.symG f)

/-- `R14 → R`. -/
def E9_5p_mG : PresMor ES R14 Q93.resultSchema where
  KG := ⟨E9_5p_kgG, fun _ h => absurd h (Set.notMem_empty _)⟩
  KT := E9_5.ResTwin.Gh ES
  comm_g := PresHom.ext (E9_5.ResTwin.khom_ext (funext fun s => rfl) fun f => f.2.2.elim)
  comm_s := PresHom.ext E9_5p_KAG

/-- **The iso `φ : R ≅ R14`** (9.5), explicit. -/
noncomputable def E9_5p_phi : Q93.resultSchema.schema ES ≅ R14.schema ES where
  hom := E9_5p_mF.toMapping
  inv := E9_5p_mG.toMapping
  hom_inv_id := E9_5p_toMapping_comp_id _ _
    (PresHom.ext (E9_5.ResTwin.khom_ext (funext fun s => rfl) fun f => f.2.2.elim))
    (PresHom.ext E9_5.ResTwin.FG)
  inv_hom_id := E9_5p_toMapping_comp_id _ _
    (PresHom.ext (E9_5.ResTwin.khom_ext (funext fun s => rfl) fun f => f.2.2.elim))
    (PresHom.ext E9_5.ResTwin.GF)

end E9_5p_Phi

/-- **9.5 (a), semantic form.** The same isomorphism, in the category of schemas. -/
theorem E9_5_paper_schema_iso_sem :
    Nonempty (Q93.resultSchema.schema ES ≅ R14.schema ES) := ⟨E9_5p_phi⟩

/-- **9.5 (a).** `M_o = Q93.frozenInst` is the instance `I` of Example 6.16 (`I58`). -/
theorem E9_5_paper_frozen_iso : Nonempty (Q93.frozenInst ES ≅ I58) := by
  obtain ⟨f⟩ := E9_5p_alg_iso (P58.Etot ES) Q93.frozen.ctx Q93.frozen.eqns presI.eqns
    Q93.frozen.inCtx presI.inCtx E9_5p_H12 E9_5p_H21
  exact ⟨ObjectProperty.isoMk _
    (Functor.isoWhiskerLeft (P58.collageIncl ES) ((ObjectProperty.ι _).mapIso f))⟩

open AlgPresentation in
theorem E9_5p_compat_term (X : AlgPresentation P58.sig) (f : P58.instSem ES X ⟶ J58) {τ : TypeSide.TSort}
    (t : Term P58.sig X.ctx (.inr τ)) :
    J58data.sortEquiv J58_sat (.inr τ)
      (f.hom.app (P58.sortObj ES (.inr τ)) (evT (quotAlg (P58.Etot ES) X) (gen (P58.Etot ES) X) t)) =
      t.eval J58data.interp (SchemaPres.ptEnv J58data J58_sat X f) := by
  let σ := (Quotient.functor (homRel (P58.Etot ES))).map (singleTo t : (⟨X.ctx⟩ : Cxt P58.sig) ⟶ ⟨[.inr τ]⟩)
  have n : (SchemaPres.gHom J58data J58_sat X f).hom.app _ ((quotAlg (P58.Etot ES) X).obj.map σ (gen (P58.Etot ES) X)) =
      (J58data.alg J58_sat).obj.map σ (SchemaPres.ptOf J58data J58_sat X f) :=
    ConcreteCategory.congr_hom ((SchemaPres.gHom J58data J58_sat X f).hom.naturality σ) (gen (P58.Etot ES) X)
  have n2 := n.trans (SchemaPres.FE_obj_map (P58.Etot ES) ⟨J58data.interp, J58_sat⟩ _ _)
  have e1 := SchemaPres.gHom_app J58data J58_sat X f (P58.sortObj ES (.inr τ))
    (evT (quotAlg (P58.Etot ES) X) (gen (P58.Etot ES) X) t)
  exact (congrArg (SchemaPres.envEquiv (car := J58data.interp.car) _) (e1.trans n2)).trans rfl

/-! ### Helpers for `table` -/

theorem E9_5p_adminE (ρ : Env J58data.interp.car GamI) :
    (E9_3.adminT (Γ := GamI)).eval J58data.interp ρ = strC "Admin" :=
  (Interp.eval_eq_of_provable J58_sat (E9_5p_admin_prov (Γ := GamI)) ρ).trans (adminT_eval ρ)

/-- The pair of generator values of a transform `M_o → J`. -/
noncomputable def E9_5p_q (f : Q93.frozenInst ES ⟶ J58) : Fin 7 × Fin 3 :=
  (SchemaPres.ptEnv J58data J58_sat Q93.frozen f (s := .inl Ent58.emp) Var.zero,
   SchemaPres.ptEnv J58data J58_sat Q93.frozen f (s := .inl Ent58.dept) (Var.succ Var.zero))

theorem E9_5p_ptEnv_eq (f : Q93.frozenInst ES ⟶ J58) :
    SchemaPres.ptEnv J58data J58_sat Q93.frozen f = envOf (E9_5p_q f) := by
  funext s v
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v

theorem E9_5p_q_inj : Function.Injective E9_5p_q := fun f g h => by
  apply SchemaPres.instHom_inj J58data J58_sat Q93.frozen
  rw [E9_5p_ptEnv_eq, E9_5p_ptEnv_eq, h]

theorem E9_5p_envOf_inj {p p' : Fin 7 × Fin 3} (h : envOf p = envOf p') : p = p' :=
  Prod.ext (congrFun (congrFun h (.inl Ent58.emp)) Var.zero)
    (congrFun (congrFun h (.inl Ent58.dept)) (Var.succ Var.zero))

theorem E9_5p_range_iff (ρ : Env J58data.interp.car presI.ctx) :
    (∃ f : Q93.frozenInst ES ⟶ J58, SchemaPres.ptEnv J58data J58_sat Q93.frozen f = ρ) ↔
    ∃ f : I58 ⟶ J58, SchemaPres.ptEnv J58data J58_sat presI f = ρ := by
  refine (SchemaPres.instHom_range J58data J58_sat Q93.frozen ρ).trans
    (Iff.trans ?_ (SchemaPres.instHom_range J58data J58_sat presI ρ).symm)
  constructor
  · intro H e he
    rcases he with rfl | rfl
    · exact (H E9_3.whereAdmin (Or.inl rfl)).trans ((E9_5p_adminE ρ).trans (adminT_eval ρ).symm)
    · exact H E9_3.whereSal (Or.inr rfl)
  · intro H e he
    rcases he with rfl | rfl
    · exact (H _ (Or.inl rfl)).trans ((adminT_eval ρ).trans (E9_5p_adminE ρ).symm)
    · exact H _ (Or.inr rfl)

theorem E9_5p_range : Set.range E9_5p_q = {(5, 0), (1, 0), (5, 1)} := by
  rw [← E6_17_paper_range]
  ext p
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨f', hf'⟩ := (E9_5p_range_iff (envOf (E9_5p_q f))).1 ⟨f, E9_5p_ptEnv_eq f⟩
    exact ⟨f', E9_5p_envOf_inj ((ptEnv_eq f').symm.trans hf')⟩
  · rintro ⟨f', rfl⟩
    obtain ⟨f, hf⟩ := (E9_5p_range_iff (envOf (evalGen f'))).2 ⟨f', ptEnv_eq f'⟩
    exact ⟨f, E9_5p_envOf_inj ((E9_5p_ptEnv_eq f).symm.trans hf)⟩

open AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith in
theorem E9_5p_sub_eval {Γ : Ctx P58.sig} (x y : Term P58.sig Γ (.inr TSort.int))
    (ρ : Env J58data.interp.car Γ) (a b : ℤ)
    (hx : x.eval J58data.interp ρ = numC a) (hy : y.eval J58data.interp ρ = numC b) :
    (E9_3.subT x y).eval J58data.interp ρ = numC (a - b) := by
  have h := eval_closed (add (num a) (neg (num b)) : Term TypeSig [] TSort.int) (fun _ v => nomatch v)
  have hp : presElem ES Jpres (Term.inclC Jpres.ctx (add (num a) (neg (num b)) : Term TypeSig [] TSort.int)) =
      numC (a - b) := by
    refine presElem_congr ES Jpres (Provable.inclC (E := ES) Jpres.ctx
      (F := AlgPresentation.fullEqns ES Jpres) (fun e he => Or.inl ⟨e, he, rfl⟩) ?_)
    have h1 : Provable ES (add (num a) (neg (num b)) : Term TypeSig [] TSort.int) (add (num a) (num (-b))) :=
      cong_add (Provable.refl _) (num_neg (ES := ES) Set.Subset.rfl b)
    have h2 := num_add (ES := ES) (Γ := []) Set.Subset.rfl a (-b)
    rw [← sub_eq_add_neg] at h2
    exact h1.trans h2
  rw [← hp, ← h]
  show Mt58.obj.op TSym.add _ = Mt58.obj.op TSym.add _
  congr 1
  funext s v
  cases v with
  | zero => exact hx.trans (eval_closed (num a : Term TypeSig [] TSort.int) _).symm
  | succ v => cases v with
    | zero =>
      show Mt58.obj.op TSym.neg _ = Mt58.obj.op TSym.neg _
      congr 1
      funext s v
      cases v with
      | zero => exact hy.trans (eval_closed (num b : Term TypeSig [] TSort.int) _).symm
      | succ v => cases v
    | succ v => cases v

/-- **9.5 (b).** `Γ_Q(J)(∗)` has three rows, with the printed values: an enumeration
`e : Γ_Q(J)(∗) ≃ Fin 3` such that the triple `(emp_last, dept_name, diff)` of the row `e⁻¹ i` is
the `i`-th printed row, the columns read as elements of `J_t` through `J58data.sortEquiv`.
(The enumeration is existential: row order is not part of the paper's content.) -/
theorem E9_5_paper_table :
    ∃ e : ((Q93.eval ES).obj J58).obj.obj (Q93.resultSchema.sortObj ES (.inl ResNode.star)) ≃ Fin 3,
      ∀ i : Fin 3,
        let row := e.symm i
        let col : ∀ {τ : TypeSide.TSort}, Var Q93.Qa τ → Mt58.obj.car τ := fun {τ} y =>
          J58data.sortEquiv J58_sat (.inr τ)
            (((Q93.bimodule ES).gammaTypeIso.hom.app J58).app
              ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)
              (((Q93.eval ES).obj J58).obj.map (Q93.attArrow ES y) row))
        (col empLast, col deptName, col diff) =
          ![(strC "Noether", strC "HR", numC 100),
            (strC "Euclid", strC "HR", numC 150),
            (strC "Euclid", strC "Admin", numC 0)] i := by
  obtain ⟨e1, he1⟩ := Q93.eval_table ES J58
  let g : Fin 3 → Fin 7 × Fin 3 := ![(1, 0), (5, 0), (5, 1)]
  have hg : Function.Injective g := by decide
  have hr : Set.range E9_5p_q = Set.range g := by
    rw [E9_5p_range]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g]
  have hex : ∀ i, ∃ f : Q93.frozenInst ES ⟶ J58, E9_5p_q f = g i := fun i =>
    (Set.ext_iff.1 hr (g i)).2 ⟨i, rfl⟩
  choose F hF using hex
  have hFi : Function.Injective F := fun i j h => hg ((hF i).symm.trans ((congrArg E9_5p_q h).trans (hF j)))
  have hFs : Function.Surjective F := fun f => by
    obtain ⟨i, hi⟩ := (Set.ext_iff.1 hr (E9_5p_q f)).1 ⟨f, rfl⟩
    exact ⟨i, E9_5p_q_inj ((hF i).trans hi)⟩
  let e2 : (Q93.frozenInst ES ⟶ J58) ≃ Fin 3 := (Equiv.ofBijective F ⟨hFi, hFs⟩).symm
  have hq : ∀ i, E9_5p_q (e2.symm i) = g i := fun i => hF i
  refine ⟨e1.trans e2, fun i => ?_⟩
  intro row col
  have hrow : e1 row = e2.symm i := e1.apply_symm_apply _
  have hcol : ∀ {τ : TypeSide.TSort} (y : Var Q93.Qa τ),
      col y = (Q93.Qr (Var.map Sum.inr y)).eval J58data.interp (envOf (g i)) := by
    intro τ y
    show J58data.sortEquiv J58_sat (.inr τ) _ = _
    rw [he1 row τ y, hrow]
    exact (E9_5p_compat_term Q93.frozen (e2.symm i) _).trans (by rw [E9_5p_ptEnv_eq, hq]; rfl)
  rw [hcol, hcol, hcol]
  have hs : ∀ a b : ℤ, ∀ (p : Fin 7 × Fin 3), (J58data.att Att58.sal p.1 = numC a) →
      (J58data.att Att58.sal (AlgDB.Tests.Ex.jsec p.2) = numC b) →
      (Q93.Qr (Var.map Sum.inr diff)).eval J58data.interp (envOf p) = numC (b - a) :=
    fun a b p h1 h2 => E9_5p_sub_eval _ _ _ b a h2 h1
  fin_cases i
  · exact Prod.ext rfl (Prod.ext rfl ((hs 200 300 (1, 0) rfl rfl).trans (congrArg numC (by norm_num))))
  · exact Prod.ext rfl (Prod.ext rfl ((hs 150 300 (5, 0) rfl rfl).trans (congrArg numC (by norm_num))))
  · exact Prod.ext rfl (Prod.ext rfl ((hs 150 150 (5, 1) rfl rfl).trans (congrArg numC (by norm_num))))

end AlgDB.Paper.E9_5_paper
