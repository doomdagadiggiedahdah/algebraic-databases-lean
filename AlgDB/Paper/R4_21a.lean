import AlgDB.Paper.R4_14_adj

/-!
# Remark 4.21, first half: the canonical presentation `(Σ_𝒯, E_𝒯)` of an algebraic theory

Paper, Remark 4.21 (paraphrased; `ref/paper.txt`, lines 2116-2120). Every algebraic theory 𝒯 has a
canonical presentation (Σ𝒯, E𝒯). Here Σ𝒯 is the underlying signature of Example 4.5, and an equation
in context lies in E𝒯 exactly when the morphisms of 𝒯 that it determines in the hom-set
𝒯(s₁ × ⋯ × sₙ, s) are equal. The category Cxt_Σ𝒯/E𝒯 is then isomorphic to 𝒯.

Encoding. "algebraic theory" is the paper's strict theory (`StrictATheory`, D3.1). `Σ_𝒯` is
`ATheory.underlyingSig` (E4.5). "the morphism corresponding to `t`" is the interpretation of `t`
in the `Σ_𝒯`-structure on `𝒯` with sorts `[s]` and operation `⟨l,s,g⟩ ↦ g` (`termHom`). The
`≅` is an isomorphism of categories (`Cat`), as `Cxt_Σ/E` and `𝒯` are both categories; it is
stated as data. The second half (`Cxt` fully faithful) is `R4_21b`.
-/

universe u

namespace AlgDB

open CategoryTheory MonoidalCategory Limits CartesianMonoidalCategory Syntax

namespace R4_21a

variable (𝒯 : ATheory.{u})

/-- The operation `⟨l, s, g⟩ ↦ g` of `Σ_𝒯`, as a morphism out of the iterated product
`ctxObj` (identified with the list `l`). -/
noncomputable def canonOp (σ : (ATheory.underlyingSig 𝒯).Sym) :
    FunctorialSemantics.ctxObj (fun s : 𝒯.Srt => [id s]) ((ATheory.underlyingSig 𝒯).dom σ) ⟶
      [id ((ATheory.underlyingSig 𝒯).cod σ)] :=
  eqToHom (by
    have h := (R4_14.ctxObj_eq (𝒯 := 𝒯) (S := ATheory.underlyingSig 𝒯) id σ.1)
    exact h.trans (List.map_id _)) ≫ σ.2.2

/-- `𝒯` as a `Σ_𝒯`-structure: sort `s ↦ [s]`, symbol `⟨l,s,g⟩ ↦ g`. -/
noncomputable def canonStruct : (ATheory.underlyingSig 𝒯).Structure (List 𝒯.Srt) :=
  R4_14.evStruct (S := ATheory.underlyingSig 𝒯) id (canonOp 𝒯)

/-- The morphism `𝒯(s₁ × ⋯ × sₙ, s)` corresponding to a term `x₁:s₁,…,xₙ:sₙ ⊢ t : s`. -/
noncomputable def termHom {Γ : List 𝒯.Srt} {s : 𝒯.Srt}
    (t : Term (ATheory.underlyingSig 𝒯) Γ s) : Γ ⟶ [s] :=
  eqToHom (by
    have h := (R4_14.ctxObj_eq (𝒯 := 𝒯) (S := ATheory.underlyingSig 𝒯) id Γ)
    exact (h.trans (List.map_id _)).symm) ≫ t.interp (canonStruct 𝒯)

/-- The equations `E_𝒯` (paper 4.21): `Γ ⊢ t = t' : s` is in `E_𝒯` iff the morphisms of `𝒯`
corresponding to `t` and `t'` are equal. -/
def canonEqns : Set (Equation (ATheory.underlyingSig 𝒯)) :=
  {e | termHom 𝒯 e.lhs = termHom 𝒯 e.rhs}

/-- The canonical presentation `(Σ_𝒯, E_𝒯)` as an object of `APr`. -/
def canonPres : APr.{u} := ⟨ATheory.underlyingSig 𝒯, canonEqns 𝒯⟩

/-- Membership in `E_𝒯`, restated literally as in the paper. -/
theorem mem_canonEqns_iff (e : Equation (ATheory.underlyingSig 𝒯)) :
    e ∈ canonEqns 𝒯 ↔ termHom 𝒯 e.lhs = termHom 𝒯 e.rhs := Iff.rfl

/-! ### Helpers for `R4_21a_iso` -/

open FunctorialSemantics

section Iso

set_option allowUnsafeReducibility true in
attribute [local reducible] ATheory.underlyingSig

/-- The object `⟦Γ⟧` in the canonical structure is `Γ` itself. -/
theorem R4_21a_hobj (Γ : List 𝒯.Srt) :
    ctxObj (canonStruct 𝒯).sort Γ = Γ :=
  (R4_14.ctxObj_eq (𝒯 := 𝒯) (S := ATheory.underlyingSig 𝒯) id Γ).trans (List.map_id _)

/-- Forward functor on `Cxt_{Σ_𝒯}`: a context goes to itself, a context morphism to its
interpretation (corrected by `eqToHom`). -/
noncomputable def R4_21a_G : Cxt (ATheory.underlyingSig 𝒯) ⥤ List 𝒯.Srt where
  obj Γ := (Γ.ctx : List 𝒯.Srt)
  map {Γ Δ} σ := eqToHom (R4_21a_hobj 𝒯 Γ.ctx).symm ≫ CtxHom.interp (canonStruct 𝒯) σ ≫
    eqToHom (R4_21a_hobj 𝒯 Δ.ctx)
  map_id Γ := by
    show eqToHom _ ≫ CtxHom.interp (canonStruct 𝒯) (CtxHom.id Γ.ctx) ≫ eqToHom _ = _
    rw [CtxHom.interp_id]; simp
  map_comp {Γ Δ Θ} σ τ := by
    show eqToHom _ ≫ CtxHom.interp (canonStruct 𝒯) (CtxHom.comp σ τ) ≫ eqToHom _ = _
    rw [CtxHom.interp_comp]; simp

theorem R4_21a_isModel : Signature.Structure.IsModel (canonEqns 𝒯) (canonStruct 𝒯) := by
  intro e he
  have h : termHom 𝒯 e.lhs = termHom 𝒯 e.rhs := he
  unfold termHom at h
  exact (cancel_epi (eqToHom (R4_21a_hobj 𝒯 e.ctx).symm)).1 h

/-- the quotient functor `Cxt_Σ/E ⥤ 𝒯`. -/
noncomputable def R4_21a_Gq : CxtE (canonEqns 𝒯) ⥤ List 𝒯.Srt :=
  CategoryTheory.Quotient.lift (homRel (canonEqns 𝒯)) (R4_21a_G 𝒯) fun Γ Δ σ τ h => by
    show eqToHom _ ≫ CtxHom.interp (canonStruct 𝒯) σ ≫ eqToHom _ =
      eqToHom _ ≫ CtxHom.interp (canonStruct 𝒯) τ ≫ eqToHom _
    rw [CtxHom.interp_eq_of_homRel (R4_21a_isModel 𝒯) h]

/-- projection of a variable -/
noncomputable def R4_21a_pi {Γ : List 𝒯.Srt} {s : 𝒯.Srt} (x : Var Γ s) : Γ ⟶ [s] :=
  termHom 𝒯 (Term.var x : Term (ATheory.underlyingSig 𝒯) Γ s)

/-- the operation-symbol term for `k : Γ ⟶ [s]`, applied to the variables -/
noncomputable def R4_21a_opTerm {Γ : List 𝒯.Srt} {s : 𝒯.Srt} (k : Γ ⟶ [s]) :
    Term (ATheory.underlyingSig 𝒯) Γ s :=
  Term.app (S := ATheory.underlyingSig 𝒯) (Γ := Γ) ⟨Γ, s, k⟩ (fun _ x => Term.var x)

theorem R4_21a_termHom_op {Γ : List 𝒯.Srt} {s : 𝒯.Srt} (k : Γ ⟶ [s]) :
    termHom 𝒯 (R4_21a_opTerm 𝒯 k) = k := by
  unfold R4_21a_opTerm termHom
  rw [Term.interp_app]
  have h : ctxLift (canonStruct 𝒯).sort Γ (fun _ x =>
      (Term.var x : Term (ATheory.underlyingSig 𝒯) Γ _).interp (canonStruct 𝒯)) = 𝟙 _ := by
    simp only [Term.interp_var]; exact ctxLift_proj_self _ Γ
  show eqToHom _ ≫ (ctxLift (canonStruct 𝒯).sort Γ (fun _ x =>
      (Term.var x : Term (ATheory.underlyingSig 𝒯) Γ _).interp (canonStruct 𝒯)) ≫
      canonOp 𝒯 ⟨Γ, s, k⟩) = k
  rw [h]
  erw [Category.id_comp]
  unfold canonOp
  erw [eqToHom_trans_assoc]
  show eqToHom _ ≫ k = k
  simp

theorem R4_21a_G_pi {Γ Δ : Cxt (ATheory.underlyingSig 𝒯)} (σ : Γ ⟶ Δ) {s : 𝒯.Srt}
    (x : Var Δ.ctx s) : (R4_21a_G 𝒯).map σ ≫ R4_21a_pi 𝒯 x = termHom 𝒯 (σ x) := by
  show (eqToHom _ ≫ CtxHom.interp (canonStruct 𝒯) σ ≫ eqToHom _) ≫ termHom 𝒯 (Term.var x) = _
  unfold termHom
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc]
  erw [Category.id_comp, CtxHom.interp_proj]
  rfl

theorem R4_21a_termHom_subst {Γ Θ : Cxt (ATheory.underlyingSig 𝒯)} (σ : Γ ⟶ Θ) {s : 𝒯.Srt}
    (t : Term (ATheory.underlyingSig 𝒯) Θ.ctx s) :
    termHom 𝒯 (t.subst σ) = (R4_21a_G 𝒯).map σ ≫ termHom 𝒯 t := by
  show _ = (eqToHom _ ≫ CtxHom.interp (canonStruct 𝒯) σ ≫ eqToHom _) ≫ termHom 𝒯 t
  unfold termHom
  rw [Term.interp_subst]
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc]
  erw [Category.id_comp]
  rfl

theorem R4_21a_ext {Γ Δ : List 𝒯.Srt} (g g' : Γ ⟶ Δ)
    (h : ∀ ⦃s : 𝒯.Srt⦄ (x : Var Δ s), g ≫ R4_21a_pi 𝒯 x = g' ≫ R4_21a_pi 𝒯 x) : g = g' := by
  have := ctxObj_hom_ext (canonStruct 𝒯).sort (g ≫ eqToHom (R4_21a_hobj 𝒯 Δ).symm)
    (g' ≫ eqToHom (R4_21a_hobj 𝒯 Δ).symm) (fun s x => by
      have h1 := h x
      simp only [R4_21a_pi, termHom, Term.interp_var, Category.assoc] at h1 ⊢
      exact h1)
  exact (cancel_mono (eqToHom (R4_21a_hobj 𝒯 Δ).symm)).1 this

/-- the morphism of `Cxt` attached to `g : Γ ⟶ Δ` in `𝒯` -/
noncomputable def R4_21a_Hmor {Γ Δ : List 𝒯.Srt} (g : Γ ⟶ Δ) :
    CtxHom (S := ATheory.underlyingSig 𝒯) Γ Δ :=
  fun _ x => R4_21a_opTerm 𝒯 (g ≫ R4_21a_pi 𝒯 x)

theorem R4_21a_G_Hmor {Γ Δ : List 𝒯.Srt} (g : Γ ⟶ Δ) :
    (R4_21a_G 𝒯).map (X := ⟨Γ⟩) (Y := ⟨Δ⟩) (R4_21a_Hmor 𝒯 g) = g :=
  R4_21a_ext 𝒯 _ _ fun s x => by
    exact (R4_21a_G_pi 𝒯 (Γ := ⟨Γ⟩) (Δ := ⟨Δ⟩) (R4_21a_Hmor 𝒯 g) x).trans
      (R4_21a_termHom_op 𝒯 _)

theorem R4_21a_prov {Γ : Ctx (ATheory.underlyingSig 𝒯)} {s : 𝒯.Srt}
    (t t' : Term (ATheory.underlyingSig 𝒯) Γ s) (h : termHom 𝒯 t = termHom 𝒯 t') :
    Provable (canonEqns 𝒯) t t' :=
  Provable.ax ⟨Γ, s, t, t'⟩ h

/-- backward functor `𝒯 ⥤ Cxt_Σ/E` -/
noncomputable def R4_21a_Hq : List 𝒯.Srt ⥤ CxtE (canonEqns 𝒯) where
  obj Γ := (Quotient.functor (homRel (canonEqns 𝒯))).obj ⟨Γ⟩
  map g := (Quotient.functor (homRel (canonEqns 𝒯))).map (R4_21a_Hmor 𝒯 g)
  map_id Γ := by
    have : homRel (canonEqns 𝒯) (R4_21a_Hmor 𝒯 (𝟙 Γ)) (𝟙 (⟨Γ⟩ : Cxt (ATheory.underlyingSig 𝒯))) :=
      fun s x => R4_21a_prov 𝒯 _ _ (by
        show termHom 𝒯 (R4_21a_opTerm 𝒯 (𝟙 Γ ≫ R4_21a_pi 𝒯 x)) = R4_21a_pi 𝒯 x
        rw [R4_21a_termHom_op, Category.id_comp])
    exact (CategoryTheory.Quotient.sound _ this).trans (CategoryTheory.Functor.map_id _ _)
  map_comp {Γ Δ Θ} g h := by
    have : homRel (canonEqns 𝒯) (R4_21a_Hmor 𝒯 (g ≫ h))
        (CtxHom.comp (R4_21a_Hmor 𝒯 g) (R4_21a_Hmor 𝒯 h)) :=
      fun s x => R4_21a_prov 𝒯 _ _ (by
        show termHom 𝒯 (R4_21a_opTerm 𝒯 ((g ≫ h) ≫ R4_21a_pi 𝒯 x)) =
          termHom 𝒯 ((R4_21a_opTerm 𝒯 (h ≫ R4_21a_pi 𝒯 x)).subst (R4_21a_Hmor 𝒯 g))
        rw [R4_21a_termHom_subst, R4_21a_termHom_op]
        erw [R4_21a_termHom_op, R4_21a_G_Hmor, Category.assoc]; rfl)
    exact (CategoryTheory.Quotient.sound _ this).trans (CategoryTheory.Functor.map_comp _ _ _)

theorem R4_21a_Hq_Gq : R4_21a_Gq 𝒯 ⋙ R4_21a_Hq 𝒯 = 𝟭 _ := by
  apply Quotient.lift_unique'
  refine CategoryTheory.Functor.ext (fun Γ => rfl) (fun Γ Δ σ => ?_)
  have key : (Quotient.functor (homRel (canonEqns 𝒯))).map
      (R4_21a_Hmor 𝒯 ((R4_21a_G 𝒯).map σ)) = (Quotient.functor (homRel (canonEqns 𝒯))).map σ :=
    CategoryTheory.Quotient.sound _ (fun s x => R4_21a_prov 𝒯 _ _ (by
      show termHom 𝒯 (R4_21a_opTerm 𝒯 ((R4_21a_G 𝒯).map σ ≫ R4_21a_pi 𝒯 x)) = termHom 𝒯 (σ x)
      rw [R4_21a_termHom_op]
      exact R4_21a_G_pi 𝒯 σ x))
  refine key.trans ?_
  show _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  simp

theorem R4_21a_Gq_Hq : R4_21a_Hq 𝒯 ⋙ R4_21a_Gq 𝒯 = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun Γ => rfl) (fun Γ Δ g => ?_)
  refine (R4_21a_G_Hmor 𝒯 g).trans ?_
  show _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  simp

end Iso

end R4_21a

/-- **Remark 4.21 (first half)**: `Cxt_{Σ_𝒯}/E_𝒯 ≅ 𝒯` for every algebraic theory `𝒯`, as an
isomorphism of categories (data). -/
noncomputable def R4_21a_iso (𝒯 : StrictATheory.{u}) :
    Cat.of (CxtE (R4_21a.canonEqns 𝒯.toATheory)) ≅ Cat.of (List 𝒯.Srt) where
  hom := (R4_21a.R4_21a_Gq 𝒯.toATheory).toCatHom
  inv := (R4_21a.R4_21a_Hq 𝒯.toATheory).toCatHom
  hom_inv_id := Cat.Hom.ext (R4_21a.R4_21a_Hq_Gq 𝒯.toATheory)
  inv_hom_id := Cat.Hom.ext (R4_21a.R4_21a_Gq_Hq 𝒯.toATheory)

/-- The iso of `R4_21a_iso` is the identity on objects (a context is a list of sorts). -/
theorem R4_21a_iso_obj (𝒯 : StrictATheory.{u}) (Γ : List 𝒯.Srt) :
    (R4_21a_iso 𝒯).hom.toFunctor.obj (⟨⟨Γ⟩⟩ : CxtE (R4_21a.canonEqns 𝒯.toATheory)) = Γ := rfl

end AlgDB
