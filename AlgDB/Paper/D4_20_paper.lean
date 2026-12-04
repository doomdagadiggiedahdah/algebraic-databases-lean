import AlgDB.Paper.D4_20
import AlgDB.Paper.D3_1s_paper
import AlgDB.Paper.D4_26_paper

/-!
# Definition 4.20 (paper-faithful): `Cxt : APr → ATh`

Paper, Def 4.20, paraphrased: Cxt also denotes the functor APr → ATh sending (Σ, E) to Cxt_Σ/E.
(`ref/paper.txt`, line 2115)

`ATh` is the category of (strict, Def 3.1) algebraic theories. For a presentation `P = (Σ, E)`
the theory `cxtTheory P` has base sorts `S_Σ`, objects `List S_Σ` (contexts), hom sets those of
`Cxt_Σ/E` (`cxtCat`), and its cartesian structure is built from the concatenation products
(`ofChosenFiniteProducts`), so `⊗ = ++` and `𝟙_ = []` hold by `rfl`; strictness of the
associator and unitors is the theorem `cxtTheory_isStrict`. `cxtFunctorATh` is the functor
`APr ⥤ ATh`; its action on morphisms is `cxtMap` (D4.20) read on `List S_Σ`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace Var

/-- The position of a variable in its context. -/
def idx {α : Type u} : {Γ : List α} → {s : α} → Var Γ s → Nat
  | _, _, .zero => 0
  | _, _, .succ x => x.idx + 1

theorem idx_cast {α : Type u} {Γ Γ' : List α} {s : α} (h : Γ = Γ') (x : Var Γ s) :
    (h ▸ x : Var Γ' s).idx = x.idx := by subst h; rfl

theorem eq_of_idx {α : Type u} : ∀ {Γ : List α} {s : α} (x y : Var Γ s), x.idx = y.idx → x = y
  | _, _, .zero, .zero, _ => rfl
  | _, _, .succ x, .succ y, h => by
      have := eq_of_idx x y (Nat.succ.inj h)
      rw [this]

theorem idx_inl {α : Type u} {Γ : List α} {s : α} (Δ : List α) (x : Var Γ s) :
    (x.inl Δ).idx = x.idx := by
  induction x with
  | zero => rfl
  | succ x ih => simp only [Var.inl, idx, ih]

theorem idx_inr {α : Type u} {s : α} (Γ : List α) {Δ : List α} (y : Var Δ s) :
    (y.inr Γ).idx = Γ.length + y.idx := by
  induction Γ with
  | nil => simp [Var.inr]
  | cons t Γ ih => simp only [Var.inr, idx, ih, List.length_cons]; omega

theorem idx_inr_inl {α : Type u} {s : α} (X : List α) {Y : List α} (Z : List α) (x : Var Y s) :
    ((x.inl Z).inr X).idx = ((x.inr X).inl Z).idx := by
  rw [idx_inr, idx_inl, idx_inl, idx_inr]

theorem idx_inr_inr {α : Type u} {s : α} (X Y : List α) {Z : List α} (z : Var Z s) :
    ((z.inr Y).inr X).idx = (z.inr (X ++ Y)).idx := by
  rw [idx_inr, idx_inr, idx_inr, List.length_append]; omega

end Var

namespace Pres

variable (P : APr.{u})

/-- The context `Γ` as an object of `Cxt_Σ/E`. -/
abbrev ob (Γ : Ctx P.sig) : CxtE P.eqns := (Quotient.functor (homRel P.eqns)).obj ⟨Γ⟩

/-- `Cxt_Σ/E` with object set `List S_Σ`. -/
@[instance_reducible]
def cxtCat : SmallCategory (List P.sig.Srt) where
  Hom X Y := P.ob X ⟶ P.ob Y
  id X := 𝟙 (P.ob X)
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The empty context is terminal in `cxtCat`. -/
def nilLimitCone :
    letI := cxtCat P; LimitCone (Functor.empty.{0} (List P.sig.Srt)) :=
  letI := cxtCat P
  { cone := asEmptyCone ([] : List P.sig.Srt)
    isLimit := IsTerminal.ofUniqueHom
      (fun W => (Quotient.functor (homRel P.eqns)).map (Cxt.toNil ⟨W⟩))
      (fun W m => by
        obtain ⟨m, rfl⟩ : ∃ m₀, (Quotient.functor (homRel P.eqns)).map m₀ = m :=
          ⟨Quot.out m, Quot.out_eq m⟩
        exact congrArg _ (Cxt.toNil_unique _ _)) }

/-- Concatenation `X ++ Y` with the two projections is a product in `cxtCat`. -/
noncomputable def concatLimitCone (X Y : List P.sig.Srt) :
    letI := cxtCat P; LimitCone (pair X Y) :=
  letI := cxtCat P
  let h := concatIsLimitE P.eqns ⟨X⟩ ⟨Y⟩
  { cone := BinaryFan.mk (P := X ++ Y)
      ((Quotient.functor (homRel P.eqns)).map (Cxt.fst ⟨X⟩ ⟨Y⟩))
      ((Quotient.functor (homRel P.eqns)).map (Cxt.snd ⟨X⟩ ⟨Y⟩))
    isLimit := BinaryFan.IsLimit.mk _
      (fun f g => (BinaryFan.IsLimit.lift' h f g).1)
      (fun f g => (BinaryFan.IsLimit.lift' h f g).2.1)
      (fun f g => (BinaryFan.IsLimit.lift' h f g).2.2)
      (fun f g _ h₁ h₂ => BinaryFan.IsLimit.hom_ext h
        (h₁.trans (BinaryFan.IsLimit.lift' h f g).2.1.symm)
        (h₂.trans (BinaryFan.IsLimit.lift' h f g).2.2.symm)) }

/-- The algebraic theory `Cxt_Σ/E` underlying a presentation (paper Def 4.20). -/
noncomputable def cxtATheory (P : APr.{u}) : ATheory.{u} :=
  letI := cxtCat P
  { Srt := P.sig.Srt
    cat := cxtCat P
    cartesian := ofChosenFiniteProducts (nilLimitCone P) (concatLimitCone P)
    tensor_eq := fun _ _ => rfl
    unit_eq := rfl }

/-- The identity-on-homs functor `cxtCat P ⥤ Cxt_Σ/E`. -/
def obFunctor (P : APr.{u}) : List (cxtATheory P).Srt ⥤ CxtE P.eqns where
  obj Γ := P.ob Γ
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance obFunctor_isEquivalence (P : APr.{u}) : (obFunctor P).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.as.ctx, ⟨Iso.refl _⟩⟩⟩

/-- An `eqToHom` followed by a renaming `σ` equals a renaming `τ` when `σ`, `τ` have the same
variable positions. -/
theorem eqToHom_comp_Q {l l' : List (cxtATheory P).Srt} (h : l = l')
    {A : Cxt P.sig} (σ : (⟨l'⟩ : Cxt P.sig) ⟶ A) (τ : (⟨l⟩ : Cxt P.sig) ⟶ A)
    (hστ : ∀ ⦃s⦄ (x : Var A.ctx s), ∃ v w : Var _ s, σ x = .var v ∧ τ x = .var w ∧ v.idx = w.idx) :
    (eqToHom h : l ⟶ l') ≫ (show l' ⟶ A.ctx from (Quotient.functor (homRel P.eqns)).map σ) =
      (show l ⟶ A.ctx from (Quotient.functor (homRel P.eqns)).map τ) := by
  subst h
  have : σ = τ := by
    funext s x
    obtain ⟨v, w, hv, hw, hi⟩ := hστ x
    rw [hv, hw, Var.eq_of_idx v w hi]
  subst this
  exact Category.id_comp _

/-- `Cxt_Σ/E` is strict monoidal: associator and unitors are the identity renamings. -/
theorem cxtTheory_isStrict : (cxtATheory P).IsStrict := by
  -- hint: each structural map is `Q.map` of the identity renaming along `List.append_assoc` /
  -- `nil_append` / `append_nil`; compare projections with `BinaryFan.IsLimit.hom_ext`, then
  -- `eqToHom` of a list equality is `Q.map` of the variable cast (induct on the equality)
  refine ⟨fun X Y Z => ?_, fun X => ?_, fun X => ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.associator_hom_fst]
      symm
      refine eqToHom_comp_Q P _ _ _ ?_
      intro s x
      refine ⟨x.inl _, (x.inl Y).inl Z, rfl, ?_, ?_⟩
      · exact Term.subst_var _ _
      · exact (Var.idx_inl _ x).trans ((Var.idx_inl _ x).symm.trans (Var.idx_inl _ _).symm)
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc]
        rw [CartesianMonoidalCategory.associator_hom_snd_fst]
        symm
        refine eqToHom_comp_Q P (ATheory.assoc_obj _ X Y Z) (A := ⟨Y⟩)
          (Cxt.snd ⟨X⟩ ⟨Y ++ Z⟩ ≫ Cxt.fst ⟨Y⟩ ⟨Z⟩) (Cxt.fst ⟨X ++ Y⟩ ⟨Z⟩ ≫ Cxt.snd ⟨X⟩ ⟨Y⟩) ?_
        intro s x
        refine ⟨(x.inl Z).inr X, (x.inr X).inl Z, Cxt.comp_fst_apply _ x, Cxt.comp_snd_apply _ x, ?_⟩
        exact Var.idx_inr_inl X Z x
      · simp only [Category.assoc]
        rw [CartesianMonoidalCategory.associator_hom_snd_snd]
        symm
        refine eqToHom_comp_Q P (ATheory.assoc_obj _ X Y Z) (A := ⟨Z⟩)
          (Cxt.snd ⟨X⟩ ⟨Y ++ Z⟩ ≫ Cxt.snd ⟨Y⟩ ⟨Z⟩) (Cxt.snd ⟨X ++ Y⟩ ⟨Z⟩) ?_
        intro s x
        refine ⟨(x.inr Y).inr X, x.inr (X ++ Y), Cxt.comp_snd_apply _ x, rfl, ?_⟩
        exact Var.idx_inr_inr X Y x
  · rw [CartesianMonoidalCategory.leftUnitor_hom]
    have := eqToHom_comp_Q P (ATheory.leftUnitor_obj _ X) (A := ⟨X⟩)
      (𝟙 (⟨X⟩ : Cxt P.sig)) (Cxt.snd ⟨[]⟩ ⟨X⟩) (fun s x => ⟨x, x, rfl, rfl, rfl⟩)
    exact this.symm.trans (Category.comp_id _)
  · rw [CartesianMonoidalCategory.rightUnitor_hom]
    have := eqToHom_comp_Q P (ATheory.rightUnitor_obj _ X) (A := ⟨X⟩)
      (𝟙 (⟨X⟩ : Cxt P.sig)) (Cxt.fst ⟨X⟩ ⟨[]⟩)
      (fun s x => ⟨x, x.inl [], rfl, rfl, (Var.idx_inl _ x).symm⟩)
    exact this.symm.trans (Category.comp_id _)

/-- `Cxt_Σ/E` as a strict algebraic theory (paper Def 3.1). -/
noncomputable def cxtTheory : StrictATheory.{u} :=
  { toATheory := cxtATheory P, strict := cxtTheory_isStrict P }

end Pres

variable {P Q : APr.{u}}

/-- `Cxt(F)` on `List S_Σ`: `Γ ↦ F_S(Γ)`, acting on morphisms as `cxtMap F`. -/
def cxtMapL (F : P ⟶ Q) : List (Pres.cxtATheory P).Srt ⥤ List (Pres.cxtATheory Q).Srt where
  obj X := X.map F.toKHom.onSrt
  map f := (cxtMap F).map f
  map_id X := (cxtMap F).map_id (P.ob X)
  map_comp f g := (cxtMap F).map_comp f g

theorem cxtMapL_preservesFiniteProducts (F : P ⟶ Q) :
    PreservesFiniteProducts (cxtMapL F) := by
  -- `cxtMapL F ⋙ obFunctor Q = obFunctor P ⋙ cxtMap F` and `obFunctor` is an equivalence
  have h1 := cxtMap_preservesFiniteProducts F
  have e : cxtMapL F ⋙ Pres.obFunctor Q = Pres.obFunctor P ⋙ cxtMap F := rfl
  refine ⟨fun n => ?_⟩
  have h2 : PreservesLimitsOfShape (Discrete (Fin n)) (cxtMapL F ⋙ Pres.obFunctor Q) := by
    rw [e]
    exact comp_preservesLimitsOfShape (Pres.obFunctor P) (cxtMap F)
  exact preservesLimitsOfShape_of_reflects_of_preserves (cxtMapL F) (Pres.obFunctor Q)

/-- `Cxt(F)` as a morphism of `ATh`. -/
noncomputable def cxtHom (F : P ⟶ Q) : Pres.cxtATheory P ⟶ Pres.cxtATheory Q where
  F := cxtMapL F
  preserves := cxtMapL_preservesFiniteProducts F
  base s := ⟨F.toKHom.onSrt s, rfl⟩

/-- Morphisms of `ATh` are determined by their underlying functor (`preserves`, `base` are props). -/
theorem atHom_ext {A B : ATheory.{u}} {F G : A ⟶ B} (h : F.F = G.F) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- Morphism-level transport of `cxtMap_id`. -/
theorem heq_cxtMap_id (P : APr.{u}) {X Y : List P.sig.Srt} (f : P.ob X ⟶ P.ob Y) :
    HEq ((cxtMap (𝟙 P)).map f) ((𝟭 (CxtE P.eqns)).map f) :=
  (cxtMap_id P) ▸ HEq.rfl

/-- Morphism-level transport of `cxtMap_comp`. -/
theorem heq_cxtMap_comp {P Q R : APr.{u}} (F : P ⟶ Q) (G : Q ⟶ R) {X Y : List P.sig.Srt}
    (f : P.ob X ⟶ P.ob Y) :
    HEq ((cxtMap (F ≫ G)).map f) ((cxtMap F ⋙ cxtMap G).map f) :=
  (cxtMap_comp F G) ▸ HEq.rfl

theorem cxtMapL_id (P : APr.{u}) : cxtMapL (𝟙 P) = 𝟭 _ := by
  refine Functor.hext (fun X => ?_) (fun X Y f => ?_)
  · exact List.map_id X
  · exact heq_cxtMap_id P f

theorem cxtMapL_comp {R : APr.{u}} (F : P ⟶ Q) (G : Q ⟶ R) :
    cxtMapL (F ≫ G) = cxtMapL F ⋙ cxtMapL G := by
  refine Functor.hext (fun X => ?_) (fun X Y f => ?_)
  · show X.map (G.toKHom.onSrt ∘ F.toKHom.onSrt) = (X.map F.toKHom.onSrt).map G.toKHom.onSrt
    exact List.map_map.symm
  · exact heq_cxtMap_comp F G f

theorem cxtHom_id (P : APr.{u}) : cxtHom (𝟙 P) = 𝟙 (Pres.cxtATheory P) :=
  atHom_ext (cxtMapL_id P)

theorem cxtHom_comp {R : APr.{u}} (F : P ⟶ Q) (G : Q ⟶ R) :
    cxtHom (F ≫ G) = cxtHom F ≫ cxtHom G :=
  atHom_ext (cxtMapL_comp F G)

/-- **Definition 4.20.** The functor `Cxt : APr → ATh`, `(Σ, E) ↦ Cxt_Σ/E`. Its values are strict
theories: `cxtFunctorATh_isStrict`. -/
noncomputable def cxtFunctorATh : APr.{u} ⥤ ATheory.{u} where
  obj P := Pres.cxtATheory P
  map F := cxtHom F
  map_id P := cxtHom_id P
  map_comp F G := cxtHom_comp F G

theorem cxtFunctorATh_isStrict (P : APr.{u}) : (cxtFunctorATh.obj P).IsStrict :=
  Pres.cxtTheory_isStrict P

end AlgDB.Syntax
