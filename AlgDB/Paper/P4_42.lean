import AlgDB.Paper.D4_41
import AlgDB.Paper.D4_20
import AlgDB.Paper.R4_27_paper
import AlgDB.FunctorialSemantics.Restriction
import AlgDB.FunctorialSemantics.Interpretation
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Whiskering

/-!
# Proposition 4.42 (`Cxt_G/E` is the free finite-product category on `Fr(G)/E`)

Proposition 4.42. Let (G, E) be a category presentation. Then Cxt_G/E is the free category-with-finite-products on Fr(G)/E. Consequently, the category of (Cxt_G/E)-algebras is equivalent to the functor category [Fr(G)/E, Set].
(`ref/paper.txt`, lines 2329-2331)

Encoding.
* `(G, E)` is `P : CatPresentationSyn` (the paper's literal presentation: unary equations over
  the unary signature of `G`); `Fr(G)/E` is `P.Presented`, the full subcategory of `Cxt_G/E` on
  singleton contexts (Def 4.41), and `Cxt_G/E` is `CxtE P.eqns`.
* The category 𝒞' with its embedding ι : 𝒞 → 𝒞' is the free category-with-finite-products on 𝒞; this is the universal
  property: for every category `D` with finite products, restriction along `ι` induces an
  equivalence `Fun^{fp}(𝒞', D) ≃ Fun(𝒞, D)` (`fpRestrict`). Here `ι` is `P.toCxtE`, the full
  inclusion.
* The second claim is the case `D = Set`, with `Fun^{fp}(Cxt_G/E, Set) = (Cxt_G/E)-Alg`
  (`Alg`, Def 3.3); the equivalence `≌` is asserted to be restriction along `ι`.
-/

universe u v w

namespace AlgDB.Syntax

open CategoryTheory Limits

/-- `ι : Fr(G)/E ⥤ Cxt_G/E`, the full inclusion of the singleton contexts (Def 4.41). -/
def CatPresentationSyn.toCxtE (P : CatPresentationSyn.{u}) : P.Presented ⥤ CxtE P.eqns :=
  ObjectProperty.ι _

/-- Restriction along `ι` of finite-product-preserving functors `Cxt_G/E ⥤ D`:
`Fun^{fp}(Cxt_G/E, D) ⥤ Fun(Fr(G)/E, D)`. -/
def fpRestrict (P : CatPresentationSyn.{u}) (D : Type w) [Category.{v} D] :
    ObjectProperty.FullSubcategory
        (fun F : CxtE P.eqns ⥤ D => PreservesFiniteProducts F) ⥤ (P.Presented ⥤ D) :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ D).obj P.toCxtE

/-- Restriction along `ι` of `(Cxt_G/E)`-algebras: `(Cxt_G/E)-Alg ⥤ [Fr(G)/E, Set]`. -/
def restrictAlg (P : CatPresentationSyn.{u}) : Alg (CxtE P.eqns) ⥤ (P.Presented ⥤ Type u) :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj P.toCxtE


/-! ### Proof of Proposition 4.42 -/

open MonoidalCategory CartesianMonoidalCategory AlgDB.FunctorialSemantics

section P4_42_proof

variable (P : CatPresentationSyn.{u})

/-- The singleton context `(x : a)` as an object of `Fr(G)/E`. -/
def P4_42_sing (a : (Signature.ofQuiver P.V).Srt) : P.Presented :=
  ⟨(Restriction.Q P.eqns).obj ⟨[a]⟩, a, rfl⟩

variable {P}

/-- The morphism `X ⟶ (x : s)` of `Fr(G)/E` given by a term `X ⊢ t : s`. -/
def P4_42_tm {X : P.Presented} {s : (Signature.ofQuiver P.V).Srt}
    (t : Term (Signature.ofQuiver P.V) X.obj.as.ctx s) : X ⟶ P4_42_sing P s :=
  ObjectProperty.homMk ((Restriction.Q P.eqns).map (singleCxt t))

/-- The source node of an edge `f`, so that `dom f = [src f]`. -/
def P4_42_src (f : (Signature.ofQuiver P.V).Sym) : (Signature.ofQuiver P.V).Srt := f.1

/-- The unique variable of `dom f`. -/
def P4_42_v0 (f : (Signature.ofQuiver P.V).Sym) :
    Var ((Signature.ofQuiver P.V).dom f) (P4_42_src f) := Var.zero

/-- The context morphism `(x : src f) ⊢ f(x)`. -/
def P4_42_symHom (f : (Signature.ofQuiver P.V).Sym) :
    (⟨[P4_42_src f]⟩ : Cxt (Signature.ofQuiver P.V)) ⟶ ⟨[(Signature.ofQuiver P.V).cod f]⟩ :=
  singleCxt (Γ := [P4_42_src f]) (Term.app f fun _ x => .var x)

variable (P) in
/-- The edge `f` as a morphism of `Fr(G)/E`. -/
def P4_42_opMor (f : (Signature.ofQuiver P.V).Sym) :
    P4_42_sing P (P4_42_src f) ⟶ P4_42_sing P ((Signature.ofQuiver P.V).cod f) :=
  ObjectProperty.homMk ((Restriction.Q P.eqns).map (P4_42_symHom f))

theorem P4_42_single_var_zero (a : (Signature.ofQuiver P.V).Srt) :
    singleCxt (S := Signature.ofQuiver P.V) (Γ := [a]) (.var .zero) =
      𝟙 (⟨[a]⟩ : Cxt (Signature.ofQuiver P.V)) := by
  funext s x
  cases x with
  | zero => rfl
  | succ y => cases y

theorem P4_42_tm_var_zero (a : (Signature.ofQuiver P.V).Srt) :
    P4_42_tm (X := P4_42_sing P a) (.var .zero) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  show (Restriction.Q P.eqns).map (singleCxt (.var .zero)) = 𝟙 _
  rw [P4_42_single_var_zero]
  exact (Restriction.Q P.eqns).map_id _

theorem P4_42_single_app {Γ : Ctx (Signature.ofQuiver P.V)} (f : (Signature.ofQuiver P.V).Sym)
    (a : ∀ ⦃s : (Signature.ofQuiver P.V).Srt⦄, Var ((Signature.ofQuiver P.V).dom f) s →
      Term (Signature.ofQuiver P.V) Γ s) :
    singleCxt (a (P4_42_v0 f)) ≫ P4_42_symHom f =
      singleCxt (S := Signature.ofQuiver P.V) (Term.app f a) := by
  revert a
  obtain ⟨a', b', e⟩ := f
  intro a
  funext s x
  cases x with
  | zero =>
    show Term.app _ (fun _ x => _) = Term.app _ _
    congr 1
    funext s y
    cases y with
    | zero => rfl
    | succ z => cases z
  | succ y => cases y

theorem P4_42_Q_comp_var {Γ Θ : Ctx (Signature.ofQuiver P.V)} (σ : (⟨Γ⟩ : Cxt _) ⟶ ⟨Θ⟩)
    {s : (Signature.ofQuiver P.V).Srt} (y : Var Θ s) :
    (Restriction.Q P.eqns).map σ ≫ (Restriction.Q P.eqns).map (singleCxt (.var y)) =
      (Restriction.Q P.eqns).map (singleCxt (σ y)) := by
  rw [← Functor.map_comp]
  exact congrArg _ ((comp_singleCxt σ (.var y)).trans (by rw [Term.subst_var]))

variable {D : Type w} [Category.{v} D] [CartesianMonoidalCategory D]

section full

variable (F G : CxtE P.eqns ⥤ D) (β : P.toCxtE ⋙ F ⟶ P.toCxtE ⋙ G)

/-- The components of `β` at the sorts. -/
def P4_42_bs (s : (Signature.ofQuiver P.V).Srt) :
    Restriction.sortObj F s ⟶ Restriction.sortObj G s :=
  β.app (P4_42_sing P s)

/-- The extension of `β` to all contexts, through the product comparison isomorphisms. -/
noncomputable def P4_42_ext [PreservesFiniteProducts G] (Γ : Ctx (Signature.ofQuiver P.V)) :
    F.obj ((Restriction.Q P.eqns).obj ⟨Γ⟩) ⟶ G.obj ((Restriction.Q P.eqns).obj ⟨Γ⟩) :=
  Restriction.ctxHom F Γ ≫ ctxMap (P4_42_bs F G β) Γ ≫ (Restriction.ctxIso G Γ).hom

variable [PreservesFiniteProducts G]

@[reassoc]
theorem P4_42_ext_ctxHom (Γ : Ctx (Signature.ofQuiver P.V)) :
    P4_42_ext F G β Γ ≫ Restriction.ctxHom G Γ =
      Restriction.ctxHom F Γ ≫ ctxMap (P4_42_bs F G β) Γ := by
  simp [P4_42_ext]

theorem P4_42_ext_var (Γ : Ctx (Signature.ofQuiver P.V)) {s : (Signature.ofQuiver P.V).Srt}
    (x : Var Γ s) :
    P4_42_ext F G β Γ ≫ G.map ((Restriction.Q P.eqns).map (singleCxt (.var x))) =
      F.map ((Restriction.Q P.eqns).map (singleCxt (.var x))) ≫ P4_42_bs F G β s := by
  rw [← Restriction.ctxHom_proj G, ← Category.assoc, P4_42_ext_ctxHom, Category.assoc,
    ctxMap_proj, ← Category.assoc, Restriction.ctxHom_proj]

theorem P4_42_ext_single (a : (Signature.ofQuiver P.V).Srt) :
    P4_42_ext F G β [a] = P4_42_bs F G β a := by
  have := P4_42_ext_var F G β [a] (Var.zero)
  rw [P4_42_single_var_zero] at this
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] using this

theorem P4_42_ext_term (Γ : Ctx (Signature.ofQuiver P.V)) {s : (Signature.ofQuiver P.V).Srt}
    (t : Term (Signature.ofQuiver P.V) Γ s) :
    P4_42_ext F G β Γ ≫ G.map ((Restriction.Q P.eqns).map (singleCxt t)) =
      F.map ((Restriction.Q P.eqns).map (singleCxt t)) ≫ P4_42_bs F G β s := by
  induction t with
  | var x => exact P4_42_ext_var F G β Γ x
  | app f a ih =>
    rw [← P4_42_single_app, Functor.map_comp, Functor.map_comp, ← Category.assoc, ih,
      Functor.map_comp, Category.assoc, Category.assoc]
    congr 1
    exact (β.naturality (P4_42_opMor P f)).symm

theorem P4_42_full_aux : ∃ α : F ⟶ G, Functor.whiskerLeft P.toCxtE α = β := by
  refine ⟨{ app := fun Z => P4_42_ext F G β Z.as.ctx, naturality := ?_ }, ?_⟩
  · intro Z₁ Z₂ m
    obtain ⟨σ, rfl⟩ : ∃ σ, (Restriction.Q P.eqns).map σ = m := ⟨Quot.out m, Quot.out_eq m⟩
    show F.map ((Restriction.Q P.eqns).map σ) ≫ P4_42_ext F G β Z₂.as.ctx =
      P4_42_ext F G β Z₁.as.ctx ≫ G.map ((Restriction.Q P.eqns).map σ)
    have := Restriction.isIso_ctxHom G Z₂.as.ctx
    rw [← cancel_mono (Restriction.ctxHom G Z₂.as.ctx)]
    refine ctxObj_hom_ext _ _ _ fun s y => ?_
    simp only [Category.assoc]
    rw [P4_42_ext_ctxHom_assoc, ctxMap_proj, Restriction.ctxHom_proj,
      Restriction.ctxHom_proj_assoc, ← Functor.map_comp_assoc, P4_42_Q_comp_var,
      ← Functor.map_comp, P4_42_Q_comp_var, P4_42_ext_term]
  · ext Z
    obtain ⟨⟨⟨Γ⟩⟩, a, h⟩ := Z
    obtain rfl : Γ = [a] := h
    exact P4_42_ext_single F G β a

end full

variable (P) in
theorem P4_42_faithful : (fpRestrict P D).Faithful where
  map_injective {X Y} α β h := by
    have := Y.property
    apply ObjectProperty.hom_ext
    ext Z
    show α.hom.app ((Restriction.Q P.eqns).obj ⟨Z.as.ctx⟩) =
      β.hom.app ((Restriction.Q P.eqns).obj ⟨Z.as.ctx⟩)
    have := Restriction.isIso_ctxHom Y.obj Z.as.ctx
    rw [← cancel_mono (Restriction.ctxHom Y.obj Z.as.ctx), ← Restriction.ctxHom_comp_ctxMap,
      ← Restriction.ctxHom_comp_ctxMap]
    have hs : (fun s => α.hom.app ((Restriction.Q P.eqns).obj ⟨[s]⟩)) =
        (fun s => β.hom.app ((Restriction.Q P.eqns).obj ⟨[s]⟩)) :=
      funext fun s => congrArg (fun γ => NatTrans.app γ (P4_42_sing P s)) h
    rw [hs]

variable (P) in
theorem P4_42_full : (fpRestrict P D).Full where
  map_surjective {X Y} β := by
    have := Y.property
    obtain ⟨α, hα⟩ := P4_42_full_aux X.obj Y.obj β
    exact ⟨ObjectProperty.homMk α, hα⟩

section essSurj

variable (H : P.Presented ⥤ D)

/-- The `G`-structure in `D` of a functor `H : Fr(G)/E ⥤ D`. -/
noncomputable abbrev P4_42_struct : (Signature.ofQuiver P.V).Structure D where
  sort a := H.obj (P4_42_sing P a)
  op f := ctxProj (fun a => H.obj (P4_42_sing P a)) (P4_42_v0 f) ≫ H.map (P4_42_opMor P f)

/-- The projection `H X ⟶ H(x : s)` for a variable `x` of `X`. -/
def P4_42_proj (X : P.Presented) {s : (Signature.ofQuiver P.V).Srt} (x : Var X.obj.as.ctx s) :
    H.obj X ⟶ (P4_42_struct H).sort s :=
  H.map (P4_42_tm (.var x))

/-- The comparison `H X ⟶ ∏ H(xᵢ)` given by the variable projections. -/
noncomputable def P4_42_phi (X : P.Presented) :
    H.obj X ⟶ ctxObj (P4_42_struct H).sort X.obj.as.ctx :=
  ctxLift (P4_42_struct H).sort X.obj.as.ctx fun _ x => P4_42_proj H X x

theorem P4_42_phi_interp (X : P.Presented) {s : (Signature.ofQuiver P.V).Srt}
    (t : Term (Signature.ofQuiver P.V) X.obj.as.ctx s) :
    P4_42_phi H X ≫ t.interp (P4_42_struct H) = H.map (P4_42_tm t) := by
  induction t with
  | var x => rw [Term.interp_var, P4_42_phi, ctxLift_proj]; rfl
  | app f a ih =>
    rw [Term.interp_app, ← Category.assoc, comp_ctxLift]
    show _ ≫ (ctxProj (P4_42_struct H).sort (P4_42_v0 f) ≫ H.map (P4_42_opMor P f)) = _
    rw [ctxLift_proj_assoc, ih]
    refine (H.map_comp _ _).symm.trans ?_
    congr 1
    apply ObjectProperty.hom_ext
    show (Restriction.Q P.eqns).map _ ≫ (Restriction.Q P.eqns).map _ = _
    rw [← Functor.map_comp, P4_42_single_app]
    rfl

theorem P4_42_phi_isIso (X : P.Presented) : IsIso (P4_42_phi H X) := by
  obtain ⟨⟨⟨Γ⟩⟩, a, h⟩ := X
  obtain rfl : Γ = [a] := h
  have h1 : P4_42_phi H (P4_42_sing P a) ≫
      fst ((P4_42_struct H).sort a) (ctxObj (P4_42_struct H).sort []) = 𝟙 _ := by
    have := ctxLift_proj (P4_42_struct H).sort
      (fun _ x => P4_42_proj H (P4_42_sing P a) x) (Γ := [a]) Var.zero
    refine this.trans ?_
    show H.map (P4_42_tm (X := P4_42_sing P a) (.var .zero)) = _
    rw [P4_42_tm_var_zero, H.map_id]
  refine ⟨⟨fst ((P4_42_struct H).sort a) (ctxObj (P4_42_struct H).sort []), h1, ?_⟩⟩
  refine ctxObj_hom_ext _ _ _ fun s x => ?_
  cases x with
  | zero =>
    exact (Category.assoc _ _ _).trans ((congrArg _ h1).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  | succ y => cases y

theorem P4_42_isModel : Signature.Structure.IsModel P.eqns (P4_42_struct H) := by
  intro e he
  obtain ⟨a, ha⟩ := P.unary e he
  rcases e with ⟨ctx, srt, lhs, rhs⟩
  obtain rfl : ctx = [a] := ha
  have := P4_42_phi_isIso H (P4_42_sing P a)
  show lhs.interp _ = rhs.interp _
  apply (cancel_epi (P4_42_phi H (P4_42_sing P a))).1
  refine (P4_42_phi_interp H (P4_42_sing P a) lhs).trans
    (Eq.trans ?_ (P4_42_phi_interp H (P4_42_sing P a) rhs).symm)
  congr 1
  apply ObjectProperty.hom_ext
  refine (Quotient.functor_map_eq_iff _ _ _).2 fun s' x => ?_
  cases x with
  | zero => exact Provable.ax _ he
  | succ y => cases y

/-- The model of `E` in `D` of a functor `H : Fr(G)/E ⥤ D`. -/
noncomputable def P4_42_model : Signature.Model D P.eqns :=
  ⟨P4_42_struct H, P4_42_isModel H⟩

/-- The comparison `H ⟶ ι ⋙ ⟦-⟧` as a natural transformation. -/
noncomputable def P4_42_phiNat :
    H ⟶ P.toCxtE ⋙ Signature.Model.toFunctor (P4_42_model H) where
  app X := P4_42_phi H X
  naturality X Y m := by
    obtain ⟨σ, hσ⟩ : ∃ σ, (Restriction.Q P.eqns).map σ = m.hom :=
      ⟨Quot.out m.hom, Quot.out_eq m.hom⟩
    obtain rfl : m = ObjectProperty.homMk ((Restriction.Q P.eqns).map σ) :=
      ObjectProperty.hom_ext _ hσ.symm
    show H.map _ ≫ P4_42_phi H Y = P4_42_phi H X ≫ CtxHom.interp (P4_42_struct H) σ
    refine ctxObj_hom_ext _ _ _ fun s y => ?_
    rw [Category.assoc, Category.assoc, CtxHom.interp_proj, P4_42_phi_interp, P4_42_phi,
      ctxLift_proj]
    refine (H.map_comp _ _).symm.trans (congrArg H.map ?_)
    apply ObjectProperty.hom_ext
    exact P4_42_Q_comp_var σ y

end essSurj

variable (P) in
theorem P4_42_essSurj : (fpRestrict P D).EssSurj where
  mem_essImage H := by
    have : ∀ X, IsIso ((P4_42_phiNat H).app X) := P4_42_phi_isIso H
    have : IsIso (P4_42_phiNat H) := NatIso.isIso_of_isIso_app _
    exact ⟨⟨Signature.Model.toFunctor (P4_42_model H),
      Signature.Model.preservesFiniteProducts_toFunctor _⟩, ⟨(asIso (P4_42_phiNat H)).symm⟩⟩

end P4_42_proof

/-- **Proposition 4.42** (first sentence): `Cxt_G/E` is the free category-with-finite-products on
`Fr(G)/E`: for every category `D` with finite products, restriction along `ι : Fr(G)/E → Cxt_G/E`
is an equivalence `Fun^{fp}(Cxt_G/E, D) ≌ Fun(Fr(G)/E, D)`. -/
theorem P4_42_free (P : CatPresentationSyn.{u}) (D : Type w) [Category.{v} D]
    [HasFiniteProducts D] : (fpRestrict P D).IsEquivalence := by
  let _ := CartesianMonoidalCategory.ofHasFiniteProducts (C := D)
  exact { faithful := P4_42_faithful P, full := P4_42_full P, essSurj := P4_42_essSurj P }

/-- **Proposition 4.42** (second sentence): `(Cxt_G/E)-Alg ≃ [Fr(G)/E, Set]`, the equivalence
being restriction along `ι`. -/
theorem P4_42_alg (P : CatPresentationSyn.{u}) :
    ∃ e : Alg (CxtE P.eqns) ≌ (P.Presented ⥤ Type u), e.functor = restrictAlg P := by
  have := P4_42_free P (Type u)
  exact ⟨(fpRestrict P (Type u)).asEquivalence, rfl⟩

end AlgDB.Syntax
