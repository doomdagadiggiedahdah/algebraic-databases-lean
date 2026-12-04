import AlgDB.Paper.L8_7
import AlgDB.Paper.E6_10b
import AlgDB.Paper.P8_24
import AlgDB.Paper.LB_6

/-!
# Proposition A.4: right closure of bimodules (PA.4)

`ref/paper.txt` lines 6115-6147:

Proposition A.4: for bimodules N : S ⇸ T and P : R ⇸ T, the bimodule N ▷ P : R ⇸ S has entity part (N ▷ P)_e(r, s) = T-Inst(N(s), P(r)) (a pointwise pullback), and (N ▷ P)_t = P_t, (N ▷ P)_r = P_r; the observation map (N ▷ P)_o is the composite (N ▷ P)_e ⊗ S_o → Type-Alg(N_t(–), P_t(–)) ⊗ N_t → P_t.

(By Erratum B.9 this, not the formula of Prop 8.16, is the correct right closure.)

Formalised for weak bimodules as an existence statement for `Q = N ▷ P : R ⇸ S`:

* entity component: `Q(r)(s) ≃ T-Inst(N(s), P(r))` for `r : R.E`, `s : S.E`;
* type component `(N ▷ P)_t = P_t`: `U ∘ Q ≅ U ∘ P` as functors `R̃ᵒᵖ ⥤ T-Alg`-valued, i.e.
  the underlying type algebras agree (naturally in `r ∈ R̃`, which includes `P_r`);
* the closure property (right adjointness), natural in `M`: `Bimod(M ⊙ N, P) ≃ Bimod(M, Q)`.

The component description of `N ▷ P` is not pinned beyond these clauses (the `P_r`, `P_o`
clauses are absorbed by the naturality in `r ∈ R̃`, and the adjunction).
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace Bimodule

variable {R S T : Schema 𝒯}

attribute [local instance] instance_hasColimits

/-- Bimodule composition `– ⊙ N` on morphisms: whisker with `Λ_N`. -/
noncomputable def compMap (N : Bimodule S T) {M M' : Bimodule R S} (f : M ⟶ M') :
    M.comp N ⟶ M'.comp N where
  φ := Functor.whiskerRight f.φ N.Lambda
  comm := by
    ext X
    have h := congrArg (fun k => (NatTrans.app k X)) f.comm
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app] at h
    simp [Bimodule.comp, Bimodule.postcomp, ← h]

/-- The element `P_r(o) : N(i_T t) → P(i_e e)`: `N(t) ≅ y t ≅ P(t) → P(e)` via the attribute. -/
noncomputable def rcAttr (N : Bimodule S T) (P : Bimodule R T) (e : R.E) (t : 𝒯)
    (o : (R.O.obj (op e)).obj t) :
    N.M.obj (op (S.ιT.obj t)) ⟶ P.M.obj (op (R.ιE.obj e)) :=
  (N.α.hom.app (op t)) ≫ (P.α.inv.app (op t)) ≫ P.M.map (R.attr o).op

/-- The triple presenting `N ▷ P`: `M_o(r) = Γ_N(P(r))`, `M_t = y ∘ i_Tᵒᵖ`, `α = id`,
`M_r` from `P_r`. -/
noncomputable def rightClosureTriple (N : Bimodule S T) (P : Bimodule R T) : BimTriple R S where
  Mo := R.ιE.op ⋙ P.M ⋙ N.Gamma
  Mt := S.ιT.op ⋙ yInst S
  α := Iso.refl _
  Mr := fun e t o => (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj e)))) t).symm (rcAttr N P e t o)
  hE := fun {e e'} f t o => by
    apply (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj e)))) t).injective
    erw [yHom_post, Equiv.apply_symm_apply]
    have h0 := Equiv.apply_symm_apply (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj e')))) t)
      (rcAttr N P e' t o)
    erw [h0]
    change _ = rcAttr N P e' t o ≫ P.M.map (R.ιE.map f).op
    have key : P.M.map (R.attr ((R.O.map f.op).app t o)).op =
        P.M.map (R.attr o).op ≫ P.M.map (R.ιE.map f).op :=
      P.M.map_comp (R.attr o).op (R.ιE.map f).op
    unfold rcAttr
    erw [key]
    simp only [Category.assoc]
    try rfl
  hT := fun e {t t'} g o => by
    apply (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj e)))) t').injective
    erw [yHom_pre, Equiv.apply_symm_apply]
    have h0 := Equiv.apply_symm_apply (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj e)))) t)
      (rcAttr N P e t o)
    erw [h0]
    change _ = N.M.map (S.ιT.map g).op ≫ rcAttr N P e t o
    have key : P.M.map (R.attr ((R.O.obj (op e)).map g o)).op =
        P.M.map (R.ιT.map g).op ≫ P.M.map (R.attr o).op :=
      P.M.map_comp (R.ιT.map g).op (R.attr o).op
    unfold rcAttr
    erw [key]
    have e1 : N.α.hom.app (op t') ≫ (yInst T).map (T.ιT.map g).op =
        N.M.map (S.ιT.map g).op ≫ N.α.hom.app (op t) := (N.α.hom.naturality g.op).symm
    have e2 : P.α.inv.app (op t') ≫ P.M.map (R.ιT.map g).op =
        (yInst T).map (T.ιT.map g).op ≫ P.α.inv.app (op t) := (P.α.inv.naturality g.op).symm
    have e2' : ∀ {Z : Instance T} (h : P.M.obj (op (R.ιT.obj t)) ⟶ Z),
        P.α.inv.app (op t') ≫ P.M.map (R.ιT.map g).op ≫ h =
          (yInst T).map (T.ιT.map g).op ≫ P.α.inv.app (op t) ≫ h := by
      intro Z h; rw [← Category.assoc, e2, Category.assoc]
    have e1' : ∀ {Z : Instance T} (h : (yInst T).obj (op (T.ιT.obj t)) ⟶ Z),
        N.α.hom.app (op t') ≫ (yInst T).map (T.ιT.map g).op ≫ h =
          N.M.map (S.ιT.map g).op ≫ N.α.hom.app (op t) ≫ h := by
      intro Z h; rw [← Category.assoc, e1, Category.assoc]
    erw [e2', e1']
    rfl

/-- **Proposition A.4** (definition). The right closure `N ▷ P : R ⇸ S`. -/
noncomputable def rightClosure (N : Bimodule S T) (P : Bimodule R T) : Bimodule R S :=
  (rightClosureTriple N P).toBimodule

@[inherit_doc] scoped infixr:60 " ▷ " => rightClosure

/-- Both `y_S(i_T t)` and `y_T(i_T t)` have underlying type algebra `Hom_𝒯(t, –)`. -/
noncomputable def pa4YTypeIso (S T : Schema 𝒯) (t : 𝒯) :
    (restrictT S).obj ((yInst S).obj (op (S.ιT.obj t))) ≅
      (restrictT T).obj ((yInst T).obj (op (T.ιT.obj t))) :=
  NatIso.ofComponents (fun t' => Iso.refl _) (fun {a b} g => by
    ext x; rfl)

theorem pa4_gammaTypeIso_app (N : Bimodule S T) (J : Instance T) (t : 𝒯)
    (φ : N.M.obj (op (S.ιT.obj t)) ⟶ J) :
    (N.gammaTypeIso.hom.app J).app t φ = yHom J t (N.α.inv.app (op t) ≫ φ) := by
  rfl

theorem pa4_yHom_app' {S : Schema 𝒯} (J : Instance S) {t t' : 𝒯}
    (f : (yInst S).obj (op (S.ιT.obj t)) ⟶ J) (x : S.ιT.obj t ⟶ S.ιT.obj t') :
    f.hom.app (S.ιT.obj t') x = J.obj.map x (yHom J t f) := by
  have := NatTrans.naturality_apply f.hom x (𝟙 (S.ιT.obj t))
  exact (congrArg (f.hom.app (S.ιT.obj t')) (Category.id_comp x).symm).trans this

noncomputable def pa4RcTypeIso (N : Bimodule S T) (P : Bimodule R T) :
    (N ▷ P).M ⋙ restrictT S ≅ P.M ⋙ restrictT T :=
  NatIso.ofComponents
    (fun X => match X with
      | .op (.ent e) => N.gammaTypeIso.app (P.M.obj (op (R.ιE.obj e)))
      | .op (.ty t) => pa4YTypeIso S T t ≪≫ (restrictT T).mapIso (P.α.app (op t)).symm)
    (by
      rintro ⟨(a | a)⟩ ⟨(b | b)⟩ g
      · exact N.gammaTypeIso.hom.naturality _
      · exact PEmpty.elim g.unop
      · ext t' x
        change (N.gammaTypeIso.hom.app (P.M.obj (op (R.ιE.obj b)))).app t'
            (((rightClosureTriple N P).Mr b a g.unop).hom.app (S.ιT.obj t') x) =
          (P.M.map (R.attr g.unop).op).hom.app (T.ιT.obj t')
            ((P.α.inv.app (op a)).hom.app (T.ιT.obj t') x)
        have hx : ((rightClosureTriple N P).Mr b a g.unop).hom.app (S.ιT.obj t') x =
            N.M.map (x : S.ιT.obj a ⟶ S.ιT.obj t').op ≫ rcAttr N P b a g.unop := by
          erw [pa4_yHom_app', Equiv.apply_symm_apply]
          rfl
        rw [hx]
        have e1 : N.α.inv.app (op t') ≫ N.M.map (x : S.ιT.obj a ⟶ S.ιT.obj t').op ≫
            N.α.hom.app (op a) = (yInst T).map (x : T.ιT.obj a ⟶ T.ιT.obj t').op := by
          have n := N.α.hom.naturality (show a ⟶ t' from x).op
          erw [n, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
          rfl
        erw [pa4_gammaTypeIso_app]
        unfold rcAttr
        have e2 : N.α.inv.app (op t') ≫ N.M.map (x : S.ιT.obj a ⟶ S.ιT.obj t').op ≫
            N.α.hom.app (op a) ≫ P.α.inv.app (op a) ≫ P.M.map (R.attr g.unop).op =
            (yInst T).map (x : T.ιT.obj a ⟶ T.ιT.obj t').op ≫ P.α.inv.app (op a) ≫
              P.M.map (R.attr g.unop).op := by
          rw [← e1]; simp only [Category.assoc]
        have e3 := pa4_yHom_app' (P.M.obj (op (R.ιE.obj b))) (P.α.inv.app (op a) ≫ P.M.map (R.attr g.unop).op) (x : T.ιT.obj a ⟶ T.ιT.obj t')
        erw [e2]
        erw [yHom_pre]
        exact e3.symm
      · ext t x
        have h := congrArg (fun k => ((restrictT T).map k).app t
            (show ((restrictT T).obj ((yInst T).obj (op (T.ιT.obj a)))).obj t from x))
          (P.α.inv.naturality (show b ⟶ a from g.unop).op)
        refine Eq.trans ?_ (Eq.trans h ?_)
        · rfl
        · rfl)



end Bimodule

open Bimodule

variable {R S T : Schema 𝒯}

/-- **PA.4, entity component.** `(N ▷ P)_e(r, s) ≃ T-Inst(N(s), P(r))`. -/
theorem rightClosure_entity (N : Bimodule S T) (P : Bimodule R T) (r : R.E) (s : S.E) :
    Nonempty (((N ▷ P).M.obj (op (R.ιE.obj r))).obj.obj (S.ιE.obj s) ≃
      (N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r)))) :=
  ⟨Equiv.refl _⟩

/-- **PA.4, type component.** `(N ▷ P)_t = P_t`, as functors to type algebras. -/
theorem rightClosure_type (N : Bimodule S T) (P : Bimodule R T) :
    Nonempty ((N ▷ P).M ⋙ restrictAlg S ≅ P.M ⋙ restrictAlg T) :=
  ⟨Functor.fullyFaithfulCancelRight (IsAlg 𝒯).ι (pa4RcTypeIso N P)⟩

/-- **PA.4, `(N ▷ P)_r = P_r`.** Under the entity-component bijection, the attribute `o` of `R`
acts on `(N ▷ P)` by the element `P_r(o)` (`rcAttr`), i.e. `M_r` of the presenting triple. -/
theorem rightClosure_Mr (N : Bimodule S T) (P : Bimodule R T) (e : R.E) (t : 𝒯)
    (o : (R.O.obj (op e)).obj t) :
    (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj e)))) t).symm (rcAttr N P e t o) =
      (rightClosureTriple N P).Mr e t o := rfl

/-- **PA.4, `(N ▷ P)_o`.** The action `(N ▷ P)_e(r,s) ⊗ S_o(s,t) → P_t(r)(t)` is composition:
an attribute `a : s ⟶ t` of `S` sends `φ : N(s) → P(r)` to `N(a) ≫ φ : N(t) → P(r)`
(an element of `(N ▷ P)(r)(i_T t) = T-Inst(N(t), P(r))`, identified with `P_t(r)(t)` by `N_t`). -/
theorem rightClosure_Mo (N : Bimodule S T) (P : Bimodule R T) (r : R.E) (s : S.E) (t : 𝒯)
    (a : (S.O.obj (op s)).obj t)
    (φ : N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r))) :
    ((N ▷ P).M.obj (op (R.ιE.obj r))).obj.map (S.attr a) φ =
      (N.M.map (S.attr a).op ≫ φ :
        N.M.obj (op (S.ιT.obj t)) ⟶ P.M.obj (op (R.ιE.obj r))) := rfl

section adjoint

open Limits

attribute [local instance] instance_hasColimits

theorem lamHomEquiv_left (N : Bimodule S T) {X' X : Instance S} {Y : Instance T}
    (f : X' ⟶ X) (a : N.Lambda.obj X ⟶ Y) :
    lamHomEquiv N X' Y (N.Lambda.map f ≫ a) = f ≫ lamHomEquiv N X Y a := by
  apply (lamHomEquiv N X' Y).symm.injective
  rw [Equiv.symm_apply_apply, lamHomEquiv_naturality_left_symm, Equiv.symm_apply_apply]

theorem lamHomEquiv_symm_right (N : Bimodule S T) {X : Instance S} {Y Y' : Instance T}
    (ψ : X ⟶ N.Gamma.obj Y) (h : Y ⟶ Y') :
    (lamHomEquiv N X Y').symm (ψ ≫ N.Gamma.map h) = (lamHomEquiv N X Y).symm ψ ≫ h := by
  apply (lamHomEquiv N X Y').injective
  rw [Equiv.apply_symm_apply, lamHomEquiv_naturality_right, Equiv.apply_symm_apply]

theorem lambdaUnit_symm (N : Bimodule S T) (c : S.Collageᵒᵖ) {J : Instance T}
    (ψ : (yInst S).obj c ⟶ N.Gamma.obj J) :
    N.lambdaUnit.app c ≫ (lamHomEquiv N ((yInst S).obj c) J).symm ψ = yE c ψ := by
  have := (lamIsColimit N ((yInst S).obj c)).fac (fromCocone N ψ)
    (CostructuredArrow.mk (𝟙 _))
  have h2 : (lamCocone N ((yInst S).obj c)).ι.app (CostructuredArrow.mk (𝟙 _)) =
      N.lambdaUnit.app c ≫ N.Lambda.map (𝟙 _) := rfl
  rw [h2] at this
  have h3 : N.Lambda.map (𝟙 ((yInst S).obj c)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  erw [h3, Category.comp_id] at this
  refine this.trans ?_
  change yE c (𝟙 _ ≫ ψ) = yE c ψ
  rw [Category.id_comp]

theorem symm_Mr (N : Bimodule S T) (P : Bimodule R T) (e : R.E) (t : 𝒯)
    (o : (R.O.obj (op e)).obj t) :
    (lamHomEquiv N ((yInst S).obj (op (S.ιT.obj t))) (P.M.obj (op (R.ιE.obj e)))).symm
        ((rightClosureTriple N P).Mr e t o) =
      haveI := N.isIso_lambdaUnit
      inv (N.lambdaUnit.app (op (S.ιT.obj t))) ≫ rcAttr N P e t o := by
  haveI := N.isIso_lambdaUnit
  apply (cancel_epi (N.lambdaUnit.app (op (S.ιT.obj t)))).1
  rw [IsIso.hom_inv_id_assoc]
  refine (lambdaUnit_symm N (op (S.ιT.obj t)) _).trans ?_
  exact Equiv.apply_symm_apply (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj e)))) t) _

variable (N : Bimodule S T) (P : Bimodule R T) (M : Bimodule R S)

noncomputable def adjFwd (g : BimTriple.ofBimodule.obj (M.comp N) ⟶ BimTriple.ofBimodule.obj P) :
    BimTriple.ofBimodule.obj M ⟶ BimTriple.ofBimodule.obj (N ▷ P) where
  φo :=
    { app := fun e => lamHomEquiv N (M.M.obj (op (R.ιE.obj e.unop))) (P.M.obj (op (R.ιE.obj e.unop)))
        (show N.Lambda.obj (M.M.obj (op (R.ιE.obj e.unop))) ⟶ P.M.obj (op (R.ιE.obj e.unop)) from
          g.φo.app e)
      naturality := fun {e e'} f => by
        have hn := g.φo.naturality f
        erw [← lamHomEquiv_left, ← lamHomEquiv_naturality_right]
        exact congrArg _ hn }
  φt := M.α.hom
  commα := (Iso.inv_hom_id _).trans rfl
  commr := fun e t o => by
    haveI := N.isIso_lambdaUnit
    apply (lamHomEquiv N _ _).symm.injective
    have h1 := g.commr e t o
    have h2 : g.φt.app (op t) = (M.comp N).α.hom.app (op t) ≫ P.α.inv.app (op t) := by
      have h := NatTrans.congr_app g.commα (op t)
      change (M.comp N).α.inv.app (op t) ≫ g.φt.app (op t) = P.α.inv.app (op t) at h
      erw [← h, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    have h3 : (M.comp N).α.hom.app (op t) =
        N.Lambda.map (M.α.hom.app (op t)) ≫ inv (N.lambdaUnit.app (op (S.ιT.obj t))) ≫
          N.α.hom.app (op t) := by
      simp [Bimodule.comp, Bimodule.postcomp, Bimodule.lambdaTypeIso]
    have hL : (lamHomEquiv N _ _).symm (M.M.map (R.attr o).op ≫
        lamHomEquiv N (M.M.obj (op (R.ιE.obj e))) (P.M.obj (op (R.ιE.obj e)))
          (g.φo.app (op e))) =
        N.Lambda.map (M.M.map (R.attr o).op) ≫ g.φo.app (op e) := by
      erw [← lamHomEquiv_left, Equiv.symm_apply_apply]
      rfl
    have hR : (lamHomEquiv N _ _).symm (M.α.hom.app (op t) ≫
        (rightClosureTriple N P).Mr e t o) =
        N.Lambda.map (M.α.hom.app (op t)) ≫ inv (N.lambdaUnit.app (op (S.ιT.obj t))) ≫
          rcAttr N P e t o := by
      erw [lamHomEquiv_naturality_left_symm, symm_Mr]
    erw [hL, hR]
    refine h1.trans ?_
    rw [h2, h3]
    unfold rcAttr
    change ((N.Lambda.map (M.α.hom.app (op t)) ≫ inv (N.lambdaUnit.app (op (S.ιT.obj t))) ≫
        N.α.hom.app (op t)) ≫ P.α.inv.app (op t)) ≫ P.M.map (R.attr o).op = _
    simp only [Category.assoc]
    rfl

theorem adjPhiT (g : BimTriple.ofBimodule.obj (M.comp N) ⟶ BimTriple.ofBimodule.obj P) :
    g.φt = (M.comp N).α.hom ≫ P.α.inv := by
  have h := g.commα
  change (M.comp N).α.inv ≫ g.φt = P.α.inv at h
  erw [← h, Iso.hom_inv_id_assoc]

theorem adjPhiT' (ψ : BimTriple.ofBimodule.obj M ⟶ BimTriple.ofBimodule.obj (N ▷ P)) :
    ψ.φt = M.α.hom := by
  have h := ψ.commα
  change M.α.inv ≫ ψ.φt = 𝟙 _ at h
  exact ((Iso.inv_comp_eq M.α).1 h).trans (Category.comp_id _)

noncomputable def adjBwd (ψ : BimTriple.ofBimodule.obj M ⟶ BimTriple.ofBimodule.obj (N ▷ P)) :
    BimTriple.ofBimodule.obj (M.comp N) ⟶ BimTriple.ofBimodule.obj P where
  φo :=
    { app := fun e => (lamHomEquiv N (M.M.obj (op (R.ιE.obj e.unop)))
          (P.M.obj (op (R.ιE.obj e.unop)))).symm
        (show M.M.obj (op (R.ιE.obj e.unop)) ⟶ N.Gamma.obj (P.M.obj (op (R.ιE.obj e.unop))) from
          ψ.φo.app e)
      naturality := fun {e e'} f => by
        have hn := ψ.φo.naturality f
        erw [← lamHomEquiv_naturality_left_symm, ← lamHomEquiv_symm_right]
        exact congrArg _ hn }
  φt := (M.comp N).α.hom ≫ P.α.inv
  commα := by
    change (M.comp N).α.inv ≫ (M.comp N).α.hom ≫ P.α.inv = P.α.inv
    rw [Iso.inv_hom_id_assoc]
  commr := fun e t o => by
    haveI := N.isIso_lambdaUnit
    have hc := ψ.commr e t o
    have hψ : ψ.φt.app (op t) = M.α.hom.app (op t) :=
      congrArg (fun k => k.app (op t)) (adjPhiT' N P M ψ)
    have h3 : (M.comp N).α.hom.app (op t) =
        N.Lambda.map (M.α.hom.app (op t)) ≫ inv (N.lambdaUnit.app (op (S.ιT.obj t))) ≫
          N.α.hom.app (op t) := by
      simp [Bimodule.comp, Bimodule.postcomp, Bimodule.lambdaTypeIso]
    have hR : (lamHomEquiv N _ _).symm (M.α.hom.app (op t) ≫
        (rightClosureTriple N P).Mr e t o) =
        N.Lambda.map (M.α.hom.app (op t)) ≫ inv (N.lambdaUnit.app (op (S.ιT.obj t))) ≫
          rcAttr N P e t o := by
      erw [lamHomEquiv_naturality_left_symm, symm_Mr]
    have hs := congrArg (lamHomEquiv N _ _).symm hc
    erw [lamHomEquiv_naturality_left_symm, hψ, hR] at hs
    refine hs.trans ?_
    change _ = ((M.comp N).α.hom.app (op t) ≫ P.α.inv.app (op t)) ≫ P.M.map (R.attr o).op
    rw [h3]
    unfold rcAttr
    change _ = ((N.Lambda.map (M.α.hom.app (op t)) ≫ inv (N.lambdaUnit.app (op (S.ιT.obj t))) ≫
        N.α.hom.app (op t)) ≫ P.α.inv.app (op t)) ≫ P.M.map (R.attr o).op
    simp only [Category.assoc]
    rfl

noncomputable def adjEquiv :
    (BimTriple.ofBimodule.obj (M.comp N) ⟶ BimTriple.ofBimodule.obj P) ≃
      (BimTriple.ofBimodule.obj M ⟶ BimTriple.ofBimodule.obj (N ▷ P)) where
  toFun := adjFwd N P M
  invFun := adjBwd N P M
  left_inv g := by
    refine BimTriple.Hom.ext ?_ ?_
    · refine NatTrans.ext (funext fun e => ?_)
      exact Equiv.symm_apply_apply _ _
    · exact (adjPhiT N P M g).symm
  right_inv ψ := by
    refine BimTriple.Hom.ext ?_ ?_
    · refine NatTrans.ext (funext fun e => ?_)
      exact Equiv.apply_symm_apply _ _
    · exact (adjPhiT' N P M ψ).symm

theorem adjFwd_natural {M M' : Bimodule R S} (f : M ⟶ M')
    (g : BimTriple.ofBimodule.obj (M'.comp N) ⟶ BimTriple.ofBimodule.obj P) :
    adjFwd N P M (BimTriple.ofBimodule.map (compMap N f) ≫ g) =
      BimTriple.ofBimodule.map f ≫ adjFwd N P M' g := by
  refine BimTriple.Hom.ext ?_ ?_
  · refine NatTrans.ext (funext fun e => ?_)
    exact lamHomEquiv_left N _ _
  · have := NatTrans.congr_app f.comm
    refine NatTrans.ext (funext fun t => ?_)
    exact (this t).symm

end adjoint

/-- **PA.4, closure property.** `Bimod(M ⊙ N, P) ≃ Bimod(M, N ▷ P)`, natural in `M`. -/
theorem rightClosure_adjoint (N : Bimodule S T) (P : Bimodule R T) :
    ∃ e : ∀ M : Bimodule R S, (M.comp N ⟶ P) ≃ (M ⟶ N ▷ P),
      ∀ (M M' : Bimodule R S) (f : M ⟶ M') (g : M'.comp N ⟶ P),
        e M (N.compMap f ≫ g) = f ≫ e M' g := by
  haveI := ofB_faithful (R := R) (S := T)
  haveI := ofB_full (R := R) (S := T)
  haveI := ofB_faithful (R := R) (S := S)
  haveI := ofB_full (R := R) (S := S)
  let hT := Functor.FullyFaithful.ofFullyFaithful (BimTriple.ofBimodule (R := R) (S := T))
  let hS := Functor.FullyFaithful.ofFullyFaithful (BimTriple.ofBimodule (R := R) (S := S))
  refine ⟨fun M => hT.homEquiv.trans ((adjEquiv N P M).trans hS.homEquiv.symm), ?_⟩
  intro M M' f g
  apply hS.homEquiv.injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  simp only [Functor.FullyFaithful.homEquiv_apply, Functor.map_comp,
    Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage]
  exact adjFwd_natural N P f _


end AlgDB
