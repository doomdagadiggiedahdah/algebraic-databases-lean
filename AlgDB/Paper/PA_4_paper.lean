import AlgDB.Paper.PA_4
import AlgDB.Paper.S8_5

/-!
# Proposition A.4, faithful statements (PA.4, sibling of `PA_4.lean`)

`ref/paper.txt` lines 6115-6147 (see `PA_4.lean`). Here the four component clauses of
`Q := N ▷ P` are stated through the decomposition of `Q` (`BimTriple.ofBimodule`), with the
identifications of the paper explicit:

* `θ`: the entity component, natural in `r ∈ R_e` and `s ∈ S_e`;
* `θt`: the type component `Q_t = P_t`, a natural iso of `R̃ᵒᵖ ⥤ (𝒯 ⥤ Type)` (underlying type
  algebras), compatible with `α_Q`, `α_P` (so it is *the* identification, not a free iso);
* `(N ▷ P)_r = P_r`: `θt` carries the element of `Q(e)(i_T t)` classifying `Q_r(o)` to the element
  classifying `P_r(o)`;
* `(N ▷ P)_o`: the action of an attribute `a ∈ S_o(s,t)` on `φ ∈ T-Inst(N(s), P(r))` is
  `φ ∘ N(a) ∘ α_N⁻¹`, read as an element of `P_t(r)(t)` by Yoneda.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S T : Schema 𝒯}

attribute [local instance] instance_hasColimits

open Bimodule

/-- Both `y_S(i_T t)` and `y_T(i_T t)` have underlying type algebra `Hom_𝒯(t, –)`. -/
noncomputable def yTypeIso (S T : Schema 𝒯) (t : 𝒯) :
    (restrictT S).obj ((yInst S).obj (op (S.ιT.obj t))) ≅
      (restrictT T).obj ((yInst T).obj (op (T.ιT.obj t))) :=
  NatIso.ofComponents (fun t' => Iso.refl _) (fun {a b} g => by
    ext x; rfl)

theorem gammaTypeIso_app (N : Bimodule S T) (J : Instance T) (t : 𝒯)
    (φ : N.M.obj (op (S.ιT.obj t)) ⟶ J) :
    (N.gammaTypeIso.hom.app J).app t φ = yHom J t (N.α.inv.app (op t) ≫ φ) := by
  rfl

theorem yHom_app' {S : Schema 𝒯} (J : Instance S) {t t' : 𝒯}
    (f : (yInst S).obj (op (S.ιT.obj t)) ⟶ J) (x : S.ιT.obj t ⟶ S.ιT.obj t') :
    f.hom.app (S.ιT.obj t') x = J.obj.map x (yHom J t f) := by
  have := NatTrans.naturality_apply f.hom x (𝟙 (S.ιT.obj t))
  exact (congrArg (f.hom.app (S.ιT.obj t')) (Category.id_comp x).symm).trans this

noncomputable def rcTypeIso (N : Bimodule S T) (P : Bimodule R T) :
    (N ▷ P).M ⋙ restrictT S ≅ P.M ⋙ restrictT T :=
  NatIso.ofComponents
    (fun X => match X with
      | .op (.ent e) => N.gammaTypeIso.app (P.M.obj (op (R.ιE.obj e)))
      | .op (.ty t) => yTypeIso S T t ≪≫ (restrictT T).mapIso (P.α.app (op t)).symm)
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
          erw [yHom_app', Equiv.apply_symm_apply]
          rfl
        rw [hx]
        have e1 : N.α.inv.app (op t') ≫ N.M.map (x : S.ιT.obj a ⟶ S.ιT.obj t').op ≫
            N.α.hom.app (op a) = (yInst T).map (x : T.ιT.obj a ⟶ T.ιT.obj t').op := by
          have n := N.α.hom.naturality (show a ⟶ t' from x).op
          erw [n, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
          rfl
        erw [gammaTypeIso_app]
        unfold rcAttr
        have e2 : N.α.inv.app (op t') ≫ N.M.map (x : S.ιT.obj a ⟶ S.ιT.obj t').op ≫
            N.α.hom.app (op a) ≫ P.α.inv.app (op a) ≫ P.M.map (R.attr g.unop).op =
            (yInst T).map (x : T.ιT.obj a ⟶ T.ιT.obj t').op ≫ P.α.inv.app (op a) ≫
              P.M.map (R.attr g.unop).op := by
          rw [← e1]; simp only [Category.assoc]
        have e3 := yHom_app' (P.M.obj (op (R.ιE.obj b))) (P.α.inv.app (op a) ≫ P.M.map (R.attr g.unop).op) (x : T.ιT.obj a ⟶ T.ιT.obj t')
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


/-- **A.4, the four component clauses.** -/
theorem rightClosure_paper (N : Bimodule S T) (P : Bimodule R T) :
    ∃ (θ : ∀ (r : R.E) (s : S.E),
        ((N ▷ P).M.obj (op (R.ιE.obj r))).obj.obj (S.ιE.obj s) ≃
          (N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r))))
      (θt : (N ▷ P).M ⋙ restrictT S ≅ P.M ⋙ restrictT T),
      -- entity component natural in `r`
      (∀ (r r' : R.E) (f : r ⟶ r') (s : S.E)
          (x : ((N ▷ P).M.obj (op (R.ιE.obj r'))).obj.obj (S.ιE.obj s)),
        θ r s (((N ▷ P).M.map (R.ιE.map f).op).hom.app (S.ιE.obj s) x) =
          θ r' s x ≫ P.M.map (R.ιE.map f).op) ∧
      -- entity component natural in `s`
      (∀ (r : R.E) (s s' : S.E) (g : s ⟶ s')
          (x : ((N ▷ P).M.obj (op (R.ιE.obj r))).obj.obj (S.ιE.obj s)),
        θ r s' (((N ▷ P).M.obj (op (R.ιE.obj r))).obj.map (S.ιE.map g) x) =
          N.M.map (S.ιE.map g).op ≫ θ r s x) ∧
      -- `(N ▷ P)_t = P_t`, compatible with `α_{N▷P}` and `α_P`
      (∀ t : 𝒯,
        θt.hom.app (op (R.ιT.obj t)) ≫ (restrictT T).map (P.α.hom.app (op t)) =
          (restrictT S).map ((N ▷ P).α.hom.app (op t)) ≫ (yTypeIso S T t).hom) ∧
      -- `(N ▷ P)_r = P_r`
      (∀ (e : R.E) (t : 𝒯) (o : (R.O.obj (op e)).obj t),
        (θt.hom.app (op (R.ιE.obj e))).app t
            (yHom ((N ▷ P).M.obj (op (R.ιE.obj e))) t
              (((N ▷ P).α.inv.app (op t)) ≫ (N ▷ P).M.map (R.attr o).op)) =
          yHom (P.M.obj (op (R.ιE.obj e))) t
            ((P.α.inv.app (op t)) ≫ P.M.map (R.attr o).op)) ∧
      -- `(N ▷ P)_o`: composition through `N_t`
      (∀ (r : R.E) (s : S.E) (t : 𝒯) (a : (S.O.obj (op s)).obj t)
          (x : ((N ▷ P).M.obj (op (R.ιE.obj r))).obj.obj (S.ιE.obj s)),
        (θt.hom.app (op (R.ιE.obj r))).app t
            (((N ▷ P).M.obj (op (R.ιE.obj r))).obj.map (S.attr a) x) =
          yHom (P.M.obj (op (R.ιE.obj r))) t
            ((N.α.inv.app (op t)) ≫ N.M.map (S.attr a).op ≫ θ r s x)) := by
  refine ⟨fun r s => Equiv.refl _, rcTypeIso N P, ?_, ?_, ?_, ?_, ?_⟩
  · intro r r' f s x; rfl
  · intro r s s' g x; rfl
  · intro t
    change (yTypeIso S T t).hom ≫ (restrictT T).map (P.α.app (op t)).inv ≫
        (restrictT T).map (P.α.app (op t)).hom = 𝟙 _ ≫ (yTypeIso S T t).hom
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  · intro e t o
    have h1 : (N ▷ P).α.inv.app (op t) = 𝟙 _ := rfl
    erw [h1, Category.id_comp]
    change (N.gammaTypeIso.hom.app (P.M.obj (op (R.ιE.obj e)))).app t
        (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj e)))) t
          ((rightClosureTriple N P).Mr e t o)) = _
    have h0 := Equiv.apply_symm_apply (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj e)))) t)
      (rcAttr N P e t o)
    erw [h0, gammaTypeIso_app]
    unfold rcAttr
    rw [← Category.assoc (N.α.inv.app (op t)), Iso.inv_hom_id_app, Category.id_comp]
  · intro r s t a x
    change (N.gammaTypeIso.hom.app (P.M.obj (op (R.ιE.obj r)))).app t
        (N.M.map (S.attr a).op ≫ x) = _
    rw [gammaTypeIso_app]; rfl

/-- The morphism part of `N ▷ –`: `Γ_N` applied to `f_e` on entities, identity on types. -/
noncomputable def rightClosureMap (N : Bimodule S T) {P P' : Bimodule R T} (f : P ⟶ P') :
    N ▷ P ⟶ N ▷ P' where
  φ :=
    { app := fun c => match c with
        | .op (.ent e) => N.Gamma.map (f.φ.app (op (R.ιE.obj e)))
        | .op (.ty t) => 𝟙 _
      naturality := by
        rintro ⟨(a | a)⟩ ⟨(b | b)⟩ g
        · show N.Gamma.map _ ≫ N.Gamma.map _ = N.Gamma.map _ ≫ N.Gamma.map _
          rw [← N.Gamma.map_comp, ← N.Gamma.map_comp]
          exact congrArg N.Gamma.map (f.φ.naturality (R.ιE.map g.unop).op)
        · exact PEmpty.elim g.unop
        · change (yHom (N.Gamma.obj (P.M.obj (op (R.ιE.obj b)))) a).symm
              (rcAttr N P b a g.unop) ≫ N.Gamma.map (f.φ.app (op (R.ιE.obj b))) =
            𝟙 _ ≫ (yHom (N.Gamma.obj (P'.M.obj (op (R.ιE.obj b)))) a).symm
              (rcAttr N P' b a g.unop)
          apply (yHom (N.Gamma.obj (P'.M.obj (op (R.ιE.obj b)))) a).injective
          erw [yHom_post, Category.id_comp, Equiv.apply_symm_apply]
          have h0 := Equiv.apply_symm_apply
            (yHom (N.Gamma.obj (P'.M.obj (op (R.ιE.obj b)))) a) (rcAttr N P' b a g.unop)
          erw [h0]
          have hc : P.α.inv.app (op a) ≫ f.φ.app (op (R.ιT.obj a)) = P'.α.inv.app (op a) := by
            have := NatTrans.congr_app f.comm (op a)
            simp only [Functor.whiskerLeft_app, NatTrans.comp_app] at this
            apply (cancel_mono (P'.α.hom.app (op a))).1
            simp only [Category.assoc, Iso.inv_hom_id_app]
            erw [this]
            exact Iso.inv_hom_id_app P.α (op a)
          have hn : P.M.map (R.attr g.unop).op ≫ f.φ.app (op (R.ιE.obj b)) =
              f.φ.app (op (R.ιT.obj a)) ≫ P'.M.map (R.attr g.unop).op :=
            f.φ.naturality (R.attr g.unop).op
          change rcAttr N P b a g.unop ≫ f.φ.app (op (R.ιE.obj b)) = rcAttr N P' b a g.unop
          unfold rcAttr
          simp only [Category.assoc]
          erw [hn, ← Category.assoc (P.α.inv.app (op a)), hc]
          rfl
        · exact (Category.comp_id _).trans (Category.id_comp _).symm }
  comm := by
    refine NatTrans.ext (funext fun t => ?_)
    exact Category.id_comp _

/-- **The functor `N ▷ – : R Bimod T ⥤ R Bimod S`** (paper A.4, right closure in `P`). -/
noncomputable def rightClosureFunctor (N : Bimodule S T) (R : Schema 𝒯) :
    Bimodule R T ⥤ Bimodule R S where
  obj P := N ▷ P
  map f := rightClosureMap N f
  map_id := by
    intro P
    apply Bimodule.hom_ext
    refine NatTrans.ext (funext fun c => ?_)
    rcases c with ⟨(a | a)⟩
    · exact N.Gamma.map_id _
    · rfl
  map_comp := by
    intro P P' P'' f g
    apply Bimodule.hom_ext
    refine NatTrans.ext (funext fun c => ?_)
    rcases c with ⟨(a | a)⟩
    · exact N.Gamma.map_comp _ _
    · exact (Category.comp_id _).symm

end AlgDB
