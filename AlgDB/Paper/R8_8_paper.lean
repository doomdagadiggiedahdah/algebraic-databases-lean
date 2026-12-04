import AlgDB.Paper.R8_8
import AlgDB.Paper.P8_6
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Remark 8.8 (faithful restatement): `Λ_M ⊣ Γ_M` is the restriction of the general realisation/nerve adjunction

Paper, Remark 8.8, l.4225-4230 (paraphrased; `ref/paper.txt`). The adjunction Λ_M ⊣ Γ_M is an instance of
the general geometric realisation/nerve adjunction Set^𝒮 ⇆ 𝒞 induced by a functor F : 𝒮 → 𝒞 into a
cocomplete category 𝒞 (see e.g. [20, pp. 244–245] or [26]). Here F is the functor M : R̃ᵒᵖ → S-Inst, and
the conditions of Definition 8.3 ensure that the nerve lands in the full subcategory R-Inst ⊆ [R̃, Set].

Here `𝒮 = R̃ᵒᵖ`, `Set^𝒮ᵒᵖ = [R̃, Set]`, `𝒞 = S-Inst`. Mathlib has no packaged realisation/nerve
adjunction, so the general adjunction `remark_8_8_paper_adj` is stated here as data.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace Bimodule

variable {R S : Schema 𝒯} (M : Bimodule R S)

/-- General realisation of `F = M : R̃ᵒᵖ ⥤ S-Inst`: left Kan extension of `M` along the Yoneda
embedding `R̃ᵒᵖ ⥤ [R̃, Set]`. -/
noncomputable def remark_8_8_paper_realisation : (R.Collage ⥤ Type u) ⥤ Instance S :=
  coyoneda.pointwiseLeftKanExtension M.M

/-- General nerve of `F = M`: `J ↦ S-Inst(M(-), J) : R̃ ⥤ Set`, i.e. Mathlib's `restrictedYoneda`
of `M` (transported along `R̃ ≌ (R̃ᵒᵖ)ᵒᵖ`). -/
noncomputable def remark_8_8_paper_nerve : Instance S ⥤ (R.Collage ⥤ Type u) :=
  Presheaf.restrictedYoneda M.M ⋙
    (Functor.whiskeringLeft _ _ _).obj (opOpEquivalence R.Collage).inverse

/-- Unit of the general realisation (the Kan-extension unit `M ⟶ y ⋙ Lan_y M`). -/
noncomputable def remark_8_8_paper_unit :
    M.M ⟶ coyoneda ⋙ M.remark_8_8_paper_realisation :=
  coyoneda.pointwiseLeftKanExtensionUnit M.M

/-- Factorisation property of the pointwise colimit presenting `Lan_y M (P)`. -/
theorem remark_8_8_paper_fac (P : R.Collage ⥤ Type u)
    (cc : Cocone (CostructuredArrow.proj coyoneda P ⋙ M.M))
    (k : CostructuredArrow coyoneda P) :
    M.remark_8_8_paper_unit.app k.left ≫ M.remark_8_8_paper_realisation.map k.hom ≫
      (coyoneda.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension M.M P).desc cc =
      cc.ι.app k :=
  (coyoneda.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension M.M P).fac cc k

/-- The hom-set bijection of the general realisation/nerve adjunction `Lan_y M ⊣ N_M`:
`f ↦ (x ∈ P(c) ↦ unit_c ≫ Lan(x) ≫ f)`, inverse by the universal property of the colimit. -/
noncomputable def remark_8_8_paper_homEquiv (P : R.Collage ⥤ Type u) (J : Instance S) :
    (M.remark_8_8_paper_realisation.obj P ⟶ J) ≃ (P ⟶ M.remark_8_8_paper_nerve.obj J) where
  toFun f :=
    { app := fun c => TypeCat.ofHom fun x => M.remark_8_8_paper_unit.app (op c) ≫
        M.remark_8_8_paper_realisation.map (coyonedaEquiv.symm x) ≫ f
      naturality := by
        intro c c' f
        ext x
        dsimp [remark_8_8_paper_nerve]
        have h := M.remark_8_8_paper_unit.naturality f.op
        simp only [Functor.comp_map] at h
        rw [coyonedaEquiv_symm_map, Functor.map_comp, ← Category.assoc (M.M.map _), h]
        simp }
  invFun g :=
    (coyoneda.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension M.M P).desc
      { pt := J
        ι := { app := fun k => (g.app k.left.unop).hom (coyonedaEquiv k.hom)
               naturality := by
                 intro k k' a
                 have hw := CostructuredArrow.w a
                 have e : coyonedaEquiv k.hom =
                     P.map a.left.unop (coyonedaEquiv k'.hom) := by
                   rw [← hw, coyonedaEquiv_naturality, coyonedaEquiv_comp]
                   rfl
                 have hn2 := congrArg (fun t => t.hom (coyonedaEquiv k'.hom))
                   (g.naturality a.left.unop)
                 dsimp [remark_8_8_paper_nerve] at hn2 ⊢
                 rw [e]
                 simp only [Category.comp_id]
                 exact hn2.symm } }
  left_inv f := by
    refine (coyoneda.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension M.M P).hom_ext
      (fun k => ?_)
    refine (Category.assoc _ _ _).trans ((M.remark_8_8_paper_fac P _ k).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    change M.remark_8_8_paper_unit.app k.left ≫
        M.remark_8_8_paper_realisation.map (coyonedaEquiv.symm (coyonedaEquiv k.hom)) ≫ f = _
    rw [Equiv.symm_apply_apply]
    exact (Category.assoc _ _ _).symm
  right_inv g := by
    ext c x
    refine (M.remark_8_8_paper_fac P _ (CostructuredArrow.mk (coyonedaEquiv.symm x : coyoneda.obj (op c) ⟶ P))).trans ?_
    exact congrArg (fun y => (g.app c).hom y) (coyonedaEquiv.apply_symm_apply x)

theorem remark_8_8_paper_homEquiv_symm_fac (P : R.Collage ⥤ Type u) (J : Instance S)
    (g : P ⟶ M.remark_8_8_paper_nerve.obj J) (k : CostructuredArrow coyoneda P) :
    M.remark_8_8_paper_unit.app k.left ≫ M.remark_8_8_paper_realisation.map k.hom ≫
      (M.remark_8_8_paper_homEquiv P J).symm g =
      (g.app (unop k.left)).hom (coyonedaEquiv k.hom) :=
  M.remark_8_8_paper_fac P _ k

theorem remark_8_8_paper_homEquiv_app (P : R.Collage ⥤ Type u) (J : Instance S)
    (f : M.remark_8_8_paper_realisation.obj P ⟶ J) (c : R.Collage) (x : P.obj c) :
    ((M.remark_8_8_paper_homEquiv P J f).app c).hom x =
      M.remark_8_8_paper_unit.app (op c) ≫
        M.remark_8_8_paper_realisation.map (coyonedaEquiv.symm x) ≫ f := rfl

/-- The general realisation/nerve adjunction `Lan_y M ⊣ N_M` (paper: the general fact cited);
its hom-equivalence is `remark_8_8_paper_homEquiv`. -/
noncomputable def remark_8_8_paper_adj :
    M.remark_8_8_paper_realisation ⊣ M.remark_8_8_paper_nerve :=
  Adjunction.mkOfHomEquiv
    { homEquiv := M.remark_8_8_paper_homEquiv
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        refine (coyoneda.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension M.M X').hom_ext
          (fun k => ?_)
        change M.remark_8_8_paper_unit.app k.left ≫ M.remark_8_8_paper_realisation.map k.hom ≫
          (M.remark_8_8_paper_homEquiv X' Y).symm (f ≫ g) = _
        rw [M.remark_8_8_paper_homEquiv_symm_fac]
        have h2 := M.remark_8_8_paper_homEquiv_symm_fac X Y g (CostructuredArrow.mk (k.hom ≫ f))
        change _ = (M.remark_8_8_paper_unit.app k.left ≫ M.remark_8_8_paper_realisation.map k.hom) ≫
          _
        rw [Category.assoc, ← Category.assoc (M.remark_8_8_paper_realisation.map k.hom),
          ← Functor.map_comp]
        refine Eq.trans ?_ h2.symm
        change (g.app _).hom ((f.app _).hom (coyonedaEquiv k.hom)) =
          (g.app _).hom (coyonedaEquiv (k.hom ≫ f))
        rw [coyonedaEquiv_comp]
      homEquiv_naturality_right := by
        intro X Y Y' f g
        ext c x
        rw [NatTrans.comp_app]
        change _ = M.remark_8_8_paper_unit.app (op c) ≫
          M.remark_8_8_paper_realisation.map (coyonedaEquiv.symm x) ≫ f ≫ g
        rfl }

/-- A concrete adjunction `Λ_M ⊣ Γ_M` (Prop. 8.6), the term underlying `lambda_adj_gamma`. -/
noncomputable def remark_8_8_paper_lambdaAdj : M.Lambda ⊣ M.Gamma :=
  Adjunction.mkOfHomEquiv
    { homEquiv := lamHomEquiv M
      homEquiv_naturality_left_symm := fun f g => lamHomEquiv_naturality_left_symm M f g
      homEquiv_naturality_right := fun f g => lamHomEquiv_naturality_right M f g }

/-- Auxiliary: `ι` is fully faithful, so maps into `N_M J = ι (Γ_M J)` come from `R-Inst`. -/
noncomputable def remark_8_8_paper_toR (X : Instance R) (J : Instance S) :
    ((IsInstance R).ι.obj X ⟶ M.remark_8_8_paper_nerve.obj J) ≃ (X ⟶ M.Gamma.obj J) :=
  ((IsInstance R).fullyFaithfulι.homEquiv (X := X) (Y := M.Gamma.obj J)).symm

theorem remark_8_8_paper_toR_map {X : Instance R} {J : Instance S}
    (u : (IsInstance R).ι.obj X ⟶ M.remark_8_8_paper_nerve.obj J) :
    (IsInstance R).ι.map (M.remark_8_8_paper_toR X J u) = u :=
  (IsInstance R).fullyFaithfulι.map_preimage (X := X) (Y := M.Gamma.obj J) u

/-- Auxiliary: the general adjunction restricted along the fully faithful inclusion
`ι : R-Inst ⊆ [R̃, Set]`, an adjunction `ι ⋙ Lan_y M ⊣ Γ_M`. -/
noncomputable def remark_8_8_paper_restrAdj :
    (IsInstance R).ι ⋙ M.remark_8_8_paper_realisation ⊣ M.Gamma :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X J =>
        (M.remark_8_8_paper_adj.homEquiv ((IsInstance R).ι.obj X) J).trans
          (M.remark_8_8_paper_toR X J)
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        have : (M.remark_8_8_paper_toR X' Y).symm (f ≫ g) =
            (IsInstance R).ι.map f ≫ (M.remark_8_8_paper_toR X Y).symm g := by
          change (IsInstance R).ι.map (f ≫ g) = _
          rw [Functor.map_comp]
          rfl
        change (M.remark_8_8_paper_adj.homEquiv _ _).symm
          ((M.remark_8_8_paper_toR X' Y).symm (f ≫ g)) = _
        rw [this]
        exact M.remark_8_8_paper_adj.homEquiv_naturality_left_symm _ _
      homEquiv_naturality_right := by
        intro X Y Y' f g
        apply (IsInstance R).fullyFaithfulι.map_injective
        change (IsInstance R).ι.map (M.remark_8_8_paper_toR X Y'
            (M.remark_8_8_paper_adj.homEquiv _ _ (f ≫ g))) =
          (IsInstance R).ι.map (M.remark_8_8_paper_toR X Y
            (M.remark_8_8_paper_adj.homEquiv _ _ f) ≫ M.Gamma.map g)
        rw [Functor.map_comp, M.remark_8_8_paper_toR_map, M.remark_8_8_paper_toR_map]
        exact M.remark_8_8_paper_adj.homEquiv_naturality_right _ _ }

/-- (i) `Λ_M` is the restriction of the general realisation along `ι : R-Inst ⊆ [R̃, Set]`. -/
noncomputable def remark_8_8_paper_lambdaIso :
    (IsInstance R).ι ⋙ M.remark_8_8_paper_realisation ≅ M.Lambda :=
  Adjunction.leftAdjointUniq M.remark_8_8_paper_restrAdj M.remark_8_8_paper_lambdaAdj

/-- (i) pinned: `lambdaIso` is compatible with the Kan-extension units (34) of `Λ_M` and of the
general realisation, at the representables `y(r)`. -/
theorem remark_8_8_paper_lambdaIso_unit (r : R.Collageᵒᵖ) :
    M.remark_8_8_paper_unit.app r ≫ (M.remark_8_8_paper_lambdaIso).hom.app ((yInst R).obj r) =
      M.lambdaUnit.app r :=
  by
  have hlam : ∀ (X : Instance R) (J : Instance S),
      (M.remark_8_8_paper_lambdaAdj).homEquiv X J = lamHomEquiv M X J := by
    intro X J
    rw [remark_8_8_paper_lambdaAdj, Adjunction.mkOfHomEquiv_homEquiv]
  have hr : ∀ (X : Instance R) (J : Instance S) (h : M.remark_8_8_paper_realisation.obj
      ((IsInstance R).ι.obj X) ⟶ J),
      (M.remark_8_8_paper_adj).homEquiv ((IsInstance R).ι.obj X) J h =
        (IsInstance R).ι.map ((M.remark_8_8_paper_restrAdj).homEquiv X J h) := by
    intro X J h
    rw [remark_8_8_paper_restrAdj, Adjunction.mkOfHomEquiv_homEquiv]
    exact (M.remark_8_8_paper_toR_map _).symm
  set X : Instance R := (yInst R).obj r with hX
  have hψ : (M.remark_8_8_paper_restrAdj).homEquiv X _ ((M.remark_8_8_paper_lambdaIso).hom.app X) =
      (M.remark_8_8_paper_lambdaAdj).unit.app X := by
    rw [Adjunction.homEquiv_unit]
    exact Adjunction.unit_leftAdjointUniq_hom_app _ _ X
  have hs : (lamHomEquiv M X (M.Lambda.obj X)).symm ((M.remark_8_8_paper_lambdaAdj).unit.app X) =
      𝟙 _ := by
    rw [Equiv.symm_apply_eq, ← hlam, Adjunction.homEquiv_unit]
    simp
  have hfac := (lamIsColimit M X).fac
    (fromCocone M ((M.remark_8_8_paper_lambdaAdj).unit.app X)) (CostructuredArrow.mk (𝟙 X))
  have e : (lamIsColimit M X).desc (fromCocone M ((M.remark_8_8_paper_lambdaAdj).unit.app X)) =
      𝟙 _ := hs
  rw [e] at hfac
  have hB := M.remark_8_8_paper_homEquiv_symm_fac ((IsInstance R).ι.obj X) _
    ((M.remark_8_8_paper_adj).homEquiv ((IsInstance R).ι.obj X) _
      ((M.remark_8_8_paper_lambdaIso).hom.app X)) (CostructuredArrow.mk (𝟙 _))
  have hadj : ∀ P J, (M.remark_8_8_paper_adj).homEquiv P J = M.remark_8_8_paper_homEquiv P J := by
    intro P J
    rw [remark_8_8_paper_adj, Adjunction.mkOfHomEquiv_homEquiv]
  rw [← hadj, Equiv.symm_apply_apply, hr, hψ] at hB
  have hA : M.lambdaUnit.app r =
      yE r ((M.remark_8_8_paper_lambdaAdj).unit.app X) := by
    have hfac := (Category.comp_id ((M.lamCocone X).ι.app (CostructuredArrow.mk (𝟙 X)))).symm.trans hfac
    refine Eq.trans ?_ (hfac.trans ?_)
    · change M.lambdaUnit.app r = M.lambdaUnit.app r ≫ M.Lambda.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    · change yE _ (𝟙 _ ≫ _) = _
      rw [Category.id_comp]
      rfl
  rw [hA]
  have h0 : M.remark_8_8_paper_unit.app r ≫ M.remark_8_8_paper_lambdaIso.hom.app X =
      M.remark_8_8_paper_unit.app r ≫ M.remark_8_8_paper_realisation.map (𝟙 _) ≫
        M.remark_8_8_paper_lambdaIso.hom.app X := by
    rw [CategoryTheory.Functor.map_id]
    exact congrArg (M.remark_8_8_paper_unit.app r ≫ ·) (Category.id_comp _).symm
  refine h0.trans (hB.trans ?_)
  rfl


/-- (ii) `Γ_M` is the general nerve, corestricted to `R-Inst` (identity on objects). -/
noncomputable def remark_8_8_paper_gammaIso :
    M.Gamma ⋙ (IsInstance R).ι ≅ M.remark_8_8_paper_nerve :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- (iv) The conditions of Definition 8.3 ensure that the nerve lands in `R-Inst`. -/
theorem remark_8_8_paper_nerve_isInstance (J : Instance S) :
    IsInstance R (M.remark_8_8_paper_nerve.obj J) :=
  M.isInstance_gammaFun J

/-- (iii) Under (i), (ii), the hom-equivalence of the concrete `Λ_M ⊣ Γ_M` is that of the general
adjunction. -/
theorem remark_8_8_paper_adj_compat (X : Instance R) (J : Instance S) (g : M.Lambda.obj X ⟶ J) :
    (IsInstance R).ι.map ((M.remark_8_8_paper_lambdaAdj).homEquiv X J g) ≫
        (M.remark_8_8_paper_gammaIso).hom.app J =
      (M.remark_8_8_paper_adj).homEquiv ((IsInstance R).ι.obj X) J
        ((M.remark_8_8_paper_lambdaIso).hom.app X ≫ g) :=
  by
  have h3 : ∀ (h : M.remark_8_8_paper_realisation.obj ((IsInstance R).ι.obj X) ⟶ J),
      (M.remark_8_8_paper_adj).homEquiv ((IsInstance R).ι.obj X) J h =
        (IsInstance R).ι.map ((M.remark_8_8_paper_restrAdj).homEquiv X J h) := by
    intro h
    rw [remark_8_8_paper_restrAdj, Adjunction.mkOfHomEquiv_homEquiv]
    exact (M.remark_8_8_paper_toR_map _).symm
  have h2 : (M.remark_8_8_paper_restrAdj).homEquiv X J
      ((M.remark_8_8_paper_lambdaIso).hom.app X ≫ g) =
      (M.remark_8_8_paper_lambdaAdj).homEquiv X J g := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    congr 1
    exact Adjunction.unit_leftAdjointUniq_hom_app _ _ X
  rw [h3, h2]
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]


end Bimodule

end AlgDB
