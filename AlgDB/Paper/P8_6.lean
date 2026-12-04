import AlgDB.Paper.S8_5
import AlgDB.Paper.R6_11b

/-!
# Proposition 8.6: `Λ_M ⊣ Γ_M`

`ref/paper.txt` lines 4166-4203:

Proposition 8.6. For any bimodule `M : R ⇸ S`, the functor `Λ_M` is left adjoint to `Γ_M`. Proof. Hom-sets agree by a coend computation: `S-Inst(Λ_M I, J) ≅ ∫_r Set(I(r), S-Inst(M(r), J)) ≅ R-Inst(I, Γ_M J)`.

Stated for weak bimodules (DB.5).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace Bimodule

variable {R S : Schema 𝒯} (M : Bimodule R S)

variable {M}

/-- Yoneda for `y : R̃ᵒᵖ ⥤ R-Inst`: `R-Inst(y(r), X) ≃ X(r)`. -/
noncomputable def yE {X : Instance R} (r : R.Collageᵒᵖ) :
    ((yInst R).obj r ⟶ X) ≃ X.obj.obj r.unop :=
  ((IsInstance R).fullyFaithfulι.homEquiv).trans coyonedaEquiv

theorem yE_naturality_left {X : Instance R} {r r' : R.Collageᵒᵖ} (h : r ⟶ r')
    (g : (yInst R).obj r' ⟶ X) : yE r ((yInst R).map h ≫ g) = X.obj.map h.unop (yE r' g) := by
  change ((yInst R).map h ≫ g).hom.app _ (𝟙 _) = X.obj.map h.unop (g.hom.app _ (𝟙 _))
  refine Eq.trans ?_ (NatTrans.naturality_apply g.hom h.unop (𝟙 (unop r')))
  change g.hom.app _ (h.unop ≫ 𝟙 _) = g.hom.app _ (𝟙 _ ≫ h.unop)
  rw [Category.comp_id, Category.id_comp]

theorem yE_comp {X Y : Instance R} (r : R.Collageᵒᵖ) (g : (yInst R).obj r ⟶ X) (f : X ⟶ Y) :
    yE r (g ≫ f) = f.hom.app _ (yE r g) := rfl

/-- The colimit cocone presenting `Λ_M I` (paper (35)). -/
noncomputable abbrev lamCocone (M : Bimodule R S) (I : Instance R) :=
  (Functor.LeftExtension.mk _ ((yInst R).pointwiseLeftKanExtensionUnit M.M)).coconeAt I

noncomputable def lamIsColimit (M : Bimodule R S) (I : Instance R) :
    IsColimit (lamCocone M I) :=
  (yInst R).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension M.M I

/-- Density of `y` at `I`: `I` is the colimit of `y(r)` over `y(r) ⟶ I`. -/
noncomputable def denseIsColimit (I : Instance R) :
    IsColimit ((Functor.LeftExtension.mk (𝟭 _) (yInst R).rightUnitor.inv).coconeAt I) :=
  haveI := yInst_isDense R; (yInst R).denseAt I

theorem dense_fac {I : Instance R}
    (c : Cocone (CostructuredArrow.proj (yInst R) I ⋙ yInst R))
    (k : CostructuredArrow (yInst R) I) : k.hom ≫ (denseIsColimit I).desc c = c.ι.app k := by
  have := (denseIsColimit I).fac c k
  exact (Eq.trans (by simp) this)

theorem dense_hom_ext {I X : Instance R} {f g : I ⟶ X}
    (h : ∀ k : CostructuredArrow (yInst R) I, k.hom ≫ f = k.hom ≫ g) : f = g :=
  (denseIsColimit I).hom_ext fun k => by
    change (𝟙 _ ≫ k.hom) ≫ f = (𝟙 _ ≫ k.hom) ≫ g
    simp [h k]

theorem lamCocone_ι_map (M : Bimodule R S) {I I' : Instance R} (f : I ⟶ I')
    (k : CostructuredArrow (yInst R) I) :
    (lamCocone M I).ι.app k ≫ M.Lambda.map f =
      (lamCocone M I').ι.app ((CostructuredArrow.map f).obj k) := by
  have := congrArg (fun g => ((yInst R).pointwiseLeftKanExtensionUnit M.M).app k.left ≫ g)
    (M.Lambda.map_comp k.hom f)
  exact (Category.assoc _ _ _).trans this.symm

variable (M) in
/-- Cocone with point `Γ_M J` induced by `φ : Λ_M I ⟶ J`. -/
noncomputable def toCocone {I : Instance R} {J : Instance S} (φ : M.Lambda.obj I ⟶ J) :
    Cocone (CostructuredArrow.proj (yInst R) I ⋙ yInst R) where
  pt := M.Gamma.obj J
  ι :=
    { app := fun k => (yE k.left).symm ((lamCocone M I).ι.app k ≫ φ)
      naturality := fun k k' a => by
        refine Eq.trans ?_ (Category.comp_id _).symm
        apply (yE k.left).injective
        refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
        refine (yE_naturality_left (X := M.Gamma.obj J) a.left _).trans ?_
        have h1 := Equiv.apply_symm_apply (yE (X := M.Gamma.obj J) k'.left)
          (show (M.Gamma.obj J).obj.obj k'.left.unop from (lamCocone M I).ι.app k' ≫ φ)
        refine (congrArg (fun x => (M.Gamma.obj J).obj.map a.left.unop x) h1).trans ?_
        exact (lamCocone M I).w_assoc a φ }

variable (M) in
/-- Cocone with point `J` induced by `ψ : I ⟶ Γ_M J`. -/
noncomputable def fromCocone {I : Instance R} {J : Instance S} (ψ : I ⟶ M.Gamma.obj J) :
    Cocone (CostructuredArrow.proj (yInst R) I ⋙ M.M) where
  pt := J
  ι :=
    { app := fun k => yE k.left (k.hom ≫ ψ)
      naturality := fun k k' a => by
        refine Eq.trans ?_ (Category.comp_id _).symm
        change _ = yE k.left (k.hom ≫ ψ)
        rw [← CostructuredArrow.w a, Category.assoc, yE_naturality_left]
        rfl }

variable (M) in
/-- The hom-set bijection `S-Inst(Λ_M I, J) ≃ R-Inst(I, Γ_M J)` of Prop 8.6. -/
noncomputable def lamHomEquiv (I : Instance R) (J : Instance S) :
    (M.Lambda.obj I ⟶ J) ≃ (I ⟶ M.Gamma.obj J) where
  toFun φ := (denseIsColimit I).desc (toCocone M φ)
  invFun ψ := (lamIsColimit M I).desc (fromCocone M ψ)
  left_inv φ := by
    apply (lamIsColimit M I).hom_ext; intro k
    refine ((lamIsColimit M I).fac _ k).trans ?_
    refine (congrArg (yE k.left) (dense_fac (toCocone M φ) k)).trans ?_
    exact Equiv.apply_symm_apply _ _
  right_inv ψ := by
    apply dense_hom_ext; intro k
    refine (dense_fac _ k).trans ?_
    apply (yE k.left).injective
    refine (Equiv.apply_symm_apply _ _).trans ?_
    exact (lamIsColimit M I).fac _ k

variable (M) in
theorem lamHomEquiv_naturality_left_symm {X' X : Instance R} {Y : Instance S}
    (f : X' ⟶ X) (g : X ⟶ M.Gamma.obj Y) :
    (lamHomEquiv M X' Y).symm (f ≫ g) = M.Lambda.map f ≫ (lamHomEquiv M X Y).symm g := by
  apply (lamIsColimit M X').hom_ext; intro k
  refine ((lamIsColimit M X').fac _ k).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_
    (congrArg (fun t => t ≫ (lamHomEquiv M X Y).symm g) (lamCocone_ι_map M f k)).symm
  refine Eq.trans ?_ ((lamIsColimit M X).fac (fromCocone M g) ((CostructuredArrow.map f).obj k)).symm
  exact congrArg (yE k.left) (Category.assoc _ _ _).symm

variable (M) in
theorem lamHomEquiv_naturality_right {X : Instance R} {Y Y' : Instance S}
    (f : M.Lambda.obj X ⟶ Y) (g : Y ⟶ Y') :
    lamHomEquiv M X Y' (f ≫ g) = lamHomEquiv M X Y f ≫ M.Gamma.map g := by
  apply dense_hom_ext; intro k
  refine (dense_fac _ k).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ M.Gamma.map g) (dense_fac _ k)).symm
  apply (yE k.left).injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (yE_comp _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun x => (M.Gamma.map g).hom.app k.left.unop x)
    (Equiv.apply_symm_apply (yE (X := M.Gamma.obj Y) k.left)
      (show (M.Gamma.obj Y).obj.obj k.left.unop from (lamCocone M X).ι.app k ≫ f))).symm
  exact (Category.assoc _ _ _).symm

variable (M)

/-- **Proposition 8.6.** `Λ_M ⊣ Γ_M`. -/
theorem lambda_adj_gamma : Nonempty (M.Lambda ⊣ M.Gamma) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv := lamHomEquiv M
      homEquiv_naturality_left_symm := fun f g => lamHomEquiv_naturality_left_symm M f g
      homEquiv_naturality_right := fun f g => lamHomEquiv_naturality_right M f g }⟩

end Bimodule

end AlgDB
