import AlgDB.Paper.D3_11_paper
import AlgDB.Paper.X3_c

/-!
# Item 3.11(c): the stand-in composite `compM` is the real `Paper.tensor`, cellwise

`ref/paper.txt` l.1906-1908.  Route (A).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

section D311c

variable {C D E C' D' E' : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  [SmallCategory C'] [SmallCategory D'] [SmallCategory E']

/-- **The natural iso** `M ⊙ M' ≅ M ⋙ Λ_{M'}` in the direction `compM ≅ Paper.tensor` (data). -/
noncomputable def compM_tensorIso (M : Paper.Prof.{u} C D) (M' : Paper.Prof.{u} D E) :
    compM M M' ≅ Paper.tensor M M' :=
  (LanCoyo.bridge M M').symm

/-- Horizontal composite of framed cells on the real tensor (the cell of `⊙` in `ℙrof₁`),
characterised on generators by `tensorHComp_mk`: `[d, x, y] ↦ [g d, α x, α' y]`. -/
noncomputable def tensorHComp
    {M : Paper.Prof.{u} C D} {M₁ : Paper.Prof.{u} C' D'}
    {M' : Paper.Prof.{u} D E} {M'₁ : Paper.Prof.{u} D' E'}
    (f : C ⥤ C') (g : D ⥤ D') (k : E ⥤ E')
    (α : M ⟶ Prof.pull f g M₁) (α' : M' ⟶ Prof.pull g k M'₁) :
    Paper.tensor M M' ⟶ Prof.pull f k (Paper.tensor M₁ M'₁) :=
  (LanCoyo.bridge M M').hom ≫ compCell f g k α α' ≫
    Prof.pullMap f k (compM_tensorIso M₁ M'₁).hom

/-- `compM_tensorIso` intertwines `compCell` with the horizontal composite on `Paper.tensor`. -/
theorem compM_tensorIso_compCell
    {M : Paper.Prof.{u} C D} {M₁ : Paper.Prof.{u} C' D'}
    {M' : Paper.Prof.{u} D E} {M'₁ : Paper.Prof.{u} D' E'}
    (f : C ⥤ C') (g : D ⥤ D') (k : E ⥤ E')
    (α : M ⟶ Prof.pull f g M₁) (α' : M' ⟶ Prof.pull g k M'₁) :
    (compM_tensorIso M M').hom ≫ tensorHComp f g k α α' =
      compCell f g k α α' ≫ Prof.pullMap f k (compM_tensorIso M₁ M'₁).hom := by
  unfold tensorHComp compM_tensorIso
  simp only [Iso.symm_hom]
  exact Iso.inv_hom_id_assoc _ _

/-- On generators: `(α ⊙ α')[d, x, y] = [g d, α x, α' y]`. -/
theorem tensorHComp_mk
    {M : Paper.Prof.{u} C D} {M₁ : Paper.Prof.{u} C' D'}
    {M' : Paper.Prof.{u} D E} {M'₁ : Paper.Prof.{u} D' E'}
    (f : C ⥤ C') (g : D ⥤ D') (k : E ⥤ E')
    (α : M ⟶ Prof.pull f g M₁) (α' : M' ⟶ Prof.pull g k M'₁)
    (c : Cᵒᵖ) (e : E) (d : D) (x : (M.obj c).obj d) (y : (M'.obj (op d)).obj e) :
    (((tensorHComp f g k α α').app c).app e).hom (Quot.mk _ ⟨op d, (x, y)⟩) =
      Quot.mk _ ⟨op (g.obj d), (((α.app c).app d).hom x, ((α'.app (op d)).app e).hom y)⟩ := by
  have hinj : Function.Injective
      (((LanCoyo.bridge M₁ M'₁).hom.app (op (f.obj c.unop))).app (k.obj e)).hom :=
    fun a b h => by
      let i := asIso (((LanCoyo.bridge M₁ M'₁).hom.app (op (f.obj c.unop))).app (k.obj e))
      have hi : ∀ a, i.inv.hom (i.hom.hom a) = a := fun a =>
        ConcreteCategory.congr_hom i.hom_inv_id a
      exact (hi a).symm.trans ((congrArg i.inv.hom h).trans (hi b))
  apply hinj
  have h1 := ConcreteCategory.congr_hom
    (congr_app (LanCoyo.leg_natI M' ((α.app c)) d x) e) y
  have h2 := ConcreteCategory.congr_hom
    (congr_app (lanLeg_lanCell (((Functor.whiskeringLeft E E' (Type u)).obj k)) g M' M'₁ α'
      (M₁.obj (op (f.obj c.unop))) d ((α.app c).app d x)) e) y
  refine (ConcreteCategory.congr_hom (congr_app (congr_app (LanCoyo.bridge M₁ M'₁).inv_hom_id
    (op (f.obj c.unop))) (k.obj e)) _).trans ?_
  change (((lanCell ((Functor.whiskeringLeft E E' (Type u)).obj k) g M' M'₁ α'
      (M₁.obj (op (f.obj c.unop)))).app e).hom
      ((((coyoneda.lan.obj M').map (α.app c)).app e).hom
        (((LanCoyo.leg M' (M.obj c) d x).app e).hom y))) = _
  exact (congrArg (((lanCell ((Functor.whiskeringLeft E E' (Type u)).obj k) g M' M'₁ α'
    (M₁.obj (op (f.obj c.unop)))).app e).hom) h1).trans h2

/-- On generators the horizontal composite is functorial: identities. -/
theorem tensorHComp_id (M : Paper.Prof.{u} C D) (M' : Paper.Prof.{u} D E) :
    tensorHComp (𝟭 C) (𝟭 D) (𝟭 E) (𝟙 M) (𝟙 M') = 𝟙 (Paper.tensor M M') := by
  apply NatTrans.ext
  funext c
  apply NatTrans.ext
  funext e
  ext x
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨j, x, y⟩ := p
    exact tensorHComp_mk (𝟭 C) (𝟭 D) (𝟭 E) (𝟙 M) (𝟙 M') c e j.unop x y

variable {C₂ D₂ E₂ : Type u} [SmallCategory C₂] [SmallCategory D₂] [SmallCategory E₂]

/-- The horizontal composite is functorial: composition (as in `CompObj`'s category). -/
theorem tensorHComp_comp
    {M : Paper.Prof.{u} C D} {M₁ : Paper.Prof.{u} C' D'} {M₂ : Paper.Prof.{u} C₂ D₂}
    {M' : Paper.Prof.{u} D E} {M'₁ : Paper.Prof.{u} D' E'} {M'₂ : Paper.Prof.{u} D₂ E₂}
    (f : C ⥤ C') (g : D ⥤ D') (k : E ⥤ E') (f' : C' ⥤ C₂) (g' : D' ⥤ D₂) (k' : E' ⥤ E₂)
    (α : M ⟶ Prof.pull f g M₁) (α' : M' ⟶ Prof.pull g k M'₁)
    (α₂ : M₁ ⟶ Prof.pull f' g' M₂) (α'₂ : M'₁ ⟶ Prof.pull g' k' M'₂) :
    tensorHComp (f ⋙ f') (g ⋙ g') (k ⋙ k')
        (α ≫ Prof.pullMap f g α₂ ≫ eqToHom (Prof.pull_comp f f' g g' _))
        (α' ≫ Prof.pullMap g k α'₂ ≫ eqToHom (Prof.pull_comp g g' k k' _)) =
      tensorHComp f g k α α' ≫ Prof.pullMap f k (tensorHComp f' g' k' α₂ α'₂) ≫
        eqToHom (Prof.pull_comp f f' k k' _) := by
  rw [eqToHom_pull_comp, eqToHom_pull_comp, eqToHom_pull_comp]
  erw [Category.comp_id, Category.comp_id, Category.comp_id]
  apply NatTrans.ext
  funext c
  apply NatTrans.ext
  funext e
  ext x
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨j, x, y⟩ := p
    refine (tensorHComp_mk (f ⋙ f') (g ⋙ g') (k ⋙ k') _ _ c e j.unop x y).trans ?_
    refine Eq.trans ?_ (congrArg
      ((((Prof.pullMap f k (tensorHComp f' g' k' α₂ α'₂)).app c).app e).hom)
      (tensorHComp_mk f g k α α' c e j.unop x y)).symm
    exact (tensorHComp_mk f' g' k' α₂ α'₂ _ (k.obj e) (g.obj j.unop) _ _).symm

end D311c

/-- `(M ⊙ M', N)` with the **real** tensor `Paper.tensor` and its horizontal composite of cells. -/
noncomputable def Comp3Obj.pairLP : Comp3Obj.{u} ⥤ CompObj.{u} where
  obj X := ⟨X.C, X.E, X.T, Paper.tensor X.M X.M', X.N, X.alg⟩
  map φ := ⟨φ.f, φ.k, φ.h, tensorHComp φ.f φ.g φ.k φ.α φ.α', φ.β⟩
  map_id X := CompHom.ext' rfl rfl rfl (heq_of_eq (tensorHComp_id X.M X.M')) HEq.rfl
  map_comp φ ψ := CompHom.ext' rfl rfl rfl
    (heq_of_eq (tensorHComp_comp φ.f φ.g φ.k ψ.f ψ.g ψ.k φ.α φ.α' ψ.α ψ.α')) HEq.rfl

/-- Objectwise comparison `(Paper.tensor M M', N) ≅ (compM M M', N)` in `ℙrof₁ ×_Cat Prof×`. -/
noncomputable def pairLPObjIso (X : Comp3Obj.{u}) :
    Comp3Obj.pairLP.obj X ≅ Comp3Obj.pairL.obj X where
  hom := ⟨𝟭 _, 𝟭 _, 𝟙 _, (compM_tensorIso X.M X.M').inv, 𝟙 _⟩
  inv := ⟨𝟭 _, 𝟭 _, 𝟙 _, (compM_tensorIso X.M X.M').hom, 𝟙 _⟩
  hom_inv_id := by
    refine CompHom.ext' rfl rfl rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · exact (compM_tensorIso X.M X.M').inv_hom_id
    · exact Category.id_comp _
  inv_hom_id := by
    refine CompHom.ext' rfl rfl rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · exact (compM_tensorIso X.M X.M').hom_inv_id
    · exact Category.id_comp _

/-- The real-tensor pair is naturally isomorphic to the stand-in pair; naturality is
`compM_tensorIso_compCell`. -/
noncomputable def pairLPIso : Comp3Obj.pairLP ≅ Comp3Obj.pairL :=
  NatIso.ofComponents pairLPObjIso (by
    intro X Y φ
    refine CompHom.ext' rfl rfl rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · change tensorHComp φ.f φ.g φ.k φ.α φ.α' ≫
          Prof.pullMap φ.f φ.k (compM_tensorIso Y.M Y.M').inv ≫
            eqToHom (Prof.pull_comp φ.f (𝟭 _) φ.k (𝟭 _) _) =
        (compM_tensorIso X.M X.M').inv ≫
          Prof.pullMap (𝟭 _) (𝟭 _) (compCell φ.f φ.g φ.k φ.α φ.α') ≫
            eqToHom (Prof.pull_comp (𝟭 _) φ.f (𝟭 _) φ.k _)
      have key : tensorHComp φ.f φ.g φ.k φ.α φ.α' =
          (compM_tensorIso X.M X.M').inv ≫ compCell φ.f φ.g φ.k φ.α φ.α' ≫
            Prof.pullMap φ.f φ.k (compM_tensorIso Y.M Y.M').hom := rfl
      have hP : Prof.pullMap φ.f φ.k (compM_tensorIso Y.M Y.M').hom ≫
          Prof.pullMap φ.f φ.k (compM_tensorIso Y.M Y.M').inv = 𝟙 _ := by
        apply NatTrans.ext; funext c; apply NatTrans.ext; funext e; ext x
        exact ConcreteCategory.congr_hom (congr_app (congr_app
          (compM_tensorIso Y.M Y.M').hom_inv_id _) _) _
      rw [key]
      simp only [Category.assoc]
      erw [eqToHom_refl, Category.comp_id, Category.comp_id]
      erw [hP, Category.comp_id]
      rfl
    · change φ.β ≫ Prof.pullMap φ.k φ.h.F (𝟙 Y.N) ≫ eqToHom (Prof.pull_comp φ.k (𝟭 _) φ.h.F (𝟭 _) _) =
        𝟙 X.N ≫ Prof.pullMap (𝟭 _) (𝟭 _) φ.β ≫ eqToHom (Prof.pull_comp (𝟭 _) φ.k (𝟭 _) φ.h.F _)
      erw [eqToHom_refl, Category.comp_id])

/-- **Associator over the real tensor** (paper l.1906-1908):
`(M ⊙ M') ⊗ N ≅ M ⊗ (M' ⊗ N)` with `⊙ = Paper.tensor`, natural in all framed cells. -/
theorem associator_paper :
    Nonempty (Comp3Obj.pairLP ⋙ CompObj.tensor ≅ Comp3Obj.pairR ⋙ CompObj.tensor) :=
  ⟨Functor.isoWhiskerRight pairLPIso CompObj.tensor ≪≫ associatorIso⟩

/-- The unit pair of `unitor` uses exactly `Paper.homProf` as the left unit. -/
theorem unitPair_obj_M (N : ProfXObj.{u}) : (unitPair.obj N).M = Paper.homProf N.C := rfl

/-- **Left unitor over the real unit** `Paper.homProf = Hom`: `Hom ⊗ N ≅ N`, natural in all
cells of `Prof×` (the unit cell of `φ.f` is the functor action on `Hom`). -/
theorem unitor_paper : Nonempty (unitPair ⋙ CompObj.tensor ≅ 𝟭 ProfXObj.{u}) := unitor

end AlgDB
