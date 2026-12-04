import AlgDB.Paper.S2_5_coeq
import AlgDB.Paper.S2_6_bicat

/-!
# S2.5 (R6 siblings): naturality of (4) in `M`, `N` and of the Hom units in `M`

Paper `ref/paper.txt` l.289-371.  Sibling decls only; no new hypotheses.
* `coendProfFunctor`, `tensorCoendNatIso`: (4) is a natural iso of functors
  `Prof C D × Prof D E ⥤ Prof C E` between `⊙` (`tensorFunctor`) and the coend formula.
* `tensorHomLeftNatIso`, `tensorHomRightNatIso`: the unit isos are natural in `M`.
(Naturality of (6) in `F`, `G` is `coYonedaIso_natural`, `coYonedaIso'_natural` in `S2_5_coeq`.)
-/

namespace AlgDB.Paper

open CategoryTheory Opposite Limits

universe u

variable {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]

/-- The map of coend integrands induced by `a : M ⟶ M'`, `b : N ⟶ N'`. -/
def E25_diagMap {M M' : Prof.{u} C D} {N N' : Prof.{u} D E} (a : M ⟶ M') (b : N ⟶ N')
    (c : Cᵒᵖ) (e : E) :
    ((tensorDiagram M N).obj c).obj e ⟶ ((tensorDiagram M' N').obj c).obj e where
  app U := { app V := TypeCat.ofHom (Prod.map ((a.app c).app V) ((b.app U).app e))
             naturality := by
               intro V V' g; ext x
               exact Prod.ext (by
                 simp only [tensorDiagram, tensorDiagE, tensorDiagU, tensorDiagV]
                 exact ConcreteCategory.congr_hom ((a.app c).naturality g) x.1) rfl }
  naturality := by
    intro U U' h; ext V x
    refine Prod.ext rfl ?_
    simp only [tensorDiagram, tensorDiagE, tensorDiagU, tensorDiagV]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality h) e) x.2


/-- The action of `⊙` on a pair of morphisms, on representatives. -/
lemma E25_tensor_map_mk {M M' : Prof.{u} C D} {N N' : Prof.{u} D E} (a : M ⟶ M') (b : N ⟶ N')
    (c : Cᵒᵖ) (e : E) (x : (j : Dᵒᵖ) × ((cdiag M N c.unop e).obj (op j)).obj j) :
    (((tensorFunctor C D E).map (X := (M, N)) (Y := (M', N')) (a, b)).app c).app e
      (Quot.mk _ x : Quot (Types.coendRel (cdiag M N c.unop e))) =
     (Quot.mk _ ⟨x.1, ((a.app c).app x.1.unop x.2.1, (b.app x.1).app e x.2.2)⟩ :
       Quot (Types.coendRel (cdiag M' N' c.unop e))) := by
  rfl

/-- The coend formula functor `(M, N) ↦ ∫^d M(–,d) × N(d,–)`, with the evident action on morphisms. -/
noncomputable def coendProfMap {M M' : Prof.{u} C D} {N N' : Prof.{u} D E} (a : M ⟶ M') (b : N ⟶ N') :
    coendProf M N ⟶ coendProf M' N' where
  app c := { app e := chosenCoendFunctor.map (E25_diagMap a b c e)
             naturality := by
               intro e e' g; ext x
               induction x using Quot.ind with
               | _ x =>
                 change chosenCoendFunctor.map (E25_diagMap a b c e')
                     (((coendProf M N).obj c).map g (Quot.mk _ x)) =
                   ((coendProf M' N').obj c).map g
                     (chosenCoendFunctor.map (E25_diagMap a b c e) (Quot.mk _ x))
                 erw [Limits.chosenCoend.map_apply, Limits.chosenCoend.map_apply]
                 erw [Limits.chosenCoend.map_apply, Limits.chosenCoend.map_apply]
                 refine congrArg (Quot.mk _) ?_
                 refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
                 exact ConcreteCategory.congr_hom ((b.app (op x.1)).naturality g) x.2.2 }
  naturality := by
    intro c c' f; ext e x
    induction x using Quot.ind with
    | _ x =>
      change chosenCoendFunctor.map (E25_diagMap a b c' e)
          (((coendProf M N).map f).app e (Quot.mk _ x)) =
        ((coendProf M' N').map f).app e (chosenCoendFunctor.map (E25_diagMap a b c e) (Quot.mk _ x))
      erw [Limits.chosenCoend.map_apply, Limits.chosenCoend.map_apply]
      erw [Limits.chosenCoend.map_apply, Limits.chosenCoend.map_apply]
      refine congrArg (Quot.mk _) ?_
      refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f) x.1) x.2.1

/-- `coendProf` as a functor in `(M, N)`. -/
noncomputable def coendProfFunctor (C D E : Type u) [SmallCategory C] [SmallCategory D]
    [SmallCategory E] : (Prof.{u} C D) × (Prof.{u} D E) ⥤ Prof.{u} C E where
  obj p := coendProf p.1 p.2
  map f := coendProfMap f.1 f.2
  map_id _ := by
    ext c e x
    induction x using Quot.ind with
    | _ x => rfl
  map_comp _ _ := by
    ext c e x
    induction x using Quot.ind with
    | _ x => rfl

/-- **(4) is natural in `M` and `N`**: `⊙ ≅ ∫^d M × N` as functors `Prof C D × Prof D E ⥤ Prof C E`,
with components `tensorCoendIso`. -/
noncomputable def tensorCoendNatIso (C D E : Type u) [SmallCategory C] [SmallCategory D]
    [SmallCategory E] : tensorFunctor C D E ≅ coendProfFunctor C D E :=
  NatIso.ofComponents (fun p => tensorCoendIso p.1 p.2)
    (by
      intro p q f; ext c e x
      induction x using Quot.ind with
      | _ x =>
        obtain ⟨M, N⟩ := p
        obtain ⟨M', N'⟩ := q
        obtain ⟨a, b⟩ := f
        have h := E25_tensor_map_mk a b c e x
        exact (congrArg (toCoend M' N' c.unop e) h).trans rfl)

@[simp] lemma tensorCoendNatIso_hom_app (M : Prof.{u} C D) (N : Prof.{u} D E) :
    (tensorCoendNatIso C D E).hom.app (M, N) = (tensorCoendIso M N).hom := rfl

/-- Naturality of (4), componentwise form. -/
theorem tensorCoendIso_natural {M M' : Prof.{u} C D} {N N' : Prof.{u} D E} (a : M ⟶ M') (b : N ⟶ N') :
    (tensorFunctor C D E).map (X := (M, N)) (Y := (M', N')) (a, b) ≫ (tensorCoendIso M' N').hom =
      (tensorCoendIso M N).hom ≫ coendProfMap a b :=
  (tensorCoendNatIso C D E).hom.naturality (X := (M, N)) (Y := (M', N')) (a, b)

/-- `Hom ⊙ –` as an endofunctor of `Prof C D`. -/
noncomputable def homTensorLeft (C D : Type u) [SmallCategory C] [SmallCategory D] :
    Prof.{u} C D ⥤ Prof.{u} C D :=
  Functor.prod' ((Functor.const _).obj (homProf C)) (𝟭 _) ⋙ tensorFunctor C C D

/-- `– ⊙ Hom` as an endofunctor of `Prof C D`. -/
noncomputable def homTensorRight (C D : Type u) [SmallCategory C] [SmallCategory D] :
    Prof.{u} C D ⥤ Prof.{u} C D :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (homProf D)) ⋙ tensorFunctor C D D

open Bicategory in
/-- Naturality of the left unit iso `Hom ⊙ M ≅ M` in `M`. -/
theorem tensorHomLeft_natural {M M' : Prof.{u} C D} (φ : M ⟶ M') :
    (homTensorLeft C D).map φ ≫ (tensorHomLeft M').hom = (tensorHomLeft M).hom ≫ φ := by
  have hn := (profEquiv C D).unitIso.inv.naturality φ
  have key : (𝟙 (toProfCat (homProf C)) ▷ toProfCat M ≫ toProfCat (homProf C) ◁ (profEquiv C D).functor.map φ) ≫
      ((compIsoLeft (homIso C) (toProfCat M') ≪≫ (toProfCat M').leftUnitor).hom) =
      ((compIsoLeft (homIso C) (toProfCat M) ≪≫ (toProfCat M).leftUnitor).hom) ≫
        (profEquiv C D).functor.map φ := by
    change (𝟙 (toProfCat (homProf C)) ▷ toProfCat M ≫
        toProfCat (homProf C) ◁ (profEquiv C D).functor.map φ) ≫
        ((homIso C).hom ▷ toProfCat M' ≫ (λ_ (toProfCat M')).hom) =
      ((homIso C).hom ▷ toProfCat M ≫ (λ_ (toProfCat M)).hom) ≫ (profEquiv C D).functor.map φ
    rw [Bicategory.id_whiskerRight, Category.id_comp, Bicategory.whisker_exchange_assoc]
    simp
  change (profEquiv C D).inverse.map ((𝟙 (toProfCat (homProf C)) ▷ toProfCat M ≫ toProfCat (homProf C) ◁ (profEquiv C D).functor.map φ)) ≫
    ((profEquiv C D).inverse.map ((compIsoLeft (homIso C) (toProfCat M') ≪≫ (toProfCat M').leftUnitor).hom) ≫ ((profEquiv C D).unitIso.app M').inv) =
    ((profEquiv C D).inverse.map ((compIsoLeft (homIso C) (toProfCat M) ≪≫ (toProfCat M).leftUnitor).hom) ≫ ((profEquiv C D).unitIso.app M).inv) ≫ φ
  rw [Category.assoc, ← Category.assoc ((profEquiv C D).inverse.map _), ← Functor.map_comp, key,
    Functor.map_comp, Category.assoc]
  congr 1

open Bicategory in
/-- Naturality of the right unit iso `M ⊙ Hom ≅ M` in `M`. -/
theorem tensorHomRight_natural {M M' : Prof.{u} C D} (φ : M ⟶ M') :
    (homTensorRight C D).map φ ≫ (tensorHomRight M').hom = (tensorHomRight M).hom ≫ φ := by
  have hn := (profEquiv C D).unitIso.inv.naturality φ
  have key : ((profEquiv C D).functor.map φ ▷ toProfCat (homProf D) ≫ toProfCat M' ◁ 𝟙 (toProfCat (homProf D))) ≫
      ((compIsoRight (toProfCat M') (homIso D) ≪≫ (toProfCat M').rightUnitor).hom) =
      ((compIsoRight (toProfCat M) (homIso D) ≪≫ (toProfCat M).rightUnitor).hom) ≫
        (profEquiv C D).functor.map φ := by
    change ((profEquiv C D).functor.map φ ▷ toProfCat (homProf D) ≫ toProfCat M' ◁ 𝟙 (toProfCat (homProf D))) ≫
        (toProfCat M' ◁ (homIso D).hom ≫ (ρ_ (toProfCat M')).hom) =
      (toProfCat M ◁ (homIso D).hom ≫ (ρ_ (toProfCat M)).hom) ≫ (profEquiv C D).functor.map φ
    rw [Bicategory.whiskerLeft_id, Category.comp_id, ← Bicategory.whisker_exchange_assoc]
    simp
  change (profEquiv C D).inverse.map (((profEquiv C D).functor.map φ ▷ toProfCat (homProf D) ≫ toProfCat M' ◁ 𝟙 (toProfCat (homProf D)))) ≫
    ((profEquiv C D).inverse.map ((compIsoRight (toProfCat M') (homIso D) ≪≫ (toProfCat M').rightUnitor).hom) ≫ ((profEquiv C D).unitIso.app M').inv) =
    ((profEquiv C D).inverse.map ((compIsoRight (toProfCat M) (homIso D) ≪≫ (toProfCat M).rightUnitor).hom) ≫ ((profEquiv C D).unitIso.app M).inv) ≫ φ
  rw [Category.assoc, ← Category.assoc ((profEquiv C D).inverse.map _), ← Functor.map_comp, key,
    Functor.map_comp, Category.assoc]
  congr 1

/-- **Left unit natural in `M`**: `Hom ⊙ – ≅ 𝟭` as functors on `Prof C D`, components `tensorHomLeft`. -/
noncomputable def tensorHomLeftNatIso (C D : Type u) [SmallCategory C] [SmallCategory D] :
    homTensorLeft C D ≅ 𝟭 (Prof.{u} C D) :=
  NatIso.ofComponents (fun M => tensorHomLeft M) (fun φ => tensorHomLeft_natural φ)

/-- **Right unit natural in `M`**: `– ⊙ Hom ≅ 𝟭` as functors on `Prof C D`, components `tensorHomRight`. -/
noncomputable def tensorHomRightNatIso (C D : Type u) [SmallCategory C] [SmallCategory D] :
    homTensorRight C D ≅ 𝟭 (Prof.{u} C D) :=
  NatIso.ofComponents (fun M => tensorHomRight M) (fun φ => tensorHomRight_natural φ)

end AlgDB.Paper
