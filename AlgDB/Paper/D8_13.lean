import AlgDB.Bicat.Equipment

/-!
# Definition 8.13: the double category 𝔻ata

`ref/paper.txt` lines 4402-4530:

Paper, Def 8.13 (ref/paper.txt lines 4402-4450), paraphrased: the double category 𝔻ata has schemas as objects, schema mappings as vertical morphisms and bimodules as horizontal morphisms. A 2-cell of shape (39) is a natural transformation θ : M → Δ_G ∘ N ∘ F̃ᵒᵖ, i.e. a morphism θ ∈ _R Bimod_S(M, F N G). The composite of bimodules is M ⊙ N := Λ_N ∘ M (40), and the unit bimodule U_R is the Yoneda embedding y. Horizontal composition of 2-cells (41) composes θ with Λ_φ and then passes through the counit of Σ_G ⊣ Δ_G; vertical composition is the evident one. These data satisfy the double-category axioms of Definition 2.8, with vertical category 𝔻ata₀ = Schema and horizontal bicategory H(𝔻ata)(R, S) = _R Bimod_S.

Phase-1 encoding (no double-category structure in the library yet):
* objects, 1-cells, `⊙` (40) and `U_R`: `HData` / `HData.bicategory` with `comp_eq`, `id_eq`
  (`AlgDB/Bicat/Horizontal.lean`, all coherence proved); vertical category: `Schema 𝒯`
  (`D5_11`); 2-cells (39): `HData.DataCell F G M N := M ⟶ F N G` (`Bicat/Equipment.lean`).
* Vertical structure (the evident one), as data: restriction is a functor
  `restrictFunctor F G : R' Bimod S' ⥤ R Bimod S` (S8.12's `F Bimod G`), with identity-component
  isos `restrictIdIso`, `restrictCompIso` (along identities / composites), natural in the bottom
  bimodule; identity cells `idCell`, vertical composite `vcomp θ θ' := θ ≫ F θ' G ≫ iso`; and the
  category laws of vertical composition (stated with `HEq`, since `id ; F` and `(F;F');F''` agree
  with `F`, `F;(F';F'')` only propositionally).
* Deferred (needs a double-category structure): the horizontal composite of 2-cells (41) and the
  D2.8 axioms (interchange etc.).
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]


namespace Bimodule

variable {R S R' S' R'' S'' : Schema 𝒯}

/-- Restriction on morphisms: `F f G : F N G ⟶ F N' G` for `f : N ⟶ N'`. -/
noncomputable def restrictMap (F : SchemaMapping R R') (G : SchemaMapping S S') {N N' : Bimodule R' S'}
    (f : N ⟶ N') : restrict N F G ⟶ restrict N' F G :=
  ⟨Functor.whiskerLeft F.collage.op (Functor.whiskerRight f.φ (delta G)), by
    refine NatTrans.ext (funext fun t => ?_)
    have h := congrArg (fun η => (delta G).map (η.app t)) f.comm
    simp only [Functor.map_comp, NatTrans.comp_app, Functor.whiskerLeft_app] at h
    change (delta G).map (f.φ.app _) ≫ (𝟙 _ ≫ (delta G).map (N'.α.hom.app t) ≫ _) =
      𝟙 _ ≫ (delta G).map (N.α.hom.app t) ≫ _
    rw [← h]
    simp only [Category.id_comp, Category.assoc]⟩

/-- **S8.12 / D8.13.** Restriction `F (–) G : R' Bimod S' ⥤ R Bimod S`. -/
noncomputable def restrictFunctor (F : SchemaMapping R R') (G : SchemaMapping S S') :
    Bimodule R' S' ⥤ Bimodule R S where
  obj N := restrict N F G
  map f := restrictMap F G f
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- Restriction along identities is the identity (identity components). -/
noncomputable def restrictIdIso (N : Bimodule R S) :
    restrict N (SchemaMapping.id R) (SchemaMapping.id S) ≅ N :=
  isoMk
    (Functor.isoWhiskerRight (NatIso.op (HData.collageIdIso R)).symm (N.M ⋙ delta _) ≪≫
      Functor.isoWhiskerLeft N.M (HData.deltaIdIso S) ≪≫ N.M.rightUnitor)
    (by
      refine NatTrans.ext (funext fun t => ?_)
      apply ObjectProperty.hom_ext
      ext X x
      cases X with
      | ent c => exact PEmpty.elim (show PEmpty from
          (((N.restrict (SchemaMapping.id R) (SchemaMapping.id S)).α.hom.app t).hom.app _ x))
      | ty τ =>
        obtain ⟨t⟩ := t
        have h1 : N.M.map ((HData.collageIdIso R).inv.app (R.ιT.obj t)).op = 𝟙 _ := by
          exact N.M.map_id _
        simp [Bimodule.restrict]
        erw [h1]
        first
          | rfl
          | (simp [HData.deltaIdIso, deltaYNatIso, deltaYIso]; done)
          | (simp [HData.deltaIdIso, deltaYNatIso, deltaYIso]; rfl))

/-- Restricting twice is restricting along the composites (identity components). -/
noncomputable def restrictCompIso (P : Bimodule R'' S'') (F : SchemaMapping R R')
    (F' : SchemaMapping R' R'') (G : SchemaMapping S S') (G' : SchemaMapping S' S'') :
    restrict (restrict P F' G') F G ≅ restrict P (F.comp F') (G.comp G') :=
  isoMk
    ((Iso.refl _ : (restrict (restrict P F' G') F G).M ≅
        (F.collage ⋙ F'.collage).op ⋙ P.M ⋙ (delta G' ⋙ delta G)) ≪≫
      Functor.isoWhiskerLeft ((F.collage ⋙ F'.collage).op ⋙ P.M) (HData.deltaCompIso G G').symm ≪≫
      Functor.isoWhiskerRight (NatIso.op (HData.collageCompIso F F')) (P.M ⋙ delta (G.comp G')))
    (by
      refine NatTrans.ext (funext fun t => ?_)
      apply ObjectProperty.hom_ext
      ext X x
      cases X with
      | ent c => exact PEmpty.elim (show PEmpty from
          (((restrict (restrict P F' G') F G).α.hom.app t).hom.app (Schema.Collage.ent c) x))
      | ty τ =>
        obtain ⟨t⟩ := t
        have h2 : (delta (G.comp G')).map
            (P.M.map ((HData.collageCompIso F F').hom.app (R.ιT.obj t)).op) = 𝟙 _ := by
          have e : P.M.map ((HData.collageCompIso F F').hom.app (R.ιT.obj t)).op = 𝟙 _ :=
            P.M.map_id _
          rw [e]
          exact (delta (G.comp G')).map_id _
        simp [Bimodule.restrict]
        erw [h2]
        first
          | rfl
          | (simp [HData.deltaCompIso, deltaYNatIso, deltaYIso]; done)
          | (simp [HData.deltaCompIso, deltaYNatIso, deltaYIso]; rfl))

/-- `restrictIdIso` is natural in the bottom bimodule. -/
theorem restrictIdIso_natural {N N' : Bimodule R S} (f : N ⟶ N') :
    restrictMap (SchemaMapping.id R) (SchemaMapping.id S) f ≫ (restrictIdIso N').hom =
      (restrictIdIso N).hom ≫ f := by
  apply hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨X⟩ := X
  apply ObjectProperty.hom_ext
  ext Y y
  cases X <;> cases Y <;> simp [restrictCompIso, restrictIdIso, restrictMap, isoMk,
      HData.collageIdIso, HData.collageCompIso, HData.deltaIdIso, HData.deltaCompIso, restrict] <;>
    (repeat erw [CategoryTheory.op_id]) <;> (repeat erw [CategoryTheory.Functor.map_id]) <;>
    rfl

/-- `restrictCompIso` is natural in the bottom bimodule. -/
theorem restrictCompIso_natural {P P' : Bimodule R'' S''} (f : P ⟶ P') (F : SchemaMapping R R')
    (F' : SchemaMapping R' R'') (G : SchemaMapping S S') (G' : SchemaMapping S' S'') :
    restrictMap F G (restrictMap F' G' f) ≫ (restrictCompIso P' F F' G G').hom =
      (restrictCompIso P F F' G G').hom ≫ restrictMap (F.comp F') (G.comp G') f := by
  apply hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨X⟩ := X
  apply ObjectProperty.hom_ext
  ext Y y
  cases X <;> cases Y <;> simp [restrictCompIso, restrictIdIso, restrictMap, isoMk,
      HData.collageIdIso, HData.collageCompIso, HData.deltaIdIso, HData.deltaCompIso, restrict] <;>
    (repeat erw [CategoryTheory.op_id]) <;> (repeat erw [CategoryTheory.Functor.map_id]) <;>
    rfl


attribute [reassoc] restrictCompIso_natural

/-! ### Helpers: functoriality of `restrictMap`, coherence of the restriction isos

The coherence lemmas are restated (and locked) in `AlgDB/Double/RestrictCoh.lean`; the proofs live
here so that the vertical-composition laws below can use them. -/

theorem restrictMap_id (F : SchemaMapping R R') (G : SchemaMapping S S') (N : Bimodule R' S') :
    restrictMap F G (𝟙 N) = 𝟙 _ := (restrictFunctor F G).map_id N

@[reassoc]
theorem restrictMap_comp (F : SchemaMapping R R') (G : SchemaMapping S S')
    {N N' N'' : Bimodule R' S'} (f : N ⟶ N') (g : N' ⟶ N'') :
    restrictMap F G (f ≫ g) = restrictMap F G f ≫ restrictMap F G g :=
  (restrictFunctor F G).map_comp f g

theorem restrictCompIso_id_left_aux (N : Bimodule R' S') (F : SchemaMapping R R')
    (G : SchemaMapping S S') :
    (restrictCompIso N (SchemaMapping.id R) F (SchemaMapping.id S) G).hom =
      (restrictIdIso (restrict N F G)).hom := by
  apply hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨X⟩ := X
  apply ObjectProperty.hom_ext
  ext Y y
  cases X <;> cases Y <;> simp [restrictCompIso, restrictIdIso, restrictMap, isoMk,
      HData.collageIdIso, HData.collageCompIso, HData.deltaIdIso, HData.deltaCompIso, restrict] <;>
    (repeat erw [CategoryTheory.op_id]) <;> (repeat erw [CategoryTheory.Functor.map_id]) <;>
    rfl

theorem restrictCompIso_id_right_aux (N : Bimodule R' S') (F : SchemaMapping R R')
    (G : SchemaMapping S S') :
    (restrictCompIso N F (SchemaMapping.id R') G (SchemaMapping.id S')).hom =
      restrictMap F G (restrictIdIso N).hom := by
  apply hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨X⟩ := X
  apply ObjectProperty.hom_ext
  ext Y y
  cases X <;> cases Y <;> simp [restrictCompIso, restrictIdIso, restrictMap, isoMk,
      HData.collageIdIso, HData.collageCompIso, HData.deltaIdIso, HData.deltaCompIso, restrict] <;>
    (repeat erw [CategoryTheory.op_id]) <;> (repeat erw [CategoryTheory.Functor.map_id]) <;>
    rfl

theorem restrictCompIso_assoc_aux {R₃ S₃ : Schema 𝒯} (Q : Bimodule R₃ S₃)
    (F : SchemaMapping R R') (F' : SchemaMapping R' R'') (F'' : SchemaMapping R'' R₃)
    (G : SchemaMapping S S') (G' : SchemaMapping S' S'') (G'' : SchemaMapping S'' S₃) :
    restrictMap F G (restrictCompIso Q F' F'' G' G'').hom ≫
        (restrictCompIso Q F (F'.comp F'') G (G'.comp G'')).hom =
      (restrictCompIso (restrict Q F'' G'') F F' G G').hom ≫
        (restrictCompIso Q (F.comp F') F'' (G.comp G') G'').hom := by
  apply hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨X⟩ := X
  apply ObjectProperty.hom_ext
  ext Y y
  cases X <;> cases Y <;> simp [restrictCompIso, restrictMap, isoMk,
      HData.collageCompIso, HData.deltaCompIso, restrict] <;>
    (repeat erw [CategoryTheory.op_id]) <;> (repeat erw [CategoryTheory.Functor.map_id]) <;>
    rfl

theorem vcomp_id_left_aux {F : SchemaMapping R R'} {G : SchemaMapping S S'} {M : Bimodule R S}
    {N : Bimodule R' S'} (θ : M ⟶ restrict N F G) :
    (restrictIdIso M).inv ≫ restrictMap (SchemaMapping.id R) (SchemaMapping.id S) θ ≫
      (restrictCompIso N (SchemaMapping.id R) F (SchemaMapping.id S) G).hom = θ := by
  rw [restrictCompIso_id_left_aux]
  exact (congrArg ((restrictIdIso M).inv ≫ ·) (restrictIdIso_natural θ)).trans
    (Iso.inv_hom_id_assoc _ θ)

theorem vcomp_id_right_aux {F : SchemaMapping R R'} {G : SchemaMapping S S'} {M : Bimodule R S}
    {N : Bimodule R' S'} (θ : M ⟶ restrict N F G) :
    θ ≫ restrictMap F G (restrictIdIso N).inv ≫
      (restrictCompIso N F (SchemaMapping.id R') G (SchemaMapping.id S')).hom = θ := by
  rw [restrictCompIso_id_right_aux]
  exact (congrArg (θ ≫ ·) ((restrictMap_comp F G _ _).symm.trans
    ((congrArg (restrictMap F G) (Iso.inv_hom_id _)).trans (restrictMap_id F G _)))).trans
      (Category.comp_id θ)

theorem vcomp_assoc_aux {R₃ S₃ : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {F' : SchemaMapping R' R''} {G' : SchemaMapping S' S''}
    {F'' : SchemaMapping R'' R₃} {G'' : SchemaMapping S'' S₃}
    {M : Bimodule R S} {N : Bimodule R' S'} {P : Bimodule R'' S''} {Q : Bimodule R₃ S₃}
    (θ : M ⟶ restrict N F G) (θ' : N ⟶ restrict P F' G') (θ'' : P ⟶ restrict Q F'' G'') :
    (θ ≫ restrictMap F G θ' ≫ (restrictCompIso P F F' G G').hom) ≫
        restrictMap (F.comp F') (G.comp G') θ'' ≫
          (restrictCompIso Q (F.comp F') F'' (G.comp G') G'').hom =
      θ ≫ restrictMap F G
          (θ' ≫ restrictMap F' G' θ'' ≫ (restrictCompIso Q F' F'' G' G'').hom) ≫
        (restrictCompIso Q F (F'.comp F'') G (G'.comp G'')).hom := by
  rw [restrictMap_comp, restrictMap_comp]
  simp only [Category.assoc]
  exact congrArg (θ ≫ restrictMap F G θ' ≫ ·)
    ((restrictCompIso_natural_assoc θ'' F F' G G'
        (restrictCompIso Q (F.comp F') F'' (G.comp G') G'').hom).symm.trans
      (congrArg (restrictMap F G (restrictMap F' G' θ'') ≫ ·)
        (restrictCompIso_assoc_aux Q F F' F'' G G' G'').symm))

end Bimodule

namespace HData

variable {R S R' S' R'' S'' R''' S''' : Schema 𝒯}

/-- **Definition 8.13 (2-cells, (39)).** A 2-cell with frames `F, G`, top `M`, bottom `N` is a
bimodule morphism `M ⟶ F N G = Δ_G ∘ N ∘ F̃ᵒᵖ`. -/
theorem D8_13_cell (F : SchemaMapping R R') (G : SchemaMapping S S')
    (M : of R ⟶ of S) (N : of R' ⟶ of S') :
    DataCell F G M N = (M ⟶ (show of R ⟶ of S from Bimodule.restrict N F G)) := rfl

/-- The vertical identity 2-cell on a bimodule `M` (frames `id`, `id`). -/
noncomputable def idCell (M : Bimodule R S) :
    DataCell (SchemaMapping.id R) (SchemaMapping.id S) M M :=
  (Bimodule.restrictIdIso M).inv

/-- **Definition 8.13 (vertical composition of 2-cells).** For `θ : M ⇒ N` over `(F, G)` and
`θ' : N ⇒ P` over `(F', G')`, the composite `M ⇒ P` over `(F;F', G;G')` is
`M → F N G → F (F' P G') G ≅ (F;F') P (G;G')`. -/
noncomputable def vcomp {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {F' : SchemaMapping R' R''} {G' : SchemaMapping S' S''}
    {M : Bimodule R S} {N : Bimodule R' S'} {P : Bimodule R'' S''}
    (θ : DataCell F G M N) (θ' : DataCell F' G' N P) :
    DataCell (F.comp F') (G.comp G') M P :=
  θ ≫ Bimodule.restrictMap F G θ' ≫ (Bimodule.restrictCompIso P F F' G G').hom

/-- Vertical composition is left unital. -/
theorem vcomp_id_left {F : SchemaMapping R R'} {G : SchemaMapping S S'} {M : Bimodule R S}
    {N : Bimodule R' S'} (θ : DataCell F G M N) : HEq (vcomp (idCell M) θ) θ := by
  -- `id ; F = F` definitionally, so the `HEq` is an equation
  exact heq_of_eq (Bimodule.vcomp_id_left_aux θ)

/-- Vertical composition is right unital. -/
theorem vcomp_id_right {F : SchemaMapping R R'} {G : SchemaMapping S S'} {M : Bimodule R S}
    {N : Bimodule R' S'} (θ : DataCell F G M N) : HEq (vcomp θ (idCell N)) θ := by
  exact heq_of_eq (Bimodule.vcomp_id_right_aux θ)

/-- Vertical composition is associative. -/
theorem vcomp_assoc {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {F' : SchemaMapping R' R''} {G' : SchemaMapping S' S''}
    {F'' : SchemaMapping R'' R'''} {G'' : SchemaMapping S'' S'''}
    {M : Bimodule R S} {N : Bimodule R' S'} {P : Bimodule R'' S''} {Q : Bimodule R''' S'''}
    (θ : DataCell F G M N) (θ' : DataCell F' G' N P) (θ'' : DataCell F'' G'' P Q) :
    HEq (vcomp (vcomp θ θ') θ'') (vcomp θ (vcomp θ' θ'')) := by
  -- `(F;F');F'' = F;(F';F'')` definitionally, so the `HEq` is an equation
  exact heq_of_eq (Bimodule.vcomp_assoc_aux θ θ' θ'')

end HData

end AlgDB
