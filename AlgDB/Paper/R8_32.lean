import AlgDB.Double.DataDoubleRows
import AlgDB.Double.Prof
import AlgDB.Paper.R8_4
import AlgDB.Double.DataHPaste

/-!
# Remark 8.32: the collage correspondence `(−)~ : 𝔻ata → ℙrof` is a lax double functor
(DRAFT: statements only; every `sorry` is a proof obligation, none is data)

`ref/paper.txt` lines 5363-5380 (the remark is stated, not used or proved, in the paper).
The repo has no lax double functors, so a minimal one is defined here (Grandis-Pare style):

* `LaxDoubleData`: a functor on vertical categories, an action on proarrows, an action on cells
  (frames pushed forward by the functor), and the comparison 2-cells `Fᵖ M ⊙ Fᵖ N ⇒ Fᵖ (M ⊙ N)`
  and `U_{FA} ⇒ Fᵖ U_A`, as globular cells of the target horizontal bicategory;
* `LaxDoubleFunctor`: the laws (cells functorial, comparison natural in cells, associativity,
  left/right unit).
-/

universe w v₁ u₁ w₂ v₂ u₂ w' v₁' u₁' w₂' v₂' u₂' u

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

section Lax

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]
  {V' : Type u₁'} [Category.{v₁'} V'] {H' : Type u₂'} [Bicategory.{w₂', v₂'} H']
  [PseudoDoubleCat.{w'} V' H']

/-- The data of a lax double functor `𝔻 ⥤ 𝔼`: `obj` on vertical arrows, `mapH` on proarrows,
`mapCell` on cells, and the comparison cells `compH`, `unitH`. -/
structure LaxDoubleData (V : Type u₁) [Category.{v₁} V] (H : Type u₂) [Bicategory.{w₂, v₂} H]
    [PseudoDoubleCat.{w} V H]
    (V' : Type u₁') [Category.{v₁'} V'] (H' : Type u₂') [Bicategory.{w₂', v₂'} H']
    [PseudoDoubleCat.{w'} V' H'] where
  /-- the functor on vertical categories -/
  obj : V ⥤ V'
  /-- the action on proarrows -/
  mapH : {A B : V} → (PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B) →
    (PseudoDoubleCat.ob (obj.obj A) ⟶ PseudoDoubleCat.ob (obj.obj B))
  /-- the action on cells -/
  mapCell : {A B C D : V} → {f : A ⟶ C} → {g : B ⟶ D} →
    {M : PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B} →
    {N : PseudoDoubleCat.ob C ⟶ PseudoDoubleCat.ob D} →
    PseudoDoubleCat.Cell f g M N →
    PseudoDoubleCat.Cell (obj.map f) (obj.map g) (mapH M) (mapH N)
  /-- the comparison `F M ⊙ F N ⇒ F (M ⊙ N)` -/
  compH : {A B E : V} → (M : PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B) →
    (N : PseudoDoubleCat.ob B ⟶ PseudoDoubleCat.ob E) → (mapH M ≫ mapH N ⟶ mapH (M ≫ N))
  /-- the comparison `U_{F A} ⇒ F U_A` -/
  unitH : (A : V) → (𝟙 (PseudoDoubleCat.ob (obj.obj A)) ⟶ mapH (𝟙 (PseudoDoubleCat.ob A)))

namespace LaxDoubleData

/-- The action on globular 2-cells of the horizontal bicategory: a cell with identity frames,
pushed forward and re-framed along `F 1 = 1`. -/
def map₂ (L : LaxDoubleData V H V' H') {A B : V} {M N : PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B}
    (α : M ⟶ N) : L.mapH M ⟶ L.mapH N :=
  PseudoDoubleCat.globular (V := V') (H := H')
    (PseudoDoubleCat.reframe (L.obj.map_id A) (L.obj.map_id B)
      (L.mapCell ((PseudoDoubleCat.globular (V := V) (H := H)).symm α)))

end LaxDoubleData

/-- A lax double functor (laws for `LaxDoubleData`). -/
structure LaxDoubleFunctor (V : Type u₁) [Category.{v₁} V] (H : Type u₂)
    [Bicategory.{w₂, v₂} H] [PseudoDoubleCat.{w} V H]
    (V' : Type u₁') [Category.{v₁'} V'] (H' : Type u₂') [Bicategory.{w₂', v₂'} H']
    [PseudoDoubleCat.{w'} V' H'] extends LaxDoubleData V H V' H' where
  mapCell_vid : ∀ {A B : V} (M : PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B),
    mapCell (PseudoDoubleCat.vid M) =
      PseudoDoubleCat.reframe (obj.map_id A).symm (obj.map_id B).symm
        (PseudoDoubleCat.vid (mapH M))
  mapCell_vcomp : ∀ {A B C D E F : V} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E} {g' : D ⟶ F}
    {M : PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B}
    {N : PseudoDoubleCat.ob C ⟶ PseudoDoubleCat.ob D}
    {P : PseudoDoubleCat.ob E ⟶ PseudoDoubleCat.ob F}
    (θ : PseudoDoubleCat.Cell f g M N) (θ' : PseudoDoubleCat.Cell f' g' N P),
    mapCell (PseudoDoubleCat.vcomp θ θ') =
      PseudoDoubleCat.reframe (obj.map_comp f f').symm (obj.map_comp g g').symm
        (PseudoDoubleCat.vcomp (mapCell θ) (mapCell θ'))
  /-- `compH` is natural in cells (cells `θ : M ⇒ N`, `φ : M' ⇒ N'`). -/
  compH_natural : ∀ {A B E C D F : V} {f : A ⟶ C} {g : B ⟶ D} {h : E ⟶ F}
    {M : PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B}
    {M' : PseudoDoubleCat.ob B ⟶ PseudoDoubleCat.ob E}
    {N : PseudoDoubleCat.ob C ⟶ PseudoDoubleCat.ob D}
    {N' : PseudoDoubleCat.ob D ⟶ PseudoDoubleCat.ob F}
    (θ : PseudoDoubleCat.Cell f g M N) (φ : PseudoDoubleCat.Cell g h M' N'),
    PseudoDoubleCat.reframe (Category.comp_id _) (Category.comp_id _)
        (PseudoDoubleCat.vcomp (PseudoDoubleCat.hcomp (mapCell θ) (mapCell φ))
          ((PseudoDoubleCat.globular (V := V') (H := H')).symm (compH N N'))) =
      PseudoDoubleCat.reframe (Category.id_comp _) (Category.id_comp _)
        (PseudoDoubleCat.vcomp ((PseudoDoubleCat.globular (V := V') (H := H')).symm (compH M M'))
          (mapCell (PseudoDoubleCat.hcomp θ φ)))
  /-- `unitH` is natural in vertical arrows (`U_f` goes to `U_{F f}` up to `unitH`). -/
  unitH_natural : ∀ {A C : V} (f : A ⟶ C),
    PseudoDoubleCat.reframe (Category.comp_id _) (Category.comp_id _)
        (PseudoDoubleCat.vcomp (PseudoDoubleCat.hU (obj.map f))
          ((PseudoDoubleCat.globular (V := V') (H := H')).symm (unitH C))) =
      PseudoDoubleCat.reframe (Category.id_comp _) (Category.id_comp _)
        (PseudoDoubleCat.vcomp ((PseudoDoubleCat.globular (V := V') (H := H')).symm (unitH A))
          (mapCell (PseudoDoubleCat.hU f)))
  /-- associativity of the comparison -/
  compH_assoc : ∀ {A B E G : V} (M : PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B)
    (N : PseudoDoubleCat.ob B ⟶ PseudoDoubleCat.ob E)
    (P : PseudoDoubleCat.ob E ⟶ PseudoDoubleCat.ob G),
    (α_ (mapH M) (mapH N) (mapH P)).hom ≫ mapH M ◁ compH N P ≫ compH M (N ≫ P) =
      compH M N ▷ mapH P ≫ compH (M ≫ N) P ≫ LaxDoubleData.map₂ toLaxDoubleData (α_ M N P).hom
  /-- left unit law -/
  compH_leftUnit : ∀ {A B : V} (M : PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B),
    unitH A ▷ mapH M ≫ compH (𝟙 (PseudoDoubleCat.ob A)) M ≫
        LaxDoubleData.map₂ toLaxDoubleData (λ_ M).hom = (λ_ (mapH M)).hom
  /-- right unit law -/
  compH_rightUnit : ∀ {A B : V} (M : PseudoDoubleCat.ob A ⟶ PseudoDoubleCat.ob B),
    mapH M ◁ unitH B ≫ compH M (𝟙 (PseudoDoubleCat.ob B)) ≫
        LaxDoubleData.map₂ toLaxDoubleData (ρ_ M).hom = (ρ_ (mapH M)).hom

end Lax


end AlgDB.Double

namespace AlgDB

open CategoryTheory Bicategory Opposite Double Double.ProfDouble HData Paper

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] HData.dataDouble

/-! ### The collage correspondence `(−)~` as lax double data

Paper (`ref/paper.txt` l.5363-5380), **8.32 Remark** (unused later, summary). The collage
correspondences of Remarks 5.3, 5.12 and 8.4 assemble into a lax double functor (see [13])
`(−)~ : 𝔻ata → ℙrof`. Laxness is genuine: for bimodules `R ⇸(M) S ⇸(N) T` the canonical map
`M~ ⊙ N~ → (M ⊙ N)~` in ℙrof, from the pointwise colimit (4) `∫^{s ∈ S~} M~(r, s) × N~(s, −)`
to the T-Inst composite (40), fails to be invertible (Remark 6.9).

Symbol map: `R~ = Schema.Collage`, `F~ = SchemaMapping.collage`, `M~ = (ProfBimodule.ofBimodule M).P`
(Remark 8.4), `⊙` in ℙrof is `Paper.tensor`, `⊙` in 𝔻ata is `Bimodule.comp`, the cell `θ~` is
`ofBimodule.map θ` (its components are `(θ_e, θ_t)`, `thetaE`/`thetaT`).
Decls: `E8_32_data` (the data), `R8_32_lax` (it is a lax double functor), `R8_32_not_strong`
(the comparison is not invertible in general). -/

/-- The underlying profunctor `M~ : R~ ⇸ S~` of a bimodule (Remark 8.4). -/
noncomputable def E8_32_mapH {R S : Schema 𝒯} (M : Bimodule R S) :
    Prof.{u} R.Collage S.Collage :=
  (ProfBimodule.ofBimodule.obj M).P

/-- Elements of `(M⊙N)~(r, t)` from `m ∈ M~(r, s)`, `n ∈ N~(s, t)`: transpose `m` along Yoneda,
apply `Λ_N`, and feed `n` through the unit `N ≅ Λ_N ∘ y`. -/
noncomputable def E8_32_compMk {R S T : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T)
    (r : R.Collage) (t : T.Collage) (s : S.Collage)
    (m : ((E8_32_mapH M).obj (op r)).obj s) (n : ((E8_32_mapH N).obj (op s)).obj t) :
    ((E8_32_mapH (M.comp N)).obj (op r)).obj t :=
  let y : (yInst S).obj (op s) ⟶ M.M.obj (op r) :=
    ObjectProperty.homMk (coyonedaEquiv.symm m)
  ((N.Lambda.map y).hom.app t) (((N.lambdaUnit.app (op s)).hom.app t) n)


/-- Transposition of an element along `Λ`-free Yoneda: naturality in the source. -/
theorem E8_32_y_map {R S : Schema 𝒯} (M : Bimodule R S) (r : R.Collage) {s s' : S.Collage}
    (g : s ⟶ s') (m : ((E8_32_mapH M).obj (op r)).obj s) :
    (ObjectProperty.homMk (coyonedaEquiv.symm (((E8_32_mapH M).obj (op r)).map g m)) :
        (yInst S).obj (op s') ⟶ M.M.obj (op r)) =
      (yInst S).map g.op ≫
        (ObjectProperty.homMk (coyonedaEquiv.symm m) : (yInst S).obj (op s) ⟶ M.M.obj (op r)) := by
  apply ObjectProperty.hom_ext
  change coyonedaEquiv.symm (((E8_32_mapH M).obj (op r)).map g m) =
    coyoneda.map g.op ≫ coyonedaEquiv.symm m
  exact coyonedaEquiv_symm_map g m

/-- Transposition of an element of a presheaf is compatible with postcomposition. -/
theorem E8_32_coyo_symm_comp {S : Schema 𝒯} {F G : S.Collage ⥤ Type u} (β : F ⟶ G) {d : S.Collage} (x : F.obj d) :
    coyonedaEquiv.symm (β.app d x) = coyonedaEquiv.symm x ≫ β := by
  apply coyonedaEquiv.injective
  rw [Equiv.apply_symm_apply, coyonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Transposition is natural in the target (the `R`-variable). -/
theorem E8_32_y_nat {R S : Schema 𝒯} (M : Bimodule R S) {c c' : R.Collage} (f : c ⟶ c')
    (d : S.Collage) (m : ((E8_32_mapH M).obj (op c')).obj d) :
    (ObjectProperty.homMk (coyonedaEquiv.symm (((E8_32_mapH M).map f.op).app d m)) :
        (yInst S).obj (op d) ⟶ M.M.obj (op c)) =
      (ObjectProperty.homMk (coyonedaEquiv.symm m) : (yInst S).obj (op d) ⟶ M.M.obj (op c')) ≫
        M.M.map f.op := by
  apply ObjectProperty.hom_ext
  exact E8_32_coyo_symm_comp (M.M.map f.op).hom m

/-- Dinaturality of the transposed composite in the middle variable (`Λ_N` and the unit). -/
theorem E8_32_dinat {R S T : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T) (r : R.Collage)
    (t : T.Collage) {s s' : S.Collage} (g : s ⟶ s') (m : ((E8_32_mapH M).obj (op r)).obj s)
    (n : ((E8_32_mapH N).obj (op s')).obj t) :
    E8_32_compMk M N r t s' (((E8_32_mapH M).obj (op r)).map g m) n =
      E8_32_compMk M N r t s m (((E8_32_mapH N).map g.op).app t n) := by
  simp only [E8_32_compMk]
  rw [E8_32_y_map, Functor.map_comp]
  have hn := congrArg (fun k => k.hom.app t n) (N.lambdaUnit.naturality g.op)
  exact congrArg (fun z => (N.Lambda.map (ObjectProperty.homMk (coyonedaEquiv.symm m) :
    (yInst S).obj (op s) ⟶ M.M.obj (op r))).hom.app t z) hn.symm

/-- Naturality of the transposed composite in the left variable (`R`). -/
theorem E8_32_nl {R S T : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T) {c c' : R.Collage}
    (f : c ⟶ c') (e : T.Collage) (d : S.Collage) (m : ((E8_32_mapH M).obj (op c')).obj d)
    (n : ((E8_32_mapH N).obj (op d)).obj e) :
    E8_32_compMk M N c e d (((E8_32_mapH M).map f.op).app d m) n =
      ((E8_32_mapH (M.comp N)).map f.op).app e (E8_32_compMk M N c' e d m n) := by
  simp only [E8_32_compMk]
  rw [E8_32_y_nat M f d m, Functor.map_comp]
  rfl

/-- Naturality of the transposed composite in the right variable (`T`). -/
theorem E8_32_nr {R S T : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T) (c : R.Collage)
    {e e' : T.Collage} (k : e ⟶ e') (d : S.Collage) (m : ((E8_32_mapH M).obj (op c)).obj d)
    (n : ((E8_32_mapH N).obj (op d)).obj e) :
    E8_32_compMk M N c e' d m (((E8_32_mapH N).obj (op d)).map k n) =
      ((E8_32_mapH (M.comp N)).obj (op c)).map k (E8_32_compMk M N c e d m n) := by
  simp only [E8_32_compMk]
  exact (congrArg (fun z => (N.Lambda.map (ObjectProperty.homMk (coyonedaEquiv.symm m) :
      (yInst S).obj (op d) ⟶ M.M.obj (op c))).hom.app e' z)
      (NatTrans.naturality_apply (N.lambdaUnit.app (op d)).hom k n)).trans
    (NatTrans.naturality_apply (N.Lambda.map (ObjectProperty.homMk (coyonedaEquiv.symm m) :
      (yInst S).obj (op d) ⟶ M.M.obj (op c))).hom k _)

/-- The comparison `M~ ⊙ N~ ⇒ (M ⊙ N)~` in ℙrof: the unique transformation out of the coend
with `tmk m n ↦ E8_32_compMk m n` (dinaturality and naturality hold by the Kan-extension
properties of `Λ_N`). -/
noncomputable def E8_32_compH {R S T : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T) :
    tensor (E8_32_mapH M) (E8_32_mapH N) ⟶ E8_32_mapH (M.comp N) :=
  tdesc (fun r t s m n => E8_32_compMk M N r t s m n)
    (fun r t _ _ g m n => E8_32_dinat M N r t g m n)
    (fun f e d m n => E8_32_nl M N f e d m n)
    (fun r {_ _} k d m n => E8_32_nr M N r k d m n)

/-- The collage correspondence as lax double data `𝔻ata ⥤ ℙrof`: `R ↦ R~` and `F ↦ F~`
(Remark 5.12), `M ↦ M~` (Remark 8.4), `θ ↦ θ~` on cells (components `(θ_e, θ_t)`, Remark 5.3 /
Section 8.30), and the comparison cells `E8_32_compH` and the unit comparison `y ⇒ ι ∘ y`. -/
noncomputable def E8_32_data :
    LaxDoubleData (Schema 𝒯) (HData 𝒯) Cat.{u, u} ProfH.{u} where
  obj :=
    { obj := fun R => Cat.of R.Collage
      map := fun F => F.collage.toCatHom
      map_id := fun R => by
        change (SchemaMapping.id R).collage.toCatHom = 𝟙 _
        rw [SchemaMapping.collage_id]; rfl
      map_comp := fun F G => by
        change (F.comp G).collage.toCatHom = F.collage.toCatHom ≫ G.collage.toCatHom
        rw [SchemaMapping.collage_comp]; rfl }
  mapH := fun M => E8_32_mapH M
  mapCell := fun θ => (ProfBimodule.ofBimodule.map θ).φ
  compH := fun M N => E8_32_compH M N
  unitH := fun R => 𝟙 _


/-! ### Helpers for `R8_32_lax` -/

open PseudoDoubleCat in
/-- Components of a reframed ℙrof cell: transport along `eqToHom`s of the frames. -/
theorem E8_32_reframe_app {A B C D : Cat.{u, u}} {f f' : A ⟶ C} {g g' : B ⟶ D}
    {M : Prof.{u} A B} {N : Prof.{u} C D} (hf : f = f') (hg : g = g') (θ : PCell f g M N)
    (c : A) (d : B) (x : (M.obj (op c)).obj d) :
    (((reframe (V := Cat.{u, u}) (H := ProfH.{u}) hf hg θ : PCell f' g' M N).app (op c)).app d x) =
      cast (by rw [hf, hg]) ((θ.app (op c)).app d x) := by
  subst hf hg
  rfl

theorem E8_32_mapCell_app {R S R' S' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
    {M : Bimodule R S} {N : Bimodule R' S'} (θ : DataCell F G M N) (c : R.Collage) (d : S.Collage)
    (x : ((E8_32_mapH M).obj (op c)).obj d) :
    ((E8_32_data.mapCell (V := Schema 𝒯) (H := HData 𝒯) (f := F) (g := G) θ).app (op c)).app d x =
      (θ.φ.app (op c)).hom.app d x := rfl

open PseudoDoubleCat in
theorem E8_32_vid {R S : Schema 𝒯} (M : Bimodule R S) :
    reframe (V := Cat.{u, u}) (H := ProfH.{u}) (E8_32_data.obj.map_id R) (E8_32_data.obj.map_id S)
      (E8_32_data.mapCell (vid (V := Schema 𝒯) (H := HData 𝒯) (M : HData.of R ⟶ HData.of S))) =
      PseudoDoubleCat.vid (V := Cat.{u, u}) (H := ProfH.{u}) (E8_32_data.mapH M) := by
  refine NatTrans.ext (funext fun c => NatTrans.ext (funext fun d => ?_))
  induction c using Opposite.rec with | op c => ?_
  apply ConcreteCategory.hom_ext; intro x
  refine (E8_32_reframe_app _ _ _ c d x).trans ?_
  cases c <;> cases d <;>
  · refine eq_of_heq ((cast_heq _ _).trans (heq_of_eq ?_))
    change ((Bimodule.restrictIdIso M).inv.φ.app (op _)).hom.app _ x = x
    simp [Bimodule.restrictIdIso, Bimodule.isoMk, HData.collageIdIso, HData.deltaIdIso,
        Bimodule.restrict] <;> (repeat erw [CategoryTheory.op_id]) <;>
      (repeat erw [CategoryTheory.Functor.map_id]) <;> rfl

theorem E8_32_rci_heq {A C E B D F : Schema 𝒯} (P : Bimodule E F) (f : SchemaMapping A C)
    (f' : SchemaMapping C E) (g : SchemaMapping B D) (g' : SchemaMapping D F) (c : A.Collage)
    (d : B.Collage) (y : (((Bimodule.restrict (Bimodule.restrict P f' g') f g).M.obj (op c)).obj.obj d)) :
    HEq (((Bimodule.restrictCompIso P f f' g g').hom.φ.app (op c)).hom.app d y) y := by
  cases c <;> cases d <;>
  · apply heq_of_eq
    simp [Bimodule.restrictCompIso, Bimodule.isoMk, HData.collageCompIso, HData.deltaCompIso,
        Bimodule.restrict] <;> (repeat erw [CategoryTheory.op_id]) <;>
      (repeat erw [CategoryTheory.Functor.map_id]) <;> rfl

open PseudoDoubleCat in
theorem E8_32_vcomp {A B C D E F : Schema 𝒯} {f : A ⟶ C} {g : B ⟶ D} {f' : C ⟶ E}
    {g' : D ⟶ F} {M : Bimodule A B} {N : Bimodule C D} {P : Bimodule E F}
    (θ : Cell (V := Schema 𝒯) (H := HData 𝒯) f g (M : HData.of A ⟶ HData.of B)
      (N : HData.of C ⟶ HData.of D))
    (θ' : Cell (V := Schema 𝒯) (H := HData 𝒯) f' g' (N : HData.of C ⟶ HData.of D)
      (P : HData.of E ⟶ HData.of F)) :
    reframe (V := Cat.{u, u}) (H := ProfH.{u}) (E8_32_data.obj.map_comp f f')
        (E8_32_data.obj.map_comp g g') (E8_32_data.mapCell (PseudoDoubleCat.vcomp θ θ')) =
      PseudoDoubleCat.vcomp (V := Cat.{u, u}) (H := ProfH.{u}) (E8_32_data.mapCell θ)
        (E8_32_data.mapCell θ') := by
  refine NatTrans.ext (funext fun c => NatTrans.ext (funext fun d => ?_))
  induction c using Opposite.rec with | op c => ?_
  apply ConcreteCategory.hom_ext; intro x
  refine (E8_32_reframe_app _ _ _ c d x).trans ?_
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  change HEq (((Bimodule.restrictCompIso P f f' g g').hom.φ.app (op c)).hom.app d
    (((show N ⟶ Bimodule.restrict P f' g' from θ').φ.app (op (f.collage.obj c))).hom.app
      (g.collage.obj d) (((show M ⟶ Bimodule.restrict N f g from θ).φ.app (op c)).hom.app d x))) _
  exact E8_32_rci_heq P f f' g g' c d _

theorem E8_32_rii_heq {R S : Schema 𝒯} (N : Bimodule R S) (c : R.Collage) (d : S.Collage)
    (y : ((N.M.obj (op c)).obj.obj d)) :
    HEq (((Bimodule.restrictIdIso N).inv.φ.app (op c)).hom.app d y) y := by
  cases c <;> cases d <;>
  · apply heq_of_eq
    simp [Bimodule.restrictIdIso, Bimodule.isoMk, HData.collageIdIso, HData.deltaIdIso,
        Bimodule.restrict] <;> (repeat erw [CategoryTheory.op_id]) <;>
      (repeat erw [CategoryTheory.Functor.map_id]) <;> rfl

open PseudoDoubleCat in
/-- `map₂` of the collage functor acts componentwise. -/
theorem E8_32_map₂_app {R S : Schema 𝒯} {M N : Bimodule R S}
    (α : (M : HData.of R ⟶ HData.of S) ⟶ N) (c : R.Collage) (d : S.Collage)
    (x : ((E8_32_mapH M).obj (op c)).obj d) :
    ((LaxDoubleData.map₂ E8_32_data α).app (op c)).app d x = (α.φ.app (op c)).hom.app d x := by
  apply eq_of_heq
  refine HEq.trans (heq_of_eq (E8_32_reframe_app (E8_32_data.obj.map_id R)
    (E8_32_data.obj.map_id S) (E8_32_data.mapCell ((globular (V := Schema 𝒯)
      (H := HData 𝒯)).symm α)) c d x)) ?_
  refine (cast_heq _ _).trans ?_
  change HEq (((Bimodule.restrictIdIso N).inv.φ.app (op c)).hom.app d
    ((α.φ.app (op c)).hom.app d x)) _
  exact E8_32_rii_heq N c d _

theorem E8_32_coyo_unit {R : Schema 𝒯} {c d : R.Collage} (h : c ⟶ d) :
    (ObjectProperty.homMk (coyonedaEquiv.symm (show ((yInst R).obj (op c)).obj.obj d from h)) :
        (yInst R).obj (op d) ⟶ (yInst R).obj (op c)) = (yInst R).map h.op := by
  apply ObjectProperty.hom_ext
  change coyonedaEquiv.symm h = coyoneda.map h.op
  apply coyonedaEquiv.injective
  simp [coyonedaEquiv]

theorem E8_32_comp_apply {C D : Type u} [SmallCategory C] [SmallCategory D]
    {X Y Z : Prof.{u} C D} (a : X ⟶ Y) (b : Y ⟶ Z) (c : C) (d : D)
    (x : (X.obj (op c)).obj d) :
    ((a ≫ b).app (op c)).app d x = (b.app (op c)).app d ((a.app (op c)).app d x) := rfl

/-- The element form of `compH_assoc`: the two composites agree after `Λ_{N⊙P} ≅ Λ_N ⋙ Λ_P`. -/
theorem E8_32_assoc_elem {R S T U : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T)
    (P : Bimodule T U) (c : R.Collage) (f : U.Collage) (d : S.Collage) (e : T.Collage)
    (m : ((E8_32_mapH M).obj (op c)).obj d) (n : ((E8_32_mapH N).obj (op d)).obj e)
    (p : ((E8_32_mapH P).obj (op e)).obj f) :
    E8_32_compMk M (N.comp P) c f d m (E8_32_compMk N P d f e n p) =
      ((Bimodule.lambdaCompIso N P).inv.app (M.M.obj (op c))).hom.app f
        (E8_32_compMk (M.comp N) P c f e (E8_32_compMk M N c e d m n) p) := by
  have hinv : ∀ w, (((Bimodule.lambdaCompIso N P).inv.app (M.M.obj (op c))).hom.app f)
      ((((Bimodule.lambdaCompIso N P).hom.app (M.M.obj (op c))).hom.app f) w) = w := fun w =>
    congrArg (fun k => k.hom.app f w) ((Bimodule.lambdaCompIso N P).hom_inv_id_app (M.M.obj (op c)))
  refine (hinv _).symm.trans (congrArg _ ?_)
  let ym : (yInst S).obj (op d) ⟶ M.M.obj (op c) := ObjectProperty.homMk (coyonedaEquiv.symm m)
  let yn : (yInst T).obj (op e) ⟶ N.M.obj (op d) := ObjectProperty.homMk (coyonedaEquiv.symm n)
  have key : (ObjectProperty.homMk (coyonedaEquiv.symm (E8_32_compMk M N c e d m n)) :
      (yInst T).obj (op e) ⟶ (M.comp N).M.obj (op c)) =
      yn ≫ N.lambdaUnit.app (op d) ≫ N.Lambda.map ym := by
    apply ObjectProperty.hom_ext
    exact E8_32_coyo_symm_comp ((N.lambdaUnit.app (op d) ≫ N.Lambda.map ym).hom) n
  have h2 : (N.comp P).lambdaUnit.app (op d) ≫ (N.comp P).Lambda.map ym ≫
      (Bimodule.lambdaCompIso N P).hom.app (M.M.obj (op c)) =
      P.Lambda.map (N.lambdaUnit.app (op d)) ≫ P.Lambda.map (N.Lambda.map ym) := by
    rw [(Bimodule.lambdaCompIso N P).hom.naturality ym, ← Category.assoc,
      Bimodule.lambdaUnit_lambdaCompIso_hom_app]
    rfl
  change (((N.comp P).lambdaUnit.app (op d) ≫ (N.comp P).Lambda.map ym ≫
      (Bimodule.lambdaCompIso N P).hom.app (M.M.obj (op c))).hom.app f
      (E8_32_compMk N P d f e n p)) =
    ((P.lambdaUnit.app (op e) ≫ P.Lambda.map
      (ObjectProperty.homMk (coyonedaEquiv.symm (E8_32_compMk M N c e d m n)))).hom.app f p)
  have h3 : P.lambdaUnit.app (op e) ≫ P.Lambda.map (yn ≫ N.lambdaUnit.app (op d) ≫ N.Lambda.map ym) =
      (P.lambdaUnit.app (op e) ≫ P.Lambda.map yn) ≫
        (P.Lambda.map (N.lambdaUnit.app (op d)) ≫ P.Lambda.map (N.Lambda.map ym)) := by
    rw [P.Lambda.map_comp, P.Lambda.map_comp]
    simp only [Category.assoc]
  rw [h2, key]
  exact (congrArg (fun k => k.hom.app f p) h3).symm

/-- Yoneda: `y(Gd) → Λ_Ĝ(y d) → X` (unit then transpose of `k`) is the representable map at the
element `k(id_d)`. -/
theorem E8_32_yoneda {S S' : Schema 𝒯} (G : SchemaMapping S S') (d : S.Collage) (X : Instance S')
    (k : (yInst S).obj (op d) ⟶ (delta G).obj X) :
    G.companion.lambdaUnit.app (op d) ≫ ((hatAdj G).homEquiv _ _).symm k =
      (ObjectProperty.homMk (coyonedaEquiv.symm (Bimodule.yE (op d) k)) :
        (yInst S').obj (op (G.collage.obj d)) ⟶ X) := by
  haveI := G.companion.isIso_lambdaUnit
  have key : ∀ k' : (yInst S').obj (op (G.collage.obj d)) ⟶ X,
      Bimodule.yE (op d) ((hatAdj G).unit.app ((yInst S).obj (op d)) ≫
        (delta G).map ((asIso G.companion.lambdaUnit).inv.app (op d)) ≫ (delta G).map k') =
        coyonedaEquiv k'.hom := by
    intro k'
    have h0 := yE_hatAdj_unit_dh G d
    rw [← Category.assoc]
    exact congrArg (fun z => (k'.hom.app (G.collage.obj d)) z) h0
  have hk : k = (hatAdj G).unit.app ((yInst S).obj (op d)) ≫
      (delta G).map ((asIso G.companion.lambdaUnit).inv.app (op d)) ≫
      (delta G).map (G.companion.lambdaUnit.app (op d) ≫ ((hatAdj G).homEquiv _ _).symm k) := by
    rw [← Functor.map_comp, ← Category.assoc]
    erw [(asIso G.companion.lambdaUnit).inv_hom_id_app (op d), Category.id_comp,
      ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  apply ObjectProperty.hom_ext
  apply coyonedaEquiv.injective
  refine Eq.trans ?_ (coyonedaEquiv.apply_symm_apply _).symm
  conv_rhs => rw [hk]
  exact (key _).symm

/-- The element form of `compH_natural`, via the pasting form (41) of the horizontal composite. -/
theorem E8_32_nat_elem {R S T R' S' T' : Schema 𝒯} {F : SchemaMapping R R'}
    {G : SchemaMapping S S'} {H : SchemaMapping T T'} {M : of R ⟶ of S} {M' : of S ⟶ of T}
    {N : of R' ⟶ of S'} {N' : of S' ⟶ of T'} (θ : DataCell F G M N) (φ : DataCell G H M' N')
    (c : R.Collage) (e : T.Collage) (d : S.Collage) (m : ((E8_32_mapH M).obj (op c)).obj d)
    (n : ((E8_32_mapH M').obj (op d)).obj e) :
    E8_32_compMk N N' (F.collage.obj c) (H.collage.obj e) (G.collage.obj d)
        ((θ.φ.app (op c)).hom.app d m) ((φ.φ.app (op d)).hom.app e n) =
      ((HData.hcomp θ φ).φ.app (op c)).hom.app e (E8_32_compMk M M' c e d m n) := by
  rw [hcomp_eq_pasteHat]
  let ym : (yInst S).obj (op d) ⟶ M.M.obj (op c) := ObjectProperty.homMk (coyonedaEquiv.symm m)
  let k : (yInst S).obj (op d) ⟶ (delta G).obj (N.M.obj (op (F.collage.obj c))) :=
    ym ≫ θ.φ.app (op c)
  have hY := E8_32_yoneda G d (N.M.obj (op (F.collage.obj c))) k
  have hyE : Bimodule.yE (op d) k = (θ.φ.app (op c)).hom.app d m :=
    congrArg (fun z => (θ.φ.app (op c)).hom.app d z) (coyonedaEquiv.apply_symm_apply m)
  have hmor : M'.lambdaUnit.app (op d) ≫ M'.Lambda.map ym ≫ (pasteCell θ φ).app (op c) =
      φ.φ.app (op d) ≫ (delta H).map (N'.lambdaUnit.app (op (G.collage.obj d)) ≫
        N'.Lambda.map (ObjectProperty.homMk
          (coyonedaEquiv.symm ((θ.φ.app (op c)).hom.app d m)))) := by
    rw [← hyE]
    erw [← hY]
    change M'.lambdaUnit.app (op d) ≫ M'.Lambda.map ym ≫ (M'.Lambda.map (θ.φ.app (op c)) ≫
      (lambdaPhi φ).app ((delta G).obj (N.M.obj (op (F.collage.obj c)))) ≫
      (delta H).map (N'.Lambda.map ((hatAdj G).counit.app (N.M.obj (op (F.collage.obj c)))))) = _
    erw [← (Bimodule.Lambda M').map_comp_assoc ym (θ.φ.app (op c)),
      (lambdaPhi φ).naturality_assoc (ym ≫ θ.φ.app (op c))]
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [lambdaPhi_unit, Adjunction.homEquiv_counit]
    refine (Category.assoc _ _ _).trans (congrArg (φ.φ.app (op d) ≫ ·) ?_)
    refine (congrArg (_ ≫ ·) ((delta H).map_comp _ _).symm).trans ?_
    refine ((delta H).map_comp _ _).symm.trans (congrArg (delta H).map ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (congrArg (_ ≫ ·) ((Bimodule.Lambda N').map_comp _ _).symm).trans ?_
    exact ((Bimodule.Lambda N').map_comp _ _).symm
  exact (congrArg (fun z => z.hom.app e n) hmor).symm

/-- **Remark 8.32, part 1.** `(−)~ : 𝔻ata → ℙrof` underlies a lax double functor. -/
theorem R8_32_lax :
    ∃ L : LaxDoubleFunctor (Schema 𝒯) (HData 𝒯) Cat.{u, u} ProfH.{u},
      L.toLaxDoubleData = E8_32_data := by
  refine ⟨{ toLaxDoubleData := E8_32_data
            mapCell_vid := fun M => (PseudoDoubleCat.reframe_eq_iff _ _ _ _).1 (E8_32_vid M)
            mapCell_vcomp := fun θ θ' =>
              (PseudoDoubleCat.reframe_eq_iff _ _ _ _).1 (E8_32_vcomp θ θ')
            compH_natural := ?_
            unitH_natural := ?_
            compH_assoc := ?_
            compH_leftUnit := ?_
            compH_rightUnit := ?_ }, rfl⟩
  · intro A B E C D F f g h M M' N N' θ φ
    refine NatTrans.ext (funext fun c => NatTrans.ext (funext fun e => ?_))
    induction c using Opposite.rec with | op c => ?_
    apply ConcreteCategory.hom_ext; intro x
    refine (E8_32_reframe_app _ _ _ c e x).trans (Eq.trans ?_ (E8_32_reframe_app _ _ _ c e x).symm)
    refine eq_of_heq ((cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm))
    obtain ⟨d, m, n, rfl⟩ := tmk_surj _ _ c e x
    change ((E8_32_compH N N').app (op (SchemaMapping.collage f |>.obj c))).app
        (SchemaMapping.collage h |>.obj e) (((phcomp (E8_32_data.mapCell θ)
          (E8_32_data.mapCell φ)).app (op c)).app e (tmk _ _ c e d m n)) ≍
      ((HData.hcomp θ φ).φ.app (op c)).hom.app e (E8_32_compMk M M' c e d m n)
    erw [phcomp_tmk]
    exact heq_of_eq (E8_32_nat_elem θ φ c e d m n)
  · intro A C f
    refine NatTrans.ext (funext fun c => NatTrans.ext (funext fun d => ?_))
    induction c using Opposite.rec with | op c => ?_
    apply ConcreteCategory.hom_ext; intro x
    refine (E8_32_reframe_app _ _ _ c d x).trans (Eq.trans ?_ (E8_32_reframe_app _ _ _ c d x).symm)
    refine eq_of_heq ((cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm))
    change HEq ((f : SchemaMapping A C).collage.map (show (c : A.Collage) ⟶ d from x))
      (((HData.hU (f : SchemaMapping A C)).φ.app (op c)).hom.app d x)
    exact heq_of_eq (HData.hU_apply_dh (f : SchemaMapping A C) (show (c : A.Collage) ⟶ d from x)).symm
  · intro A B E G M N P
    refine tensor_hom_ext fun c f e x p => ?_
    obtain ⟨d, m, n, rfl⟩ := tmk_surj _ _ c e x
    have h1 := profAssoc_hom_tmk (E8_32_mapH M) (E8_32_mapH N) (E8_32_mapH P) c f d e m n p
    change ((E8_32_compH M (N ≫ P)).app (op c)).app f (((wl (E8_32_mapH M) (E8_32_compH N P)).app
        (op c)).app f (((profAssoc (E8_32_mapH M) (E8_32_mapH N) (E8_32_mapH P)).hom.app
          (op c)).app f (tmk (tensor (E8_32_mapH M) (E8_32_mapH N)) (E8_32_mapH P) c f e
            (tmk (E8_32_mapH M) (E8_32_mapH N) c e d m n) p))) =
      ((LaxDoubleData.map₂ E8_32_data (α_ M N P).hom).app (op c)).app f
        (E8_32_compMk (M ≫ N) P c f e (E8_32_compMk M N c e d m n) p)
    rw [h1]
    refine Eq.trans ?_ (E8_32_map₂_app _ c f _).symm
    erw [Bimodule.associator_hom_φ_app]
    exact E8_32_assoc_elem M N P c f d e m n p
  · intro A B M
    erw [show E8_32_data.unitH A = 𝟙 _ from rfl, Bicategory.id_whiskerRight, Category.id_comp]
    refine tensor_hom_ext fun c e d h m => ?_
    erw [profLeftUnitor_hom_tmk]
    change ((LaxDoubleData.map₂ E8_32_data (λ_ (M : HData.of A ⟶ HData.of B)).hom).app (op c)).app e
      (E8_32_compMk (Bimodule.unit A) M c e d h m) = _
    refine (E8_32_map₂_app _ c e _).trans ?_
    change ((M.lambdaUnit.app (op d) ≫ M.Lambda.map (ObjectProperty.homMk (coyonedaEquiv.symm h)) ≫
      (λ_ M).hom.φ.app (op c)).hom.app e m) = _
    erw [E8_32_coyo_unit (show (c : A.Collage) ⟶ d from h), ← Category.assoc,
      ← M.lambdaUnit.naturality (show (c : A.Collage) ⟶ d from h).op, Category.assoc,
      lambdaUnit_leftUnitor_app, Category.comp_id]
    rfl
  · intro A B M
    erw [show E8_32_data.unitH B = 𝟙 _ from rfl, Bicategory.whiskerLeft_id, Category.id_comp]
    refine tensor_hom_ext fun c e d m h => ?_
    erw [profRightUnitor_hom_tmk]
    change ((LaxDoubleData.map₂ E8_32_data (ρ_ M).hom).app (op c)).app e
      (E8_32_compMk M (Bimodule.unit B) c e d m h) = _
    refine (E8_32_map₂_app _ c e _).trans ?_
    change (((Bimodule.unit B).lambdaUnit.app (op d) ≫ (Bimodule.unit B).Lambda.map
      (ObjectProperty.homMk (coyonedaEquiv.symm m)) ≫ (ρ_ M).hom.φ.app (op c)).hom.app e h) = _
    erw [Bimodule.rightUnitor_hom_φ_app, (Bimodule.lambdaUnitIso B).hom.naturality,
      ← Category.assoc, Bimodule.lambdaUnit_lambdaUnitIso_hom_app, Category.id_comp]
    rfl


open Limits

/-! ### The counterexample for `R8_32_not_strong`

Typeside `𝒯' = {a, b}` (two objects, no maps). It has no terminal object, so a functor
`𝒯' ⥤ Set` is algebraic iff all its values are subsingletons. The schema `S` has one entity and no
observables; the bimodule `B : S ⇸ S` is `y` on types and the terminal instance on the entity.
Then `B~(c, a) ⊙ B~(a, a)`-coend at `(c, a)` has two classes (through the entity `c` and through the
type `a`, which are not connected in `S~`), but `(B ⊙ B)~(c, a)` is a `T'`-instance value, hence
a subsingleton. -/

/-- The typeside: two discrete objects. -/
abbrev E8_32_Ty : Type u := Discrete (ULift.{u} Bool)

/-- A functor out of the typeside with subsingleton values is algebraic (the typeside has no
terminal object and its only products are `a × a = a`). -/
theorem E8_32_alg (F : E8_32_Ty.{u} ⥤ Type u) (h : ∀ x, Subsingleton (F.obj x)) :
    PreservesFiniteProducts F := by
  refine ⟨fun n => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  by_cases hJ : IsEmpty (Fin n)
  · exfalso
    let y : E8_32_Ty.{u} := ⟨⟨!c.pt.as.down⟩⟩
    let s : Limits.Cone K :=
      { pt := y
        π := { app := fun j => (hJ.false j.as).elim
               naturality := fun j => (hJ.false j.as).elim } }
    have e := Discrete.eq_of_hom (hc.lift s)
    have e' : (!c.pt.as.down) = c.pt.as.down := congrArg ULift.down e
    revert e'
    generalize c.pt.as.down = b
    cases b <;> simp
  · rw [not_isEmpty_iff] at hJ
    obtain ⟨j0⟩ := hJ
    have hc0 : c.pt = K.obj ⟨j0⟩ := Discrete.ext (Discrete.eq_of_hom (c.π.app ⟨j0⟩))
    exact ⟨{ lift := fun s => ↾(fun x => F.map (eqToHom hc0.symm) (s.π.app ⟨j0⟩ x))
             fac := fun s j => by
               ext x
               exact @Subsingleton.elim _ (h _) _ _
             uniq := fun s m _ => by
               ext x
               exact @Subsingleton.elim _ (h _) _ _ }⟩

/-- Conversely, an algebraic functor out of the typeside has subsingleton values. -/
theorem E8_32_sub (F : E8_32_Ty.{u} ⥤ Type u) [PreservesFiniteProducts F] (x : E8_32_Ty.{u}) :
    Subsingleton (F.obj x) := by
  have hl : Limits.IsLimit (Limits.BinaryFan.mk (𝟙 x) (𝟙 x)) :=
    Limits.BinaryFan.isLimitMk (fun s => s.fst) (fun s => by simp)
      (fun s => Subsingleton.elim _ _) (fun s m _ _ => Subsingleton.elim _ _)
  have hF := Limits.isLimitOfPreserves F hl
  refine ⟨fun p q => ?_⟩
  let s : Limits.Cone (Limits.pair x x ⋙ F) :=
    { pt := PUnit.{u + 1}
      π := Discrete.natTrans (fun j => match j with
        | ⟨Limits.WalkingPair.left⟩ => ↾(fun _ => p)
        | ⟨Limits.WalkingPair.right⟩ => ↾(fun _ => q)) }
  have h1 := ConcreteCategory.congr_hom (hF.fac s ⟨Limits.WalkingPair.left⟩) PUnit.unit
  have h2 := ConcreteCategory.congr_hom (hF.fac s ⟨Limits.WalkingPair.right⟩) PUnit.unit
  simp at h1 h2
  exact h1.symm.trans h2

/-- The schema: one entity `c`, no observables. -/
noncomputable def E8_32_S : Schema E8_32_Ty.{u} where
  E := Discrete PUnit.{u + 1}
  O := (Functor.const _).obj ((Functor.const _).obj PEmpty)
  alg := fun _ => E8_32_alg _ (fun _ => show Subsingleton PEmpty from inferInstance)

/-- All maps in `S~` are identities. -/
theorem E8_32_hom_eq : ∀ {X Y : (E8_32_S.{u}).Collage} (f : X ⟶ Y), ∃ h : X = Y, f = eqToHom h := by
  rintro (a | a) (b | b) f
  · have hab : a = b := Discrete.ext (Subsingleton.elim (α := PUnit) _ _)
    subst hab
    exact ⟨rfl, @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom (α := PUnit.{u+1}) a a) _ _⟩
  · exact PEmpty.elim (f : (E8_32_S.{u}).O.obj (Opposite.op a) |>.obj b)
  · exact PEmpty.elim (f : PEmpty)
  · have hab : a = b := Discrete.ext (Discrete.eq_of_hom (show a ⟶ b from f))
    subst hab
    exact ⟨rfl, @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom (α := ULift.{u} Bool) a a) _ _⟩

/-- The terminal `S`-instance. -/
noncomputable def E8_32_term : Instance (E8_32_S.{u}) :=
  ⟨(Functor.const _).obj PUnit.{u + 1},
    E8_32_alg _ (fun _ => show Subsingleton PUnit from inferInstance)⟩

/-- The objects of the bimodule `B`: terminal on the entity, `y` on types. -/
noncomputable def E8_32_objU : (E8_32_S.{u}).Collage → Instance (E8_32_S.{u})
  | .ent _ => E8_32_term
  | .ty t => (yInst E8_32_S).obj (Opposite.op (.ty t))

/-- The functor of `B`. -/
noncomputable def E8_32_Bfun : (E8_32_S.{u}).Collageᵒᵖ ⥤ Instance (E8_32_S.{u}) where
  obj X := E8_32_objU X.unop
  map {X Y} f := eqToHom (congrArg E8_32_objU (E8_32_hom_eq f.unop).1.symm)
  map_id X := by simp
  map_comp f g := by rw [eqToHom_trans]

theorem E8_32_yMap {X Y : (E8_32_S.{u}).Collage} (g : X ⟶ Y) :
    (yInst E8_32_S).map g.op =
      eqToHom (congrArg (fun Z => (yInst E8_32_S).obj (Opposite.op Z)) (E8_32_hom_eq g).1.symm) := by
  obtain ⟨h, rfl⟩ := E8_32_hom_eq g
  subst h
  simp

/-- The bimodule `B : S ⇸ S`. -/
noncomputable def E8_32_B : Bimodule (E8_32_S.{u}) (E8_32_S.{u}) where
  M := E8_32_Bfun
  α := NatIso.ofComponents (fun t => Iso.refl _) (by
    intro X Y f
    simp only [Iso.refl_hom, Functor.comp_map]
    exact (E8_32_yMap _).symm)

/-- Entity / type indicator on the collage. -/
def E8_32_isEnt : (E8_32_S.{u}).Collage → Bool
  | .ent _ => true
  | .ty _ => false

/-- A separating function on the coend: it records the sort of the middle variable. -/
noncomputable def E8_32_sep (c e : (E8_32_S.{u}).Collage) :
    ((tensor (E8_32_mapH E8_32_B) (E8_32_mapH E8_32_B)).obj (op c)).obj e → Bool :=
  Quot.lift (fun x => E8_32_isEnt x.1.unop) (by
    rintro _ _ ⟨g, x⟩
    exact congrArg E8_32_isEnt (E8_32_hom_eq g.unop).1.symm)

theorem E8_32_notIso : ¬ IsIso (E8_32_compH (E8_32_B.{u}) E8_32_B) := by
  intro hI
  let c : (E8_32_S.{u}).Collage := .ent ⟨PUnit.unit⟩
  let a : (E8_32_S.{u}).Collage := .ty ⟨⟨true⟩⟩
  have h1 : IsIso ((E8_32_compH (E8_32_B.{u}) E8_32_B).app (op c)) := inferInstance
  have h2 : IsIso (((E8_32_compH (E8_32_B.{u}) E8_32_B).app (op c)).app a) := inferInstance
  have hb := (isIso_iff_bijective _).1 h2
  let x1 := tmk (E8_32_mapH (E8_32_B.{u})) (E8_32_mapH E8_32_B) c a c PUnit.unit PUnit.unit
  let x2 := tmk (E8_32_mapH (E8_32_B.{u})) (E8_32_mapH E8_32_B) c a a PUnit.unit
    (𝟙 (show (E8_32_S.{u}).Collage from a))
  have hsub : Subsingleton (((E8_32_mapH ((E8_32_B.{u}).comp E8_32_B)).obj (op c)).obj a) := by
    have hp : PreservesFiniteProducts
        ((E8_32_S.{u}).ιT ⋙ (((E8_32_B.{u}).comp E8_32_B).M.obj (op c)).obj) :=
      (((E8_32_B.{u}).comp E8_32_B).M.obj (op c)).property
    exact @E8_32_sub _ hp ⟨⟨true⟩⟩
  have he : x1 = x2 := hb.1 (a₁ := x1) (a₂ := x2) (Subsingleton.elim _ _)
  have := congrArg (E8_32_sep c a) he
  exact absurd this (by decide)

/-- **Remark 8.32, part 2 (only lax).** The comparison `M~ ⊙ N~ ⇒ (M ⊙ N)~` is not invertible in
general: for some typeside `𝒯`, schemas `R, S, T` and bimodules `M : R ⇸ S`, `N : S ⇸ T`,
it is not an isomorphism in ℙrof (the pointwise colimit (4) differs from the `T`-Inst
composite (40), Remark 6.9). -/
theorem R8_32_not_strong :
    ∃ (𝒯' : Type u) (_ : SmallCategory 𝒯') (R S T : Schema 𝒯')
      (M : Bimodule R S) (N : Bimodule S T), ¬ IsIso (E8_32_compH M N) := by
  exact ⟨E8_32_Ty.{u}, inferInstance, E8_32_S, E8_32_S, E8_32_S, E8_32_B, E8_32_B, E8_32_notIso⟩


end AlgDB
