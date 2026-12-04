import AlgDB.Paper.P8_20_nvFun

/-!
# P8.20, step 2: `nvFun` is essentially surjective (sub-lemma)
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace P8_20

variable (R S : Schema 𝒯)

namespace NvES

variable {R S}

/-- The attribute action of the instance at `r`. -/
def act (X : NerveTriple R S) (r : R.Eᵒᵖ) (c : S.E) (t : 𝒯) (o : (S.O.obj (op c)).obj t)
    (x : (X.Me.obj r).obj c) : (X.Mt.obj r).obj.obj t :=
  (show S.OAlg.obj (op c) ⟶ X.Mt.obj r from (X.Mo.app r).app c x).hom.app t o

theorem act_hE (X : NerveTriple R S) (r : R.Eᵒᵖ) {c d : S.E} (f : c ⟶ d) (t : 𝒯)
    (o : (S.O.obj (op d)).obj t) (x : (X.Me.obj r).obj c) :
    act X r d t o ((X.Me.obj r).map f x) = act X r c t ((S.O.map f.op).app t o) x := by
  have h := NatTrans.naturality_apply (X.Mo.app r) f x
  exact congrArg (fun k : S.OAlg.obj (op d) ⟶ X.Mt.obj r => k.hom.app t o) h

theorem act_hT (X : NerveTriple R S) (r : R.Eᵒᵖ) (c : S.E) {t t' : 𝒯} (g : t ⟶ t')
    (o : (S.O.obj (op c)).obj t) (x : (X.Me.obj r).obj c) :
    act X r c t' ((S.O.obj (op c)).map g o) x = (X.Mt.obj r).obj.map g (act X r c t o x) :=
  NatTrans.naturality_apply
    (show S.OAlg.obj (op c) ⟶ X.Mt.obj r from (X.Mo.app r).app c x).hom g o

/-- The instance at `r`. -/
def inst (X : NerveTriple R S) (r : R.Eᵒᵖ) : Instance S :=
  haveI : PreservesFiniteProducts (X.Mt.obj r).obj := (X.Mt.obj r).property
  Instance.mk' S (X.Me.obj r) (X.Mt.obj r).obj (act X r) (act_hE X r) (act_hT X r)

theorem act_nat (X : NerveTriple R S) {r r' : R.Eᵒᵖ} (g : r ⟶ r') (c : S.E) (t : 𝒯)
    (o : (S.O.obj (op c)).obj t) (x : (X.Me.obj r).obj c) :
    (X.Mt.map g).hom.app t (act X r c t o x) = act X r' c t o ((X.Me.map g).app c x) := by
  have h := congrArg (fun k => k.app c x) (X.Mo.naturality g)
  have h2 := congrArg (fun k : S.OAlg.obj (op c) ⟶ X.Mt.obj r' => k.hom.app t o) h
  exact h2.symm

/-- The map at `g : r ⟶ r'`. -/
def instMap (X : NerveTriple R S) {r r' : R.Eᵒᵖ} (g : r ⟶ r') : inst X r ⟶ inst X r' :=
  ObjectProperty.homMk
    { app := fun
        | .ent c => (X.Me.map g).app c
        | .ty t => (X.Mt.map g).hom.app t
      naturality := by
        rintro (a | s) (b | t) f
        · exact (X.Me.map g).naturality f
        · ext x; exact act_nat X g a t f x
        · exact PEmpty.elim f
        · exact (X.Mt.map g).hom.naturality f }

/-- The functor `R_eᵒᵖ ⥤ S-Inst` built from a nerve triple. -/
def toF (X : NerveTriple R S) : R.Eᵒᵖ ⥤ Instance S where
  obj := inst X
  map := instMap X
  map_id r := by
    apply (IsInstance S).ι.map_injective
    ext (a | s) x
    · have := congrArg (fun k => k.app a) (X.Me.map_id r)
      exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x
    · have := congrArg (fun k => k.hom.app s) (X.Mt.map_id r)
      exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x
  map_comp f g := by
    apply (IsInstance S).ι.map_injective
    ext (a | s) x
    · have := congrArg (fun k => k.app a) (X.Me.map_comp f g)
      exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x
    · have := congrArg (fun k => k.hom.app s) (X.Mt.map_comp f g)
      exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x

end NvES

/-- **Sub-lemma P8_20_nvES (medium).** For `X : NerveTriple R S` build
`F : R_eᵒᵖ ⥤ S-Inst`, `F(r) := Instance.mk' S (X.Me.obj r) (X.Mt.obj r).obj act` with
`act s t o x := ((X.Mo.app r).app s x).hom.app t o`, and `F(g)` by `ObjectProperty.homMk` with
components `(X.Me.map g)`, `(X.Mt.map g).hom` (naturality from `X.Mo.naturality`). Then
`nvFun.obj F ≅ X` with identity components. -/
theorem nvFun_essSurj : (nvFun R S).EssSurj :=
  ⟨fun X => ⟨NvES.toF X, ⟨Iso.refl _⟩⟩⟩

end P8_20

end AlgDB
