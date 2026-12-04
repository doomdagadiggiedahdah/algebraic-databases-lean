import AlgDB.Paper.C8_35
import AlgDB.Paper.R7_6
import AlgDB.Paper.X7_a
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Corollary 8.35 (ℛ, as printed) is false

The printed ℛ of Corollary 8.35 is spanned by `Π_G ∘ Δ_F` for spans `S <--F-- P --G--> R`.
Counterexample: take `S` with **no entities**. Then any span has `P.E = ∅` (it maps to `S.E = ∅`),
so `(Π_G Δ_F I)(r) ≅ Hom(R_o(r,-), I_t)` only sees the attributes of `r` in `R`. But the cospan
right adjoint `Δ_{G'} ∘ Π_{F'}` through a schema `X` in which `r` has *more* attributes than in
`R` also sees those extra attributes (Π creates one row per possible attribute value).

* `C8_35_right_paper_false_fp`: the paper's setting. `𝒯 = FinSetᵒᵖ` (skeleton), the algebraic
  theory with one sort `Int` and no operations, with `HasFiniteProducts 𝒯`. `R1` has one entity
  with no attributes (`R1_o(r,-) = 𝒯(1,-)`, the initial algebra); `X1` has one entity with one
  attribute of sort `Int`. Then `(Δ_G Π_F I)(r) ≅ I(Int)` has 2 elements for `I_t = 𝒯(2,-)`,
  while every span gives `Hom(𝒯(1,-), I_t) ≅ I(1)`, a subsingleton.
* `C8_35_right_paper_false_nofp`: a simpler typeside without finite products.
-/

namespace AlgDB.C8_35p

open CategoryTheory Limits Opposite

/-- The constant `PUnit` functor (the terminal algebra) preserves all finite products. -/
theorem constPUnit_pfp (C : Type) [SmallCategory C] :
    PreservesFiniteProducts ((Functor.const C).obj PUnit.{1}) :=
  ⟨fun _ => ⟨fun {_} => ⟨fun {_} _ => ⟨{
      lift := fun _ => TypeCat.ofHom (fun _ => PUnit.unit)
      fac := fun _ _ => by ext; rfl
      uniq := fun _ _ _ => by ext; rfl }⟩⟩⟩⟩

section generic

variable (𝒯 : Type) [SmallCategory 𝒯]

/-- `S0 𝒯`: the schema with no entities. -/
def S0 : Schema 𝒯 where
  E := Discrete PEmpty
  O := (Functor.const _).obj ((Functor.const 𝒯).obj PUnit)
  alg := fun _ => constPUnit_pfp 𝒯

variable {𝒯}

/-- The empty mapping out of `S0 𝒯`. -/
def emptyMap (X : Schema 𝒯) : SchemaMapping (S0 𝒯) X where
  E := Discrete.functor (fun x => PEmpty.elim x)
  O := { app := fun c => PEmpty.elim c.unop.as
         naturality := fun c => PEmpty.elim c.unop.as }

/-- The `S0 𝒯`-instance with type algebra `A`. -/
def instOf (A : 𝒯 ⥤ Type) [PreservesFiniteProducts A] : Instance (S0 𝒯) :=
  Instance.mk' (S0 𝒯) (Discrete.functor (fun x => PEmpty.elim x)) A
    (fun c => PEmpty.elim c.as) (fun {c} => PEmpty.elim c.as) (fun c => PEmpty.elim c.as)

/-- The cospan right adjoint `Δ_G ∘ Π_F` as an object of `RAdj_Type(S0-Inst, R-Inst)`. -/
noncomputable def cospanObj {R X : Schema 𝒯} (G : SchemaMapping R X) : RAdjType (S0 𝒯) R :=
  ⟨⟨Pi (emptyMap X) ⋙ delta G, Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Pi (emptyMap X)) (delta_restrict_iso G).some ≪≫
        (pi_restrict_iso (emptyMap X)).some⟩,
    ((adjSigma G).comp (adjPi (emptyMap X))).isRightAdjoint⟩

/-- From an object `H` of the printed ℛ that is isomorphic to `H2`, a bijection between the
values at `(I, c)` of some span form and of `H2`. -/
theorem span_equiv {R : Schema 𝒯} (h : C8_35_right_paper (S0 𝒯) R) (H2 : RAdjType (S0 𝒯) R)
    (I : Instance (S0 𝒯)) (c : R.Collage) :
    ∃ (P : Schema 𝒯) (p : SchemaMapping P (S0 𝒯)) (q : SchemaMapping P R),
      Nonempty (((delta p ⋙ Pi q).obj I).obj.obj c ≃ (H2.obj.H.obj I).obj.obj c) := by
  have : (C8_35_R_paper (S0 𝒯) R).ι.IsEquivalence := h
  let Y := (C8_35_R_paper (S0 𝒯) R).ι.objPreimage H2
  let k : (C8_35_R_paper (S0 𝒯) R).ι.obj Y ≅ H2 :=
    (C8_35_R_paper (S0 𝒯) R).ι.objObjPreimageIso H2
  obtain ⟨P, p, q, hY⟩ := Y.property
  let e0 : Y.obj.obj.H ≅ H2.obj.H :=
    { hom := k.hom.hom.τ
      inv := k.inv.hom.τ
      hom_inv_id := congrArg (fun f : Y.obj ⟶ Y.obj => f.hom.τ) k.hom_inv_id
      inv_hom_id := congrArg (fun f : H2 ⟶ H2 => f.hom.τ) k.inv_hom_id }
  let e1 := ((IsInstance R).ι ⋙ (evaluation _ _).obj c).mapIso (e0.app I)
  refine ⟨P, p, q, ⟨?_⟩⟩
  have hY' : (delta p ⋙ Pi q) = Y.obj.obj.H := hY.symm
  rw [hY']
  exact e1.toEquiv

end generic

/-! ## Paper setting: `𝒯 = FinSetᵒᵖ`, with finite products -/

/-- The algebraic theory with one sort and no operations: `FinSetᵒᵖ` (skeleton). -/
abbrev TI := (FintypeCat.Skeleton.{0})ᵒᵖ

instance : HasFiniteColimits FintypeCat.Skeleton.{0} :=
  ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence FintypeCat.Skeleton.incl⟩

instance : HasFiniteProducts TI := inferInstance

/-- The terminal object `1 = [0]` of `TI`. -/
abbrev t1 : TI := op (FintypeCat.Skeleton.mk 0)
/-- The sort `Int = [1]`. -/
abbrev tInt : TI := op (FintypeCat.Skeleton.mk 1)
/-- `Int × Int = [2]`. -/
abbrev t2 : TI := op (FintypeCat.Skeleton.mk 2)

instance (s : TI) : Subsingleton (s ⟶ t1) :=
  ⟨fun f g => Quiver.Hom.unop_inj (funext fun x => x.down.elim0)⟩

/-- `R1`: one entity, no attributes (`R1_o(r,-) = 𝒯(1,-)`, the initial algebra). -/
def R1 : Schema TI where
  E := Discrete PUnit
  O := (Functor.const _).obj (coyoneda.obj (op t1))
  alg := fun _ => (inferInstance : PreservesFiniteProducts (coyoneda.obj (op t1)))

/-- `X1`: one entity with one attribute of sort `Int`. -/
def X1 : Schema TI where
  E := Discrete PUnit
  O := (Functor.const _).obj (coyoneda.obj (op tInt))
  alg := fun _ => (inferInstance : PreservesFiniteProducts (coyoneda.obj (op tInt)))

/-- The unique arrow `Int ⟶ 1`. -/
def toT1 : tInt ⟶ t1 := Quiver.Hom.op (fun x => x.down.elim0)

/-- `G1 : R1 → X1`, `r ↦ x`. -/
def G1 : SchemaMapping R1 X1 where
  E := 𝟭 _
  O := { app := fun _ => coyoneda.map toT1.op }

/-- The `S0`-instance with type algebra `𝒯(2,-)`, so `I1(Int) = 𝒯(2, Int)` has 2 elements. -/
def I1 : Instance (S0 TI) := instOf (coyoneda.obj (op t2))

/-- The two projections `2 ⟶ Int`. -/
def proj (i : Fin 2) : t2 ⟶ tInt := Quiver.Hom.op (fun _ => ULift.up i)

/-- A row of `Π_F I1` at `x`, from a value `e ∈ I1(Int)`. -/
def cospanRow (e : t2 ⟶ tInt) :
    (emptyMap X1).collage ⋙ coyoneda.obj (op (Schema.Collage.ent ⟨PUnit.unit⟩)) ⟶ I1.obj where
  app y := match y with
    | .ent z => PEmpty.elim z.as
    | .ty _ => TypeCat.ofHom (fun o => e ≫ o)
  naturality := by
    rintro (z | t) (z' | t') f
    · exact PEmpty.elim z.as
    · exact PEmpty.elim z.as
    · exact PEmpty.elim f
    · ext o
      exact (Category.assoc e o f).symm

theorem cospan_two :
    ∃ g g' : (((cospanObj G1).obj.H).obj I1).obj.obj (Schema.Collage.ent ⟨PUnit.unit⟩), g ≠ g' := by
  refine ⟨(piE (emptyMap X1) I1 _).symm (cospanRow (proj 0)),
    (piE (emptyMap X1) I1 _).symm (cospanRow (proj 1)), fun h => ?_⟩
  have h1 := congrArg (fun η => η.app (Schema.Collage.ty tInt) (𝟙 tInt))
    ((piE (emptyMap X1) I1 _).symm.injective h)
  have h2 : proj 0 ≫ 𝟙 tInt = proj 1 ≫ 𝟙 tInt := h1
  rw [Category.comp_id, Category.comp_id] at h2
  have h3 := congrFun (congrArg Quiver.Hom.unop h2) (ULift.up (show Fin 1 from ⟨0, Nat.zero_lt_one⟩))
  exact absurd (congrArg ULift.down h3) (by decide)

theorem span_subsingleton (P : Schema TI) (p : SchemaMapping P (S0 TI)) (q : SchemaMapping P R1) :
    Subsingleton (((delta p ⋙ Pi q).obj I1).obj.obj (Schema.Collage.ent ⟨PUnit.unit⟩)) := by
  constructor
  intro g g'
  apply (piE q ((delta p).obj I1) _).injective
  set η := piE q ((delta p).obj I1) _ g
  set η' := piE q ((delta p).obj I1) _ g'
  ext y o
  cases y with
  | ent z => exact PEmpty.elim (p.E.obj z).as
  | ty t =>
    have key : ∀ θ : (coyoneda ⋙ (Functor.whiskeringLeft P.Collage R1.Collage Type).obj
        q.collage).obj (op (Schema.Collage.ent (show R1.E from ⟨PUnit.unit⟩))) ⟶
        ((delta p).obj I1).obj,
        θ.app (Schema.Collage.ty t) o =
          I1.obj.map (show (Schema.Collage.ty t1 : (S0 TI).Collage) ⟶ Schema.Collage.ty t from o)
            (θ.app (Schema.Collage.ty t1) (show t1 ⟶ t1 from 𝟙 t1)) := by
      intro θ
      have hn := NatTrans.naturality_apply θ
        (show (Schema.Collage.ty t1 : P.Collage) ⟶ Schema.Collage.ty t from o)
        (show t1 ⟶ t1 from 𝟙 t1)
      refine Eq.trans ?_ hn
      exact congrArg (θ.app (Schema.Collage.ty t)) (Category.id_comp (obj := TI) o).symm
    exact (key η).trans ((congrArg (I1.obj.map _)
      ((show ∀ a b : (t2 ⟶ t1), a = b from fun a b => Subsingleton.elim a b) _ _)).trans (key η').symm)

/-- **Erratum to Corollary 8.35 (ℛ), paper setting.** Over the algebraic theory `FinSetᵒᵖ`
(one sort, no operations; it has finite products), the printed span form `Π_G ∘ Δ_F` is not
essentially surjective onto `RAdj_Type(S-Inst, R-Inst)`. -/
theorem C8_35_right_paper_false_fp :
    ∃ (𝒯 : Type) (_ : SmallCategory 𝒯) (_ : HasFiniteProducts 𝒯) (S R : Schema 𝒯),
      ¬ C8_35_right_paper S R := by
  refine ⟨TI, inferInstance, inferInstance, S0 TI, R1, fun h => ?_⟩
  obtain ⟨P, p, q, ⟨e⟩⟩ := span_equiv h (cospanObj G1) I1 (Schema.Collage.ent ⟨PUnit.unit⟩)
  obtain ⟨g, g', hne⟩ := cospan_two
  have := span_subsingleton P p q
  exact hne (e.symm.injective (Subsingleton.elim _ _))

/-! ## Typeside without finite products -/

/-- Typeside: two types and no arrows (no finite products). -/
abbrev T2 := Discrete Bool

/-- The type `a`. -/
abbrev ta : T2 := Discrete.mk true

/-- `R0`: one entity with one attribute of type `a`. -/
def R0 : Schema T2 where
  E := Discrete PUnit
  O := (Functor.const _).obj (coyoneda.obj (op ta))
  alg := fun _ => (inferInstance : PreservesFiniteProducts (coyoneda.obj (op ta)))

/-- `X0`: one entity whose observables are the terminal algebra. -/
def X0 : Schema T2 where
  E := Discrete PUnit
  O := (Functor.const _).obj ((Functor.const T2).obj PUnit)
  alg := fun _ => constPUnit_pfp T2

/-- `G0 : R0 → X0`, `r ↦ x`. -/
def G0 : SchemaMapping R0 X0 where
  E := 𝟭 _
  O := { app := fun _ => { app := fun _ => TypeCat.ofHom (fun _ => PUnit.unit) } }

/-- The `S0`-instance with type algebra `𝒯(a,-)`. -/
def I0 : Instance (S0 T2) := instOf (coyoneda.obj (op ta))

theorem H2_empty :
    IsEmpty ((((cospanObj G0).obj.H).obj I0).obj.obj (Schema.Collage.ent ⟨PUnit.unit⟩)) := by
  constructor
  intro g
  have η := piE (emptyMap X0) I0 _ g
  have z := η.app (Schema.Collage.ty (Discrete.mk false)) (show PUnit from PUnit.unit)
  exact absurd (Discrete.eq_of_hom (show ta ⟶ Discrete.mk false from z)) (by decide)

theorem span_nonempty (P : Schema T2) (p : SchemaMapping P (S0 T2)) (q : SchemaMapping P R0) :
    Nonempty (((delta p ⋙ Pi q).obj I0).obj.obj (Schema.Collage.ent ⟨PUnit.unit⟩)) := by
  refine ⟨(piE q ((delta p).obj I0) _).symm ?_⟩
  exact
    { app := fun y => match y with
        | .ent z => PEmpty.elim (p.E.obj z).as
        | .ty _ => TypeCat.ofHom (fun o => o)
      naturality := by
        rintro (z | t) (z' | t') f
        · exact PEmpty.elim (p.E.obj z).as
        · exact PEmpty.elim (p.E.obj z).as
        · exact PEmpty.elim f
        · ext o; rfl }

/-- **C8.35 printed ℛ, no-products typeside.** Over `Discrete Bool` (no finite products, so not
an algebraic theory in the paper's sense) the printed span form fails. This only shows that the
locked `C8_35_right_paper`, which does not assume `HasFiniteProducts 𝒯`, is too general; the
paper erratum proper is `C8_35_right_paper_false_fp`. -/
theorem C8_35_right_paper_false_nofp :
    ∃ (𝒯 : Type) (_ : SmallCategory 𝒯) (S R : Schema 𝒯), ¬ C8_35_right_paper S R := by
  refine ⟨T2, inferInstance, S0 T2, R0, fun h => ?_⟩
  obtain ⟨P, p, q, ⟨e⟩⟩ := span_equiv h (cospanObj G0) I0 (Schema.Collage.ent ⟨PUnit.unit⟩)
  obtain ⟨g⟩ := span_nonempty P p q
  exact H2_empty.false (e g)

end AlgDB.C8_35p
