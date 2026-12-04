import AlgDB.Paper.D3_11_paper
import AlgDB.Paper.LanCoyoneda
import AlgDB.Paper.R4_14_adj

/-!
# R3.10(d): ordinary profunctor composition does not preserve algebraicity

Proof: the constant profunctor `M = const (ULift Bool)` composed with the constant
terminal profunctor `N = const PUnit` gives a composite whose value at the terminal context has
two distinct elements, so it does not preserve the terminal object.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

/-- Helper: the constant functor to the one-point type preserves all limits. -/
instance R3_10d_const_punit_preservesLimitsOfShape {L : Type u} [SmallCategory L] (J : Type*)
    [Category J] : PreservesLimitsOfShape J ((Functor.const L).obj (PUnit.{u+1})) where
  preservesLimit := fun {K} => {
    preserves := fun {c} _ =>
      ⟨{ lift := fun _ => TypeCat.ofHom (fun _ => PUnit.unit)
         fac := fun _ _ => rfl
         uniq := fun _ _ _ => rfl }⟩ }

/-- Helper: the constant one-point functor is algebraic. -/
theorem R3_10d_const_pfp {L : Type u} [SmallCategory L] :
    PreservesFiniteProducts ((Functor.const L).obj (PUnit.{u+1})) :=
  ⟨fun _ => inferInstance⟩

/-- Helper: `M` is the constant profunctor with value `ULift Bool`. -/
abbrev R3_10d_M : (Discrete PUnit.{u+1})ᵒᵖ ⥤ Discrete PUnit.{u+1} ⥤ Type u :=
  (Functor.const (Discrete PUnit.{u+1})ᵒᵖ).obj
    ((Functor.const (Discrete PUnit.{u+1})).obj (ULift.{u} Bool))

/-- Helper: `N` is the constant profunctor with value `PUnit` (terminal, so algebraic). -/
abbrev R3_10d_N (T : ATheory.{u}) : (Discrete PUnit.{u+1})ᵒᵖ ⥤ List T.Srt ⥤ Type u :=
  (Functor.const (Discrete PUnit.{u+1})ᵒᵖ).obj ((Functor.const (List T.Srt)).obj PUnit.{u+1})

/-- Helper: the composite `compM R3_10d_M (R3_10d_N T)` is not algebraic. -/
theorem R3_10d_not_alg (T : ATheory.{u}) :
    ¬ IsAlgebraicProfunctor (compM R3_10d_M (R3_10d_N T)) := by
  intro h
  let c : (Discrete PUnit.{u+1})ᵒᵖ := op (Discrete.mk PUnit.unit)
  have hpf : PreservesFiniteProducts ((compM R3_10d_M (R3_10d_N T)).obj c) := h c
  let F := (compM R3_10d_M (R3_10d_N T)).obj c
  have : PreservesLimit (Functor.empty.{0} (List T.Srt)) F := inferInstance
  have hT : IsTerminal (F.obj (𝟙_ (List T.Srt))) :=
    IsTerminal.isTerminalObj F _
      (CartesianMonoidalCategory.isTerminalTensorUnit : IsTerminal (𝟙_ (List T.Srt)))
  let adj := AlgDB.LanCoyo.adj (R3_10d_N T)
  let X : Discrete PUnit.{u+1} ⥤ Type u := (Functor.const _).obj (ULift.{u} Bool)
  let G : List T.Srt ⥤ Type u := (Functor.const _).obj (ULift.{u} Bool)
  -- the constant natural transformations `PUnit ⟶ ULift Bool`
  let θ : ∀ d : Discrete PUnit.{u+1}, ULift.{u} Bool → ((R3_10d_N T).obj (op d) ⟶ G) :=
    fun d b => { app := fun _ => TypeCat.ofHom (fun _ => b), naturality := fun _ _ _ => rfl }
  let g : X ⟶ (AlgDB.LanCoyo.nerve (R3_10d_N T)).obj G :=
    { app := fun d => TypeCat.ofHom (fun x => θ d x)
      naturality := by
        intro d d' f
        have : d = d' := by cases d; cases d'; rfl
        subst this
        rfl }
  let f := (adj.homEquiv X G).symm g
  -- the unit element: `ηb d b : N(d) ⟶ Lan N X`
  let ηb : ∀ d : Discrete PUnit.{u+1}, ULift.{u} Bool →
      ((R3_10d_N T).obj (op d) ⟶ (coyoneda.lan.obj (R3_10d_N T)).obj X) :=
    fun d b => TypeCat.Hom.hom ((adj.unit.app X).app d) b
  have hfg : adj.unit.app X ≫ (AlgDB.LanCoyo.nerve (R3_10d_N T)).map f = g := by
    have e : adj.homEquiv X G f = g := Equiv.apply_symm_apply _ _
    rw [← e, Adjunction.homEquiv_unit]
  have hpt : ∀ (d : Discrete PUnit.{u+1}) (x : ULift.{u} Bool), θ d x = ηb d x ≫ f := by
    intro d x
    have := congrArg (fun k => TypeCat.Hom.hom (k.app d) x) hfg
    exact this.symm
  have hval : ∀ (d : Discrete PUnit.{u+1}) (b : ULift.{u} Bool),
      TypeCat.Hom.hom (f.app (𝟙_ (List T.Srt)))
        (TypeCat.Hom.hom ((ηb d b).app (𝟙_ (List T.Srt))) PUnit.unit) = b := by
    intro d b
    have := congrArg (fun k : (R3_10d_N T).obj (op d) ⟶ G =>
      TypeCat.Hom.hom (k.app (𝟙_ _)) PUnit.unit) (hpt d b)
    exact this.symm
  let a : ULift.{u} Bool → F.obj (𝟙_ (List T.Srt)) := fun b =>
    TypeCat.Hom.hom ((ηb (Discrete.mk PUnit.unit) b).app (𝟙_ _)) PUnit.unit
  have hA : a (ULift.up true) = a (ULift.up false) := by
    let p1 : PUnit.{u+1} ⟶ F.obj (𝟙_ (List T.Srt)) := TypeCat.ofHom (fun _ => a (ULift.up true))
    let p2 : PUnit.{u+1} ⟶ F.obj (𝟙_ (List T.Srt)) := TypeCat.ofHom (fun _ => a (ULift.up false))
    have := hT.hom_ext p1 p2
    exact congrArg (fun k => TypeCat.Hom.hom k PUnit.unit) this
  have k1 : TypeCat.Hom.hom (f.app (𝟙_ (List T.Srt))) (a (ULift.up true)) = ULift.up true :=
    hval (Discrete.mk PUnit.unit) (ULift.up true)
  have k2 : TypeCat.Hom.hom (f.app (𝟙_ (List T.Srt))) (a (ULift.up false)) = ULift.up false :=
    hval (Discrete.mk PUnit.unit) (ULift.up false)
  rw [hA, k2] at k1
  exact absurd (congrArg ULift.down k1) (by decide)

/-- R3.10(d): there is a pair of composable profunctors, the latter algebraic, whose ordinary
composite is not algebraic. -/
theorem R3_10d_compM_not_algebraic :
    ∃ (C D : Type u) (_ : SmallCategory C) (_ : SmallCategory D) (T : ATheory.{u})
      (M : Cᵒᵖ ⥤ D ⥤ Type u) (N : Dᵒᵖ ⥤ List T.Srt ⥤ Type u),
      IsAlgebraicProfunctor N ∧ ¬ IsAlgebraicProfunctor (compM M N) := by
  refine ⟨Discrete PUnit.{u+1}, Discrete PUnit.{u+1}, inferInstance, inferInstance,
    R4_14.CxtTheory.{u} R4_14.Sg1.{u}, R3_10d_M, R3_10d_N (R4_14.CxtTheory.{u} R4_14.Sg1.{u}),
    ?_, ?_⟩
  · intro c
    exact R3_10d_const_pfp
  · exact R3_10d_not_alg _

end AlgDB
