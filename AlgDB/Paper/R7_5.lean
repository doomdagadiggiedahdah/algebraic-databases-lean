import AlgDB.Paper.E5_13_paper
import AlgDB.Pres.Instance
import AlgDB.Statements

/-!
# Remark 7.5: presenting `Σ_F(I)`

Paper (`ref/paper.txt` l. 3612-3622): "The coend (31) is not typically a pointwise colimit [...]
However, obtaining the presentation of Σ(I) from a presentation of I is almost trivial:
if I is presented by a context Γ = (x_1 : s_1, ..., x_n : s_n) and some equations, then
Σ_F(I) is presented by the context F(Γ) = (x_1 : F̃(s_1), ..., x_n : F̃(s_n))
and respective equations by applying F̃ to edges, attributes of the term expressions."

Encoding: `F` is the schema mapping induced by a presentation morphism `m : PresMor ES P Q`
(E5.13), over a common typeside; `F̃` on generator sorts and terms is the Kleisli translation
`m.KT` (identity on type sorts, `F_e` on entity sorts). The presented context and equations are
mapped by `AlgPresentation.mapK`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

namespace AlgPresentation

variable {S T : Signature.{u}}

/-- `F(Γ), F(E')`: map a presentation along a Kleisli translation `K` (context sortwise,
equations termwise via `Equation.translateK`). -/
def mapK (K : KHom S T) (X : AlgPresentation S) : AlgPresentation T where
  ctx := X.ctx.map K.onSrt
  eqns := Equation.translateK K '' X.eqns
  inCtx := by
    rintro _ ⟨e, he, rfl⟩
    exact congrArg (List.map K.onSrt) (X.inCtx e he)

end AlgPresentation

end AlgDB.Syntax

open AlgDB.Syntax CategoryTheory Limits Opposite

namespace AlgDB.Syntax.AlgPresentation
variable {S : Signature.{u}} (E : Set (Equation S)) (X : AlgPresentation S)

theorem app_gen_mem (A B : Alg (CxtE E)) (f : A ⟶ B) (a : A.obj.obj (genObj E X))
    (ha : a ∈ X.solSet E A) : f.hom.app (genObj E X) a ∈ X.solSet E B := by
  intro e he
  have n1 := ConcreteCategory.congr_hom (f.hom.naturality (X.eqnHoms E e he).1) a
  have n2 := ConcreteCategory.congr_hom (f.hom.naturality (X.eqnHoms E e he).2) a
  exact n1.symm.trans ((congrArg (f.hom.app _) (ha e he)).trans n2)

/-- `κ[Γ]/E' ⟶ B` is a `Γ`-point of `B` satisfying `E'`. -/
noncomputable def homSol (B : Alg (CxtE E)) : (quotAlg E X ⟶ B) ≃ ↥(X.solSet E B) where
  toFun f := ⟨f.hom.app (genObj E X) (gen E X), app_gen_mem E X _ B f _ (gen_mem_solSet E X)⟩
  invFun a := toAlgHom B a.1 a.2
  left_inv f := by
    obtain ⟨g, hg, huniq⟩ := universal (E := E) (P := X) B (f.hom.app (genObj E X) (gen E X))
      (app_gen_mem E X _ B f _ (gen_mem_solSet E X))
    exact (huniq (toAlgHom B _ (app_gen_mem E X _ B f _ (gen_mem_solSet E X)))
      (toA_gen B _ (app_gen_mem E X _ B f _ (gen_mem_solSet E X)))).trans (huniq f rfl).symm
  right_inv a := Subtype.ext (toA_gen B a.1 a.2)

theorem homSol_comp {B B' : Alg (CxtE E)} (f : quotAlg E X ⟶ B) (g : B ⟶ B') :
    ((homSol E X B') (f ≫ g)).1 = g.hom.app (genObj E X) ((homSol E X B f).1) := rfl

end AlgDB.Syntax.AlgPresentation

namespace AlgDB.Syntax.SchemaPres
variable {S : Signature.{u}} {ES : Set (Equation S)} {P Q : SchemaPres S} (m : PresMor ES P Q)

/-- `Cxt(F)` on theories. -/
noncomputable abbrev Kf : CxtE (P.Etot ES) ⥤ CxtE (Q.Etot ES) := cxtMap m.KT

instance Kf_pfp : PreservesFiniteProducts (Kf m) := CxtE.mapK_preservesFiniteProducts _ _

/-- reduct of algebras -/
noncomputable def Kstar : Alg (CxtE (Q.Etot ES)) ⥤ Alg (CxtE (P.Etot ES)) :=
  (IsAlg (CxtE (P.Etot ES))).lift ((IsAlg (CxtE (Q.Etot ES))).ι ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj (Kf m))
    (fun B => by
      have h2 : PreservesFiniteProducts B.obj := B.property
      exact (inferInstance : PreservesFiniteProducts (Kf m ⋙ B.obj)))

theorem collage_comm : m.toMapping.collage ⋙ Q.collageIncl ES = P.collageIncl ES ⋙ Kf m := by
  have hE := m.eqL
  have hM := m.eqM
  refine CategoryTheory.Functor.ext (fun X => ?_) (h_map := fun X Y f => ?_)
  · rcases X with c | t
    · exact (congrArg (fun G => G.obj c) hE).symm
    · exact (congrArg (fun G => G.obj t) hM).symm
  · rcases X with a | s <;> rcases Y with b | t
    · exact Functor.congr_hom hE.symm f
    · simp only [Functor.comp_map, Functor.comp_obj]
      show (eqToIso m.eqL).inv.app a ≫ (cxtMap m.KT).map f ≫ (eqToIso m.eqM).hom.app t = _
      erw [eqToHom_app, eqToHom_app]
      · rfl
      · exact hM
      · exact hE.symm

    · exact PEmpty.elim f
    · exact Functor.congr_hom hM.symm f

/-- `Δ_F ∘ restr_Q ≅ restr_P ∘ (reduct along F̃)`. -/
noncomputable def deltaRestrIso :
    Kstar m ⋙ P.R6_7_restr ES ≅ Q.R6_7_restr ES ⋙ AlgDB.delta m.toMapping :=
  NatIso.ofComponents
    (fun B => ObjectProperty.isoMk _ (Functor.isoWhiskerRight (eqToIso (collage_comm m).symm) B.obj))
    (fun {B B'} g => by
      apply ObjectProperty.hom_ext
      ext X x
      exact (ConcreteCategory.congr_hom (g.hom.naturality ((eqToIso (collage_comm m).symm).hom.app X)) x).symm)


variable (X : AlgPresentation P.sig)

theorem eqnHoms_mapK (e : Equation P.sig) (he : e ∈ X.eqns)
    (he' : Equation.translateK m.KT.toKHom e ∈ (X.mapK m.KT.toKHom).eqns) :
    AlgPresentation.eqnHoms (Q.Etot ES) (X.mapK m.KT.toKHom) _ he' =
      ((Kf m).map (AlgPresentation.eqnHoms (P.Etot ES) X e he).1,
       (Kf m).map (AlgPresentation.eqnHoms (P.Etot ES) X e he).2) := by
  have h := X.inCtx e he
  obtain ⟨c, s, l, r⟩ := e
  change c = X.ctx at h
  subst h
  have key : ∀ t : Term P.sig X.ctx s, CtxHom.translate m.KT.toKHom (AlgPresentation.singleTo t) =
      AlgPresentation.singleTo (t.translateV m.KT.toKHom) := by
    intro t
    funext s' y
    cases y with
    | zero => rfl
    | succ y => exact nomatch y
  have key2 : ∀ t : Term P.sig X.ctx s, (Kf m).map ((Quotient.functor (homRel (P.Etot ES))).map
      (AlgPresentation.singleTo t)) = (Quotient.functor (homRel (Q.Etot ES))).map
      (AlgPresentation.singleTo (t.translateV m.KT.toKHom)) := by
    intro t
    exact congrArg (Quot.mk _) (key t)
  refine Prod.ext ?_ ?_
  · exact (key2 l).symm
  · exact (key2 r).symm


theorem solSet_mapK (B : Alg (CxtE (Q.Etot ES))) :
    (X.mapK m.KT.toKHom).solSet (Q.Etot ES) B =
      (X.solSet (P.Etot ES) ((Kstar m).obj B) :
        Set (B.obj.obj (AlgPresentation.genObj (Q.Etot ES) (X.mapK m.KT.toKHom)))) := by
  ext a
  constructor
  · intro ha e he
    have h1 := ha _ ⟨e, he, rfl⟩
    have c1 := congrArg Prod.fst (eqnHoms_mapK m X e he ⟨e, he, rfl⟩)
    have c2 := congrArg Prod.snd (eqnHoms_mapK m X e he ⟨e, he, rfl⟩)
    simp only at c1 c2
    exact (congrArg (fun f => B.obj.map f a) c1).symm.trans (h1.trans (congrArg (fun f => B.obj.map f a) c2))
  · intro ha e' he'
    obtain ⟨e, he, rfl⟩ := he'
    have h1 := ha e he
    have c1 := congrArg Prod.fst (eqnHoms_mapK m X e he ⟨e, he, rfl⟩)
    have c2 := congrArg Prod.snd (eqnHoms_mapK m X e he ⟨e, he, rfl⟩)
    simp only at c1 c2
    exact (congrArg (fun f => B.obj.map f a) c1).trans (h1.trans (congrArg (fun f => B.obj.map f a) c2).symm)

noncomputable instance rIsEq (R : SchemaPres S) : (R.R6_7_restr ES).IsEquivalence := by
  have := R.R6_7_faithful ES
  have := R.R6_7_full ES
  have := R.R6_7_essSurj'' ES
  exact {}

noncomputable def rFF (R : SchemaPres S) : (R.R6_7_restr ES).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

/-- the chain of equivalences, `Σ I0 → rQ B` to `Q' → B`. -/
noncomputable def psi (B : Alg (CxtE (Q.Etot ES))) :
    ((AlgDB.Sigma m.toMapping).obj (P.instSem ES X) ⟶ (Q.R6_7_restr ES).obj B) ≃
      (AlgPresentation.quotAlg (Q.Etot ES) (X.mapK m.KT.toKHom) ⟶ B) :=
  ((AlgDB.adjSigma m.toMapping).homEquiv _ _).trans <|
  (Iso.homCongr (Iso.refl (P.instSem ES X)) ((deltaRestrIso m).app B).symm).trans <|
  ((rFF (ES := ES) P).homEquiv (X := AlgPresentation.quotAlg (P.Etot ES) X)
      (Y := (Kstar m).obj B)).symm.trans <|
  (AlgPresentation.homSol (P.Etot ES) X ((Kstar m).obj B)).trans <|
  (Equiv.subtypeEquivRight (fun a => Set.ext_iff.mp (solSet_mapK m X B).symm a)).trans <|
  (AlgPresentation.homSol (Q.Etot ES) (X.mapK m.KT.toKHom) B).symm

theorem psi_comp {B B' : Alg (CxtE (Q.Etot ES))}
    (h : (AlgDB.Sigma m.toMapping).obj (P.instSem ES X) ⟶ (Q.R6_7_restr ES).obj B) (g : B ⟶ B') :
    psi m X B' (h ≫ (Q.R6_7_restr ES).map g) = psi m X B h ≫ g := by
  apply (AlgPresentation.homSol (Q.Etot ES) (X.mapK m.KT.toKHom) B').injective
  apply Subtype.ext
  rw [AlgPresentation.homSol_comp]
  have hs : ∀ (C : Alg (CxtE (Q.Etot ES)))
      (x : (AlgDB.Sigma m.toMapping).obj (P.instSem ES X) ⟶ (Q.R6_7_restr ES).obj C),
      (AlgPresentation.homSol (Q.Etot ES) (X.mapK m.KT.toKHom) C (psi m X C x)).1 =
      (AlgPresentation.homSol (P.Etot ES) X ((Kstar m).obj C)
        ((rFF (ES := ES) P).homEquiv.symm
          (Iso.homCongr (Iso.refl (P.instSem ES X)) ((deltaRestrIso m).app C).symm
            ((AlgDB.adjSigma m.toMapping).homEquiv _ _ x)))).1 := by
    intro C x
    unfold psi
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [hs, hs]
  have e1 := (AlgDB.adjSigma m.toMapping).homEquiv_naturality_right h ((Q.R6_7_restr ES).map g)
  have e2 := (deltaRestrIso m).hom.naturality g
  have e3 : (delta m.toMapping).map ((Q.R6_7_restr ES).map g) ≫ ((deltaRestrIso m).app B').inv =
      ((deltaRestrIso m).app B).inv ≫ (P.R6_7_restr ES).map ((Kstar m).map g) := by
    rw [← cancel_mono ((deltaRestrIso m).hom.app B')]
    rw [Category.assoc, Category.assoc]
    erw [Iso.inv_hom_id, e2]
    rw [← Category.assoc]
    erw [Iso.inv_hom_id]
    simp
  have e4 : ((rFF (ES := ES) P).homEquiv (X := AlgPresentation.quotAlg (P.Etot ES) X)
          (Y := (Kstar m).obj B')).symm
        (((Iso.refl (P.instSem ES X)).homCongr ((deltaRestrIso m).app B').symm)
          (((AlgDB.adjSigma m.toMapping).homEquiv _ _) (h ≫ (Q.R6_7_restr ES).map g))) =
      ((rFF (ES := ES) P).homEquiv (X := AlgPresentation.quotAlg (P.Etot ES) X)
          (Y := (Kstar m).obj B)).symm
        (((Iso.refl (P.instSem ES X)).homCongr ((deltaRestrIso m).app B).symm)
          (((AlgDB.adjSigma m.toMapping).homEquiv _ _) h)) ≫ (Kstar m).map g := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    erw [Functor.FullyFaithful.homEquiv_apply, Functor.map_comp]
    have hb : (P.R6_7_restr ES).map (((rFF (ES := ES) P).homEquiv (X := AlgPresentation.quotAlg (P.Etot ES) X)
          (Y := (Kstar m).obj B)).symm
        (((Iso.refl (P.instSem ES X)).homCongr ((deltaRestrIso m).app B).symm)
          (((AlgDB.adjSigma m.toMapping).homEquiv _ _) h))) =
        ((Iso.refl (P.instSem ES X)).homCongr ((deltaRestrIso m).app B).symm)
          (((AlgDB.adjSigma m.toMapping).homEquiv _ _) h) := (rFF (ES := ES) P).map_preimage _
    erw [hb, e1]
    simp only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Category.assoc]
    erw [e3]
    exact (Category.assoc _ _ _).symm
  rw [e4, AlgPresentation.homSol_comp]
  rfl

noncomputable def remark_7_5Aux (m : PresMor ES P Q) (X : AlgPresentation P.sig) :
    (AlgDB.Sigma m.toMapping).obj (P.instSem ES X) ≅ Q.instSem ES (X.mapK m.KT.toKHom) := by
  let rQ := Q.R6_7_restr ES
  let I := (AlgDB.Sigma m.toMapping).obj (P.instSem ES X)
  let C : Alg (CxtE (Q.Etot ES)) := rQ.asEquivalence.inverse.obj I
  let ε : rQ.obj C ≅ I := rQ.asEquivalence.counitIso.app I
  let e : ∀ B : Alg (CxtE (Q.Etot ES)), (C ⟶ B) ≃
      (AlgPresentation.quotAlg (Q.Etot ES) (X.mapK m.KT.toKHom) ⟶ B) := fun B =>
    ((rFF (ES := ES) Q).homEquiv (X := C) (Y := B)).trans <|
      (Iso.homCongr ε (Iso.refl (rQ.obj B))).trans (psi m X B)
  have e_comp : ∀ {B B' : Alg (CxtE (Q.Etot ES))} (f : C ⟶ B) (g : B ⟶ B'),
      e B' (f ≫ g) = e B f ≫ g := by
    intro B B' f g
    show psi m X B' (Iso.homCongr ε (Iso.refl (rQ.obj B')) (rQ.map (f ≫ g))) =
      psi m X B (Iso.homCongr ε (Iso.refl (rQ.obj B)) (rQ.map f)) ≫ g
    rw [← psi_comp]
    congr 1
  let nat : coyoneda.obj (op C) ≅ coyoneda.obj
      (op (AlgPresentation.quotAlg (Q.Etot ES) (X.mapK m.KT.toKHom))) :=
    NatIso.ofComponents (fun B => (e B).toIso) (by
      intro B B' g
      ext f
      exact e_comp f g)
  let iso : C ≅ AlgPresentation.quotAlg (Q.Etot ES) (X.mapK m.KT.toKHom) :=
    (Coyoneda.fullyFaithful.preimageIso nat).unop.symm
  exact ε.symm ≪≫ rQ.mapIso iso

end AlgDB.Syntax.SchemaPres

namespace AlgDB.Syntax

namespace SchemaPres

variable {S : Signature.{u}} {ES : Set (Equation S)} {P Q : SchemaPres S}

/-- **Remark 7.5**: `Σ_F(⟨Γ | E'⟩) ≅ ⟨F(Γ) | F(E')⟩`. -/
noncomputable def remark_7_5 (m : PresMor ES P Q) (X : AlgPresentation P.sig) :
    (AlgDB.Sigma m.toMapping).obj (P.instSem ES X) ≅ Q.instSem ES (X.mapK m.KT.toKHom) :=
  remark_7_5Aux m X

end SchemaPres
end AlgDB.Syntax
