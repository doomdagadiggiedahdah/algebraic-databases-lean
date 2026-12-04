import AlgDB.Paper.R4_21b_paper
import AlgDB.Paper.R4_14_adj
import AlgDB.Paper.R4_21a

/-!
# Remark 4.21(b) / Appendix B.3: the strict repair `APr/≈ ≃ ATh`

Paper `ref/paper.txt` l.1757-1762 (Def 3.1): an algebraic theory is a cartesian STRICT monoidal
category whose monoid of objects is free on the base sorts; morphisms of `ATh` are product
preserving functors sending base sorts to base sorts. Appendix B.3, first bullet (l.6184-6188): define provable equality of morphisms of APr, show it
is a congruence ≈, and conclude that the quotient APr/≈ is equivalent to ATh.

Encoding. `ATheory` (D3_1s) allows non-strict associators and `ATheory.Hom` preserves finite
products only up to iso; against that weak `ATh` the B.3 equivalence fails (fullness fails). Here `ATh` is read as in Def 3.1 for strict monoidal categories:
objects are strict theories (`ATheory.IsStrict`), morphisms are strict monoidal product preserving
functors (`ATheory.StrictHomProp`: `F [] = []`, `F (X ++ Y) = F X ++ F Y` with the comparison map
the identity), i.e. the full subcategory of `ATheoryStr` (R4_14_adj) on strict theories.
`≈` is `APr.provEq` and `APr/≈` is `APrQ` (R4_21b_paper).
-/

namespace AlgDB.Syntax

open CategoryTheory


namespace RB_3s

open Limits MonoidalCategory CartesianMonoidalCategory FunctorialSemantics

section QsSec
variable (P : APr.{0})

/-- The quotient functor `Cxt_Σ ⥤ Cxt_Σ/E`, identity on objects (contexts). -/
noncomputable def qsF : List (R4_14.CxtTheory P.sig).Srt ⥤ List (Pres.cxtATheory P).Srt where
  obj Γ := Γ
  map {Γ Δ} σ := (Quotient.functor (homRel P.eqns)).map (X := ⟨Γ⟩) (Y := ⟨Δ⟩) σ
  map_id Γ := (Quotient.functor (homRel P.eqns)).map_id (⟨Γ⟩ : Cxt P.sig)
  map_comp {Γ Δ Θ} σ τ := (Quotient.functor (homRel P.eqns)).map_comp
    (X := (⟨Γ⟩ : Cxt P.sig)) (Y := ⟨Δ⟩) (Z := ⟨Θ⟩) σ τ

theorem qsF_pair (X Y : List (R4_14.CxtTheory P.sig).Srt) :
    PreservesLimit (pair X Y) (qsF P) := by
  refine preservesLimit_of_preserves_limit_cone (R4_14.cxtIsLimit P.sig X Y) ?_
  letI := Pres.cxtCat P
  have h := (Pres.concatLimitCone P X Y).isLimit
  exact (isLimitMapConeBinaryFanEquiv (qsF P) _ _).symm h

theorem qsF_pres : PreservesFiniteProducts (qsF P) := by
  have hS : IsTerminal ([] : List (R4_14.CxtTheory P.sig).Srt) := R4_14.cxtNilIsTerminal P.sig
  have hT : IsTerminal ([] : List (Pres.cxtATheory P).Srt) := by
    letI := Pres.cxtCat P
    exact (Pres.nilLimitCone P).isLimit
  have hterm : PreservesLimit (Functor.empty.{0} (List (R4_14.CxtTheory P.sig).Srt)) (qsF P) :=
    preservesTerminal_of_iso (qsF P)
      ((qsF P).mapIso (terminalIsTerminal.uniqueUpToIso hS) ≪≫
        hT.uniqueUpToIso terminalIsTerminal)
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (qsF P) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  have : PreservesLimitsOfShape (Discrete WalkingPair) (qsF P) :=
    ⟨fun {K} => by
      have := qsF_pair P (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)
      exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- The quotient map `Cxt_Σ ⟶ Cxt_Σ/E` as a morphism of theories. -/
noncomputable def qs : R4_14.CxtTheory P.sig ⟶ Pres.cxtATheory P where
  F := qsF P
  preserves := qsF_pres P
  base s := ⟨s, rfl⟩

theorem qs_strict : ATheory.StrictHomProp (qs P) := by
  refine ⟨rfl, fun X Y => ⟨rfl, ?_⟩⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.prodComparison_fst]
    exact (Category.id_comp _).symm
  · rw [CartesianMonoidalCategory.prodComparison_snd]
    exact (Category.id_comp _).symm

end QsSec

section KSec
variable {S T : Signature.{0}}

section
attribute [local instance] R4_14.cxtCat

/-- `Cxt F : Cxt_S ⥤ Cxt_T` for a `KHom` (no equations needed). -/
def cxtMapFunK (F : KHom S T) : List S.Srt ⥤ List T.Srt where
  obj Γ := Γ.map F.onSrt
  map σ := CtxHom.translate F σ
  map_id Γ := CtxHom.translate_id F Γ
  map_comp σ τ := CtxHom.translate_comp F σ τ

theorem cxtMapFunK_fst (F : KHom S T) (X Y : List S.Srt) :
    (cxtMapFunK F).map (Cxt.fst (S := S) ⟨X⟩ ⟨Y⟩) =
      eqToHom (List.map_append (f := F.onSrt) (l₁ := X) (l₂ := Y)) ≫
        Cxt.fst (S := T) ⟨X.map F.onSrt⟩ ⟨Y.map F.onSrt⟩ :=
  eq_eqToHom_of_heq _ _ _ (CtxHom.translate_fst_heq F ⟨X⟩ ⟨Y⟩).symm

theorem cxtMapFunK_snd (F : KHom S T) (X Y : List S.Srt) :
    (cxtMapFunK F).map (Cxt.snd (S := S) ⟨X⟩ ⟨Y⟩) =
      eqToHom (List.map_append (f := F.onSrt) (l₁ := X) (l₂ := Y)) ≫
        Cxt.snd (S := T) ⟨X.map F.onSrt⟩ ⟨Y.map F.onSrt⟩ :=
  eq_eqToHom_of_heq _ _ _ (CtxHom.translate_snd_heq F ⟨X⟩ ⟨Y⟩).symm

theorem cxtMapFunK_pair (F : KHom S T) (X Y : List S.Srt) :
    PreservesLimit (pair X Y) (cxtMapFunK F) := by
  refine preservesLimit_of_preserves_limit_cone (R4_14.cxtIsLimit S X Y) ?_
  refine (isLimitMapConeBinaryFanEquiv (cxtMapFunK F) _ _).symm ?_
  have h : (X.map F.onSrt ++ Y.map F.onSrt) = (X ++ Y).map F.onSrt := List.map_append.symm
  refine IsLimit.ofIsoLimit (R4_14.cxtIsLimit T (X.map F.onSrt) (Y.map F.onSrt))
    (BinaryFan.ext (eqToIso h) ?_ ?_)
  · show _ = eqToHom h ≫ (cxtMapFunK F).map _
    rw [cxtMapFunK_fst]; erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl
  · show _ = eqToHom h ≫ (cxtMapFunK F).map _
    rw [cxtMapFunK_snd]; erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl

theorem cxtMapFunK_pres (F : KHom S T) : PreservesFiniteProducts (cxtMapFunK F) := by
  letI := R4_14.cxtCartesian S
  letI := R4_14.cxtCartesian T
  haveI : HasTerminal (List S.Srt) := (R4_14.cxtNilIsTerminal S).hasTerminal
  haveI : HasTerminal (List T.Srt) := (R4_14.cxtNilIsTerminal T).hasTerminal
  have hT : PreservesLimit (Functor.empty.{0} (List S.Srt)) (cxtMapFunK F) :=
    preservesTerminal_of_iso (cxtMapFunK F)
      ((cxtMapFunK F).mapIso (terminalIsTerminal.uniqueUpToIso (R4_14.cxtNilIsTerminal S)) ≪≫
        (R4_14.cxtNilIsTerminal T).uniqueUpToIso terminalIsTerminal)
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (cxtMapFunK F) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  have : PreservesLimitsOfShape (Discrete WalkingPair) (cxtMapFunK F) :=
    ⟨fun {K} => by
      have := cxtMapFunK_pair F (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)
      exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

end

/-- `Cxt F` as a hom of the free theories. -/
noncomputable def cxtK (F : KHom S T) : R4_14.CxtTheory S ⟶ R4_14.CxtTheory T :=
  { F := cxtMapFunK F
    preserves := cxtMapFunK_pres F
    base := fun s => ⟨F.onSrt s, rfl⟩ }

theorem cxtK_strict (F : KHom S T) : ATheory.StrictHomProp (cxtK F) := by
  refine ⟨rfl, fun X Y => ⟨List.map_append, ?_⟩⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.prodComparison_fst]
    exact (cxtMapFunK_fst F X Y).trans (by rfl)
  · rw [CartesianMonoidalCategory.prodComparison_snd]
    exact (cxtMapFunK_snd F X Y).trans (by rfl)

end KSec

section NatSec
variable {P Q : APr.{0}}

/-- Naturality of the quotient maps: `Cxt_Σ ⥤ Cxt_Σ/E ⥤ Cxt_Σ'/E'` equals `Cxt_Σ ⥤ Cxt_Σ' ⥤ Cxt_Σ'/E'`. -/
theorem qs_nat (F : P ⟶ Q) :
    qsF P ⋙ cxtMapL F = (cxtK F.toKHom).F ⋙ qsF Q := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y σ => ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Every morphism of `Cxt_Σ/E` is the image of a context morphism. -/
theorem qs_rep {X Y : List (Pres.cxtATheory P).Srt} (f : X ⟶ Y) :
    ∃ σ : (⟨X⟩ : Cxt P.sig) ⟶ ⟨Y⟩, (qsF P).map (X := X) (Y := Y) σ = f :=
  ⟨Quot.out f, Quot.out_eq f⟩

/-- Homs out of `Cxt_Σ/E` are determined by their precomposition with the quotient map. -/
theorem qs_epi {𝒯 : ATheory.{0}} (G1 G2 : Pres.cxtATheory P ⟶ 𝒯)
    (h : qsF P ⋙ G1.F = qsF P ⋙ G2.F) : G1 = G2 := by
  refine atHom_ext (Functor.hext (fun X => Functor.congr_obj h X) (fun X Y f => ?_))
  obtain ⟨σ, rfl⟩ := qs_rep (P := P) f
  exact R4_21b_map_congr h (X := X) (Y := Y) σ

end NatSec

section FaithSec

theorem tV_app_vars {S T : Signature.{0}} (F : KHom S T) (σ : S.Sym) :
    (Term.app σ (fun _ x => Term.var x) : Term S (S.dom σ) (S.cod σ)).translateV F =
      F.onSym σ := by
  have hc : CtxHom.ofMap F.onSrt (S.dom σ) (fun _ x => Term.var (Var.map F.onSrt x)) =
      CtxHom.id ((S.dom σ).map F.onSrt) := by
    funext _ z
    exact ofMap_var_eq (Δ := (S.dom σ).map F.onSrt) F.onSrt (S.dom σ)
      (fun _ x => Var.map F.onSrt x) (fun _ z' => z') (fun _ x => rfl) z
  show (F.onSym σ).subst (CtxHom.ofMap F.onSrt (S.dom σ)
      (fun _ y => Term.var (Var.map F.onSrt y))) = F.onSym σ
  rw [hc]
  exact Term.subst_id _

theorem cxtHom_onSrt' {P Q : APr.{0}} (F : P ⟶ Q) (s : P.sig.Srt) :
    ATheory.Hom.onSrt (cxtHom F) s = F.toKHom.onSrt s := by
  have h := ATheory.Hom.obj_singleton (cxtHom F) s
  have h2 : [F.toKHom.onSrt s] = [ATheory.Hom.onSrt (cxtHom F) s] := h
  exact (List.singleton_inj.1 h2).symm

theorem prov_of_cxtHom {P Q : APr.{0}} (F G : P ⟶ Q) (h : cxtHom F = cxtHom G) :
    APr.provEq F G := by
  have hs : F.toKHom.onSrt = G.toKHom.onSrt := by
    funext s
    rw [← cxtHom_onSrt' F s, ← cxtHom_onSrt' G s, h]
  obtain ⟨⟨fs, fy⟩, fr⟩ := F
  obtain ⟨⟨gs, gy⟩, gr⟩ := G
  obtain rfl : fs = gs := hs
  refine ⟨rfl, fun σ => ?_⟩
  show Provable Q.eqns (fy σ) (gy σ)
  have hF : cxtMapL (⟨⟨fs, fy⟩, fr⟩ : P ⟶ Q) = cxtMapL (⟨⟨fs, gy⟩, gr⟩ : P ⟶ Q) :=
    congrArg ATheory.Hom.F h
  let M : (⟨P.sig.dom σ⟩ : Cxt P.sig) ⟶ ⟨[P.sig.cod σ]⟩ :=
    singleCxt (Term.app σ (fun _ x => Term.var x))
  have hm : (cxtMapL (⟨⟨fs, fy⟩, fr⟩ : P ⟶ Q)).map ((qsF P).map (X := P.sig.dom σ) (Y := [P.sig.cod σ]) M) =
      (cxtMapL (⟨⟨fs, gy⟩, gr⟩ : P ⟶ Q)).map ((qsF P).map (X := P.sig.dom σ) (Y := [P.sig.cod σ]) M) :=
    eq_of_heq (R4_21b_map_congr hF _)
  have hm2 : (qsF Q).map (X := (P.sig.dom σ).map fs) (Y := [P.sig.cod σ].map fs)
        (CtxHom.translate (⟨fs, fy⟩ : KHom P.sig Q.sig) M) =
      (qsF Q).map (X := (P.sig.dom σ).map fs) (Y := [P.sig.cod σ].map fs)
        (CtxHom.translate (⟨fs, gy⟩ : KHom P.sig Q.sig) M) := hm
  have hm3 := (Quotient.functor_map_eq_iff (homRel Q.eqns) _ _).1 hm2 (s := fs (P.sig.cod σ)) Var.zero
  have e1 : (CtxHom.translate (⟨fs, fy⟩ : KHom P.sig Q.sig) M) Var.zero =
      fy σ := tV_app_vars (⟨fs, fy⟩ : KHom P.sig Q.sig) σ
  have e2 : (CtxHom.translate (⟨fs, gy⟩ : KHom P.sig Q.sig) M) Var.zero =
      gy σ := tV_app_vars (⟨fs, gy⟩ : KHom P.sig Q.sig) σ
  exact (congrArg₂ (fun a b => Provable Q.eqns a b) e1 e2).mp hm3

end FaithSec

section FullSec

theorem sym_eq_of_heq {𝒯 : ATheory.{0}} {l1 l2 : List 𝒯.Srt} {c1 c2 : 𝒯.Srt}
    (x1 : l1 ⟶ [c1]) (x2 : l2 ⟶ [c2]) (hl : l1 = l2) (hc : c1 = c2) (hx : HEq x1 x2) :
    (⟨l1, c1, x1⟩ : (ATheory.underlyingSig 𝒯).Sym) = ⟨l2, c2, x2⟩ := by
  subst hl; subst hc; obtain rfl := eq_of_heq hx; rfl

/-- Two strict homs out of a free theory with the same values on generators give the same
signature morphism under the adjunction bijection. -/
theorem toFunA_ext_of_hmap {S : Signature.{0}} {𝒯 : ATheory.{0}}
    {a b : R4_14.CxtTheory S ⟶ 𝒯}
    (ha : ATheory.StrictHomProp a) (hb : ATheory.StrictHomProp b)
    (ho : ∀ s, a.onSrt s = b.onSrt s)
    (hm : ∀ σ : S.Sym, HEq (a.F.map (X := S.dom σ) (Y := [S.cod σ])
        (singleCxt (Term.app σ fun _ x => Term.var x)))
      (b.F.map (X := S.dom σ) (Y := [S.cod σ])
        (singleCxt (Term.app σ fun _ x => Term.var x)))) :
    R4_14.toFunA a = R4_14.toFunA b := by
  refine ATheory.sigHom_ext _ _ (funext ho) (funext fun σ => ?_)
  rw [R4_14.toFunA_onSym, R4_14.toFunA_onSym]
  refine sym_eq_of_heq _ _ (by rw [funext ho]) (ho _) ?_
  rw [R4_14.strict_objIso_inv ha, R4_14.strict_objIso_inv hb]
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff,
    heq_comp_eqToHom_iff]
  exact hm σ

end FullSec

section FullSec2
variable {P Q : APr.{0}}

/-- A chosen context-morphism representative of a morphism of `Cxt_Σ/E`. -/
noncomputable def qsRepr {X Y : List (Pres.cxtATheory Q).Srt} (f : X ⟶ Y) :
    (⟨X⟩ : Cxt Q.sig) ⟶ ⟨Y⟩ := Classical.choose (qs_rep f)

theorem qsRepr_spec {X Y : List (Pres.cxtATheory Q).Srt} (f : X ⟶ Y) :
    (qsF Q).map (X := X) (Y := Y) (qsRepr f) = f := Classical.choose_spec (qs_rep f)

/-- The value of a hom out of the free theory on the generator `σ`. -/
noncomputable def mSym (K : R4_14.CxtTheory P.sig ⟶ Pres.cxtATheory Q) (σ : P.sig.Sym) :
    (P.sig.dom σ).map K.onSrt ⟶ [K.onSrt (P.sig.cod σ)] :=
  (K.objIso (P.sig.dom σ)).inv ≫ K.F.map (X := P.sig.dom σ) (Y := [P.sig.cod σ])
    (singleCxt (Term.app σ fun _ x => Term.var x)) ≫ eqToHom (K.obj_singleton _)

/-- The `KHom` determined by a hom out of the free theory. -/
noncomputable def kF (K : R4_14.CxtTheory P.sig ⟶ Pres.cxtATheory Q) : KHom P.sig Q.sig where
  onSrt := K.onSrt
  onSym σ := (qsRepr (mSym K σ)) Var.zero

theorem singleCxt_apply_zero {Γ : Ctx Q.sig} {c : Q.sig.Srt} (r : (⟨Γ⟩ : Cxt Q.sig) ⟶ ⟨[c]⟩) :
    singleCxt (r Var.zero) = r := by
  funext s' x
  cases x with
  | zero => rfl
  | succ y => cases y

theorem qsF_kF_single (K : R4_14.CxtTheory P.sig ⟶ Pres.cxtATheory Q) (σ : P.sig.Sym) :
    (qsF Q).map (X := (P.sig.dom σ).map K.onSrt) (Y := [K.onSrt (P.sig.cod σ)])
      (singleCxt ((kF K).onSym σ)) = mSym K σ := by
  have := singleCxt_apply_zero (qsRepr (mSym K σ))
  show (qsF Q).map (singleCxt ((qsRepr (mSym K σ)) Var.zero)) = _
  exact (congrArg (fun r => (qsF Q).map (X := (P.sig.dom σ).map K.onSrt)
    (Y := [K.onSrt (P.sig.cod σ)]) r) this).trans (qsRepr_spec _)

theorem cxtK_single {S T : Signature.{0}} (F : KHom S T) (σ : S.Sym) :
    (cxtK F).F.map (X := S.dom σ) (Y := [S.cod σ]) (singleCxt (Term.app σ fun _ x => Term.var x)) =
      singleCxt (F.onSym σ) := by
  funext s' x
  cases x with
  | zero => exact tV_app_vars F σ
  | succ y => cases y

theorem full_key (K : R4_14.CxtTheory P.sig ⟶ Pres.cxtATheory Q) (hK : ATheory.StrictHomProp K) :
    K = cxtK (kF K) ≫ qs Q := by
  have hb : ATheory.StrictHomProp (cxtK (kF K) ≫ qs Q) :=
    MorphismProperty.comp_mem _ _ _ (cxtK_strict _) (qs_strict Q)
  refine R4_14.toFunA_inj hK hb (toFunA_ext_of_hmap hK hb ?_ ?_)
  · intro s
    have h : [(kF K).onSrt s] = [ATheory.Hom.onSrt (cxtK (kF K) ≫ qs Q) s] :=
      (cxtK (kF K) ≫ qs Q).obj_singleton s
    exact List.singleton_inj.1 h
  · intro σ
    have e1 : (cxtK (kF K) ≫ qs Q).F.map (X := P.sig.dom σ) (Y := [P.sig.cod σ])
        (singleCxt (Term.app σ fun _ x => Term.var x)) = mSym K σ := by
      show (qsF Q).map ((cxtK (kF K)).F.map (X := P.sig.dom σ) (Y := [P.sig.cod σ])
        (singleCxt (Term.app σ fun _ x => Term.var x))) = _
      rw [cxtK_single]
      exact qsF_kF_single K σ
    rw [e1]
    unfold mSym
    rw [R4_14.strict_objIso_inv hK]
    exact (heq_eqToHom_comp_iff _ _ _).2 ((heq_comp_eqToHom_iff _ _ _).2 HEq.rfl)

theorem kF_resp (H : Pres.cxtATheory P ⟶ Pres.cxtATheory Q) (hH : ATheory.StrictHomProp H) :
    (kF (qs P ≫ H)).Resp P.eqns Q.eqns := by
  intro e he
  have hK : ATheory.StrictHomProp (qs P ≫ H) :=
    MorphismProperty.comp_mem _ _ _ (qs_strict P) hH
  have key := full_key (qs P ≫ H) hK
  have h1 : (qsF P).map (X := e.ctx) (Y := [e.srt]) (singleCxt e.lhs) =
      (qsF P).map (X := e.ctx) (Y := [e.srt]) (singleCxt e.rhs) := by
    refine (Quotient.functor_map_eq_iff (homRel P.eqns) _ _).2 ?_
    intro s x
    cases x with
    | zero => exact Provable.ax e he
    | succ y => cases y
  have h2 : (qs P ≫ H).F.map (X := e.ctx) (Y := [e.srt]) (singleCxt e.lhs) =
      (qs P ≫ H).F.map (X := e.ctx) (Y := [e.srt]) (singleCxt e.rhs) := congrArg H.F.map h1
  have h3 := fun {X Y : List (R4_14.CxtTheory P.sig).Srt} (f : X ⟶ Y) =>
    R4_21b_map_congr (congrArg ATheory.Hom.F key) f
  have h4 := ((h3 (singleCxt e.lhs)).symm.trans ((heq_of_eq h2).trans (h3 (singleCxt e.rhs))))
  have h5 := eq_of_heq h4
  have h6 : (qsF Q).map (X := e.ctx.map (kF (qs P ≫ H)).onSrt)
        (Y := [e.srt].map (kF (qs P ≫ H)).onSrt)
        (CtxHom.translate (kF (qs P ≫ H)) (singleCxt e.lhs)) =
      (qsF Q).map (X := e.ctx.map (kF (qs P ≫ H)).onSrt)
        (Y := [e.srt].map (kF (qs P ≫ H)).onSrt)
        (CtxHom.translate (kF (qs P ≫ H)) (singleCxt e.rhs)) := h5
  exact (Quotient.functor_map_eq_iff (homRel Q.eqns) _ _).1 h6 Var.zero

theorem full_aux (H : Pres.cxtATheory P ⟶ Pres.cxtATheory Q) (hH : ATheory.StrictHomProp H) :
    ∃ F : P ⟶ Q, cxtHom F = H := by
  have hK : ATheory.StrictHomProp (qs P ≫ H) :=
    MorphismProperty.comp_mem _ _ _ (qs_strict P) hH
  refine ⟨⟨kF (qs P ≫ H), kF_resp H hH⟩, ?_⟩
  refine qs_epi _ _ ?_
  have key := congrArg ATheory.Hom.F (full_key (qs P ≫ H) hK)
  have n := qs_nat (P := P) (Q := Q) ⟨kF (qs P ≫ H), kF_resp H hH⟩
  exact n.trans key.symm

end FullSec2

section EssSec
open R4_21a

variable (𝒯 : ATheory.{0})

/-- `G : Cxt(canon 𝒯) ⥤ 𝒯` on the nose (identity on objects). -/
noncomputable def GF : List (Pres.cxtATheory (canonPres 𝒯)).Srt ⥤ List 𝒯.Srt :=
  Pres.obFunctor (canonPres 𝒯) ⋙ R4_21a_Gq 𝒯

/-- `H : 𝒯 ⥤ Cxt(canon 𝒯)` on the nose (identity on objects). -/
noncomputable def HF : List 𝒯.Srt ⥤ List (Pres.cxtATheory (canonPres 𝒯)).Srt where
  obj Γ := Γ
  map g := (R4_21a_Hq 𝒯).map g
  map_id Γ := (R4_21a_Hq 𝒯).map_id Γ
  map_comp g h := (R4_21a_Hq 𝒯).map_comp g h

theorem HF_comp_ob : HF 𝒯 ⋙ Pres.obFunctor (canonPres 𝒯) = R4_21a_Hq 𝒯 := rfl

theorem HF_GF : HF 𝒯 ⋙ GF 𝒯 = 𝟭 _ := by
  have : HF 𝒯 ⋙ GF 𝒯 = (HF 𝒯 ⋙ Pres.obFunctor (canonPres 𝒯)) ⋙ R4_21a_Gq 𝒯 := rfl
  rw [this, HF_comp_ob]
  exact R4_21a_Gq_Hq 𝒯

instance Gq_equiv : (R4_21a_Gq 𝒯).IsEquivalence :=
  Functor.IsEquivalence.mk' (R4_21a_Hq 𝒯) (eqToIso (R4_21a_Hq_Gq 𝒯).symm)
    (eqToIso (R4_21a_Gq_Hq 𝒯))

instance GF_equiv : (GF 𝒯).IsEquivalence := by
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (Pres.obFunctor (canonPres 𝒯)) (R4_21a_Gq 𝒯)
    (Pres.obFunctor_isEquivalence _) (Gq_equiv 𝒯)

instance HF_equiv : (HF 𝒯).IsEquivalence := by
  have h1 : (HF 𝒯 ⋙ Pres.obFunctor (canonPres 𝒯)).IsEquivalence := by
    rw [HF_comp_ob]
    exact Functor.IsEquivalence.mk' (R4_21a_Gq 𝒯) (eqToIso (R4_21a_Gq_Hq 𝒯).symm)
      (eqToIso (R4_21a_Hq_Gq 𝒯))
  exact Functor.isEquivalence_of_comp_right (HF 𝒯) (Pres.obFunctor (canonPres 𝒯))

instance GF_pres : PreservesFiniteProducts (GF 𝒯) := inferInstance
instance HF_pres : PreservesFiniteProducts (HF 𝒯) := inferInstance

end EssSec

section EssSec2
open R4_21a

set_option allowUnsafeReducibility true in
attribute [local reducible] ATheory.underlyingSig

variable (𝒯 : ATheory.{0})

theorem pi_fst (hT : 𝒯.IsStrict) (X Y : List 𝒯.Srt) {s : 𝒯.Srt} (x : Var X s) :
    eqToHom (𝒯.tensor_eq X Y) ≫ R4_21a_pi 𝒯 (x.inl Y) = fst X Y ≫ R4_21a_pi 𝒯 x := by
  have key := R4_14.ctxObj_fst hT (canonStruct 𝒯).sort X Y x
  have hA := R4_21a_hobj 𝒯 X
  have hB := R4_21a_hobj 𝒯 Y
  have g := R4_14.eqToHom_fst_gen (𝒯 := 𝒯) hA.symm hB.symm (by rw [hA, hB])
  unfold R4_21a_pi termHom
  simp only [Term.interp_var]
  have g2 := congrArg (· ≫ ctxProj (canonStruct 𝒯).sort x) g
  simp only [Category.assoc] at g2
  refine Eq.trans ?_ g2
  rw [← key]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
  rfl

theorem pi_snd (hT : 𝒯.IsStrict) (X Y : List 𝒯.Srt) {s : 𝒯.Srt} (y : Var Y s) :
    eqToHom (𝒯.tensor_eq X Y) ≫ R4_21a_pi 𝒯 (y.inr X) = snd X Y ≫ R4_21a_pi 𝒯 y := by
  have key := R4_14.ctxObj_snd hT (canonStruct 𝒯).sort X Y y
  have hA := R4_21a_hobj 𝒯 X
  have hB := R4_21a_hobj 𝒯 Y
  have g := R4_14.eqToHom_snd_gen (𝒯 := 𝒯) hA.symm hB.symm (by rw [hA, hB])
  unfold R4_21a_pi termHom
  simp only [Term.interp_var]
  have g2 := congrArg (· ≫ ctxProj (canonStruct 𝒯).sort y) g
  simp only [Category.assoc] at g2
  refine Eq.trans ?_ g2
  rw [← key]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
  rfl

end EssSec2

section EssSec3
open R4_21a

set_option allowUnsafeReducibility true in
attribute [local reducible] ATheory.underlyingSig

variable (𝒯 : ATheory.{0})

/-- `G` as a morphism of `ATh`. -/
noncomputable def GH : Pres.cxtATheory (canonPres 𝒯) ⟶ 𝒯 where
  F := GF 𝒯
  preserves := inferInstance
  base s := ⟨s, rfl⟩

/-- `H` as a morphism of `ATh`. -/
noncomputable def HH : 𝒯 ⟶ Pres.cxtATheory (canonPres 𝒯) where
  F := HF 𝒯
  preserves := inferInstance
  base s := ⟨s, rfl⟩

theorem GH_strict (hT : 𝒯.IsStrict) : ATheory.StrictHomProp (GH 𝒯) := by
  refine ⟨𝒯.unit_eq.symm, fun X Y => ⟨(𝒯.tensor_eq X Y).symm, ?_⟩⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.prodComparison_fst]
    refine R4_21a_ext 𝒯 _ _ fun s x => ?_
    refine (R4_21a_G_pi 𝒯 (Cxt.fst ⟨X⟩ ⟨Y⟩) x).trans ?_
    refine Eq.trans ?_ ((congrArg (fun m => eqToHom (𝒯.tensor_eq X Y).symm ≫ m)
      (pi_fst 𝒯 hT X Y x)).trans (Category.assoc _ _ _).symm)
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  · rw [CartesianMonoidalCategory.prodComparison_snd]
    refine R4_21a_ext 𝒯 _ _ fun s x => ?_
    refine (R4_21a_G_pi 𝒯 (Cxt.snd ⟨X⟩ ⟨Y⟩) x).trans ?_
    refine Eq.trans ?_ ((congrArg (fun m => eqToHom (𝒯.tensor_eq X Y).symm ≫ m)
      (pi_snd 𝒯 hT X Y x)).trans (Category.assoc _ _ _).symm)
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

end EssSec3

section EssSec4
open R4_21a

set_option allowUnsafeReducibility true in
attribute [local reducible] ATheory.underlyingSig

variable (𝒯 : ATheory.{0})

theorem GF_HF_map {X Y : List 𝒯.Srt} (f : X ⟶ Y) : (GF 𝒯).map ((HF 𝒯).map f) = f := by
  have := Functor.congr_hom (HF_GF 𝒯) f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

theorem HH_strict (hT : 𝒯.IsStrict) : ATheory.StrictHomProp (HH 𝒯) := by
  have hG := GH_strict 𝒯 hT
  refine ⟨𝒯.unit_eq, fun X Y => ⟨𝒯.tensor_eq X Y, ?_⟩⟩
  obtain ⟨hh, hpc⟩ := hG.2 (X : List (Pres.cxtATheory (canonPres 𝒯)).Srt)
    (Y : List (Pres.cxtATheory (canonPres 𝒯)).Srt)
  have h1 := CartesianMonoidalCategory.prodComparison_fst (GH 𝒯).F
    (X : List (Pres.cxtATheory (canonPres 𝒯)).Srt) (Y : List (Pres.cxtATheory (canonPres 𝒯)).Srt)
  have h2 := CartesianMonoidalCategory.prodComparison_snd (GH 𝒯).F
    (X : List (Pres.cxtATheory (canonPres 𝒯)).Srt) (Y : List (Pres.cxtATheory (canonPres 𝒯)).Srt)
  rw [hpc] at h1 h2
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.prodComparison_fst]
    refine (GF 𝒯).map_injective ?_
    rw [Functor.map_comp]
    erw [eqToHom_map]
    refine (GF_HF_map 𝒯 _).trans ?_
    refine Eq.trans ?_ (congrArg (fun m => eqToHom _ ≫ m) h1)
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  · rw [CartesianMonoidalCategory.prodComparison_snd]
    refine (GF 𝒯).map_injective ?_
    rw [Functor.map_comp]
    erw [eqToHom_map]
    refine (GF_HF_map 𝒯 _).trans ?_
    refine Eq.trans ?_ (congrArg (fun m => eqToHom _ ≫ m) h2)
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

end EssSec4

section EssSec5
open R4_21a

set_option allowUnsafeReducibility true in
attribute [local reducible] ATheory.underlyingSig

variable (𝒯 : ATheory.{0})

theorem GF_HF : GF 𝒯 ⋙ HF 𝒯 = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y f => ?_)
  have := Functor.congr_hom (R4_21a_Hq_Gq 𝒯) ((Pres.obFunctor (canonPres 𝒯)).map f)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this ⊢
  exact this

end EssSec5

end RB_3s

/-- Paper Def 3.1 `ATh` with strict data: strict theories and strict homs. -/
abbrev AThStrict : Type 1 :=
  ObjectProperty.FullSubcategory (fun T : ATheoryStr.{0} => T.obj.IsStrict)

/-- `Cxt` of an `APr` morphism is a strict hom. -/
theorem cxtFunctorATh_map_strict {P Q : APr.{0}} (F : P ⟶ Q) :
    ATheory.StrictHomProp (cxtFunctorATh.map F) := by
  refine ⟨rfl, fun X Y => ⟨List.map_append, ?_⟩⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.prodComparison_fst]
    exact eq_eqToHom_of_heq _ _ _ (heq_Qmap Q.eqns List.map_append rfl
      (CtxHom.translate_fst_heq F.toKHom ⟨X⟩ ⟨Y⟩)).symm
  · rw [CartesianMonoidalCategory.prodComparison_snd]
    exact eq_eqToHom_of_heq _ _ _ (heq_Qmap Q.eqns List.map_append rfl
      (CtxHom.translate_snd_heq F.toKHom ⟨X⟩ ⟨Y⟩)).symm

/-- `Cxt : APr ⥤ ATh` with values in strict theories and strict homs. -/
noncomputable def cxtFunctorAThStrict : APr.{0} ⥤ AThStrict where
  obj P := ⟨⟨cxtFunctorATh.obj P⟩, cxtFunctorATh_isStrict P⟩
  map F := ObjectProperty.homMk ⟨cxtFunctorATh.map F, cxtFunctorATh_map_strict F⟩
  map_id P := by ext1; exact WideSubcategory.hom_ext _ (cxtFunctorATh.map_id P)
  map_comp F G := by ext1; exact WideSubcategory.hom_ext _ (cxtFunctorATh.map_comp F G)

/-- The induced functor `APr/≈ ⥤ ATh` (strict). -/
noncomputable def APrQ.cxtStrict : APrQ ⥤ AThStrict :=
  CategoryTheory.Quotient.lift APr.provEq cxtFunctorAThStrict (fun _ _ F G h => by
    ext1; exact WideSubcategory.hom_ext _ (APr.provEq_cxt F G h))

section Equiv
open CategoryTheory

theorem cxtStrict_functor_map {P Q : APr.{0}} (F : P ⟶ Q) :
    APrQ.cxtStrict.map ((Quotient.functor APr.provEq).map F) = cxtFunctorAThStrict.map F :=
  Quotient.lift_map_functor_map _ _ _ F

instance cxtStrict_full : APrQ.cxtStrict.Full where
  map_surjective := by
    intro X Y f
    obtain ⟨P⟩ := X
    obtain ⟨Q⟩ := Y
    obtain ⟨F, hF⟩ := RB_3s.full_aux (P := P) (Q := Q) f.hom.1 f.hom.2
    refine ⟨(Quotient.functor APr.provEq).map F, ?_⟩
    rw [cxtStrict_functor_map]
    ext1
    exact WideSubcategory.hom_ext _ hF

instance cxtStrict_faithful : APrQ.cxtStrict.Faithful where
  map_injective := by
    intro X Y f g h
    obtain ⟨P⟩ := X
    obtain ⟨Q⟩ := Y
    obtain ⟨F, rfl⟩ := (Quotient.functor APr.provEq).map_surjective f
    obtain ⟨G, rfl⟩ := (Quotient.functor APr.provEq).map_surjective g
    rw [cxtStrict_functor_map, cxtStrict_functor_map] at h
    have h' : cxtHom F = cxtHom G := congrArg (fun k => k.hom.1) h
    exact CategoryTheory.Quotient.sound _ (RB_3s.prov_of_cxtHom F G h')

end Equiv

open CategoryTheory in
noncomputable def cxtStrict_iso (T : AThStrict) :
    APrQ.cxtStrict.obj ⟨R4_21a.canonPres T.obj.obj⟩ ≅ T where
  hom := ObjectProperty.homMk ⟨RB_3s.GH T.obj.obj, RB_3s.GH_strict _ T.property⟩
  inv := ObjectProperty.homMk ⟨RB_3s.HH T.obj.obj, RB_3s.HH_strict _ T.property⟩
  hom_inv_id := by
    ext1
    exact WideSubcategory.hom_ext _ (atHom_ext (RB_3s.GF_HF T.obj.obj))
  inv_hom_id := by
    ext1
    exact WideSubcategory.hom_ext _ (atHom_ext (RB_3s.HF_GF T.obj.obj))

open CategoryTheory in
instance cxtStrict_essSurj : APrQ.cxtStrict.EssSurj where
  mem_essImage T := ⟨⟨R4_21a.canonPres T.obj.obj⟩, ⟨cxtStrict_iso T⟩⟩

/-- **Appendix B.3 (first bullet), strict repair of Remark 4.21(b)**: `APr/≈ ≃ ATh`. -/
theorem RB_3_strict_equivalence : APrQ.cxtStrict.IsEquivalence :=
  { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }

/-- The same as data: an equivalence of categories `APr/≈ ≌ ATh` whose functor is `Cxt`. -/
theorem RB_3_strict_equiv_nonempty :
    ∃ e : APrQ ≌ AThStrict, Nonempty (e.functor ≅ APrQ.cxtStrict) := by
  have := RB_3_strict_equivalence
  exact ⟨APrQ.cxtStrict.asEquivalence, ⟨CategoryTheory.Iso.refl _⟩⟩

end AlgDB.Syntax
