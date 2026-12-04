import AlgDB.Paper.RB_1_paper

/-!
# Remark 4.21 (second half), erratum draft

Paper `ref/paper.txt` l.2116-2122: "`Cxt : APr → ATh` is fully faithful, and hence an equivalence".
Appendix B.1/B.2 (l.6165-6173): false, `Cxt` is not faithful. Appendix B.3 first bullet
(l.6188-6191): define provable equality `≈` of `APr`-morphisms, show it is a congruence, and then
`APr/≈ ≃ ATh`.
-/

namespace AlgDB.Syntax

open CategoryTheory

/-- The literal claim of Remark 4.21: `Cxt : APr ⥤ ATh` is fully faithful and an equivalence. -/
def R4_21b_paper_claim : Prop :=
  (Functor.Full cxtFunctorATh.{0} ∧ Functor.Faithful cxtFunctorATh.{0}) ∧
    cxtFunctorATh.{0}.IsEquivalence

/-- Erratum B.2: the literal claim fails (`Cxt` is not faithful). -/
theorem R4_21b_paper_claim_false : ¬ R4_21b_paper_claim := by
  intro h
  obtain ⟨⟨_, hf⟩, _⟩ := h
  exact cxtFunctorATh_not_faithful hf

/-- Provable equality `≈` of `APr`-morphisms (paper B.3, first bullet): same map on sorts and
each function symbol is sent to terms provably equal under the target's equations. -/
def APr.provEq : HomRel APr.{0} := fun _ Q F G =>
  ∃ h : F.toKHom.onSrt = G.toKHom.onSrt,
    ∀ f, Provable Q.eqns (F.toKHom.onSym f) (h ▸ G.toKHom.onSym f)

section R4_21b_helpers

variable {S T U O : Signature.{0}}

/-- Translating a term along `⟨fs, F⟩` and `⟨fs, G⟩` gives provably equal terms when the symbol
images are provably equal. -/
theorem R4_21b_key {E' : Set (Equation T)} (fs : S.Srt → T.Srt)
    (F G : ∀ f : S.Sym, Term T ((S.dom f).map fs) (fs (S.cod f)))
    (hs : ∀ f, Provable E' (F f) (G f)) {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    Provable E' (t.translateV ⟨fs, F⟩) (t.translateV ⟨fs, G⟩) := by
  induction t with
  | var x => exact .refl _
  | app f a ih =>
    refine .trans (Provable.subst_right (F f) fun _ z => ofMap_provable fs (S.dom f) _ _ ih z) ?_
    exact Provable.subst (hs f) _

theorem R4_21b_translate {E' : Set (Equation T)} (fs : S.Srt → T.Srt)
    (F G : ∀ f : S.Sym, Term T ((S.dom f).map fs) (fs (S.cod f)))
    (hs : ∀ f, Provable E' (F f) (G f)) {Γ : Ctx S} {Δ : Ctx T}
    (ρ : ∀ ⦃s : S.Srt⦄, Var Γ s → Term T Δ (fs s)) {s : S.Srt} (t : Term S Γ s) :
    Provable E' (t.translate ⟨fs, F⟩ ρ) (t.translate ⟨fs, G⟩ ρ) := by
  rw [Term.translate_eq_subst, Term.translate_eq_subst]
  exact .subst (R4_21b_key fs F G hs t) _

theorem R4_21b_refl {E' : Set (Equation T)} (F : KHom S T) :
    ∃ h : F.onSrt = F.onSrt, ∀ f, Provable E' (F.onSym f) (h ▸ F.onSym f) :=
  ⟨rfl, fun f => .refl _⟩

theorem R4_21b_symm {E' : Set (Equation T)} (F G : KHom S T) (h : F.onSrt = G.onSrt)
    (hs : ∀ f, Provable E' (F.onSym f) (h ▸ G.onSym f)) :
    ∃ h' : G.onSrt = F.onSrt, ∀ f, Provable E' (G.onSym f) (h' ▸ F.onSym f) := by
  obtain ⟨fs, fy⟩ := F
  obtain ⟨gs, gy⟩ := G
  obtain rfl : fs = gs := h
  exact ⟨rfl, fun f => .symm (hs f)⟩

theorem R4_21b_trans {E' : Set (Equation T)} (F G H : KHom S T)
    (h1 : F.onSrt = G.onSrt) (hs1 : ∀ f, Provable E' (F.onSym f) (h1 ▸ G.onSym f))
    (h2 : G.onSrt = H.onSrt) (hs2 : ∀ f, Provable E' (G.onSym f) (h2 ▸ H.onSym f)) :
    ∃ h' : F.onSrt = H.onSrt, ∀ f, Provable E' (F.onSym f) (h' ▸ H.onSym f) := by
  obtain ⟨fs, fy⟩ := F
  obtain ⟨gs, gy⟩ := G
  obtain ⟨hs', hy⟩ := H
  obtain rfl : fs = gs := h1
  obtain rfl : fs = hs' := h2
  exact ⟨rfl, fun f => .trans (hs1 f) (hs2 f)⟩

theorem R4_21b_compL {E' : Set (Equation T)} (K : KHom O S) (F G : KHom S T)
    (h : F.onSrt = G.onSrt) (hs : ∀ f, Provable E' (F.onSym f) (h ▸ G.onSym f)) :
    ∃ h' : (K.comp F).onSrt = (K.comp G).onSrt,
      ∀ f, Provable E' ((K.comp F).onSym f) (h' ▸ (K.comp G).onSym f) := by
  obtain ⟨fs, fy⟩ := F
  obtain ⟨gs, gy⟩ := G
  obtain rfl : fs = gs := h
  exact ⟨rfl, fun f => R4_21b_translate fs fy gy (fun f => hs f) _ (K.onSym f)⟩

theorem R4_21b_compR {E : Set (Equation T)} {E' : Set (Equation U)} (H : KHom T U)
    (hH : H.Resp E E') (F G : KHom S T) (h : F.onSrt = G.onSrt)
    (hs : ∀ f, Provable E (F.onSym f) (h ▸ G.onSym f)) :
    ∃ h' : (F.comp H).onSrt = (G.comp H).onSrt,
      ∀ f, Provable E' ((F.comp H).onSym f) (h' ▸ (G.comp H).onSym f) := by
  obtain ⟨fs, fy⟩ := F
  obtain ⟨gs, gy⟩ := G
  obtain rfl : fs = gs := h
  exact ⟨rfl, fun f => Provable.translate hH _ (hs f)⟩

/-- Equal functors agree on morphisms (no `eqToHom` needed). -/
theorem R4_21b_map_congr {A : Type*} [Category A] {B : Type*} [Category B] {F G : A ⥤ B}
    (h : F = G) {X Y : A} (f : X ⟶ Y) : HEq (F.map f) (G.map f) := by
  subst h
  rfl

/-- Morphisms of `Cxt` with provably equal symbol images give equal `CxtE` functors. -/
theorem R4_21b_cxtE_eq {E : Set (Equation S)} {E' : Set (Equation T)} (fs : S.Srt → T.Srt)
    (F G : ∀ f : S.Sym, Term T ((S.dom f).map fs) (fs (S.cod f)))
    (hs : ∀ f, Provable E' (F f) (G f)) (hF : (⟨fs, F⟩ : KHom S T).Resp E E')
    (hG : (⟨fs, G⟩ : KHom S T).Resp E E') :
    CxtE.mapK ⟨fs, F⟩ hF = CxtE.mapK ⟨fs, G⟩ hG := by
  unfold CxtE.mapK
  apply CategoryTheory.Quotient.lift_unique'
  rw [CategoryTheory.Quotient.lift_spec, CategoryTheory.Quotient.lift_spec]
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun X Y σ => heq_of_eq ?_)
  refine (Quotient.functor_map_eq_iff _ _ _).2 ?_
  intro s x
  exact ofMap_provable fs _ _ _ (fun _ y => R4_21b_key fs F G hs (σ y)) x

end R4_21b_helpers

/-- Provable equality is a congruence on `APr`. -/
theorem APr.provEq_congruence : Congruence APr.provEq :=
  { comp_left := fun {X Y Z} K {F G} h => by
      obtain ⟨h', hs⟩ := h
      exact R4_21b_compL K.toKHom F.toKHom G.toKHom h' hs
    comp_right := fun {X Y Z} {F G} H h => by
      obtain ⟨h', hs⟩ := h
      exact R4_21b_compR H.toKHom H.resp F.toKHom G.toKHom h' hs
    equivalence := fun {X Y} =>
      { refl := fun F => R4_21b_refl F.toKHom
        symm := fun {F G} h => by
          obtain ⟨h', hs⟩ := h
          exact R4_21b_symm F.toKHom G.toKHom h' hs
        trans := fun {F G H} h1 h2 => by
          obtain ⟨h1', hs1⟩ := h1
          obtain ⟨h2', hs2⟩ := h2
          exact R4_21b_trans F.toKHom G.toKHom H.toKHom h1' hs1 h2' hs2 } }

/-- `APr/≈`. -/
abbrev APrQ : Type 1 := CategoryTheory.Quotient APr.provEq

/-- `≈`-related morphisms have equal image under `Cxt`. -/
theorem APr.provEq_cxt {P Q : APr.{0}} (F G : P ⟶ Q) (h : APr.provEq F G) :
    cxtFunctorATh.map F = cxtFunctorATh.map G := by
  obtain ⟨⟨fs, fy⟩, fr⟩ := F
  obtain ⟨⟨gs, gy⟩, gr⟩ := G
  obtain ⟨h', hs⟩ := h
  obtain rfl : fs = gs := h'
  have hc := R4_21b_cxtE_eq (E := P.eqns) fs fy gy hs fr gr
  refine atHom_ext (CategoryTheory.Functor.hext (fun _ => rfl) (fun X Y f => ?_))
  exact R4_21b_map_congr hc (show P.ob X ⟶ P.ob Y from f)

/-- `Cxt` factors through `APr/≈`. -/
noncomputable def APrQ.cxt : APrQ ⥤ ATheory.{0} :=
  CategoryTheory.Quotient.lift APr.provEq cxtFunctorATh (fun _ _ F G h => APr.provEq_cxt F G h)

/-! The B.3 equivalence `APr/≈ ≃ ATh` is deliberately NOT stated here: with this repo's weak
`ATheory.Hom` (finite products preserved only up to iso) `APrQ.cxt` is not full 
(see ERRATA.md and ENCODING.md). This file states the literal claim and its refutation only;
the strict repair is in `R4_21b_strict.lean`. -/

end AlgDB.Syntax
