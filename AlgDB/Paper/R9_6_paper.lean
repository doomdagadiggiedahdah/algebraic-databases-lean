import AlgDB.Paper.E9_5_paper
import AlgDB.Paper.E7_8_paper
import AlgDB.Paper.R9_6

/-!
# Remark 9.6 (b), faithful statements (DRAFT: statements only, proofs `sorry`)

`ref/paper.txt` §9.6, summary: Example 9.5's query reproduces the outcome of Examples 7.8 and
7.10; one checks that the bimodule collage is `Col(M) ≅ T` from (25) and that `F`, `G` there are
the collage inclusions.

Unlike `R9_6.lean` (hand-built twins `M93`, `T`, `F`, `G`), this speaks about the repo's presented
objects: `M = Q93.bimodule ES` (`S9_4`), `Col(M) = colSchema M`, collage inclusions `iR M`, `iS M`
(`S8_29`), and the paper's `T13`, `F14`, `G13` (`E5_13_paper`), `J58`, `K58`, `DK58`
(`E6_17_paper`, `E7_8_paper`).

Erratum choice: everything is over the strict-axioms typeside `ES := E6_17_paper.ES`, as in
`E6_17_paper`, `E7_8_paper`, `E9_5_paper` (Fig. 2 literally proves `⊤ = ⊥`).

Level: *schemas* (not presentations), up to equivalence of entity categories, because `Col(M)` is
only a schema (no presentation). "`≅`" is the twin's notion: a schema mapping `H` whose entity
functor is an equivalence and whose observation cell is invertible. The result schema `R` of `Q93`
is not literally `R14` (`E9_5_paper_schema_iso_sem` gives an iso), so `F` is transported along an
iso `φ : R ≅ R14`.
"The mappings are the collage inclusions" is read as: `iR ; H` is isomorphic to `φ ; F14` and
`iS ; H` to `G13`, where isomorphic means an iso `α` of entity functors compatible with the
observation cells (the shape of `R9_6.compat_F`, `compat_G`).
-/

namespace AlgDB.Paper.R9_6_paper

open CategoryTheory Opposite AlgDB.Syntax AlgDB.Syntax.E513 AlgDB.Bimodule AlgDB.Paper.E9_3
  AlgDB.Paper.E6_17_paper AlgDB.Paper.E7_8_paper AlgDB.Paper.E9_5_paper

section R9_6p_Generic

variable {𝒯 : Type} [SmallCategory 𝒯]

/-- A schema mapping whose entity functor is fully faithful and whose observation cell is
invertible has a fully faithful collage functor. -/
noncomputable def R9_6p_collageFF {A B : Schema 𝒯} (H : SchemaMapping A B)
    (hE : H.E.FullyFaithful) [IsIso H.O] : H.collage.FullyFaithful where
  preimage {X Y} f := match X, Y, f with
    | .ent _, .ent _, f => hE.preimage f
    | .ent a, .ty t, o => ((inv H.O).app (op a)).app t o
    | .ty _, .ty _, f => f
    | .ty _, .ent _, f => PEmpty.elim f
  map_preimage := by
    rintro (a | s) (b | t) f
    · exact hE.map_preimage f
    · have h := NatTrans.congr_app (IsIso.inv_hom_id H.O) (op a)
      rw [NatTrans.comp_app] at h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h t) f
    · exact PEmpty.elim f
    · rfl
  preimage_map := by
    rintro (a | s) (b | t) f
    · exact hE.preimage_map f
    · have h := NatTrans.congr_app (IsIso.hom_inv_id H.O) (op a)
      rw [NatTrans.comp_app] at h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h t) f
    · exact PEmpty.elim f
    · rfl

/-- (50) through an equivalence `H : Col(M) → T`: if `i_R ; H ≅ F` and `i_S ; H ≅ G`
(compatibly with the observation cells) and `H̃` is fully faithful, then
`Γ_M(J) ≅ Δ_F Π_G J`. Port of `R9_6.example_aux`. -/
theorem R9_6p_same_of {R S T : Schema 𝒯} (M : Bimodule R S) (H : SchemaMapping (colSchema M) T)
    (hH : H.collage.FullyFaithful) (F : SchemaMapping R T) (G : SchemaMapping S T)
    (αR : F.E ≅ (iR M).E ⋙ H.E)
    (hR : ∀ c, ((iR M).comp H).O.app (op c) ≫ T.O.map (αR.hom.app c).op = F.O.app (op c))
    (αS : G.E ≅ (iS M).E ⋙ H.E)
    (hS : ∀ c, ((iS M).comp H).O.app (op c) ≫ T.O.map (αS.hom.app c).op = G.O.app (op c))
    (J : Instance S) : Nonempty (M.Gamma.obj J ≅ (delta F).obj ((Pi G).obj J)) := by
  obtain ⟨γ⟩ := C8_34_gamma M
  have adjH := adjPi H
  have adj : (delta H ⋙ delta (iS M)) ⊣ (Pi (iS M) ⋙ Pi H) :=
    adjH.comp (adjPi (iS M))
  have isoG : delta G ≅ delta H ⋙ delta (iS M) :=
    R9_6.deltaIsoOfIso G ((iS M).comp H) αS hS ≪≫ HData.deltaCompIso (iS M) H
  have adj' : delta G ⊣ (Pi (iS M) ⋙ Pi H) := adj.ofNatIsoLeft isoG.symm
  have uniq : Pi G ≅ Pi (iS M) ⋙ Pi H := Adjunction.rightAdjointUniq (adjPi G) adj'
  haveI : IsIso (adjH.counit.app ((Pi (iS M)).obj J)) :=
    counit_isIso_of_fullyFaithful H hH adjH _
  let P := (Pi (iS M)).obj J
  let e1 : (delta F).obj ((Pi G).obj J) ≅ (delta F).obj ((Pi H).obj P) :=
    (delta F).mapIso (uniq.app J)
  let e2 : (delta F).obj ((Pi H).obj P) ≅ (delta ((iR M).comp H)).obj ((Pi H).obj P) :=
    (R9_6.deltaIsoOfIso F ((iR M).comp H) αR hR).app _
  let e3 : (delta ((iR M).comp H)).obj ((Pi H).obj P) ≅
      (delta (iR M)).obj ((delta H).obj ((Pi H).obj P)) :=
    (HData.deltaCompIso (iR M) H).app _
  let e4 : (delta (iR M)).obj ((delta H).obj ((Pi H).obj P)) ≅ (delta (iR M)).obj P :=
    (delta (iR M)).mapIso (asIso (adjH.counit.app P))
  exact ⟨γ.app J ≪≫ (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4).symm⟩

end R9_6p_Generic

section R9_6p_CollageOf

variable {𝒯 : Type} [SmallCategory 𝒯] {R S T : Schema 𝒯} (M : Bimodule R S)
  (F : SchemaMapping R T) (G : SchemaMapping S T)
  (e : ∀ r s, ((Mee M).obj (op r)).obj s → (F.E.obj r ⟶ G.E.obj s))

/-- The entity functor `Col(M)_e ⥤ T_e` built from `F`, `G` and the row map `e`. -/
def R9_6p_eFun
    (e_natS : ∀ r {s s' : S.E} (h : s ⟶ s') x,
      e r s' (((Mee M).obj (op r)).map h x) = e r s x ≫ G.E.map h)
    (e_natR : ∀ {r r' : R.E} (f : r ⟶ r') s x,
      e r s (((Mee M).map f.op).app s x) = F.E.map f ≫ e r' s x) : MCol M ⥤ T.E where
  obj X := match X with
    | .inl r => F.E.obj r
    | .inr s => G.E.obj s
  map {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => F.E.map f
    | .inr _, .inr _, f => G.E.map f
    | .inl r, .inr s, x => e r s x
    | .inr _, .inl _, f => PEmpty.elim f
  map_id := by
    rintro (a | s)
    · exact F.E.map_id a
    · exact G.E.map_id s
  map_comp := by
    rintro (a | s) (b | t) (c | u) f g <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    · exact F.E.map_comp (X := a) (Y := b) (Z := c) f g
    · exact e_natR (r := a) (r' := b) f u g
    · exact e_natS a (s := t) (s' := u) g f
    · exact G.E.map_comp (X := s) (Y := t) (Z := u) f g

variable (e_natS : ∀ r {s s' : S.E} (h : s ⟶ s') x,
      e r s' (((Mee M).obj (op r)).map h x) = e r s x ≫ G.E.map h)
    (e_natR : ∀ {r r' : R.E} (f : r ⟶ r') s x,
      e r s (((Mee M).map f.op).app s x) = F.E.map f ≫ e r' s x)
    (τ : ∀ r, (Met M).obj (op r) ⟶ T.O.obj (op (F.E.obj r)))
    (τ_natR : ∀ {r r' : R.E} (f : r ⟶ r'),
      (Met M).map f.op ≫ τ r = τ r' ≫ T.O.map (F.E.map f).op)
    (τ_Mo : ∀ r s x, MoNat M r s x ≫ τ r = G.O.app (op s) ≫ T.O.map (e r s x).op)

/-- The observation cell `Col(M)_o ⟶ T_o ∘ eFun`: `τ` on the `R` side, `G_o` on the `S` side. -/
def R9_6p_HO : (colSchema M).O ⟶ (R9_6p_eFun M F G e e_natS e_natR).op ⋙ T.O where
  app X := match X with
    | op (.inl r) => τ r
    | op (.inr s) => G.O.app (op s)
  naturality := by
    rintro ⟨a | s⟩ ⟨b | t⟩ ⟨f⟩
    · exact τ_natR (r := b) (r' := a) f
    · exact PEmpty.elim f
    · exact τ_Mo b s f
    · exact G.O.naturality (X := op s) (Y := op t) f.op

include e_natS e_natR τ_natR τ_Mo in
theorem R9_6p_collage_of [F.E.Full] [F.E.Faithful] [G.E.Full] [G.E.Faithful] [IsIso G.O]
    (he : ∀ r s, Function.Bijective (e r s))
    (hτ : ∀ r, IsIso (τ r))
    (τ_Mr : ∀ r, (Mr M).app (op r) ≫ τ r = F.O.app (op r))
    (hemp : ∀ s r, IsEmpty (G.E.obj s ⟶ F.E.obj r))
    (ess : ∀ x : T.E, (∃ r, Nonempty (F.E.obj r ≅ x)) ∨ (∃ s, Nonempty (G.E.obj s ≅ x))) :
    ∃ H : SchemaMapping (colSchema M) T,
      H.E.IsEquivalence ∧ IsIso H.O ∧
      (∃ αR : F.E ≅ (iR M).E ⋙ H.E,
        ∀ c, ((iR M).comp H).O.app (op c) ≫ T.O.map (αR.hom.app c).op = F.O.app (op c)) ∧
      (∃ αS : G.E ≅ (iS M).E ⋙ H.E,
        ∀ c, ((iS M).comp H).O.app (op c) ≫ T.O.map (αS.hom.app c).op = G.O.app (op c)) := by
  let E := R9_6p_eFun M F G e e_natS e_natR
  let HO := R9_6p_HO M F G e e_natS e_natR τ τ_natR τ_Mo
  refine ⟨⟨E, HO⟩, ?_, ?_, ⟨NatIso.ofComponents (fun r => Iso.refl _) (fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm), fun c => ?_⟩,
    ⟨NatIso.ofComponents (fun s => Iso.refl _) (fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm), fun c => ?_⟩⟩
  · have hfa : E.Faithful := ⟨by
      rintro (a | s) (b | t) f g h
      · exact F.E.map_injective (X := a) (Y := b) h
      · exact (he a t).1 h
      · exact PEmpty.elim f
      · exact G.E.map_injective (X := s) (Y := t) h⟩
    have hfu : E.Full := ⟨by
      rintro (a | s) (b | t) f
      · exact F.E.map_surjective (X := a) (Y := b) f
      · exact (he a t).2 f
      · exact (hemp s b).elim f
      · exact G.E.map_surjective (X := s) (Y := t) f⟩
    have hes : E.EssSurj := ⟨fun x => by
      rcases ess x with ⟨r, ⟨i⟩⟩ | ⟨s, ⟨i⟩⟩
      · exact ⟨.inl r, ⟨i⟩⟩
      · exact ⟨.inr s, ⟨i⟩⟩⟩
    exact { faithful := hfa, full := hfu, essSurj := hes }
  · have : ∀ X, IsIso (HO.app X) := by
      rintro ⟨a | s⟩
      · exact hτ a
      · exact inferInstanceAs (IsIso (G.O.app (op s)))
    exact NatIso.isIso_of_isIso_app HO
  · show ((Mr M).app (op c) ≫ τ c) ≫ T.O.map (𝟙 (F.E.obj c)).op = F.O.app (op c)
    rw [op_id, T.O.map_id, Category.comp_id, τ_Mr]
  · show (𝟙 _ ≫ G.O.app (op c)) ≫ T.O.map (𝟙 (G.E.obj c)).op = G.O.app (op c)
    erw [Category.id_comp, op_id, CategoryTheory.Functor.map_id, Category.comp_id]

end R9_6p_CollageOf

section R9_6p_One

variable {𝒯 : Type} [SmallCategory 𝒯] {R S T : Schema 𝒯} (M : Bimodule R S)
  (F : SchemaMapping R T) (G : SchemaMapping S T)

/-- `R9_6p_collage_of` when `R_e` has a single object with only the identity endomorphism. -/
theorem R9_6p_collage_of1 [F.E.Full] [F.E.Faithful] [G.E.Full] [G.E.Faithful] [IsIso G.O]
    (r0 : R.E) (hobj : ∀ r, r = r0) (hhom : ∀ f : r0 ⟶ r0, f = 𝟙 r0)
    (e0 : ∀ s, ((Mee M).obj (op r0)).obj s → (F.E.obj r0 ⟶ G.E.obj s))
    (e0_natS : ∀ {s s' : S.E} (h : s ⟶ s') x,
      e0 s' (((Mee M).obj (op r0)).map h x) = e0 s x ≫ G.E.map h)
    (τ0 : (Met M).obj (op r0) ⟶ T.O.obj (op (F.E.obj r0)))
    (τ0_Mo : ∀ s x, MoNat M r0 s x ≫ τ0 = G.O.app (op s) ≫ T.O.map (e0 s x).op)
    (he : ∀ s, Function.Bijective (e0 s)) (hτ : IsIso τ0)
    (τ_Mr : (Mr M).app (op r0) ≫ τ0 = F.O.app (op r0))
    (hemp : ∀ s, IsEmpty (G.E.obj s ⟶ F.E.obj r0))
    (ess : ∀ x : T.E, Nonempty (F.E.obj r0 ≅ x) ∨ (∃ s, Nonempty (G.E.obj s ≅ x))) :
    ∃ H : SchemaMapping (colSchema M) T,
      H.E.IsEquivalence ∧ IsIso H.O ∧
      (∃ αR : F.E ≅ (iR M).E ⋙ H.E,
        ∀ c, ((iR M).comp H).O.app (op c) ≫ T.O.map (αR.hom.app c).op = F.O.app (op c)) ∧
      (∃ αS : G.E ≅ (iS M).E ⋙ H.E,
        ∀ c, ((iS M).comp H).O.app (op c) ≫ T.O.map (αS.hom.app c).op = G.O.app (op c)) := by
  let e : ∀ r s, ((Mee M).obj (op r)).obj s → (F.E.obj r ⟶ G.E.obj s) := fun r =>
    Eq.rec (motive := fun r _ => ∀ s, ((Mee M).obj (op r)).obj s → (F.E.obj r ⟶ G.E.obj s))
      e0 (hobj r).symm
  let τ : ∀ r, (Met M).obj (op r) ⟶ T.O.obj (op (F.E.obj r)) := fun r =>
    Eq.rec (motive := fun r _ => (Met M).obj (op r) ⟶ T.O.obj (op (F.E.obj r))) τ0 (hobj r).symm
  refine R9_6p_collage_of M F G e ?_ ?_ τ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r s s' h x
    cases hobj r
    exact e0_natS h x
  · intro r r' f s x
    cases hobj r
    cases hobj r'
    obtain rfl := hhom f
    change e0 s (((Mee M).map (𝟙 r0).op).app s x) = F.E.map (𝟙 r0) ≫ e0 s x
    rw [op_id, (Mee M).map_id, F.E.map_id, Category.id_comp]
    rfl
  · intro r r' f
    cases hobj r
    cases hobj r'
    obtain rfl := hhom f
    change (Met M).map (𝟙 r0).op ≫ τ0 = τ0 ≫ T.O.map (F.E.map (𝟙 r0)).op
    rw [op_id, (Met M).map_id, F.E.map_id, op_id, T.O.map_id, Category.id_comp,
      Category.comp_id]
  · intro r s x
    cases hobj r
    exact τ0_Mo s x
  · intro r s
    cases hobj r
    exact he s
  · intro r
    cases hobj r
    exact hτ
  · intro r
    cases hobj r
    exact τ_Mr
  · intro s r
    cases hobj r
    exact hemp s
  · intro x
    rcases ess x with h | h
    · exact Or.inl ⟨r0, h⟩
    · exact Or.inr h

end R9_6p_One

section R9_6p_Phi

open SchemaPres

theorem R9_6p_ext {𝒯 : Type*} [SmallCategory 𝒯] {A B : Schema 𝒯} (F G : SchemaMapping A B)
    (hE : F.E = G.E)
    (hO : ∀ a t x, (F.O.app a).app t x =
      (B.O.map (eqToHom (Functor.congr_obj hE a.unop)).op).app t ((G.O.app a).app t x)) :
    F = G := by
  obtain ⟨E, O⟩ := F
  obtain ⟨E', O'⟩ := G
  cases hE
  congr 1
  ext a t x
  have := hO a t x
  simpa using this

theorem R9_6p_eqIso_inv {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G) (X : C) :
    ∃ h', (eqToIso h).inv.app X = eqToHom h' := by subst h; exact ⟨rfl, rfl⟩

theorem R9_6p_eqIso_hom {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G) (X : C) :
    ∃ h', (eqToIso h).hom.app X = eqToHom h' := by subst h; exact ⟨rfl, rfl⟩

theorem R9_6p_eqh_map {C D : Type*} [Category C] [Category D] (K : C ⥤ D) {X Y : C} {p : X ⟶ Y}
    (hp : ∃ h, p = eqToHom h) : ∃ h, K.map p = eqToHom h := by
  obtain ⟨h, rfl⟩ := hp; exact ⟨_, eqToHom_map K h⟩

theorem R9_6p_sandwich {C : Type*} [Category C] {X0 X1 X2 X Y Y2 Y1 : C}
    (p1 : X0 ⟶ X1) (p2 : X1 ⟶ X2) (a : X2 = X) (x : X ⟶ Y) (b : Y = Y2) (q2 : Y2 ⟶ Y1)
    (q1 : Y1 ⟶ Y) (c : X0 = X) (h1 : ∃ h, p1 = eqToHom h) (h2 : ∃ h, p2 = eqToHom h)
    (h3 : ∃ h, q2 = eqToHom h) (h4 : ∃ h, q1 = eqToHom h) :
    p1 ≫ (p2 ≫ ((eqToHom a ≫ x ≫ eqToHom b) ≫ q2)) ≫ q1 = eqToHom c ≫ x := by
  obtain ⟨e1, rfl⟩ := h1; obtain ⟨e2, rfl⟩ := h2; obtain ⟨e3, rfl⟩ := h3; obtain ⟨e4, rfl⟩ := h4
  subst e1 e2 a b e3; simp

theorem R9_6p_core {C C' : Type*} [Category C] [Category C'] (K1 : C ⥤ C') (K2 : C' ⥤ C)
    (hK : K1 ⋙ K2 = 𝟭 C) {X Y X0 : C} {X1 Y1 : C'} (x : X ⟶ Y) (p1 : X0 ⟶ K2.obj X1)
    (p2 : X1 ⟶ K1.obj X) (q2 : K1.obj Y ⟶ Y1) (q1 : K2.obj Y1 ⟶ Y) (r : X0 ⟶ X)
    (h1 : ∃ h, p1 = eqToHom h) (h2 : ∃ h, p2 = eqToHom h) (h3 : ∃ h, q2 = eqToHom h)
    (h4 : ∃ h, q1 = eqToHom h) (hr : ∃ h, r = eqToHom h) :
    p1 ≫ K2.map (p2 ≫ K1.map x ≫ q2) ≫ q1 = r ≫ x := by
  have hx := Functor.congr_hom hK x
  simp only [Functor.comp_map] at hx
  rw [Functor.map_comp, Functor.map_comp, hx]
  obtain ⟨_, rfl⟩ := hr
  obtain ⟨e1, rfl⟩ := h1; obtain ⟨e4, rfl⟩ := h4
  rw [R9_6p_eqh_map K2 h2 |>.choose_spec, R9_6p_eqh_map K2 h3 |>.choose_spec]
  simp

theorem R9_6p_toMapping_comp_id {S : Signature} {ES : Set (Equation S)} {P Q : SchemaPres S}
    (m1 : PresMor ES P Q) (m2 : PresMor ES Q P)
    (hG : m1.KG ≫ m2.KG = 𝟙 _) (hT : m1.KT ≫ m2.KT = 𝟙 _) :
    m1.toMapping.comp m2.toMapping = SchemaMapping.id _ := by
  have hG' : cxtMap m1.KG ⋙ cxtMap m2.KG = 𝟭 _ := by rw [← cxtMap_comp, hG, cxtMap_id]
  have hT' : cxtMap m1.KT ⋙ cxtMap m2.KT = 𝟭 _ := by rw [← cxtMap_comp, hT, cxtMap_id]
  have hE : m1.entMap ⋙ m2.entMap = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
    · exact ObjectProperty.FullSubcategory.ext (Functor.congr_obj hG' X.obj)
    · apply (ObjectProperty.ι _).map_injective
      simp only [Functor.map_comp, eqToHom_map, Functor.id_map]
      exact Functor.congr_hom hG' f.hom
  refine R9_6p_ext _ _ hE ?_
  intro a t x
  obtain ⟨a⟩ := a
  change (eqToIso m2.eqL).inv.app (m1.entMap.obj a) ≫ (cxtMap m2.KT).map
      ((eqToIso m1.eqL).inv.app a ≫ (cxtMap m1.KT).map x ≫ (eqToIso m1.eqM).hom.app t) ≫
      (eqToIso m2.eqM).hom.app t =
    (ObjectProperty.ι _ ⋙ P.prof.graphIncl ES).map (eqToHom (Functor.congr_obj hE a)) ≫ x
  exact R9_6p_core _ _ hT' x _ _ _ _ _ (R9_6p_eqIso_inv m2.eqL (m1.entMap.obj a))
    (R9_6p_eqIso_inv m1.eqL a) (R9_6p_eqIso_hom m1.eqM t)
    (R9_6p_eqIso_hom m2.eqM t) (by exact ⟨_, eqToHom_map _ _⟩)

open AlgDB.Paper.E9_5 in
/-- graph part of `R → R14` -/
def R9_6p_kgF : KHom (Signature.ofQuiver Q93.resultSchema.cat.V) (Signature.ofQuiver R14.cat.V) where
  onSrt := fun _ => Vtx14.A
  onSym := fun e => e.2.2.elim

/-- graph part of `R14 → R` -/
def R9_6p_kgG : KHom (Signature.ofQuiver R14.cat.V) (Signature.ofQuiver Q93.resultSchema.cat.V) where
  onSrt := fun _ => ResNode.star
  onSym := fun e => e.2.2.elim

/-- `R → R14` as a presentation morphism (graph part trivial, `Ξ̃` part `ResTwin.F`). -/
def R9_6p_mF : PresMor ES Q93.resultSchema R14 where
  KG := ⟨R9_6p_kgF, fun _ h => absurd h (Set.notMem_empty _)⟩
  KT := E9_5.ResTwin.Fh ES
  comm_g := PresHom.ext (E9_5.ResTwin.khom_ext (funext fun s => rfl) fun f => f.2.2.elim)
  comm_s := PresHom.ext E9_5.ResTwin.KAF

theorem R9_6p_KAG : E9_5.ResTwin.iB.comp E9_5.ResTwin.G = E9_5.ResTwin.iA :=
  E9_5.ResTwin.khom_ext rfl fun f => heq_of_eq (E9_5.ResTwin.symG f)

/-- `R14 → R`. -/
def R9_6p_mG : PresMor ES R14 Q93.resultSchema where
  KG := ⟨R9_6p_kgG, fun _ h => absurd h (Set.notMem_empty _)⟩
  KT := E9_5.ResTwin.Gh ES
  comm_g := PresHom.ext (E9_5.ResTwin.khom_ext (funext fun s => rfl) fun f => f.2.2.elim)
  comm_s := PresHom.ext R9_6p_KAG

/-- **The iso `φ : R ≅ R14`** (9.5), explicit. -/
noncomputable def R9_6p_phi : Q93.resultSchema.schema ES ≅ R14.schema ES where
  hom := R9_6p_mF.toMapping
  inv := R9_6p_mG.toMapping
  hom_inv_id := R9_6p_toMapping_comp_id _ _
    (PresHom.ext (E9_5.ResTwin.khom_ext (funext fun s => rfl) fun f => f.2.2.elim))
    (PresHom.ext E9_5.ResTwin.FG)
  inv_hom_id := R9_6p_toMapping_comp_id _ _
    (PresHom.ext (E9_5.ResTwin.khom_ext (funext fun s => rfl) fun f => f.2.2.elim))
    (PresHom.ext E9_5.ResTwin.GF)

end R9_6p_Phi

section R9_6p_Frozen

open AlgPresentation

theorem R9_6p_prov_toConst {S : Signature.{0}} (E : Set (Equation S)) (P : AlgPresentation S)
    {s : S.Srt} {t t' : Term S P.ctx s} (h : Provable E t t') :
    Provable (fullEqns E P) t.toConst t'.toConst := by
  rw [Term.toConst_eq t, Term.toConst_eq t']
  exact (Provable.inclC P.ctx (fun e he => Or.inl ⟨e, he, rfl⟩) h).subst _

theorem R9_6p_gen_mem {S : Signature.{0}} (E : Set (Equation S)) (Γ : Ctx S)
    (e1 e2 : Set (Equation S)) (h1 : Equation.SetInCtx e1 Γ) (h2 : Equation.SetInCtx e2 Γ)
    (hp : ∀ e ∈ e1, ∀ hc : e.ctx = Γ,
      Provable (fullEqns E ⟨Γ, e2, h2⟩) (e.toConst hc).lhs (e.toConst hc).rhs) :
    gen E ⟨Γ, e2, h2⟩ ∈ solSet E ⟨Γ, e1, h1⟩ (quotAlg E ⟨Γ, e2, h2⟩) := by
  intro e he
  have hc : e.ctx = Γ := h1 e he
  have hax := hp e he hc
  refine CategoryTheory.Quotient.sound _ (fun s' x => ?_)
  match s', x with
  | _, .zero =>
    exact (congrArg₂ (fun x y => Provable (fullEqns E ⟨Γ, e2, h2⟩) x y)
      (Term.toConst_eq _) (Term.toConst_eq _)).mp hax

noncomputable def R9_6p_algIso {S : Signature.{0}} (E : Set (Equation S)) (Γ : Ctx S)
    (e1 e2 : Set (Equation S)) (h1 : Equation.SetInCtx e1 Γ) (h2 : Equation.SetInCtx e2 Γ)
    (m12 : gen E ⟨Γ, e2, h2⟩ ∈ solSet E ⟨Γ, e1, h1⟩ (quotAlg E ⟨Γ, e2, h2⟩))
    (m21 : gen E ⟨Γ, e1, h1⟩ ∈ solSet E ⟨Γ, e2, h2⟩ (quotAlg E ⟨Γ, e1, h1⟩)) :
    quotAlg E ⟨Γ, e1, h1⟩ ≅ quotAlg E ⟨Γ, e2, h2⟩ where
  hom := toAlgHom _ _ m12
  inv := toAlgHom _ _ m21
  hom_inv_id := by
    have u := universal E ⟨Γ, e1, h1⟩ _ _ (gen_mem_solSet E ⟨Γ, e1, h1⟩)
    refine u.unique ?_ rfl
    show toA _ _ m21 _ (toA _ _ m12 _ (gen E _)) = _
    rw [toA_gen, toA_gen]
  inv_hom_id := by
    have u := universal E ⟨Γ, e2, h2⟩ _ _ (gen_mem_solSet E ⟨Γ, e2, h2⟩)
    refine u.unique ?_ rfl
    show toA _ _ m12 _ (toA _ _ m21 _ (gen E _)) = _
    rw [toA_gen, toA_gen]

theorem R9_6p_hom_gen {S : Signature.{0}} (E : Set (Equation S)) (Γ : Ctx S)
    (e1 e2 : Set (Equation S)) (h1 : Equation.SetInCtx e1 Γ) (h2 : Equation.SetInCtx e2 Γ)
    (m12 : gen E ⟨Γ, e2, h2⟩ ∈ solSet E ⟨Γ, e1, h1⟩ (quotAlg E ⟨Γ, e2, h2⟩))
    (m21 : gen E ⟨Γ, e1, h1⟩ ∈ solSet E ⟨Γ, e2, h2⟩ (quotAlg E ⟨Γ, e1, h1⟩)) :
    (R9_6p_algIso E Γ e1 e2 h1 h2 m12 m21).hom.hom.app (genObj E ⟨Γ, e1, h1⟩) (gen E _) =
      gen E ⟨Γ, e2, h2⟩ :=
  toA_gen _ _ m12

open AlgDB.Syntax.TypeSide AlgDB.Syntax.TypeSide.Arith in
theorem R9_6p_adm_TS : Provable AlgDB.Paper.E6_17_paper.ES
    (dot (lit 26) (dot (lit 3) (dot (lit 12) (dot (lit 8) (lit 13)))) : Term TypeSig [] TSort.str)
    (strT (word "Admin")) := by
  show Provable _ _ (dot (lit 26) (dot (lit 3) (dot (lit 12) (dot (lit 8) (dot (lit 13) eps)))))
  exact cong_dot (.refl _) (cong_dot (.refl _) (cong_dot (.refl _) (cong_dot (.refl _)
    (E78_dot_eps _).symm)))

theorem R9_6p_adm_prov :
    Provable (E58.Etot ES) (E9_3.adminT (Γ := GamI)) (E6_17_paper.adminT (Γ := GamI)) := by
  have h := Provable.translate (G := Signature.Hom.toKHom P58.prof.sig.inclSig)
    (E' := E58.Etot ES) (fun e he => ProfPresentation.inclSig_resp ES P58.prof e he) (Δ := GamI)
    (fun _ (x : Var ([] : Ctx TypeSide.TypeSig) _) => nomatch x) R9_6p_adm_TS
  have e : (TypeSide.Arith.strT (word "Admin") : Term TypeSide.TypeSig [] _).translate
      (Signature.Hom.toKHom P58.prof.sig.inclSig)
      (fun _ (x : Var ([] : Ctx TypeSide.TypeSig) _) => nomatch x) =
      E6_17_paper.adminT (Γ := GamI) := by
    refine (Term.translate_eq_subst _ _ _).trans ?_
    erw [translateV_inclSig]
    unfold E6_17_paper.adminT
    congr 1
    funext s x
    cases x
  exact e ▸ h

theorem R9_6p_m12 : gen (E58.Etot ES) ⟨Q93.frozen.ctx, presI.eqns, presI.inCtx⟩ ∈
    solSet (E58.Etot ES) ⟨Q93.frozen.ctx, Q93.frozen.eqns, Q93.frozen.inCtx⟩
      (quotAlg (E58.Etot ES) ⟨Q93.frozen.ctx, presI.eqns, presI.inCtx⟩) := by
  refine R9_6p_gen_mem _ _ _ _ _ _ ?_
  rintro e (rfl | rfl) hc
  · exact (Provable.ax (E78_eq1.toConst rfl) (Or.inr ⟨E78_eq1, E78_eq1_mem, rfl, rfl⟩)).trans
      (R9_6p_prov_toConst _ presI R9_6p_adm_prov).symm
  · exact Provable.ax (whereSal.toConst hc) (Or.inr ⟨whereSal, Or.inr rfl, hc, rfl⟩)

theorem R9_6p_m21 : gen (E58.Etot ES) ⟨Q93.frozen.ctx, Q93.frozen.eqns, Q93.frozen.inCtx⟩ ∈
    solSet (E58.Etot ES) ⟨Q93.frozen.ctx, presI.eqns, presI.inCtx⟩
      (quotAlg (E58.Etot ES) ⟨Q93.frozen.ctx, Q93.frozen.eqns, Q93.frozen.inCtx⟩) := by
  refine R9_6p_gen_mem _ _ _ _ _ _ ?_
  rintro e (rfl | rfl) hc
  · exact (Provable.ax (whereAdmin.toConst rfl) (Or.inr ⟨whereAdmin, Or.inl rfl, rfl, rfl⟩)).trans
      (R9_6p_prov_toConst _ Q93.frozen R9_6p_adm_prov)
  · exact Provable.ax (whereSal.toConst hc) (Or.inr ⟨whereSal, Or.inr rfl, hc, rfl⟩)

/-- `⟨Q_f⟩/Q_w ≅ κ[Γ_I]/E_I` as algebras (the two presentations differ only in how `Admin` is
spelled). -/
noncomputable def R9_6p_fIso : quotAlg (E58.Etot ES) Q93.frozen ≅ quotAlg (E58.Etot ES) presI :=
  R9_6p_algIso (E58.Etot ES) Q93.frozen.ctx _ _ Q93.frozen.inCtx presI.inCtx R9_6p_m12 R9_6p_m21

/-- `M_o ≅ I` (local; avoids `E9_5_paper_frozen_iso`). -/
noncomputable def R9_6p_frozenIso : Q93.frozenInst ES ≅ I58 :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerLeft (E58.collageIncl ES)
    ((ObjectProperty.ι _).mapIso R9_6p_fIso))

/-- `M(∗) ≅ Δ_{G13}(y qr)`. -/
noncomputable def R9_6p_θ : (Q93.bimodule ES).M.obj (op (Q93.resultSchema.sortObj ES (.inl ResNode.star))) ≅
    (AlgDB.delta (G13 ES)).obj ((T13.schema ES).yI qrObj) :=
  (asIso (Q93.fInst ES)).symm ≪≫ R9_6p_frozenIso ≪≫ E78_θ.symm

theorem R9_6p_θ_Mr {τ : TypeSide.TSort} (y : Var Q93.Qa τ) :
    R9_6p_θ.hom.hom.app (E58.sortObj ES (.inr τ))
      (MrElt (Q93.bimodule ES) (Q93.resultSchema.entObj ResNode.star)
        ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩) (Q93.attArrow ES y)) =
    E78_obsArrow (((Q93.Qr (Var.map Sum.inr y)).translateV BK).subst E7_8_σ0) := by
  refine (congrArg _ (Q93.MrElt_eq_fRet ES y)).trans ?_
  have h1 : (inv (Q93.fInst ES)).hom.app (E58.sortObj ES (.inr τ))
      ((Q93.fInst ES).hom.app (E58.sortObj ES (.inr τ)) (Q93.retElt ES y)) = Q93.retElt ES y := by
    have h := congrArg (fun m => m.hom) (IsIso.hom_inv_id (Q93.fInst ES))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) _
  have h2 : R9_6p_frozenIso.hom.hom.app (E58.sortObj ES (.inr τ)) (Q93.retElt ES y) =
      E78_zG (ES := ES) (P := E58) presI (Q93.Qr (Var.map Sum.inr y)) :=
    (toA_nat _ _ R9_6p_m12 (singleTo (Q93.Qr (Var.map Sum.inr y))) (genHom Q93.frozen)).trans
      (congrArg _ (toA_gen _ _ R9_6p_m12))
  show E78_θ.inv.hom.app _ (R9_6p_frozenIso.hom.hom.app _ ((inv (Q93.fInst ES)).hom.app _
    ((Q93.fInst ES).hom.app _ (Q93.retElt ES y)))) = _
  rw [h1, h2]
  exact E78_θ_zG _

end R9_6p_Frozen

section R9_6p_FF

variable {𝒯 : Type} [SmallCategory 𝒯] {S T : Schema 𝒯}

theorem R9_6p_ff_full (F : SchemaMapping S T) (H : F.collage.FullyFaithful) : F.E.Full :=
  ⟨fun {a b} f => ⟨H.preimage (X := .ent a) (Y := .ent b) f,
    H.map_preimage (X := .ent a) (Y := .ent b) f⟩⟩

theorem R9_6p_ff_faithful (F : SchemaMapping S T) (H : F.collage.FullyFaithful) : F.E.Faithful :=
  ⟨fun {a b} _ _ h => H.map_injective (X := .ent a) (Y := .ent b) h⟩

theorem R9_6p_ff_isIsoO (F : SchemaMapping S T) (H : F.collage.FullyFaithful) : IsIso F.O := by
  have : ∀ a, IsIso (F.O.app a) := fun a => by
    have : ∀ t, IsIso ((F.O.app a).app t) := fun t =>
      (isIso_iff_bijective _).mpr (H.map_bijective (X := .ent a.unop) (Y := .ty t))
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end R9_6p_FF

section R9_6p_Inst

open E5_13_T13twin

abbrev R9_6p_r0 : (Q93.resultSchema.schema ES).E := Q93.resultSchema.entObj ResNode.star

theorem R9_6p_res_obj (X : (Q93.resultSchema.schema ES).E) : X = R9_6p_r0 := by
  obtain ⟨⟨⟨ctx⟩⟩, a, ha⟩ := X
  change ctx = [a] at ha
  subst ha
  cases a
  rfl

theorem R9_6p_qr_sub (f g : T13.entObj Ent13.qr ⟶ T13.entObj Ent13.qr) : f = g := by
  obtain ⟨a, rfl⟩ := Gf.map_surjective (X := AlgDB.Tests.Ext.new) (Y := AlgDB.Tests.Ext.new) f
  obtain ⟨b, rfl⟩ := Gf.map_surjective (X := AlgDB.Tests.Ext.new) (Y := AlgDB.Tests.Ext.new) g
  rfl

theorem R9_6p_hemp (s : (E58.schema ES).E) :
    IsEmpty ((G13 ES).E.obj s ⟶ T13.entObj Ent13.qr) := by
  obtain ⟨⟨⟨ctx⟩⟩, a, ha⟩ := s
  change ctx = [a] at ha
  subst ha
  cases a
  · exact ⟨fun f => PEmpty.elim (Gf.preimage (X := AlgDB.Tests.Ext.old AlgDB.Tests.Ex.SOb.emp) (Y := AlgDB.Tests.Ext.new) f)⟩
  · exact ⟨fun f => PEmpty.elim (Gf.preimage (X := AlgDB.Tests.Ext.old AlgDB.Tests.Ex.SOb.dept) (Y := AlgDB.Tests.Ext.new) f)⟩

theorem R9_6p_ess (x : (T13.schema ES).E) :
    Nonempty (T13.entObj Ent13.qr ≅ x) ∨ ∃ s, Nonempty ((G13 ES).E.obj s ≅ x) := by
  obtain ⟨⟨⟨ctx⟩⟩, a, ha⟩ := x
  change ctx = [a] at ha
  subst ha
  cases a
  · exact Or.inr ⟨SchemaPres.entObj E58 .emp, ⟨Iso.refl _⟩⟩
  · exact Or.inr ⟨SchemaPres.entObj E58 .dept, ⟨Iso.refl _⟩⟩
  · exact Or.inl ⟨Iso.refl _⟩

/-- `e₀ : M(★, s) → T(qr, G s)`, from `θ`. -/
noncomputable def R9_6p_e0 (s : (E58.schema ES).E)
    (x : ((Mee (Q93.bimodule ES)).obj (op R9_6p_r0)).obj s) :
    T13.entObj Ent13.qr ⟶ (G13 ES).E.obj s :=
  R9_6p_θ.hom.hom.app (Schema.Collage.ent s) x

/-- `τ₀ : M_t(★) ⟶ T_o(qr)`, from `θ`. -/
noncomputable def R9_6p_τ0 : (Met (Q93.bimodule ES)).obj (op R9_6p_r0) ⟶
    (T13.schema ES).O.obj (op (T13.entObj Ent13.qr)) where
  app t := R9_6p_θ.hom.hom.app (Schema.Collage.ty t)
  naturality t t' g := R9_6p_θ.hom.hom.naturality (X := Schema.Collage.ty t)
    (Y := Schema.Collage.ty t') g

theorem R9_6p_e0_natS {s s' : (E58.schema ES).E} (h : s ⟶ s') x :
    R9_6p_e0 s' (((Mee (Q93.bimodule ES)).obj (op R9_6p_r0)).map h x) =
      R9_6p_e0 s x ≫ (G13 ES).E.map h :=
  NatTrans.naturality_apply R9_6p_θ.hom.hom (X := Schema.Collage.ent s)
    (Y := Schema.Collage.ent s') h x

theorem R9_6p_τ0_Mo (s : (E58.schema ES).E) x :
    MoNat (Q93.bimodule ES) R9_6p_r0 s x ≫ R9_6p_τ0 =
      (G13 ES).O.app (op s) ≫ (T13.schema ES).O.map (R9_6p_e0 s x).op := by
  ext t o
  exact NatTrans.naturality_apply R9_6p_θ.hom.hom (X := Schema.Collage.ent s)
    (Y := Schema.Collage.ty t) o x

theorem R9_6p_e0_bij (s : (E58.schema ES).E) : Function.Bijective (R9_6p_e0 s) :=
  (((ObjectProperty.ι _).mapIso R9_6p_θ).app (Schema.Collage.ent s)).toEquiv.bijective

theorem R9_6p_τ0_iso : IsIso R9_6p_τ0 := by
  have : ∀ t, IsIso (R9_6p_τ0.app t) := fun t =>
    (((ObjectProperty.ι _).mapIso R9_6p_θ).app (Schema.Collage.ty t)).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- A nat trans out of `R_o(★)` is determined by its values on the attribute arrows. -/
theorem R9_6p_ext_u0 (α β : (Q93.resultSchema.schema ES).O.obj (op R9_6p_r0) ⟶
      (T13.schema ES).O.obj (op (T13.entObj Ent13.qr)))
    (h : ∀ {τ : TypeSide.TSort} (y : Var Q93.Qa τ),
      (α.app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)) (Q93.attArrow ES y) =
        (β.app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)) (Q93.attArrow ES y)) : α = β := by
  let u0 : ((Q93.resultSchema.schema ES).O.obj (op R9_6p_r0)).obj
      ((Quotient.functor (homRel ES)).obj ⟨Q93.Qa⟩) :=
    (Quotient.functor (homRel (Q93.resultSchema.Etot ES))).map
      (X := ⟨[Sum.inl ResNode.star]⟩) (Y := ⟨Q93.Qa.map Sum.inr⟩) Q93.g0
  have hproj : ∀ {τ : TypeSide.TSort} (y : Var Q93.Qa τ),
      ((Q93.resultSchema.schema ES).O.obj (op R9_6p_r0)).map
        ((Quotient.functor (homRel ES)).map (X := ⟨Q93.Qa⟩) (Y := ⟨[τ]⟩) (CtxHom.proj y)) u0 =
        Q93.attArrow ES y := by
    intro τ y
    refine (Q93.resPhi_eq ES (CtxHom.proj y)).trans ?_
    refine (Quotient.functor_map_eq_iff _ _ _).2 (fun s x => ?_)
    cases x with
    | zero =>
      show Provable _ ((CtxHom.translate (Signature.Hom.toKHom Q93.resSig.inclSig) (CtxHom.proj y)
        (Var.map Sum.inr Var.zero)).subst Q93.g0) (Q93.attrTerm y)
      rw [Q93.res_transl_var (CtxHom.proj y) Var.zero]
      have e : Q93.g0 (Var.map Sum.inr y) = Q93.attrTerm y := ofMap_map_var _ _ _ y
      show Provable _ (Q93.g0 (Var.map Sum.inr y)) _
      rw [e]
      exact .refl _
    | succ z => cases z
  have h0 : α.app _ u0 = β.app _ u0 := by
    have := Q_preservesFiniteProducts ES
    have : Limits.PreservesFiniteProducts ((T13.schema ES).O.obj (op (T13.entObj Ent13.qr))) :=
      (T13.schema ES).alg _
    let A : Alg (Cxt TypeSide.TypeSig) :=
      ⟨Quotient.functor (homRel ES) ⋙ (T13.schema ES).O.obj (op (T13.entObj Ent13.qr)),
        (inferInstance : Limits.PreservesFiniteProducts (Quotient.functor (homRel ES) ⋙
          (T13.schema ES).O.obj (op (T13.entObj Ent13.qr))))⟩
    apply (eComp_bij A Q93.Qa).1
    funext τ y
    exact (NatTrans.naturality_apply α _ u0).symm.trans ((congrArg _ (hproj y)).trans
      ((h y).trans ((congrArg _ (hproj y)).symm.trans (NatTrans.naturality_apply β _ u0))))
  ext Θ o
  obtain ⟨f, rfl⟩ := Q93.resPhi_surj ES Θ o
  exact (NatTrans.naturality_apply α f u0).trans ((congrArg _ h0).trans
    (NatTrans.naturality_apply β f u0).symm)

/-- `φ_o` on an attribute arrow. -/
theorem R9_6p_phi_obs {τ : TypeSide.TSort} (y : Var Q93.Qa τ) :
    ((R9_6p_phi.hom.O.app (op R9_6p_r0)).app ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩))
      (Q93.attArrow ES y) =
    (Quotient.functor (homRel (R14.Etot ES))).map (X := ⟨[Sum.inl Vtx14.A]⟩)
      (Y := ⟨[Sum.inr τ]⟩) (CtxHom.single ((Q93.attrTerm y).translateV E9_5.ResTwin.F)) := by
  show ((R9_6p_mF.toMapping.O.app _).app _) _ = _
  unfold SchemaPres.PresMor.toMapping SchemaPres.profNat
  simp only [eqToIso]
  simp only [eqToHom_app]
  erw [eqToHom_app]
  change 𝟙 _ ≫ (Quotient.functor (homRel (SchemaPres.Etot ES R14))).map
      (CtxHom.translate E9_5.ResTwin.F (AlgPresentation.singleTo (Q93.attrTerm y))) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ z => cases z

theorem R9_6p_tr_last :
    (Q93.attrTerm E9_3.empLast).translateV E9_5.ResTwin.F = SchemaPres.attGen (P := R14) Att14.empLast := by
  unfold Query.attrTerm SchemaPres.attGen Term.translateV
  simp only [Term.translate]
  show Term.subst (Term.app _ (fun _ y => .var y)) _ = _
  simp only [Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ z => cases z

theorem R9_6p_tr_name :
    (Q93.attrTerm E9_3.deptName).translateV E9_5.ResTwin.F = SchemaPres.attGen (P := R14) Att14.deptName := by
  unfold Query.attrTerm SchemaPres.attGen Term.translateV
  simp only [Term.translate]
  show Term.subst (Term.app _ (fun _ y => .var y)) _ = _
  simp only [Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ z => cases z

theorem R9_6p_tr_diff :
    (Q93.attrTerm E9_3.diff).translateV E9_5.ResTwin.F = SchemaPres.attGen (P := R14) Att14.diff := by
  unfold Query.attrTerm SchemaPres.attGen Term.translateV
  simp only [Term.translate]
  show Term.subst (Term.app _ (fun _ y => .var y)) _ = _
  simp only [Term.subst]
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ z => cases z

theorem R9_6p_τ_Mr : (Mr (Q93.bimodule ES)).app (op R9_6p_r0) ≫ R9_6p_τ0 =
    (R9_6p_phi.hom.comp (F14 ES)).O.app (op R9_6p_r0) := by
  refine R9_6p_ext_u0 _ _ (fun {τ} y => ?_)
  refine (R9_6p_θ_Mr y).trans ?_
  show _ = ((F14 ES).O.app (op (R14.entObj Vtx14.A))).app _
    (((R9_6p_phi.hom.O.app (op R9_6p_r0)).app _) (Q93.attArrow ES y))
  rw [R9_6p_phi_obs y]
  match τ, y with
  | _, .zero =>
    refine (congrArg E78_obsArrow E78_α_last).trans ((F14_empLast ES).symm.trans ?_)
    exact congrArg (fun t => ((F14 ES).O.app _).app _
      (SchemaPres.obsClass (ES := ES) (P := R14) Vtx14.A _ t)) R9_6p_tr_last.symm
  | _, .succ .zero =>
    refine (congrArg E78_obsArrow E78_α_name).trans ((F14_deptName ES).symm.trans ?_)
    exact congrArg (fun t => ((F14 ES).O.app _).app _
      (SchemaPres.obsClass (ES := ES) (P := R14) Vtx14.A _ t)) R9_6p_tr_name.symm
  | _, .succ (.succ .zero) =>
    refine (congrArg E78_obsArrow E78_α_diff).trans ((F14_diff ES).symm.trans ?_)
    exact congrArg (fun t => ((F14 ES).O.app _).app _
      (SchemaPres.obsClass (ES := ES) (P := R14) Vtx14.A _ t)) R9_6p_tr_diff.symm
  | _, .succ (.succ (.succ z)) => nomatch z

theorem R9_6p_main :
    ∃ H : SchemaMapping (colSchema (Q93.bimodule ES)) (T13.schema ES),
      H.E.IsEquivalence ∧ IsIso H.O ∧
      (∃ αR : (R9_6p_phi.hom.comp (F14 ES)).E ≅ (iR (Q93.bimodule ES)).E ⋙ H.E,
        ∀ c, ((iR (Q93.bimodule ES)).comp H).O.app (op c) ≫
            (T13.schema ES).O.map (αR.hom.app c).op = (R9_6p_phi.hom.comp (F14 ES)).O.app (op c)) ∧
      (∃ αS : (G13 ES).E ≅ (iS (Q93.bimodule ES)).E ⋙ H.E,
        ∀ c, ((iS (Q93.bimodule ES)).comp H).O.app (op c) ≫
            (T13.schema ES).O.map (αS.hom.app c).op = (G13 ES).O.app (op c)) := by
  obtain ⟨hG⟩ := G13_fullyFaithful ES
  have := R9_6p_ff_full _ hG
  have := R9_6p_ff_faithful _ hG
  have := R9_6p_ff_isIsoO _ hG
  have : (R9_6p_phi.hom.comp (F14 ES)).E.Faithful :=
    ⟨fun {X Y} f g _ => Query.res_ent_sub _ _ f g⟩
  have : (R9_6p_phi.hom.comp (F14 ES)).E.Full := ⟨fun {X Y} f => by
    obtain rfl := R9_6p_res_obj X
    obtain rfl := R9_6p_res_obj Y
    exact ⟨𝟙 _, R9_6p_qr_sub _ _⟩⟩
  exact R9_6p_collage_of1 (Q93.bimodule ES) (R9_6p_phi.hom.comp (F14 ES)) (G13 ES) R9_6p_r0
    R9_6p_res_obj (fun f => Query.res_ent_sub _ _ f _) R9_6p_e0 R9_6p_e0_natS R9_6p_τ0 R9_6p_τ0_Mo
    R9_6p_e0_bij R9_6p_τ0_iso R9_6p_τ_Mr R9_6p_hemp R9_6p_ess

end R9_6p_Inst

/-- **9.6 (b).** `Col(M) ≅ T13` (an equivalence `H`), under which the collage inclusions `i_R`,
`i_S` are `F14` (after the iso `φ : R ≅ R14` of 9.5(a)) and `G13`. -/
theorem R9_6_paper_collage :
    ∃ (H : SchemaMapping (colSchema (Q93.bimodule ES)) (T13.schema ES))
      (φ : Q93.resultSchema.schema ES ≅ R14.schema ES),
      H.E.IsEquivalence ∧ IsIso H.O ∧
      (∃ αR : (φ.hom.comp (F14 ES)).E ≅ (iR (Q93.bimodule ES)).E ⋙ H.E,
        ∀ c, ((iR (Q93.bimodule ES)).comp H).O.app (op c) ≫
            (T13.schema ES).O.map (αR.hom.app c).op = (φ.hom.comp (F14 ES)).O.app (op c)) ∧
      (∃ αS : (G13 ES).E ≅ (iS (Q93.bimodule ES)).E ⋙ H.E,
        ∀ c, ((iS (Q93.bimodule ES)).comp H).O.app (op c) ≫
            (T13.schema ES).O.map (αS.hom.app c).op = (G13 ES).O.app (op c)) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := R9_6p_main
  exact ⟨H, R9_6p_phi, h1, h2, h3, h4⟩

/-- **9.6 (b), consequence.** Example 9.5's query matches Examples 7.8 and 7.10:
`Γ_Q(J) ≅ Δ_φ Δ_F Π_G J`, i.e. the result `DK58 = Δ_F K58` of Ex 7.10
read through `R ≅ R14`. (Stated with the iso `φ` of the previous theorem's shape: any `φ` with
`φ ; F14 ≅ iR ; H` works, so it is bundled with the collage data.) -/
theorem R9_6_paper_same_result :
    ∃ (H : SchemaMapping (colSchema (Q93.bimodule ES)) (T13.schema ES))
      (φ : Q93.resultSchema.schema ES ≅ R14.schema ES),
      H.E.IsEquivalence ∧ IsIso H.O ∧
      (∃ αR : (φ.hom.comp (F14 ES)).E ≅ (iR (Q93.bimodule ES)).E ⋙ H.E,
        ∀ c, ((iR (Q93.bimodule ES)).comp H).O.app (op c) ≫
            (T13.schema ES).O.map (αR.hom.app c).op = (φ.hom.comp (F14 ES)).O.app (op c)) ∧
      (∃ αS : (G13 ES).E ≅ (iS (Q93.bimodule ES)).E ⋙ H.E,
        ∀ c, ((iS (Q93.bimodule ES)).comp H).O.app (op c) ≫
            (T13.schema ES).O.map (αS.hom.app c).op = (G13 ES).O.app (op c)) ∧
      Nonempty (((Q93.eval ES).obj J58) ≅ (AlgDB.delta φ.hom).obj DK58) := by
  obtain ⟨H, φ, hE, hO, ⟨αR, hR⟩, ⟨αS, hS⟩⟩ := R9_6_paper_collage
  refine ⟨H, φ, hE, hO, ⟨αR, hR⟩, ⟨αS, hS⟩, ?_⟩
  haveI := hE
  haveI := hO
  obtain ⟨e⟩ := R9_6p_same_of (Q93.bimodule ES) H
    (R9_6p_collageFF H (Functor.FullyFaithful.ofFullyFaithful H.E)) _ (G13 ES) αR hR αS hS J58
  exact ⟨e ≪≫ (HData.deltaCompIso φ.hom (F14 ES)).app K58⟩

end AlgDB.Paper.R9_6_paper
