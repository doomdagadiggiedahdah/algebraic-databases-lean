import AlgDB.Paper.C8_34
import AlgDB.Paper.E9_5
import AlgDB.Bicat.Equipment
import AlgDB.Tests.ExamplesAux

/-!
# R9.6: a query is `Δ_{i_R} ∘ Π_{i_S}` through the collage

Paper, Section 9.6, l.5687-5712 (paraphrased; `ref/paper.txt`). By Corollary 8.34, the result of any query Q
on S, with result schema R and associated bimodule M, is obtained equivalently as the composite of data
migration functors S-Inst --Π_{i_S}--> Col(M)-Inst --Δ_{i_R}--> R-Inst, with Δ_{i_R} Π_{i_S}(J) ≅ Γ_Q(J)
(50). Here i_R : R → Col(M) ← S : i_S are the schema mappings into the bimodule collage, as in Section 8.29.
E.g. Example 9.5's query agrees with Examples 7.8 and 7.10: there Col(M) ≅ T from (25) and the
mappings F, G are the collage inclusions, giving a case of (50).

Formalisation.
* `query_collage`: (50) for a [PRES] query `Q` (S9.4's `Q.eval`), obtained from C8.34 (`C8_34_gamma`) applied to `Q.bimodule`.
* The example uses the semantic twin `M93` of E9.5, because E7.8/E7.10 exist only as twins
  (`Tests/Examples.lean`):
  - `R9_6_collage`: `Col(M) ≅ T` (an equivalence of entity categories that carries `Col(M)_o`
    to `T_o`), under which `i_R ↦ F` and `i_S ↦ G` on entities.
  - `R9_6_example`: `Γ_M(J) ≅ Δ_F Π_G(J)` (= `DK` of E7.10).
  - `R9_6_same_rows`: the E9.5 table equals the E7.10 table, proved from the two table statements.
-/

namespace AlgDB.Paper.R9_6

open CategoryTheory Opposite AlgDB.Syntax AlgDB.Bimodule AlgDB.Paper.E9_5
open AlgDB.Tests AlgDB.Tests.Ex

/-- **Remark 9.6, (50).** `Γ_Q(J) ≅ Δ_{i_R} Π_{i_S}(J)`, naturally in `J`. -/
theorem query_collage {S : Signature.{0}} {P : SchemaPres S} (Q : Query P)
    (ES : Set (Equation S)) :
    Nonempty (Q.eval ES ≅ Pi (iS (Q.bimodule ES)) ⋙ delta (iR (Q.bimodule ES))) :=
  C8_34_gamma (Q.bimodule ES)

section Helpers
open AlgDB.Tests AlgDB.Tests.Ex AlgDB.Paper.E6_16

/-- Generator row of `I` at `qgen i`. -/
def genI : (i : QGen) → IE.obj (qgen i)
  | .f => show Fin 6 from 0
  | .g => show Fin 2 from 1

/-- Row of `I` at `s` of the path `(i, q)`. -/
def psi (s : SOb) (p : Σ i : QGen, (qgen i ⟶ s)) : IE.obj s := IE.map p.2 (genI p.1)

/-- Inverse of `psi`: the path of each row. -/
def pinv : (s : SOb) → IE.obj s → Σ i : QGen, (qgen i ⟶ s)
  | .emp, x => (![⟨.f, SHom.idE⟩, ⟨.f, SHom.mgr⟩, ⟨.f, SHom.ws⟩, ⟨.f, SHom.wsm⟩,
      ⟨.g, SHom.sec⟩, ⟨.g, SHom.secm⟩] : Fin 6 → Σ i : QGen, (qgen i ⟶ .emp)) x
  | .dept, x => (![⟨.f, SHom.wrk⟩, ⟨.g, SHom.idD⟩] : Fin 2 → Σ i : QGen, (qgen i ⟶ .dept)) x

theorem psi_pinv (s : SOb) (x : IE.obj s) : psi s (pinv s x) = x := by
  cases s
  · change Fin 6 at x; fin_cases x <;> rfl
  · change Fin 2 at x; fin_cases x <;> rfl

theorem pinv_psi (s : SOb) (p : Σ i : QGen, (qgen i ⟶ s)) : pinv s (psi s p) = p := by
  obtain ⟨i, q⟩ := p
  cases i <;> cases q <;> rfl

theorem pinv_nat {s t : SOb} (h : s ⟶ t) (x : IE.obj s) :
    pinv t (IE.map h x) = ⟨(pinv s x).1, (pinv s x).2 ≫ h⟩ := by
  have := pinv_psi t ⟨(pinv s x).1, (pinv s x).2 ≫ h⟩
  rw [← this]
  congr 1
  have h1 := psi_pinv s x
  unfold psi at *
  simp only [Functor.map_comp, types_comp_apply] at *
  rw [h1]

theorem Mee_id (r : R.schema.E) (u : SOb) (g : IE.obj u) :
    ((Mee M93).map (𝟙 r).op).app u g = g := by
  rw [op_id, CategoryTheory.Functor.map_id]; rfl

/-- The functor `Col(M)_e ⥤ T_e`. -/
def eFun : MCol M93 ⥤ TOb where
  obj
    | .inl _ => .new
    | .inr s => .old s
  map {X Y} f := match X, Y, f with
    | .inl _, .inl _, _ => (PUnit.unit : (Ext.new : TOb) ⟶ .new)
    | .inl _, .inr s, x => (pinv s (show IE.obj s from x) : (Ext.new : TOb) ⟶ .old s)
    | .inr _, .inr _, f => (f : _ ⟶ _)
    | .inr _, .inl _, f => PEmpty.elim f
  map_id := by
    rintro (a | s) <;> rfl
  map_comp := by
    rintro (a | s) (b | t) (c | u) f g <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    · rfl
    · change a ⟶ b at f
      obtain ⟨⟨⟩⟩ := a
      obtain ⟨⟨⟩⟩ := b
      obtain rfl : f = 𝟙 _ := rfl
      exact congrArg (fun x => pinv u x) (Mee_id _ u g)
    · change ((Mee M93).obj (op a)).obj t at f
      change t ⟶ u at g
      exact pinv_nat g f
    · rfl


theorem eFun_inj : ∀ {X Y : MCol M93} (f g : X ⟶ Y), eFun.map f = eFun.map g → f = g := by
  rintro (a | s) (b | t) f g h
  · change a ⟶ b at f g
    obtain ⟨⟨⟩⟩ := a
    obtain ⟨⟨⟩⟩ := b
    exact Subsingleton.elim (α := (⟨⟨⟩⟩ : Discrete PUnit) ⟶ ⟨⟨⟩⟩) f g
  · change ((Mee M93).obj (op a)).obj t at f g
    have h' : pinv t (show IE.obj t from f) = pinv t (show IE.obj t from g) := h
    exact (psi_pinv t _).symm.trans ((congrArg (psi t) h').trans (psi_pinv t _))
  · exact PEmpty.elim f
  · exact h

instance : eFun.Faithful := ⟨fun {X Y} {f g} h => eFun_inj f g h⟩

instance : eFun.Full where
  map_surjective := by
    rintro (a | s) (b | t) q
    · change (Ext.new : TOb) ⟶ .new at q
      obtain ⟨⟨⟩⟩ := a
      obtain ⟨⟨⟩⟩ := b
      exact ⟨(𝟙 _ : MCol.inl _ ⟶ MCol.inl _), rfl⟩
    · change (Ext.new : TOb) ⟶ .old t at q
      exact ⟨(show IE.obj t from psi t q), pinv_psi t q⟩
    · exact PEmpty.elim (show PEmpty from q)
    · exact ⟨(q : s ⟶ t), rfl⟩

instance : eFun.EssSurj where
  mem_essImage := by
    rintro (s | _)
    · exact ⟨.inr s, ⟨Iso.refl _⟩⟩
    · exact ⟨.inl ⟨⟨⟩⟩, ⟨Iso.refl _⟩⟩

instance : eFun.IsEquivalence where

/-- The equivalence `Col(M) ≃ T` on entity categories. -/
noncomputable def eEquiv : MCol M93 ≌ TOb := Functor.asEquivalence eFun

example : eEquiv.functor = eFun := rfl


/-! ### The null space `INull` versus the observations `T_V(new)` -/

theorem Ihq (c : SOb) (x : IE.obj c) (ξ : INull) :
    S.Q c (fun d p a => ival d a (IE.map p x) ξ) := by
  obtain ⟨⟨s, l, n⟩, h0, h1, h2, h3⟩ := ξ
  cases c
  · change Fin 6 at x
    change @LE.le ℤ _ (s x) (s (imgr x))
    fin_cases x <;> simp [imgr] <;> omega
  · trivial

theorem psi_comp {s t : SOb} (p : Σ i : QGen, (qgen i ⟶ s)) (h : s ⟶ t) :
    psi t ⟨p.1, p.2 ≫ h⟩ = IE.map h (psi s p) := by
  unfold psi
  simp only [Functor.map_comp, types_comp_apply]

/-- `INull → T_V(new)`. -/
def ofI (ξ : INull) : T.V.obj (Ext.new : TOb) :=
  ⟨fun d p a => match d, p, a with
      | .old c, p, a => ival c a (psi c p) ξ
      | .new, _, a => PEmpty.elim a,
   fun d p => by
    cases d with
    | old c =>
      have h := Ihq c (psi c (p : Σ i : QGen, (qgen i ⟶ c))) ξ
      have e : (fun d' (q : c ⟶ d') (a : S.Att d') => ival d' a (IE.map q (psi c (p : Σ i : QGen, (qgen i ⟶ c)))) ξ) = (fun d' (q : c ⟶ d') (a : S.Att d') => ival d' a (psi d' ⟨(p : Σ i : QGen, (qgen i ⟶ c)).1, (p : Σ i : QGen, (qgen i ⟶ c)).2 ≫ q⟩) ξ) := by
        funext d' q a
        exact congrArg (fun x => ival d' a x ξ) (psi_comp (s := c) (t := d') (p : Σ i : QGen, (qgen i ⟶ c)) q).symm
      exact Eq.mp (congrArg (S.Q c) e) h
    | new =>
      refine ⟨?_, ?_⟩
      · exact ξ.2.2.2.2
      · rfl⟩


/-- The path of the row `i` of `I(Emp)`, as a hom `new ⟶ old emp`. -/
abbrev pE (i : Fin 6) : (Ext.new : TOb) ⟶ .old .emp := pinv .emp i
/-- The path of the row `j` of `I(Dept)`, as a hom `new ⟶ old dept`. -/
abbrev pD (j : Fin 2) : (Ext.new : TOb) ⟶ .old .dept := pinv .dept j

/-- `T_V(new) → INull`. -/
def toI (w : T.V.obj (Ext.new : TOb)) : INull :=
  ⟨(fun i : Fin 6 => (w.1 (.old .emp) (pE i) SAtt.sal : ℤ),
    fun i : Fin 6 => (w.1 (.old .emp) (pE i) SAtt.last : String),
    (w.1 (.old .dept) (pD 1) SAtt.name : String)),
   ⟨w.2 (.old .emp) (pE 0), w.2 (.old .emp) (pE 2), w.2 (.old .emp) (pE 4), (w.2 .new (𝟙 _)).1⟩⟩


theorem toI_ofI (ξ : INull) : toI (ofI ξ) = ξ := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    exact congrArg (fun x : IE.obj .emp => ival .emp .sal x ξ) (psi_pinv .emp i)
  · funext i
    exact congrArg (fun x : IE.obj .emp => ival .emp .last x ξ) (psi_pinv .emp i)
  · exact congrArg (fun x : IE.obj .dept => ival .dept .name x ξ) (psi_pinv .dept (1 : Fin 2))

theorem ofI_toI (w : T.V.obj (Ext.new : TOb)) : ofI (toI w) = w := by
  refine Subtype.ext ?_
  funext d p a
  cases d with
  | old c =>
    have hp := pinv_psi c (p : Σ i : QGen, (qgen i ⟶ c))
    cases c with
    | emp =>
      cases a
      · exact congrArg (fun q : (Ext.new : TOb) ⟶ .old .emp => w.1 (.old .emp) q .sal) hp
      · exact congrArg (fun q : (Ext.new : TOb) ⟶ .old .emp => w.1 (.old .emp) q .last) hp
    | dept =>
      cases a
      have h2 := (w.2 .new (𝟙 _)).2
      obtain ⟨i, q⟩ := (p : Σ i : QGen, (qgen i ⟶ .dept))
      cases i <;> cases q
      · exact h2.symm
      · rfl
  | new => exact PEmpty.elim a


theorem Mo_eq (s : SOb) (t : Ty) (x : IE.obj s) (o : (S.schema.O.obj (op s)).obj t) :
    Mo M93 ⟨⟨⟩⟩ s t x o = TypeCat.ofHom (S.rowObs IE (X := INull) ival
      (fun c x ξ => Ihq c x ξ) s x) ≫ o := rfl


/-- Forward cell: observables of `T` at `e X` to observables of `Col(M)` at `X`. -/
def oF : (X : MCol M93) → (T.schema.O.obj (op (eFun.obj X)) ⟶ (colSchema M93).O.obj (op X))
  | .inl _ =>
    { app := fun t => TypeCat.ofHom fun o => TypeCat.ofHom ofI ≫ o
      naturality := fun _ _ _ => rfl }
  | .inr s =>
    { app := fun t => TypeCat.ofHom fun o => TypeCat.ofHom (ρGinv s) ≫ o
      naturality := fun _ _ _ => rfl }

/-- Backward cell. -/
def oB : (X : MCol M93) → ((colSchema M93).O.obj (op X) ⟶ T.schema.O.obj (op (eFun.obj X)))
  | .inl _ =>
    { app := fun t => TypeCat.ofHom fun o => TypeCat.ofHom toI ≫ o
      naturality := fun _ _ _ => rfl }
  | .inr s =>
    { app := fun t => TypeCat.ofHom fun o => TypeCat.ofHom (ρG s) ≫ o
      naturality := fun _ _ _ => rfl }

theorem cancel1 {t : Ty} (o : INull ⟶ ι.obj t) :
    TypeCat.ofHom ofI ≫ (TypeCat.ofHom toI ≫ o) = o := by
  ext ξ
  exact congrArg (fun x => (@id (INull ⟶ ι.obj t) o) x) (toI_ofI ξ)

theorem cancel2 {t : Ty} (o : T.V.obj (Ext.new : TOb) ⟶ ι.obj t) :
    TypeCat.ofHom toI ≫ (TypeCat.ofHom ofI ≫ o) = o := by
  ext w
  exact congrArg (fun x => (@id (T.V.obj (Ext.new : TOb) ⟶ ι.obj t) o) x) (ofI_toI w)

theorem cancel3 (s : SOb) {t : Ty} (o : T.V.obj (Ext.old s) ⟶ ι.obj t) :
    TypeCat.ofHom (ρG s) ≫ (TypeCat.ofHom (ρGinv s) ≫ o) = o := by
  ext w
  exact congrArg (fun x => (@id (T.V.obj (Ext.old s) ⟶ ι.obj t) o) x) (ρGinv_ρG s w)

theorem cancel4 (s : SOb) {t : Ty} (o : S.V.obj s ⟶ ι.obj t) :
    TypeCat.ofHom (ρGinv s) ≫ (TypeCat.ofHom (ρG s) ≫ o) = o := by
  ext w
  rfl

/-- The iso of observable spaces at `X`. -/
def oIso (X : MCol M93) : T.schema.O.obj (op (eFun.obj X)) ≅ (colSchema M93).O.obj (op X) where
  hom := oF X
  inv := oB X
  hom_inv_id := by
    cases X with
    | inl r => ext t o; exact cancel2 o
    | inr s => ext t o; exact cancel3 s o
  inv_hom_id := by
    cases X with
    | inl r => ext t o; exact cancel1 (t := t) o
    | inr s => ext t o; exact cancel4 s o


theorem ofI_map {s : SOb} (x : IE.obj s) (ξ : INull) :
    T.V.map (pinv s x : (Ext.new : TOb) ⟶ .old s) (ofI ξ) =
      ρGinv s (S.rowObs IE (X := INull) ival (fun c x ξ => Ihq c x ξ) s x ξ) := by
  refine Subtype.ext ?_
  funext d' q a
  cases d' with
  | old d'' =>
    have h := psi_comp (s := s) (t := d'') (pinv s x) q
    rw [psi_pinv] at h
    exact congrArg (fun y => ival d'' a y ξ) h
  | new => exact PEmpty.elim q

theorem ρGinv_map {s t : SOb} (f : s ⟶ t) (w : S.V.obj s) :
    T.V.map (Ext.incl.map f : (Ext.old s : TOb) ⟶ .old t) (ρGinv s w) = ρGinv t (S.V.map f w) := by
  refine Subtype.ext ?_
  funext d' q a
  cases d' with
  | old d'' => rfl
  | new => exact PEmpty.elim q


theorem oIso_nat {Y X : MCol M93} (f : Y ⟶ X) :
    (eFun.op ⋙ T.schema.O).map f.op ≫ (oIso Y).hom =
      (oIso X).hom ≫ (colSchema M93).O.map f.op := by
  rcases Y with a | s <;> rcases X with b | t
  · change a ⟶ b at f
    obtain ⟨⟨⟩⟩ := a
    obtain ⟨⟨⟩⟩ := b
    obtain rfl : f = 𝟙 _ := rfl
    ext t o
    rfl
  · change ((Mee M93).obj (op a)).obj t at f
    ext t' o
    change TypeCat.ofHom ofI ≫ (T.V.map (pinv t (show IE.obj t from f)) ≫
      (show T.V.obj (Ext.old t) ⟶ ι.obj t' from o)) = TypeCat.ofHom (S.rowObs IE (X := INull) ival
        (fun c x ξ => Ihq c x ξ) t f) ≫ (TypeCat.ofHom (ρGinv t) ≫
      (show T.V.obj (Ext.old t) ⟶ ι.obj t' from o))
    ext ξ
    exact congrArg (fun y => (show T.V.obj (Ext.old t) ⟶ ι.obj t' from o) y) (ofI_map f ξ)
  · exact PEmpty.elim f
  · change s ⟶ t at f
    ext t' o
    change TypeCat.ofHom (ρGinv s) ≫ (T.V.map (Ext.incl.map f : (Ext.old s : TOb) ⟶ .old t) ≫
      (show T.V.obj (Ext.old t) ⟶ ι.obj t' from o)) = S.V.map f ≫ (TypeCat.ofHom (ρGinv t) ≫
      (show T.V.obj (Ext.old t) ⟶ ι.obj t' from o))
    ext w
    exact congrArg (fun y => (show T.V.obj (Ext.old t) ⟶ ι.obj t' from o) y) (ρGinv_map f w)




/-! ### The schema mapping `H : Col(M) → T` and the transport of `Γ_M(J)` to `Δ_F Π_G J` -/

/-- The observable iso, natural in `X`. -/
noncomputable def oNat : eFun.op ⋙ T.schema.O ≅ (colSchema M93).O :=
  NatIso.ofComponents (fun X => oIso X.unop) (fun {X Y} f => oIso_nat f.unop)

/-- The schema mapping `H : Col(M) → T`. -/
noncomputable def HMap : SchemaMapping (colSchema M93) T.schema := ⟨eFun, oNat.inv⟩

/-- Preimage on observables. -/
noncomputable def Hpre : {X Y : (colSchema M93).Collage} → (HMap.collage.obj X ⟶ HMap.collage.obj Y) → (X ⟶ Y)
  | .ent _, .ent _, f => eFun.preimage f
  | .ent a, .ty t, o => (oF a).app t o
  | .ty _, .ty _, f => f
  | .ty _, .ent _, f => PEmpty.elim f

noncomputable def hH : HMap.collage.FullyFaithful where
  preimage := Hpre
  map_preimage := by
    rintro (a | s) (b | t) f
    · exact eFun.map_preimage f
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (oIso a).hom_inv_id t) f
    · exact PEmpty.elim f
    · rfl
  preimage_map := by
    rintro (a | s) (b | t) f
    · exact eFun.preimage_map f
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (oIso a).inv_hom_id t) f
    · exact PEmpty.elim f
    · rfl


section Congr
variable {𝒯 : Type} [SmallCategory 𝒯] {S T : Schema 𝒯} (A B : SchemaMapping S T)
  (α : A.E ≅ B.E)
  (h : ∀ c, B.O.app (op c) ≫ T.O.map (α.hom.app c).op = A.O.app (op c))

/-- Isomorphic schema mappings have isomorphic collage functors. -/
def collageIsoOfIso : A.collage ≅ B.collage :=
  NatIso.ofComponents (fun X => match X with
    | .ent c => T.ιE.mapIso (α.app c)
    | .ty _ => Iso.refl _)
    (by
      rintro (a | s) (b | t) f
      · change a ⟶ b at f
        exact α.hom.naturality f
      · change (S.O.obj (op a)).obj t at f
        exact (Category.comp_id _).trans
          (congrArg (fun φ => (φ.app t) f) (h a)).symm
      · exact PEmpty.elim (show PEmpty from f)
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Isomorphic schema mappings have isomorphic `Δ`. -/
def deltaIsoOfIso : delta A ≅ delta B :=
  NatIso.ofComponents
    (fun I => (IsInstance S).isoMk (Functor.isoWhiskerRight (collageIsoOfIso A B α h) I.obj))
    (by
      intro I J f
      apply ObjectProperty.hom_ext
      ext X x
      exact (ConcreteCategory.congr_hom (f.hom.naturality ((collageIsoOfIso A B α h).hom.app X)) x).symm)

end Congr

theorem Mr_app (r : R.schema.E) (t : Ty) (o : (R.schema.O.obj (op r)).obj t) :
    ((Mr M93).app (op r)).app t o = TypeCat.ofHom (retRow r) ≫ o := rfl


/-- `F_e ≅ (i_R ; H)_e`. -/
noncomputable def αR : F.E ≅ (iRE M93 ⋙ eFun) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `G_e ≅ (i_S ; H)_e`. -/
noncomputable def αS : G.E ≅ (iSE M93 ⋙ eFun) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

theorem key_F (w : T.V.obj (Ext.new : TOb)) :
    retRow ⟨⟨⟩⟩ (toI w) = (⟨fun _ _ a => match a with
        | .diff => @HSub.hSub ℤ ℤ ℤ _ (w.1 (.old .emp) (pg ≫ psec) SAtt.sal)
            (w.1 (.old .emp) pf SAtt.sal)
        | .empLast => (w.1 (.old .emp) pf SAtt.last : String)
        | .deptName => (w.1 (.old .dept) pg SAtt.name : String),
      fun _ _ => trivial⟩ : R.V.obj ⟨⟨⟩⟩) := by
  refine Subtype.ext ?_
  funext _ _ a
  cases a <;> rfl

theorem compat_F (c : R.schema.E) :
    ((iR M93).comp HMap).O.app (op c) ≫ T.schema.O.map (αR.hom.app c).op = F.O.app (op c) := by
  ext t o
  obtain ⟨⟨⟩⟩ := c
  show (TypeCat.ofHom toI ≫ (TypeCat.ofHom (retRow ⟨⟨⟩⟩) ≫
    (show R.V.obj ⟨⟨⟩⟩ ⟶ ι.obj t from o))) = _
  ext w
  exact congrArg (fun x => (show R.V.obj ⟨⟨⟩⟩ ⟶ ι.obj t from o) x) (key_F w).symm


theorem compat_G (c : S.schema.E) :
    ((iS M93).comp HMap).O.app (op c) ≫ T.schema.O.map (αS.hom.app c).op = G.O.app (op c) := by
  have h1 : T.schema.O.map (αS.hom.app c).op = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  refine (congrArg (fun φ => ((iS M93).comp HMap).O.app (op c) ≫ φ) h1).trans
    ((Category.comp_id _).trans ?_)
  ext t o
  rfl


noncomputable def deltaFIso : delta F ≅ delta ((iR M93).comp HMap) :=
  deltaIsoOfIso F ((iR M93).comp HMap) αR compat_F

noncomputable def deltaGIso : delta G ≅ delta ((iS M93).comp HMap) :=
  deltaIsoOfIso G ((iS M93).comp HMap) αS compat_G

theorem example_aux : Nonempty (M93.Gamma.obj J ≅ DK) := by
  obtain ⟨γ⟩ := C8_34_gamma M93
  have adjH := adjPi HMap
  have adj : (delta HMap ⋙ delta (iS M93)) ⊣ (Pi (iS M93) ⋙ Pi HMap) :=
    adjH.comp (adjPi (iS M93))
  have isoG : delta G ≅ delta HMap ⋙ delta (iS M93) :=
    deltaGIso ≪≫ HData.deltaCompIso (iS M93) HMap
  have adj' : delta G ⊣ (Pi (iS M93) ⋙ Pi HMap) := adj.ofNatIsoLeft isoG.symm
  have uniq : Pi G ≅ Pi (iS M93) ⋙ Pi HMap := Adjunction.rightAdjointUniq (adjPi G) adj'
  haveI : IsIso (adjH.counit.app ((Pi (iS M93)).obj J)) :=
    counit_isIso_of_fullyFaithful HMap hH adjH _
  let P := (Pi (iS M93)).obj J
  let e1 : DK ≅ (delta F).obj ((Pi HMap).obj P) := (delta F).mapIso (uniq.app J)
  let e2 : (delta F).obj ((Pi HMap).obj P) ≅ (delta ((iR M93).comp HMap)).obj ((Pi HMap).obj P) :=
    deltaFIso.app _
  let e3 : (delta ((iR M93).comp HMap)).obj ((Pi HMap).obj P) ≅
      (delta (iR M93)).obj ((delta HMap).obj ((Pi HMap).obj P)) :=
    (HData.deltaCompIso (iR M93) HMap).app _
  let e4 : (delta (iR M93)).obj ((delta HMap).obj ((Pi HMap).obj P)) ≅ (delta (iR M93)).obj P :=
    (delta (iR M93)).mapIso (asIso (adjH.counit.app P))
  exact ⟨γ.app J ≪≫ (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4).symm⟩


end Helpers

/-- **9.6.** The bimodule collage is `Col(M) ≅ T` (25), and the mappings `F`, `G` are the collage inclusions. -/
theorem R9_6_collage :
    ∃ e : (colSchema M93).E ≌ T.schema.E,
      Nonempty (e.functor.op ⋙ T.schema.O ≅ (colSchema M93).O) ∧
      Nonempty (iRE M93 ⋙ e.functor ≅ F.E) ∧ Nonempty (iSE M93 ⋙ e.functor ≅ G.E) := by
  refine ⟨eEquiv, ⟨NatIso.ofComponents (fun X => oIso X.unop) ?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f
    exact oIso_nat f.unop
  · exact NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  · exact NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **9.6.** The query of Example 9.5 agrees with Examples 7.8 and 7.10: `Γ_M(J) ≅ Δ_F Π_G(J)`. -/
theorem R9_6_example : Nonempty (M93.Gamma.obj J ≅ DK) := by
  exact example_aux

/-- **9.6.** The two tables agree (E9.5 and E7.10). -/
theorem R9_6_same_rows :
    Set.range (fun row => (col .empLast row, col .deptName row, col .diff row)) =
      Set.range (fun r => (aVal .empLast r, aVal .deptName r, aVal .diff r)) := by
  rw [E9_5_table, ex_7_10_rows]

end AlgDB.Paper.R9_6
