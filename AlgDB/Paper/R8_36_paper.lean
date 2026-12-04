import AlgDB.Paper.C8_35
import AlgDB.Paper.S7_11
import AlgDB.Paper.R7_6
import AlgDB.Paper.C6_8
import AlgDB.Paper.E6_10a
import AlgDB.Paper.E6_10b

/-!
# Remark 8.36 (statement and typed reading)

Paper, Remark 8.36, l.5436-5445 (paraphrased; `ref/paper.txt`). A functor F : 𝒞 → 𝒟 is a parametric
right adjoint when every slice F/c : 𝒞/c → 𝒟/(Fc) is a right adjoint. For instance categories, every
parametric right adjoint between them is isomorphic to some Σ_dopf ∘ Δ ∘ Π, the left pushforward
being along a discrete op-fibration (as in Section 7.11).

Reading: `Σ_D ∘ Δ_G ∘ Π_F` is applicative (`Π_F` first): for `F : R → X`, `G : A → X`,
`D : A → S` with `D̃` a discrete opfibration, the functor `Π_F ⋙ Δ_G ⋙ Σ_D : R-Inst ⥤ S-Inst`.
The intermediate schemas `X`, `A` are existentially quantified.
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- A functor `F : 𝒞 ⥤ 𝒟` is a parametric right adjoint if for every `c`, the slice functor
`F/c = Over.post F : 𝒞/c ⥤ 𝒟/(F c)` is a right adjoint. -/
def R8_36_IsParametricRightAdjoint {C D : Type*} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∀ c : C, (Over.post (X := c) F).IsRightAdjoint

/-- The shape `Σ_dopf ◦ Δ ◦ Π`, i.e. `Π_F ⋙ Δ_G ⋙ Σ_D` with `D` a discrete opfibration. -/
def R8_36_IsSigmaDeltaPi {R S : Schema 𝒯} (H : Instance R ⥤ Instance S) : Prop :=
  ∃ (X A : Schema 𝒯) (F : SchemaMapping R X) (G : SchemaMapping A X) (D : SchemaMapping A S),
    S7_11.IsDiscreteOpfibration D.collage ∧ Nonempty (H ≅ Pi F ⋙ delta G ⋙ Sigma D)

/-- **Remark 8.36 (literal, untyped reading).** Every parametric right adjoint `R-Inst ⥤ S-Inst` is
naturally isomorphic to `Σ_dopf ∘ Δ ∘ Π`, stated as a `Prop`. It is refuted by `R8_36_paper_refuted`
below; the reading proved true is `R8_36_paper_typed`. -/
def R8_36_paper : Prop :=
  ∀ {R S : Schema 𝒯} (H : Instance R ⥤ Instance S),
    R8_36_IsParametricRightAdjoint H → R8_36_IsSigmaDeltaPi H

section R8_36_typed

open Limits Opposite

/-! ### Typed reading: helpers `R8_36_typed_*` -/

/-- A natural transformation between functors out of a collage, from its entity part, its type
part and compatibility with the observables. -/
def R8_36_typed_collageHom {S : Schema 𝒯} {M N : S.Collage ⥤ Type u}
    (φE : S.ιE ⋙ M ⟶ S.ιE ⋙ N) (φT : S.ιT ⋙ M ⟶ S.ιT ⋙ N)
    (h : ∀ (c : S.E) (t : 𝒯) (o : (S.O.obj (op c)).obj t) (x : M.obj (.ent c)),
      φT.app t (M.map (S.attr o) x) = N.map (S.attr o) (φE.app c x)) : M ⟶ N where
  app
    | .ent c => φE.app c
    | .ty t => φT.app t
  naturality := by
    rintro (a | s) (b | t) f
    · exact φE.naturality f
    · ext x; exact h a t f x
    · exact PEmpty.elim f
    · exact φT.naturality f

theorem R8_36_typed_hom_ext {S : Schema 𝒯} {I J : Instance S} {f g : I ⟶ J}
    (hE : ∀ c x, f.hom.app (.ent c) x = g.hom.app (.ent c) x)
    (hT : ∀ t x, f.hom.app (.ty t) x = g.hom.app (.ty t) x) : f = g := by
  apply ObjectProperty.hom_ext
  ext X x
  rcases X with c | t
  · exact hE c x
  · exact hT t x

theorem R8_36_typed_sig_id_aux {C : Type u} [Category.{u} C] {F : C ⥤ Type u}
    (J : F.Elements ⥤ Type u) {c : C} {p q : F.obj c}
    (u : Functor.Elements.mk p ⟶ Functor.Elements.mk q) (hu : u.hom = 𝟙 c)
    (x : J.obj (Functor.Elements.mk p)) : HEq (J.map u x) x := by
  have h : q = p := by
    have := u.map_val
    rw [hu] at this
    have h2 : F.map (𝟙 c) p = p := by simp
    exact this.symm.trans h2
  subst h
  have : u = 𝟙 _ := Functor.Elements.Hom.ext hu
  subst this
  simp

theorem R8_36_typed_sig_comp_aux {C : Type u} [Category.{u} C] {F : C ⥤ Type u}
    (J : F.Elements ⥤ Type u)
    {a b c : C} {p : F.obj a} {q : F.obj b} {r r' : F.obj c} (f : a ⟶ b) (g : b ⟶ c)
    (hu : F.map f p = q) (hv : F.map g q = r) (hw : F.map (f ≫ g) p = r')
    (x : J.obj (Functor.Elements.mk p)) :
    HEq (J.map (show Functor.Elements.mk q ⟶ Functor.Elements.mk r from ⟨g, hv⟩)
      (J.map (show Functor.Elements.mk p ⟶ Functor.Elements.mk q from ⟨f, hu⟩) x))
      (J.map (show Functor.Elements.mk p ⟶ Functor.Elements.mk r' from ⟨f ≫ g, hw⟩) x) := by
  have hr : r = r' := by rw [← hv, ← hu, ← hw, Functor.map_comp]; rfl
  subst hr
  have : (Functor.Elements.Hom.mk (x := Functor.Elements.mk p) (y := Functor.Elements.mk r)
        (f ≫ g) hw) =
      CategoryStruct.comp (X := Functor.Elements.mk p) (Y := Functor.Elements.mk q)
        (Z := Functor.Elements.mk r)
        (Functor.Elements.Hom.mk (x := Functor.Elements.mk p) (y := Functor.Elements.mk q) f hu)
        (Functor.Elements.Hom.mk (x := Functor.Elements.mk q) (y := Functor.Elements.mk r) g hv) :=
    Functor.Elements.Hom.ext rfl
  rw [this]
  simp

/-- The pointwise coproduct `c ↦ ∐_{p ∈ F c} J(c,p)`. -/
def R8_36_typed_sig {C : Type u} [Category.{u} C] (F : C ⥤ Type u) (J : F.Elements ⥤ Type u) :
    C ⥤ Type u where
  obj c := (p : F.obj c) × J.obj (Functor.Elements.mk p)
  map {c c'} g := TypeCat.ofHom fun x =>
    ⟨F.map g x.1, J.map (show Functor.Elements.mk x.1 ⟶ Functor.Elements.mk (F.map g x.1) from
      ⟨g, rfl⟩) x.2⟩
  map_id c := by
    ext ⟨p, x⟩
    · simp
    · exact R8_36_typed_sig_id_aux J _ (by simp) x
  map_comp f g := by
    ext ⟨p, x⟩
    · simp
    · exact (R8_36_typed_sig_comp_aux J f g rfl rfl (by rw [Functor.map_comp]) x).symm

section ElSchema

variable {S : Schema 𝒯} (P : Instance S)

/-- The schema of elements of (the entity part of) an `S`-instance `P`. -/
def R8_36_typed_elSchema : Schema 𝒯 where
  E := (S.ιE ⋙ P.obj).Elements
  O := (Functor.Elements.π (S.ιE ⋙ P.obj)).op ⋙ S.O
  alg c := S.alg _

/-- The projection `D : el(P) → S`. -/
def R8_36_typed_D : SchemaMapping (R8_36_typed_elSchema P) S where
  E := Functor.Elements.π _
  O := 𝟙 _

theorem R8_36_typed_dopf : S7_11.IsDiscreteOpfibration (R8_36_typed_D P).collage := by
  intro X d f
  rcases X with x | s
  · rcases d with c' | t
    · change x.obj ⟶ c' at f
      refine ⟨⟨Schema.Collage.ent (Functor.Elements.mk ((S.ιE ⋙ P.obj).map f x.val)),
        (Functor.Elements.homMk f rfl : x ⟶ _)⟩, ⟨rfl, ?_⟩, ?_⟩
      · exact S7_11.comp_eqToHom_rfl' _ _
      · rintro ⟨Y, g⟩ ⟨h, hg⟩
        rcases Y with y | t'
        · obtain @⟨c'', p''⟩ := y
          have hc : c'' = c' := by injection h
          subst hc
          have hg' := (S7_11.comp_eqToHom_rfl' _ _).symm.trans hg
          let g' : x ⟶ Functor.Elements.mk p'' := g
          have hg2 : g'.hom = f := hg'
          have hp : (S.ιE ⋙ P.obj).map f x.val = p'' := by
            rw [← hg2]; exact g'.map_val
          subst hp
          exact Sigma.ext rfl (heq_of_eq (Functor.Elements.hom_ext (x := x) (f := g') hg2))
        · cases h
    · refine ⟨⟨Schema.Collage.ty t, f⟩, ⟨rfl, ?_⟩, ?_⟩
      · exact S7_11.comp_eqToHom_rfl' _ _
      · rintro ⟨Y, g⟩ ⟨h, hg⟩
        rcases Y with y | t'
        · cases h
        · have ht : t' = t := by injection h
          subst ht
          have hg' : g = f := (S7_11.comp_eqToHom_rfl' ((R8_36_typed_D P).collage.map g) h).symm.trans hg
          subst hg'
          rfl
  · rcases d with c' | t
    · exact PEmpty.elim f
    · refine ⟨⟨Schema.Collage.ty t, f⟩, ⟨rfl, ?_⟩, ?_⟩
      · exact S7_11.comp_eqToHom_rfl' _ _
      · rintro ⟨Y, g⟩ ⟨h, hg⟩
        rcases Y with y | t'
        · exact PEmpty.elim g
        · have ht : t' = t := by injection h
          subst ht
          have hg' : g = f := (S7_11.comp_eqToHom_rfl' ((R8_36_typed_D P).collage.map g) h).symm.trans hg
          subst hg'
          rfl

end ElSchema

section SigU

theorem R8_36_typed_sig_mk_eq_aux {C : Type u} [Category.{u} C] {F : C ⥤ Type u}
    (J : F.Elements ⥤ Type u) {x : F.Elements} {c' : C} (f : x.obj ⟶ c') (q : F.obj c')
    (h : F.map f x.val = q) (y : J.obj x) :
    (⟨F.map f x.val, J.map (show x ⟶ Functor.Elements.mk (F.map f x.val) from ⟨f, rfl⟩) y⟩ :
      Σ p : F.obj c', J.obj (Functor.Elements.mk p)) =
      ⟨q, J.map (show x ⟶ Functor.Elements.mk q from ⟨f, h⟩) y⟩ := by
  subst h
  rfl

theorem R8_36_typed_sig_mk_eq {C : Type u} [Category.{u} C] {F : C ⥤ Type u}
    (J : F.Elements ⥤ Type u) {x x' : F.Elements} (g : x ⟶ x') (y : J.obj x) :
    (⟨F.map g.hom x.val, J.map (show Functor.Elements.mk x.val ⟶
        Functor.Elements.mk (F.map g.hom x.val) from ⟨g.hom, rfl⟩) y⟩ :
      Σ p : F.obj x'.obj, J.obj (Functor.Elements.mk p)) = ⟨x'.val, J.map g y⟩ := by
  obtain @⟨c', q⟩ := x'
  exact R8_36_typed_sig_mk_eq_aux J g.hom q g.map_val y

variable {S : Schema 𝒯} (P : Instance S)

local notation "𝔸" => R8_36_typed_elSchema P

/-- Entity part of `U J`, `c ↦ ∐_{p ∈ P c} J(c, p)`. -/
def R8_36_typed_UE (J : Instance 𝔸) : S.E ⥤ Type u :=
  R8_36_typed_sig (S.ιE ⋙ P.obj) ((𝔸).ιE ⋙ J.obj)

/-- `U J`: the pushforward of `J` along the projection `el(P) → S`. -/
def R8_36_typed_U_obj (J : Instance 𝔸) : Instance S :=
  haveI : PreservesFiniteProducts ((𝔸).ιT ⋙ J.obj) := J.property
  Instance.mk' S (R8_36_typed_UE P J) ((𝔸).ιT ⋙ J.obj)
    (fun _ t o x => J.obj.map
      (show (Schema.Collage.ent (Functor.Elements.mk x.1) : (𝔸).Collage) ⟶ .ty t from o) x.2)
    (by
      intro c d f t o x
      obtain ⟨p, y⟩ := x
      exact (ConcreteCategory.congr_hom (J.obj.map_comp
        (X := .ent (Functor.Elements.mk p))
        (Y := .ent (Functor.Elements.mk ((S.ιE ⋙ P.obj).map f p))) (Z := .ty t)
        (show (Schema.Collage.ent (Functor.Elements.mk p) : (𝔸).Collage) ⟶
          .ent (Functor.Elements.mk ((S.ιE ⋙ P.obj).map f p)) from ⟨f, rfl⟩) o) y).symm)
    (by
      intro c t t' g o x
      exact ConcreteCategory.congr_hom (J.obj.map_comp
        (X := .ent (Functor.Elements.mk x.1)) (Y := .ty t) (Z := .ty t') o g) x.2)

/-- `U` on morphisms. -/
def R8_36_typed_U_map {J J' : Instance 𝔸} (α : J ⟶ J') :
    R8_36_typed_U_obj P J ⟶ R8_36_typed_U_obj P J' :=
  ObjectProperty.homMk (R8_36_typed_collageHom (S := S)
    { app := fun c => TypeCat.ofHom fun x =>
        ⟨x.1, α.hom.app (.ent (Functor.Elements.mk x.1)) x.2⟩
      naturality := by
        intro c c' f
        refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
        obtain ⟨p, y⟩ := x
        exact congrArg (Sigma.mk _) (NatTrans.naturality_apply α.hom
          (show (Schema.Collage.ent (Functor.Elements.mk p) : (𝔸).Collage) ⟶
            .ent (Functor.Elements.mk ((S.ιE ⋙ P.obj).map f p)) from ⟨f, rfl⟩) y) }
    (Functor.whiskerLeft (𝔸).ιT α.hom)
    (by
      intro c t o x
      exact NatTrans.naturality_apply α.hom
        (show (Schema.Collage.ent (Functor.Elements.mk x.1) : (𝔸).Collage) ⟶ .ty t from o) x.2))

/-- `U : el(P)-Inst ⥤ S-Inst`. -/
def R8_36_typed_U : Instance 𝔸 ⥤ Instance S where
  obj := R8_36_typed_U_obj P
  map := R8_36_typed_U_map P
  map_id J := R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl)
  map_comp f g := R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl)

/-- `U ⊣ Δ_D`. -/
def R8_36_typed_adjU : R8_36_typed_U P ⊣ delta (R8_36_typed_D P) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun J M =>
        { toFun := fun α => ObjectProperty.homMk (R8_36_typed_collageHom (S := 𝔸)
              { app := fun x => TypeCat.ofHom fun y => α.hom.app (.ent x.obj) ⟨x.val, y⟩
                naturality := by
                  intro x x' g'
                  refine ConcreteCategory.hom_ext _ _ (fun y => ?_)
                  exact (congrArg (α.hom.app (.ent x'.obj))
                    (R8_36_typed_sig_mk_eq ((𝔸).ιE ⋙ J.obj) g' y)).symm.trans
                    (NatTrans.naturality_apply α.hom
                      (show (Schema.Collage.ent x.obj : S.Collage) ⟶ .ent x'.obj from g'.hom)
                      ⟨x.val, y⟩) }
              (Functor.whiskerLeft S.ιT α.hom)
              (by
                intro x t o y
                exact NatTrans.naturality_apply α.hom (S.attr o) ⟨x.val, y⟩))
          invFun := fun β => ObjectProperty.homMk (R8_36_typed_collageHom (S := S)
              { app := fun c => TypeCat.ofHom fun y =>
                  β.hom.app (.ent (Functor.Elements.mk y.1)) y.2
                naturality := by
                  intro c c' f
                  ext ⟨p, y⟩
                  exact NatTrans.naturality_apply β.hom
                    (show (Schema.Collage.ent (Functor.Elements.mk p) : (𝔸).Collage) ⟶
                      .ent (Functor.Elements.mk ((S.ιE ⋙ P.obj).map f p)) from ⟨f, rfl⟩) y }
              (Functor.whiskerLeft (𝔸).ιT β.hom)
              (by
                intro c t o y
                exact NatTrans.naturality_apply β.hom
                  (show (Schema.Collage.ent (Functor.Elements.mk y.1) : (𝔸).Collage) ⟶ .ty t
                    from o) y.2))
          left_inv := fun α => R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl)
          right_inv := fun β => R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl) }
      homEquiv_naturality_left_symm := fun f g =>
        R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl)
      homEquiv_naturality_right := fun f g =>
        R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl) }

end SigU


section Phi

variable {S : Schema 𝒯} (P : Instance S) [∀ t, Unique (P.obj.obj (.ty t))]

local notation "𝔸" => R8_36_typed_elSchema P

/-- The structure map `π_J : U J ⟶ P`. -/
def R8_36_typed_pi (J : Instance 𝔸) : R8_36_typed_U_obj P J ⟶ P :=
  ObjectProperty.homMk (R8_36_typed_collageHom (S := S)
    { app := fun c => TypeCat.ofHom fun x => x.1
      naturality := by
        intro c c' f
        rfl }
    { app := fun t => TypeCat.ofHom fun _ => (default : P.obj.obj (.ty t))
      naturality := by
        intro t t' g
        refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
        exact Subsingleton.elim (α := P.obj.obj (.ty t')) _ _ }
    (fun _ t _ _ => Subsingleton.elim (α := P.obj.obj (.ty t)) _ _))

/-- `U' : el(P)-Inst ⥤ S-Inst/P`. -/
def R8_36_typed_U' : Instance 𝔸 ⥤ Over P where
  obj J := Over.mk (R8_36_typed_pi P J)
  map α := Over.homMk ((R8_36_typed_U P).map α)
    (R8_36_typed_hom_ext (fun c x => rfl)
      (fun t x => Subsingleton.elim (α := P.obj.obj (.ty t)) _ _))
  map_id J := Over.OverMorphism.ext ((R8_36_typed_U P).map_id J)
  map_comp f g := Over.OverMorphism.ext ((R8_36_typed_U P).map_comp f g)

/-- Entity part of the fibre instance `Φ Q`. -/
def R8_36_typed_PhiE (Q : Over P) : (𝔸).E ⥤ Type u where
  obj x := {y : Q.left.obj.obj (.ent x.obj) // Q.hom.hom.app (.ent x.obj) y = x.val}
  map {x x'} g := TypeCat.ofHom fun y => ⟨Q.left.obj.map (S.ιE.map g.hom) y.1, by
    have h1 := NatTrans.naturality_apply Q.hom.hom (S.ιE.map g.hom) y.1
    exact h1.trans ((congrArg (P.obj.map (S.ιE.map g.hom)) y.2).trans g.map_val)⟩
  map_id x := by
    refine ConcreteCategory.hom_ext _ _ (fun y => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (Q.left.obj.map_id _) y.1
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ (fun y => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (Q.left.obj.map_comp (S.ιE.map f.hom) (S.ιE.map g.hom)) y.1

/-- The fibre instance `Φ Q` over `el(P)`. -/
def R8_36_typed_Phi_obj (Q : Over P) : Instance 𝔸 :=
  haveI : PreservesFiniteProducts (S.ιT ⋙ Q.left.obj) := Q.left.property
  Instance.mk' 𝔸 (R8_36_typed_PhiE P Q) (S.ιT ⋙ Q.left.obj)
    (fun x t o y => Q.left.obj.map (S.attr (c := x.obj) o) y.1)
    (by
      intro x x' f t o y
      exact (ConcreteCategory.congr_hom (Q.left.obj.map_comp (S.ιE.map f.hom) (S.attr o)) y.1).symm)
    (by
      intro x t t' g o y
      exact ConcreteCategory.congr_hom (Q.left.obj.map_comp (S.attr o) (S.ιT.map g)) y.1)

/-- `Φ` on morphisms. -/
def R8_36_typed_Phi_map {Q Q' : Over P} (f : Q ⟶ Q') :
    R8_36_typed_Phi_obj P Q ⟶ R8_36_typed_Phi_obj P Q' :=
  ObjectProperty.homMk (R8_36_typed_collageHom (S := 𝔸)
    { app := fun x => TypeCat.ofHom fun y => ⟨f.left.hom.app (.ent x.obj) y.1, by
        have h : (f.left ≫ Q'.hom).hom.app (Schema.Collage.ent x.obj) y.1 =
            Q.hom.hom.app (Schema.Collage.ent x.obj) y.1 := by rw [Over.w f]
        exact h.trans y.2⟩
      naturality := by
        intro x x' g
        refine ConcreteCategory.hom_ext _ _ (fun y => Subtype.ext ?_)
        exact NatTrans.naturality_apply f.left.hom (S.ιE.map g.hom) y.1 }
    (Functor.whiskerLeft S.ιT f.left.hom)
    (by
      intro x t o y
      exact NatTrans.naturality_apply f.left.hom (S.attr o) y.1))

/-- `Φ : S-Inst/P ⥤ el(P)-Inst`. -/
def R8_36_typed_Phi : Over P ⥤ Instance 𝔸 where
  obj := R8_36_typed_Phi_obj P
  map := R8_36_typed_Phi_map P
  map_id Q := R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl)
  map_comp f g := R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl)

/-- `U' ⊣ Φ`. -/
def R8_36_typed_adjPhi : R8_36_typed_U' P ⊣ R8_36_typed_Phi P :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun J Q =>
        { toFun := fun f => ObjectProperty.homMk (R8_36_typed_collageHom (S := 𝔸)
              { app := fun x => TypeCat.ofHom fun y =>
                  ⟨f.left.hom.app (.ent x.obj) ⟨x.val, y⟩, by
                    have h : (f.left ≫ Q.hom).hom.app (Schema.Collage.ent x.obj)
                        (show ((R8_36_typed_U' P).obj J).left.obj.obj (.ent x.obj) from
                          ⟨x.val, y⟩) =
                        ((R8_36_typed_U' P).obj J).hom.hom.app (Schema.Collage.ent x.obj)
                          ⟨x.val, y⟩ := by rw [Over.w f]
                    exact h⟩
                naturality := by
                  intro x x' g'
                  refine ConcreteCategory.hom_ext _ _ (fun y => Subtype.ext ?_)
                  exact (congrArg (f.left.hom.app (.ent x'.obj))
                    (R8_36_typed_sig_mk_eq ((𝔸).ιE ⋙ J.obj) g' y)).symm.trans
                    (NatTrans.naturality_apply f.left.hom
                      (show (Schema.Collage.ent x.obj : S.Collage) ⟶ .ent x'.obj from g'.hom)
                      ⟨x.val, y⟩) }
              (Functor.whiskerLeft S.ιT f.left.hom)
              (by
                intro x t o y
                exact NatTrans.naturality_apply f.left.hom (S.attr o) ⟨x.val, y⟩))
          invFun := fun β => Over.homMk (ObjectProperty.homMk (R8_36_typed_collageHom (S := S)
              { app := fun c => TypeCat.ofHom fun y =>
                  (β.hom.app (.ent (Functor.Elements.mk y.1)) y.2).1
                naturality := by
                  intro c c' f
                  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
                  obtain ⟨p, y⟩ := x
                  exact congrArg Subtype.val (NatTrans.naturality_apply β.hom
                    (show (Schema.Collage.ent (Functor.Elements.mk p) : (𝔸).Collage) ⟶
                      .ent (Functor.Elements.mk ((S.ιE ⋙ P.obj).map f p)) from ⟨f, rfl⟩) y) }
              (Functor.whiskerLeft (𝔸).ιT β.hom)
              (by
                intro c t o y
                exact NatTrans.naturality_apply β.hom
                  (show (Schema.Collage.ent (Functor.Elements.mk y.1) : (𝔸).Collage) ⟶ .ty t
                    from o) y.2)))
              (R8_36_typed_hom_ext (fun c x => (β.hom.app (.ent (Functor.Elements.mk x.1)) x.2).2)
                (fun t x => Subsingleton.elim (α := P.obj.obj (.ty t)) _ _))
          left_inv := fun f => Over.OverMorphism.ext
            (R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl))
          right_inv := fun β => R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl) }
      homEquiv_naturality_left_symm := fun f g => Over.OverMorphism.ext
        (R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl))
      homEquiv_naturality_right := fun f g =>
        R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl) }

theorem R8_36_typed_sigSub {X Y : Type u} (g : Y → X) {a a' : X} (e : a = a') (y : Y)
    (h : g y = a) (h' : g y = a') :
    (⟨a, ⟨y, h⟩⟩ : Σ p : X, {y : Y // g y = p}) = ⟨a', ⟨y, h'⟩⟩ := by
  subst e
  rfl

/-- `U (Φ Q) ≅ Q.left`. -/
def R8_36_typed_UPhi (Q : Over P) :
    (R8_36_typed_U P).obj ((R8_36_typed_Phi P).obj Q) ≅ Q.left where
  hom := ObjectProperty.homMk (R8_36_typed_collageHom (S := S)
    { app := fun c => TypeCat.ofHom fun x => x.2.1
      naturality := by
        intro c c' f
        rfl }
    { app := fun t => TypeCat.ofHom fun y => y
      naturality := by
        intro t t' g
        rfl }
    (fun _ _ _ _ => rfl))
  inv := ObjectProperty.homMk (R8_36_typed_collageHom (S := S)
    { app := fun c => TypeCat.ofHom fun y => ⟨Q.hom.hom.app (.ent c) y, ⟨y, rfl⟩⟩
      naturality := by
        intro c c' f
        refine ConcreteCategory.hom_ext _ _ (fun y => ?_)
        exact R8_36_typed_sigSub (Q.hom.hom.app (.ent c'))
          (NatTrans.naturality_apply Q.hom.hom (S.ιE.map f) y) _ _ _ }
    { app := fun t => TypeCat.ofHom fun y => y
      naturality := by
        intro t t' g
        rfl }
    (fun _ _ _ _ => rfl))
  hom_inv_id := R8_36_typed_hom_ext
    (fun c x => by
      obtain ⟨p, y, hy⟩ := x
      exact R8_36_typed_sigSub (Q.hom.hom.app (.ent c)) hy y rfl hy)
    (fun t x => rfl)
  inv_hom_id := R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl)

/-- `Φ ⋙ U ≅ forget`. -/
def R8_36_typed_PhiU : R8_36_typed_Phi P ⋙ R8_36_typed_U P ≅ Over.forget P :=
  NatIso.ofComponents (R8_36_typed_UPhi P)
    (fun f => R8_36_typed_hom_ext (fun c x => rfl) (fun t x => rfl))

end Phi


/-- The constant one-point `𝒯`-algebra preserves finite products. -/
def R8_36_typed_pfpPUnit : PreservesFiniteProducts ((Functor.const 𝒯).obj PUnit.{u+1}) where
  preserves _ := ⟨fun {_} => ⟨fun {_} _ => ⟨{
    lift := fun _ => TypeCat.ofHom fun _ => PUnit.unit
    fac := fun _ _ => rfl
    uniq := fun _ _ _ => rfl }⟩⟩⟩

/-- The terminal `R`-instance (one point everywhere). -/
def R8_36_typed_T1 (R : Schema 𝒯) : Instance R :=
  haveI := R8_36_typed_pfpPUnit (𝒯 := 𝒯)
  Instance.mk' R ((Functor.const R.E).obj PUnit.{u+1}) ((Functor.const 𝒯).obj PUnit.{u+1})
    (fun _ _ _ _ => PUnit.unit) (fun _ _ _ _ => rfl) (by intros; rfl)

/-- `T1` is terminal. -/
def R8_36_typed_T1_isTerminal (R : Schema 𝒯) : IsTerminal (R8_36_typed_T1 R) :=
  IsTerminal.ofUniqueHom
    (fun Y => ObjectProperty.homMk (R8_36_typed_collageHom (S := R)
      { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
        naturality := fun _ _ _ => rfl }
      { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
        naturality := fun _ _ _ => rfl }
      (fun _ _ _ _ => rfl)))
    (fun Y m => R8_36_typed_hom_ext (fun _ _ => rfl) (fun _ _ => rfl))

/-- An iso of underlying algebras transports a unique point on a type sort. -/
def R8_36_typed_unique {R S : Schema 𝒯} {I : Instance S} {J : Instance R}
    (e : (restrictAlg S).obj I ≅ (restrictAlg R).obj J) (t : 𝒯)
    [Unique (J.obj.obj (.ty t))] : Unique (I.obj.obj (.ty t)) where
  default := e.inv.hom.app t (default : J.obj.obj (.ty t))
  uniq x := by
    have h := congrArg (fun φ : (restrictAlg S).obj I ⟶ (restrictAlg S).obj I => φ.hom.app t)
      e.hom_inv_id
    have hx : e.inv.hom.app t (e.hom.hom.app t x) = x := ConcreteCategory.congr_hom h x
    rw [← hx]
    exact congrArg (e.inv.hom.app t) (Subsingleton.elim (α := J.obj.obj (.ty t)) _ _)

theorem R8_36_typed_main {R S : Schema 𝒯} (H : Instance R ⥤ Instance S)
    (hT : Nonempty (H ⋙ restrictAlg S ≅ restrictAlg R))
    (hH : R8_36_IsParametricRightAdjoint H) : R8_36_IsSigmaDeltaPi H := by
  let T1 := R8_36_typed_T1 R
  have hT1 : IsTerminal T1 := R8_36_typed_T1_isTerminal R
  let P := H.obj T1
  haveI : ∀ t, Unique (T1.obj.obj (.ty t)) := fun _ => (inferInstance : Unique PUnit)
  haveI : ∀ t, Unique (P.obj.obj (.ty t)) := fun t => R8_36_typed_unique (hT.some.app T1) t
  let E := Over.equivalenceOfIsTerminal hT1
  let K : Instance R ⥤ Instance (R8_36_typed_elSchema P) :=
    E.inverse ⋙ Over.post H ⋙ R8_36_typed_Phi P
  have hK : K.IsRightAdjoint := by
    haveI : E.inverse.IsRightAdjoint := E.toAdjunction.isRightAdjoint
    haveI := hH T1
    haveI : (R8_36_typed_Phi P).IsRightAdjoint := (R8_36_typed_adjPhi P).isRightAdjoint
    infer_instance
  let eKU : K ⋙ R8_36_typed_U P ≅ H :=
    (Functor.isoWhiskerLeft (E.inverse ⋙ Over.post H) (R8_36_typed_PhiU P) :) ≪≫
      NatIso.ofComponents (fun X => Iso.refl (H.obj X))
        (fun f => (Category.comp_id _).trans (Category.id_comp (H.map f)).symm)
  let isoR : K ⋙ restrictAlg (R8_36_typed_elSchema P) ≅ restrictAlg R :=
    NatIso.ofComponents
      (fun X => (IsAlg 𝒯).isoMk (Iso.refl _) :
        ∀ X, (K ⋙ restrictAlg (R8_36_typed_elSchema P)).obj X ≅ (H ⋙ restrictAlg S).obj X)
      (fun f => ObjectProperty.hom_ext _ (by ext t x; rfl)) ≪≫ hT.some
  let X : RAdjType R (R8_36_typed_elSchema P) := ⟨⟨K, isoR⟩, hK⟩
  have := C8_35_right R (R8_36_typed_elSchema P)
  let Yo := (C8_35_R R (R8_36_typed_elSchema P)).ι.objPreimage X
  let k := (C8_35_R R (R8_36_typed_elSchema P)).ι.objObjPreimageIso X
  obtain ⟨Xs, F, G, hY⟩ := Yo.property
  let eY : Yo.obj.obj.H ≅ K :=
    { hom := k.hom.hom.τ
      inv := k.inv.hom.τ
      hom_inv_id := congrArg (fun f : Yo.obj ⟶ Yo.obj => f.hom.τ) k.hom_inv_id
      inv_hom_id := congrArg (fun f : X ⟶ X => f.hom.τ) k.inv_hom_id }
  let eF : Pi F ⋙ delta G ≅ K := eqToIso hY.symm ≪≫ eY
  let σ : Sigma (R8_36_typed_D P) ≅ R8_36_typed_U P :=
    (adjSigma (R8_36_typed_D P)).leftAdjointUniq (R8_36_typed_adjU P)
  exact ⟨Xs, R8_36_typed_elSchema P, F, G, R8_36_typed_D P, R8_36_typed_dopf P,
    ⟨eKU.symm ≪≫ Functor.isoWhiskerLeft K σ.symm ≪≫
      Functor.isoWhiskerRight eF.symm (Sigma (R8_36_typed_D P))⟩⟩

end R8_36_typed

/-- **Remark 8.36 (typed reading).** Section 8.33-8.35 works with functors between instance
categories over `Type-Alg` (Cor 8.35: `RAdj_Type(S-Inst, R-Inst)`, functors `H` with
`restrictAlg ∘ H ≅ restrictAlg`). In that setting: every parametric right adjoint
`H : R-Inst ⥤ S-Inst` commuting with the forgetful functors to `𝒯-Alg` is naturally isomorphic
to `Σ_D ∘ Δ_G ∘ Π_F` with `D` a discrete opfibration. -/
theorem R8_36_paper_typed {R S : Schema 𝒯} (H : Instance R ⥤ Instance S)
    (hT : Nonempty (H ⋙ restrictAlg S ≅ restrictAlg R))
    (hH : R8_36_IsParametricRightAdjoint H) : R8_36_IsSigmaDeltaPi H :=
  R8_36_typed_main H hT hH


/-! ## Refutation scaffolding (helpers `R8_36_*`)

The statement of Remark 8.36 ignores the type-algebra part of an instance: `Π_F`, `Δ_G`, `Σ_D`
all preserve the underlying `𝒯`-algebra (Remark 7.6 for `Π`, `Δ`), whereas a parametric right
adjoint need not (a constant functor is one).  We exhibit this over `R = S = ∅`. -/

open Limits

/-- A schema with empty entity category has `restrictAlg` an equivalence. -/
theorem R8_36_restrictAlg_isEquivalence (Z : Schema 𝒯) [IsEmpty Z.E] :
    (restrictAlg Z).IsEquivalence := by
  haveI : (Z.ιT : 𝒯 ⥤ Z.Collage).IsEquivalence := by
    haveI : (Z.ιT : 𝒯 ⥤ Z.Collage).Full := ⟨fun f => ⟨f, rfl⟩⟩
    haveI : (Z.ιT : 𝒯 ⥤ Z.Collage).Faithful := ⟨fun h => h⟩
    haveI : (Z.ιT : 𝒯 ⥤ Z.Collage).EssSurj :=
      ⟨fun X => by
        cases X with
        | ent c => exact (IsEmpty.false c).elim
        | ty t => exact ⟨t, ⟨Iso.refl _⟩⟩⟩
    exact { }
  let W := (Functor.whiskeringLeft 𝒯 Z.Collage (Type u)).obj Z.ιT
  haveI : W.IsEquivalence := inferInstance
  haveI : (restrictAlg Z).Full :=
    ⟨fun {I J} f => by
      obtain ⟨φ, hφ⟩ := W.map_surjective (X := I.obj) (Y := J.obj) f.hom
      exact ⟨ObjectProperty.homMk φ, by
        apply ObjectProperty.hom_ext
        exact hφ⟩⟩
  haveI : (restrictAlg Z).Faithful :=
    ⟨fun {I J f g} h => by
      apply (IsInstance Z).ι.map_injective
      apply W.map_injective
      exact (IsAlg 𝒯).ι.congr_map h⟩
  haveI : (restrictAlg Z).EssSurj :=
    ⟨fun A => by
      let e := Z.ιT.asEquivalence
      let iso : Z.ιT ⋙ (e.inverse ⋙ A.obj) ≅ A.obj :=
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm A.obj ≪≫
          Functor.leftUnitor _
      have hA : PreservesFiniteProducts A.obj := A.property
      have hP : PreservesFiniteProducts (Z.ιT ⋙ (e.inverse ⋙ A.obj)) :=
        preservesFiniteProducts_of_iso iso.symm
      exact ⟨⟨e.inverse ⋙ A.obj, hP⟩, ⟨(IsAlg 𝒯).isoMk iso⟩⟩⟩
  exact { }

/-- A constant functor out of a category with an initial object is a parametric right adjoint. -/
theorem R8_36_const_pra {C D : Type*} [Category C] [Category D] [HasInitial C] (T : D) :
    R8_36_IsParametricRightAdjoint ((Functor.const C).obj T) := by
  intro c
  let I0 : Over c := Over.mk (initial.to c)
  have hI : IsInitial I0 := IsInitial.ofUniqueHom
    (fun Z => Over.homMk (initial.to Z.left) (by apply initial.hom_ext))
    (fun Z m => by apply Over.OverMorphism.ext; apply initial.hom_ext)
  have hterm : ∀ Y : Over c, IsTerminal ((Over.post (X := c) ((Functor.const C).obj T)).obj Y) :=
    fun Y => Over.mkIdTerminal (X := T)
  exact ⟨⟨(Functor.const (Over T)).obj I0, ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun _ => (hterm Y).from X
          invFun := fun _ => hI.to Y
          left_inv := fun _ => hI.hom_ext _ _
          right_inv := fun _ => (hterm Y).hom_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => hI.hom_ext _ _
      homEquiv_naturality_right := fun _ _ => (hterm _).hom_ext _ _ }⟩⟩⟩

/-- Over `R = S = ∅`, a constant functor is a parametric right adjoint that is not of the form
`Σ_D ∘ Δ_G ∘ Π_F`, provided `𝒯-Alg` has two non-isomorphic objects. -/
theorem R8_36_counterexample_of_alg (hAlg : ∃ A B : Alg 𝒯, IsEmpty (A ≅ B)) :
    ∃ (R S : Schema 𝒯) (H : Instance R ⥤ Instance S),
      R8_36_IsParametricRightAdjoint H ∧ ¬ R8_36_IsSigmaDeltaPi H := by
  obtain ⟨A₀, B₀, hAB⟩ := hAlg
  haveI : HasColimits (Instance (emptySchema 𝒯)) := instance_hasColimits _
  let T : Instance (emptySchema 𝒯) := ⊥_ _
  refine ⟨emptySchema 𝒯, emptySchema 𝒯, (Functor.const _).obj T, R8_36_const_pra T, ?_⟩
  rintro ⟨X, A, F, G, D, -, ⟨e⟩⟩
  haveI : IsEmpty A.E := ⟨fun a => PEmpty.elim (D.E.obj a).as⟩
  haveI : IsEmpty (emptySchema 𝒯).E := ⟨fun a => PEmpty.elim a.as⟩
  haveI hρA := R8_36_restrictAlg_isEquivalence A
  haveI hρS := R8_36_restrictAlg_isEquivalence (emptySchema 𝒯)
  haveI hρR := R8_36_restrictAlg_isEquivalence (emptySchema 𝒯)
  obtain ⟨iP⟩ := pi_restrict_iso F
  obtain ⟨iD⟩ := delta_restrict_iso D
  haveI : (delta D ⋙ restrictAlg A).IsEquivalence := Functor.isEquivalence_of_iso iD.symm
  haveI : (delta D).IsEquivalence :=
    Functor.isEquivalence_of_comp_right (delta D) (restrictAlg A)
  haveI : (Sigma D).IsEquivalence := (adjSigma D).isEquivalence_left_of_isEquivalence_right
  obtain ⟨iDG⟩ := delta_restrict_iso G
  have key : ∀ I : Instance (emptySchema 𝒯),
      (restrictAlg (emptySchema 𝒯)).obj T ≅ (restrictAlg (emptySchema 𝒯)).obj I := by
    intro I
    haveI : IsIso ((adjSigma D).unit.app ((delta G).obj ((Pi F).obj I))) :=
      inferInstance
    exact (restrictAlg (emptySchema 𝒯)).mapIso (e.app I) ≪≫
      (iD.app _).symm ≪≫
      (restrictAlg A).mapIso (asIso ((adjSigma D).unit.app _)).symm ≪≫
      iDG.app _ ≪≫ iP.app _
  obtain ⟨IA, ⟨hA⟩⟩ := (inferInstance : (restrictAlg (emptySchema 𝒯)).EssSurj).mem_essImage A₀
  obtain ⟨IB, ⟨hB⟩⟩ := (inferInstance : (restrictAlg (emptySchema 𝒯)).EssSurj).mem_essImage B₀
  exact hAB.false (hA.symm ≪≫ (key IA).symm ≪≫ key IB ≪≫ hB)

/-- Concrete typeside: the two-element chain (with finite products). -/
abbrev R8_36_Ty : Type u := ULift.{u} (Fin 2)

theorem R8_36_alg_two : ∃ A B : Alg (R8_36_Ty.{u}), IsEmpty (A ≅ B) := by
  refine ⟨(yAlg R8_36_Ty).obj (Opposite.op ⟨0⟩), (yAlg R8_36_Ty).obj (Opposite.op ⟨1⟩),
    ⟨fun i => ?_⟩⟩
  have h : (⟨1⟩ : R8_36_Ty) ⟶ ⟨0⟩ := i.hom.hom.app ⟨0⟩ (𝟙 _)
  have := leOfHom h
  exact absurd this (by decide)

/-- **Remark 8.36 is false as stated**: over the typeside `ULift (Fin 2)` there are schemas `R, S`
and a parametric right adjoint `R-Inst ⥤ S-Inst` (a constant functor) that is not of the form
`Σ_dopf ∘ Δ ∘ Π`, because all three functors preserve the underlying type algebra
(Remark 7.6) while a constant functor does not. -/
theorem R8_36_refutation :
    ∃ (R S : Schema R8_36_Ty.{u}) (H : Instance R ⥤ Instance S),
      R8_36_IsParametricRightAdjoint H ∧ ¬ R8_36_IsSigmaDeltaPi H :=
  R8_36_counterexample_of_alg R8_36_alg_two

/-- The literal Remark 8.36 (`R8_36_paper`) is false over the typeside `ULift (Fin 2)`. -/
theorem R8_36_paper_refuted : ¬ R8_36_paper (𝒯 := R8_36_Ty.{u}) := fun h => by
  obtain ⟨R, S, H, hP, hN⟩ := R8_36_refutation.{u}
  exact hN (h H hP)


end AlgDB
