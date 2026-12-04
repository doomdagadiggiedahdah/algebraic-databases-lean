import AlgDB.Statements
import AlgDB.Paper.P7_12_unit
import AlgDB.Paper.P7_12
import Mathlib.CategoryTheory.Elements

/-!
# Section 7.11: a pointwise formula for Σ

Paper, Section 7.11, l.3903-3925 (paraphrased; `ref/paper.txt`). Some schema mappings F have a pointwise
formula for Σ_F: those inducing a discrete opfibration F̃ : S̃ → T̃ on collages. This holds exactly when F̃
arises from the Grothendieck construction applied to a functor ∂F : T̃ → Set whose composite
∂F ∘ i_T : Type → T̃ → Set is terminal. In that case Ob S̃ is in bijection with the pairs (t, p), t ∈ T̃,
p ∈ ∂F(t), and Σ_F(I)(t) = ∐_{p∈∂F(t)} I(t,p). In particular Σ_F preserves Type-algebras, so
Σ_F(I)(τ) = I(τ) for τ ∈ Type. If F̃ is a discrete opfibration, then F_o is cartesian.

Encoding choices (all declarations in `AlgDB.S7_11`):
* The Grothendieck construction of `∂F : T̃ ⥤ Set` is `∂F.Elements` (Mathlib's category of
  elements; for set-valued functors it is the Grothendieck construction) with projection
  `Functor.Elements.π ∂F`.
* Arising via the Grothendieck construction of ∂F is `GrothPres F ∂F`: an isomorphism of
  categories `e : S̃ ≅ ∂F.Elements` (bijective on objects, full, faithful) with `e ⋙ π = F̃`
  (strict equality, as the object bijection of the paper needs it).
* `F_o` cartesian is `IsIso F.O`, as in `AlgDB.Paper.P7_12`.
* Σ_F preserving Type-algebras is `IsIso (unitT F I)`, as in `AlgDB.Paper.P7_12`.
-/

universe u

namespace AlgDB.S7_11

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S T : Schema 𝒯}

/-- A functor `G : C ⥤ D` is a discrete opfibration: every arrow `f : G c ⟶ d` has a unique
lift, i.e. a unique pair `(c', g : c ⟶ c')` with `G c' = d` and `G g = f` (the latter transported
along `G c' = d`). -/
def IsDiscreteOpfibration {C D : Type u} [Category C] [Category D] (G : C ⥤ D) : Prop :=
  ∀ (c : C) (d : D) (f : G.obj c ⟶ d),
    ∃! q : (c' : C) × (c ⟶ c'), ∃ h : G.obj q.1 = d, G.map q.2 ≫ eqToHom h = f

/-- `F̃` arises via the Grothendieck construction applied to `∂F : T̃ → Set`: there is an
isomorphism of categories `e : S̃ ≅ ∂F.Elements` over `T̃`, i.e. `e ⋙ π = F̃`. -/
structure GrothPres (F : SchemaMapping S T) (dF : T.Collage ⥤ Type u) where
  /-- the comparison functor `S̃ → ∫∂F` -/
  e : S.Collage ⥤ dF.Elements
  obj_bij : Function.Bijective e.obj
  full : e.Full
  faithful : e.Faithful
  /-- `e` lies over `T̃`: `e ⋙ π = F̃` -/
  comp_π : e ⋙ Functor.Elements.π dF = F.collage

theorem pointwiseSigma_id_aux {dF : T.Collage ⥤ Type u} (J : dF.Elements ⥤ Type u)
    {t : T.Collage} {p q : dF.obj t} (u : Functor.Elements.mk p ⟶ Functor.Elements.mk q)
    (hu : u.hom = 𝟙 t) (x : J.obj (Functor.Elements.mk p)) : HEq (J.map u x) x := by
  have h : q = p := by
    have := u.map_val
    rw [hu] at this
    have h2 : dF.map (𝟙 t) p = p := by simp
    exact this.symm.trans h2
  subst h
  have : u = 𝟙 _ := Functor.Elements.Hom.ext hu
  subst this
  simp

theorem pointwiseSigma_comp_aux {dF : T.Collage ⥤ Type u} (J : dF.Elements ⥤ Type u)
    {a b c : T.Collage} {p : dF.obj a} {q : dF.obj b} {r r' : dF.obj c} (f : a ⟶ b) (g : b ⟶ c)
    (hu : dF.map f p = q) (hv : dF.map g q = r) (hw : dF.map (f ≫ g) p = r')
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

/-- The pointwise coproduct `t ↦ ∐_{p ∈ ∂F(t)} J(t,p)` for `J : ∫∂F ⥤ Set`, as a functor
`T̃ ⥤ Set` (it is the pushforward along the projection `π : ∫∂F → T̃`). -/
def pointwiseSigma (dF : T.Collage ⥤ Type u) (J : dF.Elements ⥤ Type u) :
    T.Collage ⥤ Type u where
  obj t := (p : dF.obj t) × J.obj (Functor.Elements.mk p)
  map {t t'} g := TypeCat.ofHom fun ⟨p, x⟩ =>
    ⟨dF.map g p, J.map (show Functor.Elements.mk p ⟶ Functor.Elements.mk (dF.map g p) from
      ⟨g, rfl⟩) x⟩
  map_id t := by
    ext ⟨p, x⟩
    · simp
    · exact pointwiseSigma_id_aux J _ (by simp) x
  map_comp f g := by
    ext ⟨p, x⟩
    · simp
    · exact (pointwiseSigma_comp_aux J f g rfl rfl (by rw [Functor.map_comp]) x).symm

theorem dopf_elements_π {C : Type u} [SmallCategory C] (dF : C ⥤ Type u) :
    IsDiscreteOpfibration (Functor.Elements.π dF) := by
  intro c d f
  refine ⟨⟨Functor.Elements.mk (dF.map f c.val), ⟨f, rfl⟩⟩, ⟨rfl, by simp⟩, ?_⟩
  rintro ⟨c', g⟩ ⟨h, hg⟩
  rcases c' with @⟨o', v'⟩
  simp only [Functor.Elements.π_obj] at h
  subst h
  simp only [Functor.Elements.π_map, eqToHom_refl, Category.comp_id] at hg
  subst hg
  have hx : (Functor.Elements.mk v' : dF.Elements) =
      Functor.Elements.mk (dF.map g.hom c.val) := congrArg Functor.Elements.mk g.map_val.symm
  have key : ∀ (x y : dF.Elements) (hxy : x = y) (g1 : c ⟶ x) (g2 : c ⟶ y),
      HEq g1.hom g2.hom → HEq g1 g2 := by
    intro x y hxy g1 g2 hh
    subst hxy
    exact heq_of_eq (Functor.Elements.Hom.ext (eq_of_heq hh))
  exact Sigma.ext hx (key _ _ hx g _ HEq.rfl)

theorem dopf_comp_iso {C C' D : Type u} [Category C] [Category C'] [Category D]
    (e : C ⥤ C') [e.Full] [e.Faithful] (hb : Function.Bijective e.obj) {H : C' ⥤ D}
    (hH : IsDiscreteOpfibration H) : IsDiscreteOpfibration (e ⋙ H) := by
  intro c d f
  obtain ⟨⟨c'', g''⟩, hq, huniq⟩ := hH (e.obj c) d f
  obtain ⟨c0, rfl⟩ := hb.2 c''
  refine ⟨⟨c0, e.preimage g''⟩, by simpa using hq, ?_⟩
  rintro ⟨c1, g1⟩ hy
  have := huniq ⟨e.obj c1, e.map g1⟩ hy
  have h1 : c1 = c0 := hb.1 (congrArg Sigma.fst this)
  subst h1
  have h2 : e.map g1 = g'' := eq_of_heq (Sigma.mk.inj this).2
  subst h2
  simp

/-- The object-inverse of `G.e`. -/
noncomputable def GrothPres.σ {F : SchemaMapping S T} {dF : T.Collage ⥤ Type u}
    (G : GrothPres F dF) : dF.Elements → S.Collage :=
  (Equiv.ofBijective G.e.obj G.obj_bij).symm

theorem GrothPres.σ_spec {F : SchemaMapping S T} {dF : T.Collage ⥤ Type u}
    (G : GrothPres F dF) (X : dF.Elements) : G.e.obj (G.σ X) = X :=
  (Equiv.ofBijective G.e.obj G.obj_bij).apply_symm_apply X

/-- The strict inverse functor of `G.e`. -/
noncomputable def GrothPres.einv {F : SchemaMapping S T} {dF : T.Collage ⥤ Type u}
    (G : GrothPres F dF) : dF.Elements ⥤ S.Collage :=
  haveI := G.full
  haveI := G.faithful
  { obj := G.σ
    map := fun {X Y} f =>
      G.e.preimage (eqToHom (G.σ_spec X) ≫ f ≫ eqToHom (G.σ_spec Y).symm)
    map_id := fun X => by
      apply G.e.map_injective
      simp
    map_comp := fun {X Y Z} f g => by
      apply G.e.map_injective
      simp }

theorem GrothPres.e_comp_einv {F : SchemaMapping S T} {dF : T.Collage ⥤ Type u}
    (G : GrothPres F dF) : G.e ⋙ G.einv = 𝟭 _ := by
  haveI := G.full
  haveI := G.faithful
  have hobj : ∀ X : S.Collage, (G.e ⋙ G.einv).obj X = (𝟭 S.Collage).obj X :=
    fun X => G.obj_bij.1 (G.σ_spec (G.e.obj X))
  refine CategoryTheory.Functor.ext hobj ?_
  intro X Y f
  apply G.e.map_injective
  simp [GrothPres.einv]
  erw [eqToHom_map, eqToHom_map]

theorem dopf_of_grothPres {F : SchemaMapping S T} {dF : T.Collage ⥤ Type u}
    (G : GrothPres F dF) : IsDiscreteOpfibration F.collage := by
  haveI := G.full
  haveI := G.faithful
  rw [← G.comp_π]
  exact dopf_comp_iso G.e G.obj_bij (dopf_elements_π dF)

theorem comp_eqToHom_rfl' {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) (h : Y = Y) :
    f ≫ eqToHom h = f := by simp

theorem dopf_isIso_O (F : SchemaMapping S T) (h : IsDiscreteOpfibration F.collage) :
    IsIso F.O := by
  have hb : ∀ (c : S.E) (t : 𝒯), Function.Bijective
      (fun a : (S.O.obj (op c)).obj t => (F.O.app (op c)).app t a) := by
    intro c t
    constructor
    · intro a b hab
      obtain ⟨q, _, huniq⟩ := h (Schema.Collage.ent c) (Schema.Collage.ty t)
        ((F.O.app (op c)).app t a)
      have h1 := huniq ⟨Schema.Collage.ty t, a⟩ ⟨rfl, comp_eqToHom_rfl' _ _⟩
      have h2 := huniq ⟨Schema.Collage.ty t, b⟩ ⟨rfl, (comp_eqToHom_rfl' _ _).trans hab.symm⟩
      have h3 := h1.trans h2.symm
      exact eq_of_heq (Sigma.mk.inj h3).2
    · intro o
      obtain ⟨⟨c', g⟩, ⟨hh, hg⟩, _⟩ := h (Schema.Collage.ent c) (Schema.Collage.ty t)
        (show F.collage.obj (Schema.Collage.ent c) ⟶ Schema.Collage.ty t from o)
      rcases c' with a | t'
      · cases hh
      · cases hh
        exact ⟨g, (comp_eqToHom_rfl' _ _).symm.trans hg⟩
  have : ∀ c : S.Eᵒᵖ, IsIso (F.O.app c) := fun c => by
    have : ∀ t, IsIso ((F.O.app c).app t) := fun t => by
      rw [isIso_iff_bijective]; exact hb c.unop t
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _


section Fwd

variable (F : SchemaMapping S T) (h : IsDiscreteOpfibration F.collage)

/-- The chosen unique lift of `f : F̃ X ⟶ t`. -/
noncomputable def dfLift (X : S.Collage) (t : T.Collage) (f : F.collage.obj X ⟶ t) :
    (c' : S.Collage) × (X ⟶ c') :=
  Classical.choose (h X t f).exists

theorem dfLift_spec (X : S.Collage) (t : T.Collage) (f : F.collage.obj X ⟶ t) :
    ∃ hh : F.collage.obj (dfLift F h X t f).1 = t,
      F.collage.map (dfLift F h X t f).2 ≫ eqToHom hh = f :=
  Classical.choose_spec (h X t f).exists

theorem dfLift_unique (X : S.Collage) (t : T.Collage) (f : F.collage.obj X ⟶ t)
    (q : (c' : S.Collage) × (X ⟶ c'))
    (hq : ∃ hh : F.collage.obj q.1 = t, F.collage.map q.2 ≫ eqToHom hh = f) :
    q = dfLift F h X t f :=
  (h X t f).unique hq (dfLift_spec F h X t f)

/-- The fibre functor `∂F : T̃ ⥤ Set` of a discrete opfibration. -/
noncomputable def dfFib : T.Collage ⥤ Type u where
  obj t := {X : S.Collage // F.collage.obj X = t}
  map {t t'} g := TypeCat.ofHom fun x =>
    ⟨(dfLift F h x.1 t' (eqToHom x.2 ≫ g)).1, (dfLift_spec F h _ _ _).choose⟩
  map_id t := by
    ext ⟨X, hX⟩
    have := dfLift_unique F h X t (eqToHom hX ≫ 𝟙 t) ⟨X, 𝟙 X⟩ ⟨hX, by simp⟩
    exact (congrArg Sigma.fst this).symm
  map_comp {a b c} g g' := by
    ext ⟨X, hX⟩
    obtain ⟨hY, hu1⟩ := dfLift_spec F h X b (eqToHom hX ≫ g)
    obtain ⟨hZ, hu2⟩ := dfLift_spec F h (dfLift F h X b (eqToHom hX ≫ g)).1 c
      (eqToHom hY ≫ g')
    have := dfLift_unique F h X c (eqToHom hX ≫ g ≫ g')
      ⟨_, (dfLift F h X b (eqToHom hX ≫ g)).2 ≫
        (dfLift F h (dfLift F h X b (eqToHom hX ≫ g)).1 c (eqToHom hY ≫ g')).2⟩
      ⟨hZ, by
        simp only [Functor.map_comp, Category.assoc]
        rw [hu2, ← Category.assoc, hu1, Category.assoc]⟩
    exact (congrArg Sigma.fst this).symm


theorem dfFib_map_fst {t t' : T.Collage} (g : t ⟶ t') (x : (dfFib F h).obj t)
    (q : (c' : S.Collage) × (x.1 ⟶ c'))
    (hq : ∃ hh : F.collage.obj q.1 = t', F.collage.map q.2 ≫ eqToHom hh = eqToHom x.2 ≫ g) :
    ((dfFib F h).map g x).1 = q.1 :=
  (congrArg Sigma.fst (dfLift_unique F h x.1 t' _ q hq)).symm

/-- The comparison functor `S̃ ⥤ ∫∂F`. -/
noncomputable def dfE : S.Collage ⥤ (dfFib F h).Elements where
  obj X := Functor.Elements.mk (F := dfFib F h) (obj := F.collage.obj X) ⟨X, rfl⟩
  map {X Y} f := ⟨F.collage.map f, Subtype.ext (dfFib_map_fst F h _ _ ⟨Y, f⟩ ⟨rfl, by simp⟩)⟩
  map_id X := Functor.Elements.Hom.ext (by simp)
  map_comp f g := Functor.Elements.Hom.ext (by simp)

theorem dfFib_ty_unique (τ : 𝒯) (x y : (dfFib F h).obj (Schema.Collage.ty τ)) : x = y := by
  have key : ∀ z : (dfFib F h).obj (Schema.Collage.ty τ), z.1 = Schema.Collage.ty τ := by
    rintro ⟨X, hX⟩
    rcases X with c | σ
    · cases hX
    · have : σ = τ := by injection hX
      subst this; rfl
  exact Subtype.ext ((key x).trans (key y).symm)

theorem dfFib_terminal : Nonempty (IsTerminal (T.ιT ⋙ dfFib F h)) :=
  ⟨IsTerminal.ofUniqueHom
    (fun G => { app := fun τ => TypeCat.ofHom fun _ => ⟨Schema.Collage.ty τ, rfl⟩
                naturality := fun τ τ' f => by ext x; exact dfFib_ty_unique F h _ _ _ })
    (fun G m => by ext τ x; exact dfFib_ty_unique F h _ _ _)⟩

noncomputable def dfGrothPres : GrothPres F (dfFib F h) where
  e := dfE F h
  obj_bij := by
    constructor
    · intro X Y hxy
      exact congrArg (fun Z : (dfFib F h).Elements => Z.val.1) hxy
    · intro Z
      obtain ⟨t, v⟩ := Z
      obtain ⟨X, hX⟩ := v
      exact ⟨_, rfl⟩
  full := ⟨fun {X Y} f => by
    obtain ⟨⟨c', g⟩, ⟨hc, hg⟩, _⟩ := h X (F.collage.obj Y) f.hom
    have h1 : c' = Y :=
      (dfFib_map_fst F h f.hom ⟨X, rfl⟩ ⟨c', g⟩ ⟨hc, hg.trans (Category.id_comp _).symm⟩).symm.trans
        (congrArg Subtype.val f.map_val)
    subst h1
    exact ⟨g, Functor.Elements.Hom.ext (by simp only [eqToHom_refl, Category.comp_id] at hg; exact hg)⟩⟩
  faithful := ⟨fun {X Y} f g hfg => by
    have hh := congrArg Functor.Elements.Hom.hom hfg
    have u1 := dfLift_unique F h X (F.collage.obj Y) (F.collage.map f) ⟨Y, f⟩ ⟨rfl, by simp⟩
    have u2 := dfLift_unique F h X (F.collage.obj Y) (F.collage.map f) ⟨Y, g⟩
      ⟨rfl, by simp only [eqToHom_refl, Category.comp_id]; exact hh.symm⟩
    exact eq_of_heq (Sigma.mk.inj (u1.trans u2.symm)).2⟩
  comp_π := CategoryTheory.Functor.ext (fun X => rfl) (fun X Y f => by simp [dfE] <;> exact (Category.id_comp _).symm)

end Fwd

/-- **Paper 7.11, first claim.** `F̃ : S̃ → T̃` is a discrete opfibration iff it arises via the Grothendieck construction applied to some `∂F : T̃ → Set` with `∂F ∘ i_T` terminal. Terminality is taken in `[𝒯, Set]`. -/
theorem S7_11_dopf_iff_grothendieck (F : SchemaMapping S T) :
    IsDiscreteOpfibration F.collage ↔
      ∃ dF : T.Collage ⥤ Type u, Nonempty (IsTerminal (T.ιT ⋙ dF)) ∧ Nonempty (GrothPres F dF) :=
  ⟨fun hF => ⟨dfFib F hF, dfFib_terminal F hF, ⟨dfGrothPres F hF⟩⟩,
    fun ⟨_, _, ⟨G⟩⟩ => dopf_of_grothPres G⟩

/-- **Paper 7.11, bijection on objects.** `Ob S̃ ≅ {(t,p) | t ∈ T̃, p ∈ ∂F(t)} ≅ ∐_{t∈T̃} ∂F(t)`. Stated as an equivalence with the dependent-pair type (the coproduct in `Type`) whose first component is `F̃` on objects. -/
theorem S7_11_ob_bijection (F : SchemaMapping S T) (dF : T.Collage ⥤ Type u)
    (G : GrothPres F dF) :
    ∃ φ : S.Collage ≃ (t : T.Collage) × dF.obj t, ∀ X, (φ X).1 = F.collage.obj X := by
  refine ⟨(Equiv.ofBijective G.e.obj G.obj_bij).trans
    { toFun := fun x => ⟨x.obj, x.val⟩
      invFun := fun y => ⟨y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }, fun X => ?_⟩
  exact Functor.congr_obj G.comp_π X

/-- The object `(t,p)` of `S̃` corresponding to `t ∈ T̃`, `p ∈ ∂F(t)` under `Ob S̃ ≅ ∐ ∂F(t)`. -/
noncomputable def GrothPres.preobj {F : SchemaMapping S T} {dF : T.Collage ⥤ Type u}
    (G : GrothPres F dF) (t : T.Collage) (p : dF.obj t) : S.Collage :=
  (Equiv.ofBijective G.e.obj G.obj_bij).symm (Functor.Elements.mk p)

section PW

variable {F : SchemaMapping S T} {dF : T.Collage ⥤ Type u}

theorem GrothPres.einv_comp_e (G : GrothPres F dF) : G.einv ⋙ G.e = 𝟭 _ := by
  haveI := G.full
  haveI := G.faithful
  refine CategoryTheory.Functor.ext (fun X => G.σ_spec X) ?_
  intro X Y f
  exact G.e.map_preimage _

theorem GrothPres.σ_ty (G : GrothPres F dF) (τ : 𝒯) (p : dF.obj (Schema.Collage.ty τ)) :
    G.σ (Functor.Elements.mk p) = Schema.Collage.ty τ := by
  have h1 := Functor.congr_obj G.comp_π (G.σ (Functor.Elements.mk p))
  have h2 := congrArg Functor.Elements.obj (G.σ_spec (Functor.Elements.mk p))
  have h3 : F.collage.obj (G.σ (Functor.Elements.mk p)) = Schema.Collage.ty τ := h1.symm.trans h2
  generalize G.σ (Functor.Elements.mk p) = X at h3 ⊢
  rcases X with c | σ'
  · cases h3
  · have : σ' = τ := by injection h3
    subst this; rfl

theorem eqToHom_hom_el {Z W : dF.Elements} (h : Z = W) :
    (eqToHom h).hom = eqToHom (congrArg Functor.Elements.obj h) := by
  subst h; rfl

theorem GrothPres.e_map_eqToHom (G : GrothPres F dF) {X Y : S.Collage} (h : X = Y) :
    (G.e.map (eqToHom h)).hom = eqToHom (congrArg Functor.Elements.obj (congrArg G.e.obj h)) := by
  subst h; simp

theorem GrothPres.σ_nat (G : GrothPres F dF) {τ τ' : 𝒯} (f : τ ⟶ τ') (p : dF.obj (Schema.Collage.ty τ)) :
    G.einv.map (show Functor.Elements.mk p ⟶ Functor.Elements.mk (dF.map (T.ιT.map f) p) from
        ⟨T.ιT.map f, rfl⟩) ≫ eqToHom (G.σ_ty τ' (dF.map (T.ιT.map f) p)) =
      eqToHom (G.σ_ty τ p) ≫ S.ιT.map f := by
  haveI := G.full
  haveI := G.faithful
  apply G.e.map_injective
  apply Functor.Elements.Hom.ext
  have hf := Functor.congr_hom G.comp_π (S.ιT.map f)
  have hf' : (G.e.map (S.ιT.map f)).hom = _ := hf
  simp [GrothPres.einv, eqToHom_hom_el]
  erw [Functor.map_comp, Functor.Elements.comp_hom, G.e_map_eqToHom, G.e_map_eqToHom, hf']
  erw [eqToHom_trans_assoc, eqToHom_trans]
  rfl


/-- The comparison map `P(ty τ) → I(ty τ)`. -/
noncomputable def pwPhi (G : GrothPres F dF) (I : Instance S) (τ : 𝒯) :
    (pointwiseSigma dF (G.einv ⋙ I.obj)).obj (Schema.Collage.ty τ) →
      I.obj.obj (Schema.Collage.ty τ) :=
  fun x => I.obj.map (eqToHom (G.σ_ty τ x.1)) x.2

theorem pwPhi_bij (G : GrothPres F dF) (I : Instance S) (τ : 𝒯) :
    Function.Bijective (pwPhi G I τ) := by
  have hmap_inj : ∀ {A B : S.Collage} (h : A = B), Function.Injective (I.obj.map (eqToHom h)) := by
    intro A B h; subst h; intro x y hxy; simpa using hxy
  constructor
  · rintro ⟨p, x⟩ ⟨p', x'⟩ hxy
    have hp : p = p' := by
      have h1 : G.σ (Functor.Elements.mk p) = G.σ (Functor.Elements.mk p') :=
        (G.σ_ty τ p).trans (G.σ_ty τ p').symm
      have h2 := congrArg G.e.obj h1
      rw [G.σ_spec, G.σ_spec] at h2
      cases h2; rfl
    subst hp
    exact Sigma.ext rfl (heq_of_eq (hmap_inj _ hxy))
  · intro y
    obtain ⟨p0⟩ : Nonempty (dF.obj (Schema.Collage.ty τ)) := by
      have hZ : (G.e.obj (Schema.Collage.ty τ)).obj = Schema.Collage.ty τ :=
        Functor.congr_obj G.comp_π _
      generalize G.e.obj (Schema.Collage.ty τ) = Z at hZ
      obtain @⟨t, v⟩ := Z
      dsimp only at hZ
      subst hZ
      exact ⟨v⟩
    refine ⟨⟨p0, I.obj.map (eqToHom (G.σ_ty τ p0).symm) y⟩, ?_⟩
    simp [pwPhi]

theorem pw_isInstance (G : GrothPres F dF) (I : Instance S) :
    IsInstance T (pointwiseSigma dF (G.einv ⋙ I.obj)) := by
  have e : T.ιT ⋙ pointwiseSigma dF (G.einv ⋙ I.obj) ≅ S.ιT ⋙ I.obj :=
    NatIso.ofComponents (fun τ => (Equiv.ofBijective _ (pwPhi_bij G I τ)).toIso) (by
      intro τ τ' f
      ext ⟨p, x⟩
      have := congrArg (fun m => I.obj.map m x) (G.σ_nat f p)
      erw [Functor.map_comp, Functor.map_comp] at this
      exact this)
  have : PreservesFiniteProducts (S.ιT ⋙ I.obj) := I.property
  exact preservesFiniteProducts_of_iso e.symm

end PW

theorem pw_whisker_bij {C D E : Type*} [Category C] [Category D] [Category E] (e : C ⥤ D)
    [e.IsEquivalence] (J J' : D ⥤ E) :
    Function.Bijective (fun a : J ⟶ J' => Functor.whiskerLeft e a) := by
  have h1 : ((Functor.whiskeringLeft C D E).obj e).Full := inferInstance
  have h2 : ((Functor.whiskeringLeft C D E).obj e).Faithful := inferInstance
  exact ⟨fun a b hab => ((Functor.whiskeringLeft C D E).obj e).map_injective hab,
    fun g => ((Functor.whiskeringLeft C D E).obj e).map_surjective g⟩

theorem pw_hom_equiv {C D B : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} B]
    (e : C ⥤ D) [e.IsEquivalence] (J : D ⥤ Type u) (A : C ⥤ Type u) (hA : e ⋙ J = A)
    (π : D ⥤ B) (Fc : C ⥤ B) (h : e ⋙ π = Fc) :
    ∃ Φ : ∀ K : B ⥤ Type u, (J ⟶ π ⋙ K) ≃ (A ⟶ Fc ⋙ K),
      ∀ (K K' : B ⥤ Type u) (k : K ⟶ K') (β : J ⟶ π ⋙ K),
        Φ K' (β ≫ Functor.whiskerLeft π k) = Φ K β ≫ Functor.whiskerLeft Fc k := by
  subst hA h
  exact ⟨fun K => Equiv.ofBijective _ (pw_whisker_bij e J (π ⋙ K)), fun K K' k β => by
    ext X; rfl⟩


/-- fibrewise hom equivalence -/
noncomputable def pwΦ1 (dF : T.Collage ⥤ Type u) (J : dF.Elements ⥤ Type u) (K : T.Collage ⥤ Type u) :
    (pointwiseSigma dF J ⟶ K) ≃ (J ⟶ Functor.Elements.π dF ⋙ K) where
  toFun α :=
    { app := fun Z => TypeCat.ofHom fun x => α.app Z.obj ⟨Z.val, x⟩
      naturality := by
        intro Z W u
        have key : ∀ {w : T.Collage} (g : Z.obj ⟶ w) (q : dF.obj w) (hu : dF.map g Z.val = q),
            J.map (show Z ⟶ Functor.Elements.mk q from ⟨g, hu⟩) ≫
              TypeCat.ofHom (fun x => α.app w ⟨q, x⟩) =
            TypeCat.ofHom (fun x => α.app Z.obj ⟨Z.val, x⟩) ≫ K.map g := by
          intro w g q hu
          subst hu
          ext x
          exact congrArg (fun m => m ⟨Z.val, x⟩) (α.naturality g)
        obtain @⟨w, q⟩ := W
        obtain ⟨g, hu⟩ := u
        exact key g q hu }
  invFun β :=
    { app := fun t => TypeCat.ofHom fun x => β.app (Functor.Elements.mk x.1) x.2
      naturality := by
        intro t t' g
        ext ⟨p, x⟩
        exact congrArg (fun m => m x) (β.naturality (show Functor.Elements.mk p ⟶ Functor.Elements.mk (dF.map g p) from ⟨g, rfl⟩)) }
  left_inv α := by
    ext t ⟨p, x⟩
    rfl
  right_inv β := by
    ext Z x
    rfl

theorem pwΦ1_natural (dF : T.Collage ⥤ Type u) (J : dF.Elements ⥤ Type u) (K K' : T.Collage ⥤ Type u)
    (k : K ⟶ K') (α : pointwiseSigma dF J ⟶ K) :
    pwΦ1 dF J K' (α ≫ k) = pwΦ1 dF J K α ≫ Functor.whiskerLeft _ k := by
  ext Z x
  rfl

section PW2
variable {F : SchemaMapping S T} {dF : T.Collage ⥤ Type u}

theorem GrothPres.e_essSurj (G : GrothPres F dF) : G.e.EssSurj :=
  ⟨fun Z => ⟨G.σ Z, ⟨eqToIso (G.σ_spec Z)⟩⟩⟩

theorem pw_choose (G : GrothPres F dF) (I : Instance S) :
    ∃ Φ : ∀ K : T.Collage ⥤ Type u,
      (G.einv ⋙ I.obj ⟶ Functor.Elements.π dF ⋙ K) ≃ (I.obj ⟶ F.collage ⋙ K),
      ∀ (K K' : T.Collage ⥤ Type u) (k : K ⟶ K') (β : G.einv ⋙ I.obj ⟶ Functor.Elements.π dF ⋙ K),
        Φ K' (β ≫ Functor.whiskerLeft (Functor.Elements.π dF) k) =
          Φ K β ≫ Functor.whiskerLeft F.collage k := by
  haveI := G.full
  haveI := G.faithful
  haveI := G.e_essSurj
  haveI : G.e.IsEquivalence := {}
  exact pw_hom_equiv G.e (G.einv ⋙ I.obj) I.obj
    (by rw [← Functor.assoc, G.e_comp_einv]; rfl) _ _ G.comp_π

noncomputable def pwInst (G : GrothPres F dF) (I : Instance S) : Instance T :=
  ⟨pointwiseSigma dF (G.einv ⋙ I.obj), pw_isInstance G I⟩

noncomputable def pwCorep (G : GrothPres F dF) (I : Instance S) :
    (delta F ⋙ coyoneda.obj (op I)).CorepresentableBy (pwInst G I) where
  homEquiv {K} :=
    { toFun := fun α => ObjectProperty.homMk
        ((Classical.choose (pw_choose G I) K.obj) (pwΦ1 dF (G.einv ⋙ I.obj) K.obj α.hom))
      invFun := fun γ => ObjectProperty.homMk
        ((pwΦ1 dF (G.einv ⋙ I.obj) K.obj).symm ((Classical.choose (pw_choose G I) K.obj).symm γ.hom))
      left_inv := fun α => by
        apply ObjectProperty.hom_ext
        change (pwΦ1 dF (G.einv ⋙ I.obj) K.obj).symm
          ((Classical.choose (pw_choose G I) K.obj).symm
            ((Classical.choose (pw_choose G I) K.obj) (pwΦ1 dF (G.einv ⋙ I.obj) K.obj α.hom))) = α.hom
        exact (congrArg (pwΦ1 dF (G.einv ⋙ I.obj) K.obj).symm
          (Equiv.symm_apply_apply (Classical.choose (pw_choose G I) K.obj)
            (pwΦ1 dF (G.einv ⋙ I.obj) K.obj α.hom))).trans (Equiv.symm_apply_apply _ α.hom)
      right_inv := fun γ => by
        apply ObjectProperty.hom_ext
        change (Classical.choose (pw_choose G I) K.obj)
          (pwΦ1 dF (G.einv ⋙ I.obj) K.obj ((pwΦ1 dF (G.einv ⋙ I.obj) K.obj).symm
            ((Classical.choose (pw_choose G I) K.obj).symm γ.hom))) = γ.hom
        exact (congrArg (Classical.choose (pw_choose G I) K.obj)
          (Equiv.apply_symm_apply (pwΦ1 dF (G.einv ⋙ I.obj) K.obj)
            ((Classical.choose (pw_choose G I) K.obj).symm γ.hom))).trans
          (Equiv.apply_symm_apply _ γ.hom) }
  homEquiv_comp := by
    intro K K' g f
    apply ObjectProperty.hom_ext
    have h1 := pwΦ1_natural dF (G.einv ⋙ I.obj) K.obj K'.obj g.hom f.hom
    have h2 := Classical.choose_spec (pw_choose G I) K.obj K'.obj g.hom
      (pwΦ1 dF (G.einv ⋙ I.obj) K.obj f.hom)
    change (Classical.choose (pw_choose G I) K'.obj)
        (pwΦ1 dF (G.einv ⋙ I.obj) K'.obj (f.hom ≫ g.hom)) = _
    rw [h1, h2]
    rfl


theorem pw_iso (G : GrothPres F dF) (I : Instance S) :
    Nonempty (((Sigma F).obj I).obj ≅ pointwiseSigma dF (G.einv ⋙ I.obj)) :=
  ⟨(IsInstance T).ι.mapIso (((adjSigma F).corepresentableBy I).uniqueUpToIso (pwCorep G I))⟩

end PW2



/-- **Paper 7.11, pointwise formula** (literal form): `Σ_F(I)(t) = ∐_{p∈∂F(t)} I(t,p)`, as a
bijection of sets for each `t ∈ T̃` and `S`-instance `I`, where `I(t,p) = I(G.preobj t p)`. -/
theorem S7_11_pointwise_formula_paper (F : SchemaMapping S T) (dF : T.Collage ⥤ Type u)
    (G : GrothPres F dF) (I : Instance S) (t : T.Collage) :
    Nonempty (((Sigma F).obj I).obj.obj t ≃ (p : dF.obj t) × I.obj.obj (G.preobj t p)) := by
  obtain ⟨e⟩ := pw_iso G I
  exact ⟨(e.app t).toEquiv⟩

/-- **Paper 7.11, pointwise formula** (functorial form, strengthening of the literal one): if
`J : ∫∂F ⥤ Set` is `I` transported along `e` (`e ⋙ J = I`; such a `J` exists since `e` is an
isomorphism of categories), then `Σ_F(I) ≅ (t ↦ ∐_{p∈∂F(t)} J(t,p))` as functors `T̃ ⥤ Set`. -/
theorem S7_11_pointwise_formula (F : SchemaMapping S T) (dF : T.Collage ⥤ Type u)
    (G : GrothPres F dF) (I : Instance S) (J : dF.Elements ⥤ Type u) (hJ : G.e ⋙ J = I.obj) :
    Nonempty (((Sigma F).obj I).obj ≅ pointwiseSigma dF J) := by
  have hJ2 : J = G.einv ⋙ I.obj := by
    rw [← hJ, ← Functor.assoc, G.einv_comp_e]; rfl
  subst hJ2
  exact pw_iso G I

/-- Existence of `J` with `e ⋙ J = I` (used to make `S7_11_pointwise_formula` non-vacuous). -/
theorem S7_11_exists_transport (F : SchemaMapping S T) (dF : T.Collage ⥤ Type u)
    (G : GrothPres F dF) (I : Instance S) : ∃ J : dF.Elements ⥤ Type u, G.e ⋙ J = I.obj := by
  refine ⟨G.einv ⋙ I.obj, ?_⟩
  rw [← Functor.assoc, G.e_comp_einv]
  rfl

/-- **Paper 7.11, Type-algebras.** In this case Σ_F preserves Type-algebras
(reading of `AlgDB.Paper.P7_12`: the type-side unit `I_t → (Σ_F I)_t` is an isomorphism). -/
theorem S7_11_preserves_type_algebras (F : SchemaMapping S T) (dF : T.Collage ⥤ Type u)
    (G : GrothPres F dF) (hterm : Nonempty (IsTerminal (T.ιT ⋙ dF))) (I : Instance S) :
    IsIso (unitT F I) := by
  exact (sigma_preserves_typeAlgebras_iff F).2 (dopf_isIso_O F (dopf_of_grothPres G)) I

/-- **Paper 7.11, Type-algebras** (literal form): `Σ_F(I)(τ) = I(τ)` for every `τ ∈ Type`, as an
isomorphism of functors `𝒯 ⥤ Set` (`I_t ≅ (Σ_F I)_t`). -/
theorem S7_11_preserves_type_algebras_paper (F : SchemaMapping S T) (dF : T.Collage ⥤ Type u)
    (G : GrothPres F dF) (hterm : Nonempty (IsTerminal (T.ιT ⋙ dF))) (I : Instance S) :
    Nonempty (S.ιT ⋙ I.obj ≅ T.ιT ⋙ ((Sigma F).obj I).obj) := by
  haveI := S7_11_preserves_type_algebras F dF G hterm I
  have e := asIso (unitT F I)
  exact ⟨e⟩

/-- **Paper 7.11, last sentence.** If `F̃` is a discrete opfibration, then `F_o` is cartesian (`F_o` cartesian is `IsIso F.O`, as in Proposition 7.12). -/
theorem S7_11_dopf_cartesian (F : SchemaMapping S T) (h : IsDiscreteOpfibration F.collage) :
    IsIso F.O := by
  exact dopf_isIso_O F h

end AlgDB.S7_11
