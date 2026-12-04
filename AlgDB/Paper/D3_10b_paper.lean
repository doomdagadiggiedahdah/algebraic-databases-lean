import AlgDB.Paper.D3_10_paper
import AlgDB.Double.Prof

/-!
# D3.10(b) (paper version, draft statements): the category `Prof×`

Paper `ref/paper.txt` line 1830, summary: Prof× is the full subcategory, on the algebraic
profunctors, of the pullback `Prof× ⌟ → ℙrof₁`, `Prof× → Cat × ATh` taken over
`(L,R) : ℙrof₁ → Cat × Cat`, with L, R the frame functors (Definition 2.8).

Modelling, following the paper literally:
* `ℙrof₁ = 𝔻₁` is the category of proarrows and 2-cells of the repo's double category
  `AlgDB.Double.ProfDouble.profDouble` (Example 2.12); `D3_10b_paper_D1` builds `𝔻₁` for any
  `PseudoDoubleCat`, with `L`, `R` the frame functors (Definition 2.8).
* `Cat × ATh → Cat × Cat` is `𝟭 × ATheory.toCat` (`𝒯 ↦ 𝒯` as a category on `List 𝒯.Srt`).
* the pullback is the standard strict pullback of categories (`D3_10b_paper_Pb`).
* `Prof×` is the full subcategory on objects whose profunctor is algebraic (Lemma 3.9 first
  bullet, with the right frame identified with `𝒯` via the pullback equality).
-/

universe u

namespace AlgDB.Paper.D3_10b_paper

open CategoryTheory AlgDB AlgDB.Double AlgDB.Double.ProfDouble Opposite

noncomputable section

/-! ### `𝔻₁` of a double category, with the frame functors -/

section D1

variable (V : Type*) [Category V] (H : Type*) [Bicategory H] [𝔻 : PseudoDoubleCat V H]

/-- Objects of `𝔻₁`: proarrows `M : A ⇸ B`. -/
structure D3_10b_paper_D1Obj where
  /-- left frame object -/
  A : V
  /-- right frame object -/
  B : V
  /-- the proarrow -/
  M : PseudoDoubleCat.ob (H := H) A ⟶ PseudoDoubleCat.ob B

/-- 2-cells of `𝔻` with frames `f = L φ`, `g = R φ` (diagram (7)). -/
structure D3_10b_paper_D1Hom (M N : D3_10b_paper_D1Obj V H) where
  /-- left frame -/
  f : M.A ⟶ N.A
  /-- right frame -/
  g : M.B ⟶ N.B
  /-- the cell -/
  cell : PseudoDoubleCat.Cell f g M.M N.M

theorem D3_10b_paper_D1Hom.ext' {M N : D3_10b_paper_D1Obj V H} {a b : D3_10b_paper_D1Hom V H M N}
    (hf : a.f = b.f) (hg : a.g = b.g) (hc : HEq a.cell b.cell) : a = b := by
  cases a; cases b; cases hf; cases hg; cases hc; rfl

/-- Transport of a cell along equalities of frames. -/
theorem D3_10b_paper_cast_heq {A B C D : V} {f f' : A ⟶ C} {g g' : B ⟶ D}
    {M : PseudoDoubleCat.ob (H := H) A ⟶ PseudoDoubleCat.ob B}
    {N : PseudoDoubleCat.ob (H := H) C ⟶ PseudoDoubleCat.ob D}
    (hf : f = f') (hg : g = g') (θ : PseudoDoubleCat.Cell f g M N) :
    HEq (hf ▸ hg ▸ θ : PseudoDoubleCat.Cell f' g' M N) θ := by
  subst hf; subst hg; rfl


/-- The category `𝔻₁`: identity is `vid`, composition is vertical composition of cells. -/
instance D3_10b_paper_D1Cat : Category (D3_10b_paper_D1Obj V H) where
  Hom := D3_10b_paper_D1Hom V H
  id M := ⟨𝟙 _, 𝟙 _, PseudoDoubleCat.vid M.M⟩
  comp φ ψ := ⟨φ.f ≫ ψ.f, φ.g ≫ ψ.g, PseudoDoubleCat.vcomp φ.cell ψ.cell⟩
  id_comp φ := by
    apply D3_10b_paper_D1Hom.ext'
    · exact Category.id_comp _
    · exact Category.id_comp _
    · show HEq (PseudoDoubleCat.vcomp (PseudoDoubleCat.vid _) φ.cell) φ.cell
      rw [PseudoDoubleCat.vid_vcomp]
      exact D3_10b_paper_cast_heq V H _ _ _
  comp_id φ := by
    apply D3_10b_paper_D1Hom.ext'
    · exact Category.comp_id _
    · exact Category.comp_id _
    · show HEq (PseudoDoubleCat.vcomp φ.cell (PseudoDoubleCat.vid _)) φ.cell
      rw [PseudoDoubleCat.vcomp_vid]
      exact D3_10b_paper_cast_heq V H _ _ _
  assoc φ ψ χ := by
    apply D3_10b_paper_D1Hom.ext'
    · exact Category.assoc _ _ _
    · exact Category.assoc _ _ _
    · show HEq (PseudoDoubleCat.vcomp (PseudoDoubleCat.vcomp φ.cell ψ.cell) χ.cell)
        (PseudoDoubleCat.vcomp φ.cell (PseudoDoubleCat.vcomp ψ.cell χ.cell))
      rw [PseudoDoubleCat.vcomp_assoc]
      exact D3_10b_paper_cast_heq V H _ _ _

/-- Left frame functor `L : 𝔻₁ ⥤ 𝔻₀`. -/
def D3_10b_paper_L : D3_10b_paper_D1Obj V H ⥤ V where
  obj M := M.A
  map φ := φ.f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Right frame functor `R : 𝔻₁ ⥤ 𝔻₀`. -/
def D3_10b_paper_R : D3_10b_paper_D1Obj V H ⥤ V where
  obj M := M.B
  map φ := φ.g
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

end D1

/-- `ℙrof₁ = 𝔻₁` of the double category ℙrof (Example 2.12): objects are profunctors `𝒞 ⇸ 𝒟`
between small categories, morphisms are the paper's squares. -/
abbrev D3_10b_paper_Prof1 : Type (u + 1) := D3_10b_paper_D1Obj Cat.{u, u} ProfH.{u}

/-! ### Strict pullback of categories -/

section Pb

variable {A B Z : Type*} [Category A] [Category B] [Category Z] (F : A ⥤ Z) (G : B ⥤ Z)

/-- Objects of the strict pullback `A ×_Z B`: `(a, b)` with `F a = G b`. -/
structure D3_10b_paper_PbObj where
  /-- first component -/
  a : A
  /-- second component -/
  b : B
  /-- strict agreement over `Z` -/
  e : F.obj a = G.obj b

/-- Morphisms of the strict pullback: `(u, v)` with `F u = G v` (up to the object equalities). -/
structure D3_10b_paper_PbHom (X Y : D3_10b_paper_PbObj F G) where
  /-- first component -/
  u : X.a ⟶ Y.a
  /-- second component -/
  v : X.b ⟶ Y.b
  /-- agreement over `Z` -/
  w : F.map u ≫ eqToHom Y.e = eqToHom X.e ≫ G.map v

theorem D3_10b_paper_PbHom.ext' {X Y : D3_10b_paper_PbObj F G} {p q : D3_10b_paper_PbHom F G X Y}
    (hu : p.u = q.u) (hv : p.v = q.v) : p = q := by
  cases p; cases q; cases hu; cases hv; rfl

instance D3_10b_paper_PbCat : Category (D3_10b_paper_PbObj F G) where
  Hom := D3_10b_paper_PbHom F G
  id X := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp p q := ⟨p.u ≫ q.u, p.v ≫ q.v, by
    have h1 := p.w
    have h2 := q.w
    simp only [Functor.map_comp, Category.assoc]
    rw [h2, reassoc_of% h1]⟩
  id_comp p := by
    apply D3_10b_paper_PbHom.ext' <;> simp
  comp_id p := by
    apply D3_10b_paper_PbHom.ext' <;> simp
  assoc p q r := by
    apply D3_10b_paper_PbHom.ext' <;> simp

end Pb

/-! ### `Prof×` -/

/-- The functor `(L, R) : ℙrof₁ ⥤ Cat × Cat`. -/
def D3_10b_paper_LR : D3_10b_paper_Prof1.{u} ⥤ Cat.{u, u} × Cat.{u, u} :=
  Functor.prod' (D3_10b_paper_L Cat.{u, u} ProfH.{u}) (D3_10b_paper_R Cat.{u, u} ProfH.{u})

/-- The functor `Cat × ATh ⥤ Cat × Cat`, `(𝒞, 𝒯) ↦ (𝒞, 𝒯)`. -/
def D3_10b_paper_IdToCat : Cat.{u, u} × ATheory.{u} ⥤ Cat.{u, u} × Cat.{u, u} :=
  Functor.prod (𝟭 _) ATheory.toCat

/-- The pullback `ℙrof₁ ×_{Cat × Cat} (Cat × ATh)`. -/
abbrev D3_10b_paper_Pullback : Type (u + 1) :=
  D3_10b_paper_PbObj D3_10b_paper_LR.{u} D3_10b_paper_IdToCat.{u}

/-- An object `(M, (𝒞, 𝒯), e)` of the pullback is algebraic if `M(c, -) : 𝒯 → Set` preserves finite
products for every `c` (Lemma 3.9 bullet 1, Def. 3.10); the right frame of `M` is identified with
`List 𝒯.Srt` through the equality `e`. -/
def D3_10b_paper_IsAlg (X : D3_10b_paper_Pullback.{u}) : Prop :=
  ∀ c : X.a.A,
    Limits.PreservesFiniteProducts
      ((eqToHom (congrArg Prod.snd X.e).symm : Cat.of (List X.b.2.Srt) ⟶ X.a.B).toFunctor ⋙
        (X.a.M.obj (op c)))

/-- **Definition 3.10.** The category `Prof×`: the full subcategory of the pullback
`ℙrof₁ ×_{Cat × Cat} (Cat × ATh)` spanned by the algebraic profunctors. -/
def D3_10b_paper_ProfX : Type (u + 1) :=
  ObjectProperty.FullSubcategory (D3_10b_paper_IsAlg.{u})

instance D3_10b_paper_ProfXCat : Category D3_10b_paper_ProfX.{u} :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory (D3_10b_paper_IsAlg.{u})))

/-- Projection `Prof× ⥤ ℙrof₁`. -/
def D3_10b_paper_toProf1 : D3_10b_paper_ProfX.{u} ⥤ D3_10b_paper_Prof1.{u} where
  obj X := X.obj.a
  map p := p.hom.u
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Projection `Prof× ⥤ Cat × ATh`. -/
def D3_10b_paper_toCatATh : D3_10b_paper_ProfX.{u} ⥤ Cat.{u, u} × ATheory.{u} where
  obj X := X.obj.b
  map p := p.hom.v
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ### Agreement with `D3_10_paper` -/

section Agree

namespace Agr

/-- Transport of a profunctor along equalities of reindexing functors. -/
theorem pull_congr {𝒞 𝒞' 𝒟 𝒟' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞'] [SmallCategory 𝒟]
    [SmallCategory 𝒟'] {f f' : 𝒞 ⥤ 𝒞'} {g g' : 𝒟 ⥤ 𝒟'} (hf : f = f') (hg : g = g')
    (N : 𝒞'ᵒᵖ ⥤ 𝒟' ⥤ Type u) : Prof.pull f g N = Prof.pull f' g' N := by
  subst hf; subst hg; rfl

/-- The left comparison: the left frame of the pullback object, as a functor `𝒞 ⥤ X.a.A`. -/
def fA (X : D3_10b_paper_Pullback.{u}) : X.b.1.α ⥤ X.a.A.α :=
  (eqToHom (congrArg Prod.fst X.e).symm).toFunctor

/-- The right comparison: `List 𝒯.Srt ⥤ X.a.B`. -/
def fB (X : D3_10b_paper_Pullback.{u}) : List X.b.2.Srt ⥤ X.a.B.α :=
  (eqToHom (congrArg Prod.snd X.e).symm).toFunctor

/-- Forgetful map from `Prof×` objects to `ProfXObj`. -/
def toObj (X : D3_10b_paper_ProfX.{u}) : ProfXObj.{u} where
  C := X.obj.b.1.α
  T := X.obj.b.2
  M := Prof.pull (fA X.obj) (fB X.obj) X.obj.a.M
  alg := fun c => X.property ((fA X.obj).obj c.unop)

/-- Object-level inverse: a `ProfXObj` becomes a pullback object with strict frames. -/
def ofObj (M : ProfXObj.{u}) : D3_10b_paper_ProfX.{u} :=
  ⟨⟨⟨Cat.of M.C, Cat.of (List M.T.Srt), M.M⟩, (Cat.of M.C, M.T), rfl⟩, fun c => M.alg (Opposite.op c)⟩

/-- Transport of an `eqToHom` in the product category to its first component. -/
theorem eqToHom_fst {P Q : Cat.{u, u} × Cat.{u, u}} (h : P = Q) :
    (eqToHom h).1 = eqToHom (congrArg Prod.fst h) := by
  subst h; rfl

theorem eqToHom_snd {P Q : Cat.{u, u} × Cat.{u, u}} (h : P = Q) :
    (eqToHom h).2 = eqToHom (congrArg Prod.snd h) := by
  subst h; rfl

/-- Cancelling `eqToHom`s in `Cat` (generic, so that equalities can be substituted). -/
theorem eqToHom_comm_aux {A A' B B' : Cat.{u, u}} (a : A = B) (a' : A' = B') (f : A ⟶ A')
    (v : B ⟶ B') (h : f ≫ eqToHom a' = eqToHom a ≫ v) :
    eqToHom a.symm ≫ f = v ≫ eqToHom a'.symm := by
  subst a; subst a'; simpa using h

theorem fA_comp {X Y : D3_10b_paper_ProfX.{u}} (p : X ⟶ Y) :
    fA X.obj ⋙ p.hom.u.f.toFunctor = p.hom.v.1.toFunctor ⋙ fA Y.obj := by
  have h : p.hom.u.f ≫ (eqToHom Y.obj.e).1 = (eqToHom X.obj.e).1 ≫ p.hom.v.1 :=
    congrArg Prod.fst p.hom.w
  rw [eqToHom_fst, eqToHom_fst] at h
  exact congrArg Cat.Hom.toFunctor (eqToHom_comm_aux _ _ _ _ h)

theorem fB_comp {X Y : D3_10b_paper_ProfX.{u}} (p : X ⟶ Y) :
    fB X.obj ⋙ p.hom.u.g.toFunctor = p.hom.v.2.F ⋙ fB Y.obj := by
  have h : p.hom.u.g ≫ (eqToHom Y.obj.e).2 = (eqToHom X.obj.e).2 ≫ p.hom.v.2.F.toCatHom :=
    congrArg Prod.snd p.hom.w
  rw [eqToHom_snd, eqToHom_snd] at h
  exact congrArg Cat.Hom.toFunctor (eqToHom_comm_aux _ _ _ _ h)

theorem pullMap_comp {𝒞 𝒞' 𝒟 𝒟' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞'] [SmallCategory 𝒟]
    [SmallCategory 𝒟'] (f : 𝒞 ⥤ 𝒞') (g : 𝒟 ⥤ 𝒟') {N N' N'' : 𝒞'ᵒᵖ ⥤ 𝒟' ⥤ Type u}
    (α : N ⟶ N') (β : N' ⟶ N'') :
    Prof.pullMap f g (α ≫ β) = Prof.pullMap f g α ≫ Prof.pullMap f g β := by
  ext c d; rfl

theorem pullMap_id {𝒞 𝒞' 𝒟 𝒟' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞'] [SmallCategory 𝒟]
    [SmallCategory 𝒟'] (f : 𝒞 ⥤ 𝒞') (g : 𝒟 ⥤ 𝒟') (N : 𝒞'ᵒᵖ ⥤ 𝒟' ⥤ Type u) :
    Prof.pullMap f g (𝟙 N) = 𝟙 (Prof.pull f g N) := by
  ext c d; rfl

theorem pullMap_eqToHom {𝒞 𝒞' 𝒟 𝒟' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞'] [SmallCategory 𝒟]
    [SmallCategory 𝒟'] (f : 𝒞 ⥤ 𝒞') (g : 𝒟 ⥤ 𝒟') {N N' : 𝒞'ᵒᵖ ⥤ 𝒟' ⥤ Type u} (h : N = N') :
    Prof.pullMap f g (eqToHom h) = eqToHom (congrArg (Prof.pull f g) h) := by
  subst h; ext c d; rfl

theorem pullMap_pullMap {𝒞 𝒞' 𝒞'' 𝒟 𝒟' 𝒟'' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞']
    [SmallCategory 𝒞''] [SmallCategory 𝒟] [SmallCategory 𝒟'] [SmallCategory 𝒟'']
    (f : 𝒞 ⥤ 𝒞') (f' : 𝒞' ⥤ 𝒞'') (g : 𝒟 ⥤ 𝒟') (g' : 𝒟' ⥤ 𝒟'') {N N' : 𝒞''ᵒᵖ ⥤ 𝒟'' ⥤ Type u}
    (β : N ⟶ N') :
    Prof.pullMap f g (Prof.pullMap f' g' β) = Prof.pullMap (f ⋙ f') (g ⋙ g') β := by
  ext c d; rfl

theorem pull_congr_nat {𝒞 𝒞' 𝒟 𝒟' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞'] [SmallCategory 𝒟]
    [SmallCategory 𝒟'] {f f' : 𝒞 ⥤ 𝒞'} {g g' : 𝒟 ⥤ 𝒟'} (hf : f = f') (hg : g = g')
    {N N' : 𝒞'ᵒᵖ ⥤ 𝒟' ⥤ Type u} (β : N ⟶ N') :
    Prof.pullMap f g β ≫ eqToHom (pull_congr hf hg N') =
      eqToHom (pull_congr hf hg N) ≫ Prof.pullMap f' g' β := by
  subst hf; subst hg; simp

theorem pullMap_eqToHom_pc {𝒞 𝒞' 𝒞'' 𝒟 𝒟' 𝒟'' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞']
    [SmallCategory 𝒞''] [SmallCategory 𝒟] [SmallCategory 𝒟'] [SmallCategory 𝒟'']
    (f : 𝒞 ⥤ 𝒞') (g : 𝒟 ⥤ 𝒟') {f' f'' : 𝒞' ⥤ 𝒞''} {g' g'' : 𝒟' ⥤ 𝒟''} (hf : f' = f'') (hg : g' = g'')
    (N : 𝒞''ᵒᵖ ⥤ 𝒟'' ⥤ Type u) :
    Prof.pullMap f g (eqToHom (pull_congr hf hg N)) =
      eqToHom (pull_congr (congrArg (f ⋙ ·) hf) (congrArg (g ⋙ ·) hg) N) := by
  rw [pullMap_eqToHom]; rfl

theorem pullMap_heq {𝒞 𝒞' 𝒟 𝒟' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞'] [SmallCategory 𝒟]
    [SmallCategory 𝒟'] {f f' : 𝒞 ⥤ 𝒞'} {g g' : 𝒟 ⥤ 𝒟'} (hf : f = f') (hg : g = g')
    {N N' : 𝒞'ᵒᵖ ⥤ 𝒟' ⥤ Type u} (β : N ⟶ N') :
    HEq (Prof.pullMap f g β) (Prof.pullMap f' g' β) := by
  subst hf; subst hg; rfl

theorem comp_key {K0 K1 K2 A0 A1 A2 J0 J1 J2 B0 B1 B2 : Type u} [SmallCategory K0] [SmallCategory K1]
    [SmallCategory K2] [SmallCategory A0] [SmallCategory A1] [SmallCategory A2] [SmallCategory J0]
    [SmallCategory J1] [SmallCategory J2] [SmallCategory B0] [SmallCategory B1] [SmallCategory B2]
    (fA0 : K0 ⥤ A0) (fA1 : K1 ⥤ A1) (fA2 : K2 ⥤ A2) (fB0 : J0 ⥤ B0) (fB1 : J1 ⥤ B1) (fB2 : J2 ⥤ B2)
    (pu : A0 ⥤ A1) (qu : A1 ⥤ A2) (pg : B0 ⥤ B1) (qg : B1 ⥤ B2)
    (pv : K0 ⥤ K1) (qv : K1 ⥤ K2) (pw : J0 ⥤ J1) (qw : J1 ⥤ J2)
    (hpu : fA0 ⋙ pu = pv ⋙ fA1) (hpg : fB0 ⋙ pg = pw ⋙ fB1)
    (hqu : fA1 ⋙ qu = qv ⋙ fA2) (hqg : fB1 ⋙ qg = qw ⋙ fB2)
    (hcu : fA0 ⋙ (pu ⋙ qu) = (pv ⋙ qv) ⋙ fA2) (hcg : fB0 ⋙ (pg ⋙ qg) = (pw ⋙ qw) ⋙ fB2)
    {M0 : A0ᵒᵖ ⥤ B0 ⥤ Type u} {M1 : A1ᵒᵖ ⥤ B1 ⥤ Type u} {M2 : A2ᵒᵖ ⥤ B2 ⥤ Type u}
    (a : M0 ⟶ Prof.pull pu pg M1) (b : M1 ⟶ Prof.pull qu qg M2) :
    Prof.pullMap fA0 fB0 (a ≫ Prof.pullMap pu pg b) ≫ eqToHom (pull_congr hcu hcg M2) =
      (Prof.pullMap fA0 fB0 a ≫ eqToHom (pull_congr hpu hpg M1)) ≫
        (Prof.pullMap pv pw (Prof.pullMap fA1 fB1 b ≫ eqToHom (pull_congr hqu hqg M2)) ≫
          eqToHom (Prof.pull_comp pv qv pw qw (Prof.pull fA2 fB2 M2))) := by
  have hB4 : HEq (Prof.pullMap pv pw (Prof.pullMap fA1 fB1 b))
      (Prof.pullMap fA0 fB0 (Prof.pullMap pu pg b)) :=
    (pullMap_heq hpu hpg b).symm
  have hB3 : HEq (Prof.pullMap pv pw (Prof.pullMap fA1 fB1 b ≫ eqToHom (pull_congr hqu hqg M2)) ≫
      eqToHom (Prof.pull_comp pv qv pw qw (Prof.pull fA2 fB2 M2)))
      (Prof.pullMap pv pw (Prof.pullMap fA1 fB1 b)) := by
    refine (comp_eqToHom_heq _ _).trans ?_
    have e := pullMap_comp pv pw (Prof.pullMap fA1 fB1 b) (eqToHom (pull_congr hqu hqg M2))
    have e2 := pullMap_eqToHom pv pw (pull_congr hqu hqg M2)
    exact (heq_of_eq e).trans ((heq_of_eq (congrArg (Prof.pullMap pv pw (Prof.pullMap fA1 fB1 b) ≫ ·)
      e2)).trans (comp_eqToHom_heq _ _))
  have hA : HEq (Prof.pullMap fA0 fB0 a ≫ eqToHom (pull_congr hpu hpg M1)) (Prof.pullMap fA0 fB0 a) :=
    comp_eqToHom_heq _ _
  have hAB := heq_comp rfl (pull_congr hpu hpg M1).symm (pull_congr hcu hcg M2).symm hA
    (hB3.trans hB4)
  refine eq_of_heq ?_
  refine (comp_eqToHom_heq _ _).trans ?_
  rw [pullMap_comp]
  exact hAB.symm

/-- Morphisms of `Prof×` to morphisms of `ProfXObj`. -/
def toMor {X Y : D3_10b_paper_ProfX.{u}} (p : X ⟶ Y) : ProfXHom (toObj X) (toObj Y) where
  f := p.hom.v.1.toFunctor
  h := p.hom.v.2
  cell := Prof.pullMap (fA X.obj) (fB X.obj) p.hom.u.cell ≫
    eqToHom (pull_congr (fA_comp p) (fB_comp p) Y.obj.a.M)

/-- The functor `F : Prof× ⥤ ProfXObj` (forget the strict frames). -/
def FF : D3_10b_paper_ProfX.{u} ⥤ ProfXObj.{u} where
  obj := toObj
  map := toMor
  map_id X := by
    apply ProfXHom.ext' rfl rfl
    apply heq_of_eq
    ext c d
    simp
  map_comp {X Y Z} p q := by
    refine ProfXHom.ext' ?_ ?_ ?_
    · rfl
    · rfl
    · apply heq_of_eq
      have hc : (p ≫ q : X ⟶ Z).hom.u.cell = p.hom.u.cell ≫
          Prof.pullMap p.hom.u.f.toFunctor p.hom.u.g.toFunctor q.hom.u.cell := rfl
      have hL : (toMor (p ≫ q)).cell = Prof.pullMap (fA X.obj) (fB X.obj) (p ≫ q : X ⟶ Z).hom.u.cell ≫
          eqToHom (pull_congr (fA_comp (p ≫ q)) (fB_comp (p ≫ q)) Z.obj.a.M) := rfl
      have hR : (toMor p ≫ toMor q : toObj X ⟶ toObj Z).cell = (toMor p).cell ≫
          Prof.pullMap (toMor p).f (toMor p).h.F (toMor q).cell ≫
          eqToHom (Prof.pull_comp (toMor p).f (toMor q).f (toMor p).h.F (toMor q).h.F _) := rfl
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [hc]
      exact comp_key _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fA_comp p) (fB_comp p) (fA_comp q) (fB_comp q)
        (fA_comp (p ≫ q)) (fB_comp (p ≫ q)) _ _

/-- Morphisms of `ProfXObj` to morphisms of `Prof×` (the frames are the strict ones). -/
def ofMor {M N : ProfXObj.{u}} (φ : M ⟶ N) : ofObj M ⟶ ofObj N :=
  ObjectProperty.homMk
    ({ u := ⟨φ.f.toCatHom, φ.h.F.toCatHom, φ.cell⟩
       v := ⟨φ.f.toCatHom, φ.h⟩
       w := rfl } : D3_10b_paper_PbHom D3_10b_paper_LR.{u} D3_10b_paper_IdToCat.{u}
        (ofObj M).obj (ofObj N).obj)

/-- The functor `G : ProfXObj ⥤ Prof×`. -/
def GG : ProfXObj.{u} ⥤ D3_10b_paper_ProfX.{u} where
  obj := ofObj
  map := ofMor
  map_id M := by
    apply InducedCategory.hom_ext
    refine D3_10b_paper_PbHom.ext' D3_10b_paper_LR.{u} D3_10b_paper_IdToCat.{u} ?_ ?_
    · refine D3_10b_paper_D1Hom.ext' Cat.{u, u} ProfH.{u} ?_ ?_ ?_
      · rfl
      · rfl
      · exact HEq.rfl
    · rfl
  map_comp p q := by
    apply InducedCategory.hom_ext
    refine D3_10b_paper_PbHom.ext' D3_10b_paper_LR.{u} D3_10b_paper_IdToCat.{u} ?_ ?_
    · refine D3_10b_paper_D1Hom.ext' Cat.{u, u} ProfH.{u} ?_ ?_ ?_
      · rfl
      · rfl
      · exact HEq.rfl
    · rfl

/-- The counit: `G ⋙ F ≅ 𝟭`. -/
def counitIso : GG.{u} ⋙ FF.{u} ≅ 𝟭 ProfXObj.{u} :=
  NatIso.ofComponents (fun M => Iso.refl M) (by
    intro M N φ
    apply ProfXHom.ext' rfl rfl
    exact HEq.rfl)

theorem unit_eq {A C B D : Cat.{u, u}} (a : A = C) (b : B = D) (N : Prof.{u} A B) :
    N = Prof.pull (eqToHom a).toFunctor (eqToHom b).toFunctor
      (Prof.pull (eqToHom a.symm).toFunctor (eqToHom b.symm).toFunctor N) := by
  subst a; subst b; rfl

theorem GG_faithful : GG.{u}.Faithful where
  map_injective {M N} {φ ψ} h := by
    have h' := congrArg (fun p => p.hom.u) h
    have h'' := congrArg (fun p => p.hom.v) h
    simp only [GG, ofMor] at h' h''
    injection h' with h1 h2 h3
    injection h'' with h4 h5
    exact ProfXHom.ext' (congrArg Cat.Hom.toFunctor h4) h5 h3

theorem GG_full : GG.{u}.Full where
  map_surjective {M N} p := by
    have hw := p.hom.w
    have h1 : p.hom.u.f = p.hom.v.1 := by
      have this : p.hom.u.f ≫ 𝟙 _ = 𝟙 _ ≫ p.hom.v.1 := congrArg Prod.fst hw
      simpa using this
    have h2 : p.hom.u.g = p.hom.v.2.F.toCatHom := by
      have this : p.hom.u.g ≫ 𝟙 _ = 𝟙 _ ≫ p.hom.v.2.F.toCatHom := congrArg Prod.snd hw
      simpa using this
    refine ⟨⟨p.hom.v.1.toFunctor, p.hom.v.2,
      p.hom.u.cell ≫ eqToHom (pull_congr (congrArg Cat.Hom.toFunctor h1)
        (congrArg Cat.Hom.toFunctor h2) N.M)⟩, ?_⟩
    apply InducedCategory.hom_ext
    refine D3_10b_paper_PbHom.ext' D3_10b_paper_LR.{u} D3_10b_paper_IdToCat.{u} ?_ ?_
    · refine D3_10b_paper_D1Hom.ext' Cat.{u, u} ProfH.{u} ?_ ?_ ?_
      · exact h1.symm
      · exact h2.symm
      · exact comp_eqToHom_heq _ _
    · rfl

theorem eqToHom_pair {P Q : Cat.{u, u} × Cat.{u, u}} (e : P = Q) :
    ((eqToHom (congrArg Prod.fst e), eqToHom (congrArg Prod.snd e)) : P ⟶ Q) = eqToHom e := by
  subst e; rfl

theorem eqToHom_pair_symm {P Q : Cat.{u, u} × Cat.{u, u}} (e : P = Q) :
    ((eqToHom (congrArg Prod.fst e).symm, eqToHom (congrArg Prod.snd e).symm) : Q ⟶ P) ≫
      eqToHom e = 𝟙 Q := by
  subst e; rfl

/-- `ofObj (toObj X) ⟶ X`. -/
def iotaHom (X : D3_10b_paper_ProfX.{u}) : ofObj (toObj X) ⟶ X :=
  ObjectProperty.homMk
    ({ u := ⟨eqToHom (congrArg Prod.fst X.obj.e).symm, eqToHom (congrArg Prod.snd X.obj.e).symm,
              (𝟙 (Prof.pull (fA X.obj) (fB X.obj) X.obj.a.M) :)⟩
       v := 𝟙 X.obj.b
       w := by
         refine Eq.trans (eqToHom_pair_symm X.obj.e) ?_
         exact (Category.id_comp _).symm } :
      D3_10b_paper_PbHom D3_10b_paper_LR.{u} D3_10b_paper_IdToCat.{u}
        (ofObj (toObj X)).obj X.obj)

/-- `X ⟶ ofObj (toObj X)`. -/
def kappaHom (X : D3_10b_paper_ProfX.{u}) : X ⟶ ofObj (toObj X) :=
  ObjectProperty.homMk
    ({ u := ⟨eqToHom (congrArg Prod.fst X.obj.e), eqToHom (congrArg Prod.snd X.obj.e),
              (eqToHom (unit_eq (congrArg Prod.fst X.obj.e) (congrArg Prod.snd X.obj.e) X.obj.a.M) :)⟩
       v := 𝟙 X.obj.b
       w := by
         refine Eq.trans (eqToHom_pair X.obj.e) ?_
         exact (Category.comp_id _).symm } :
      D3_10b_paper_PbHom D3_10b_paper_LR.{u} D3_10b_paper_IdToCat.{u}
        X.obj (ofObj (toObj X)).obj)

/-- `ofObj (toObj X) ≅ X`. -/
def isoX (X : D3_10b_paper_ProfX.{u}) : ofObj (toObj X) ≅ X where
  hom := iotaHom X
  inv := kappaHom X
  hom_inv_id := by
    apply InducedCategory.hom_ext
    refine D3_10b_paper_PbHom.ext' D3_10b_paper_LR.{u} D3_10b_paper_IdToCat.{u} ?_ ?_
    · refine D3_10b_paper_D1Hom.ext' Cat.{u, u} ProfH.{u} ?_ ?_ ?_
      · show eqToHom (congrArg Prod.fst X.obj.e).symm ≫ eqToHom (congrArg Prod.fst X.obj.e) = 𝟙 _
        simp
      · show eqToHom (congrArg Prod.snd X.obj.e).symm ≫ eqToHom (congrArg Prod.snd X.obj.e) = 𝟙 _
        simp
      · show HEq ((𝟙 (Prof.pull (fA X.obj) (fB X.obj) X.obj.a.M)) ≫ Prof.pullMap (fA X.obj) (fB X.obj)
          (eqToHom (unit_eq (congrArg Prod.fst X.obj.e) (congrArg Prod.snd X.obj.e) X.obj.a.M)))
          (𝟙 (Prof.pull (fA X.obj) (fB X.obj) X.obj.a.M))
        refine (heq_of_eq (Category.id_comp _)).trans ?_
        refine (heq_of_eq (pullMap_eqToHom _ _ _)).trans ?_
        exact eqToHom_heq_id_dom _ _ _
    · exact Category.id_comp _
  inv_hom_id := by
    apply InducedCategory.hom_ext
    refine D3_10b_paper_PbHom.ext' D3_10b_paper_LR.{u} D3_10b_paper_IdToCat.{u} ?_ ?_
    · refine D3_10b_paper_D1Hom.ext' Cat.{u, u} ProfH.{u} ?_ ?_ ?_
      · show eqToHom (congrArg Prod.fst X.obj.e) ≫ eqToHom (congrArg Prod.fst X.obj.e).symm = 𝟙 _
        simp
      · show eqToHom (congrArg Prod.snd X.obj.e) ≫ eqToHom (congrArg Prod.snd X.obj.e).symm = 𝟙 _
        simp
      · show HEq (eqToHom (unit_eq (congrArg Prod.fst X.obj.e) (congrArg Prod.snd X.obj.e) X.obj.a.M) ≫
          Prof.pullMap (eqToHom (congrArg Prod.fst X.obj.e)).toFunctor
            (eqToHom (congrArg Prod.snd X.obj.e)).toFunctor
            (𝟙 (Prof.pull (fA X.obj) (fB X.obj) X.obj.a.M))) (𝟙 X.obj.a.M)
        refine (heq_of_eq (congrArg (eqToHom _ ≫ ·) (pullMap_id _ _ _))).trans ?_
        refine (heq_of_eq (Category.comp_id _)).trans ?_
        exact eqToHom_heq_id_dom _ _ _
    · exact Category.id_comp _

end Agr

end Agree

/-- **Agreement with `D3_10_paper`.** Prof× as the full-subcategory-of-pullback is equivalent
to the explicit `ProfXObj` category of `AlgDB.Paper.D3_10_paper`. -/
theorem D3_10b_paper_agrees :
    Nonempty (D3_10b_paper_ProfX.{u} ≌ ProfXObj.{u}) := by
  haveI : Agr.GG.{u}.Faithful := Agr.GG_faithful
  haveI : Agr.GG.{u}.Full := Agr.GG_full
  haveI : Agr.GG.{u}.EssSurj := ⟨fun X => ⟨Agr.toObj X, ⟨Agr.isoX X⟩⟩⟩
  haveI : Agr.GG.{u}.IsEquivalence := { }
  exact ⟨Agr.GG.{u}.asEquivalence.symm⟩

end

end AlgDB.Paper.D3_10b_paper
