import AlgDB.Paper.D3_10
import AlgDB.Paper.D3_1s

/-!
# D3.10 (paper version): the category `Prof×`

Paper `ref/paper.txt` line 1830, summary: Prof× is the full subcategory, on the algebraic
profunctors, of the pullback `Prof× → ℙrof₁`, `Prof× → Cat × ATh` taken over
`(L,R) : ℙrof₁ → Cat × Cat`, with L, R the frame functors (Definition 2.8).

Encoding. `Prof1` is the category `ℙrof₁` of profunctors and 2-cells (squares): an object is
`M : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u`, a morphism `M ⟶ N` is `(f : 𝒞 ⥤ 𝒞', g : 𝒟 ⥤ 𝒟')` with a natural
transformation `M ⟶ (f,g)^* N`. `ProfX` is the pullback along `Cat × ATh → Cat × Cat`
(`𝒯 ↦ List 𝒯.Srt`, `h ↦ h.F`), restricted to algebraic profunctors: an object is a triple
`(𝒞, 𝒯, M)` with `M : 𝒞 ⇸ 𝒯` algebraic, a morphism is `f : 𝒞 ⥤ 𝒞'`, `h : 𝒯 ⟶ 𝒯'` in `ATh` and a
square `M ⟶ (f, h.F)^* M'`. Since the pullback of categories is strict, the right frame of the
square is literally `h.F`.
-/

universe u

namespace AlgDB

open CategoryTheory

/-- Reindexing a profunctor along functors `f : 𝒞 ⥤ 𝒞'` and `g : 𝒟 ⥤ 𝒟'`: `(f,g)^* N`. -/
def Prof.pull {𝒞 𝒞' 𝒟 𝒟' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞'] [SmallCategory 𝒟]
    [SmallCategory 𝒟'] (f : 𝒞 ⥤ 𝒞') (g : 𝒟 ⥤ 𝒟') (N : 𝒞'ᵒᵖ ⥤ 𝒟' ⥤ Type u) :
    𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u :=
  f.op ⋙ N ⋙ (Functor.whiskeringLeft 𝒟 𝒟' (Type u)).obj g

/-- `(f,g)^*` on morphisms of profunctors. -/
def Prof.pullMap {𝒞 𝒞' 𝒟 𝒟' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞'] [SmallCategory 𝒟]
    [SmallCategory 𝒟'] (f : 𝒞 ⥤ 𝒞') (g : 𝒟 ⥤ 𝒟') {N N' : 𝒞'ᵒᵖ ⥤ 𝒟' ⥤ Type u} (ψ : N ⟶ N') :
    Prof.pull f g N ⟶ Prof.pull f g N' :=
  Functor.whiskerLeft f.op
    (Functor.whiskerRight ψ ((Functor.whiskeringLeft 𝒟 𝒟' (Type u)).obj g))

/-- `(f,g)^*` is pseudo-functorial: pulling back along `f ⋙ f'`, `g ⋙ g'` is pulling back twice. -/
theorem Prof.pull_comp {𝒞 𝒞' 𝒞'' 𝒟 𝒟' 𝒟'' : Type u} [SmallCategory 𝒞] [SmallCategory 𝒞']
    [SmallCategory 𝒞''] [SmallCategory 𝒟] [SmallCategory 𝒟'] [SmallCategory 𝒟'']
    (f : 𝒞 ⥤ 𝒞') (f' : 𝒞' ⥤ 𝒞'') (g : 𝒟 ⥤ 𝒟') (g' : 𝒟' ⥤ 𝒟'') (P : 𝒞''ᵒᵖ ⥤ 𝒟'' ⥤ Type u) :
    Prof.pull f g (Prof.pull f' g' P) = Prof.pull (f ⋙ f') (g ⋙ g') P := rfl

/-- The category `ℙrof₁` of profunctors and 2-cells (paper Def 2.8, Example 2.12). -/
structure Prof1Obj where
  /-- left frame -/
  C : Type u
  /-- right frame -/
  D : Type u
  [catC : SmallCategory C]
  [catD : SmallCategory D]
  /-- the profunctor `C ⇸ D` -/
  M : Cᵒᵖ ⥤ D ⥤ Type u

attribute [instance] Prof1Obj.catC Prof1Obj.catD

/-- A 2-cell in `ℙrof₁` with frames `f = L φ` and `g = R φ`. -/
structure Prof1Hom (M N : Prof1Obj.{u}) where
  /-- the left frame functor -/
  f : M.C ⥤ N.C
  /-- the right frame functor -/
  g : M.D ⥤ N.D
  /-- the cell `M ⟶ (f,g)^* N` -/
  cell : M.M ⟶ Prof.pull f g N.M

theorem Prof1Hom.ext' {M N : Prof1Obj.{u}} {a b : Prof1Hom M N} (hf : a.f = b.f)
    (hg : a.g = b.g) (hc : HEq a.cell b.cell) : a = b := by
  cases a; cases b; cases hf; cases hg; cases hc; rfl

/-- The category `ℙrof₁`. -/
instance Prof1.category : Category.{u, u + 1} Prof1Obj.{u} where
  Hom := Prof1Hom
  id M := ⟨𝟭 _, 𝟭 _, 𝟙 M.M⟩
  comp φ ψ := ⟨φ.f ⋙ ψ.f, φ.g ⋙ ψ.g,
    φ.cell ≫ Prof.pullMap φ.f φ.g ψ.cell ≫ eqToHom (Prof.pull_comp φ.f ψ.f φ.g ψ.g _)⟩
  id_comp := by intros; apply Prof1Hom.ext' rfl rfl; apply heq_of_eq; ext c d; simp [Prof.pullMap]
  comp_id := by intros; apply Prof1Hom.ext' rfl rfl; apply heq_of_eq; ext c d; simp [Prof.pullMap]
  assoc := by intros; apply Prof1Hom.ext' rfl rfl; apply heq_of_eq; ext c d; simp [Prof.pullMap]

/-- The left frame functor `L : ℙrof₁ → Cat`. -/
def Prof1.L : Prof1Obj.{u} ⥤ Cat.{u, u} where
  obj M := Cat.of M.C
  map φ := φ.f.toCatHom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The right frame functor `R : ℙrof₁ → Cat`. -/
def Prof1.R : Prof1Obj.{u} ⥤ Cat.{u, u} where
  obj M := Cat.of M.D
  map φ := φ.g.toCatHom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The functor `ATh → Cat`, `𝒯 ↦ 𝒯` (the category on `List Srt`). -/
def ATheory.toCat : ATheory.{u} ⥤ Cat.{u, u} where
  obj T := Cat.of (List T.Srt)
  map h := h.F.toCatHom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Objects of `Prof×`: a category `𝒞`, an algebraic theory `𝒯`, and an algebraic profunctor
`M : 𝒞 ⇸ 𝒯`. -/
structure ProfXObj where
  /-- the category `𝒞` -/
  C : Type u
  [catC : SmallCategory C]
  /-- the algebraic theory `𝒯` -/
  T : ATheory.{u}
  /-- the profunctor -/
  M : Cᵒᵖ ⥤ List T.Srt ⥤ Type u
  /-- the profunctor is algebraic (paper Def 3.10) -/
  alg : IsAlgebraicProfunctor M

attribute [instance] ProfXObj.catC

/-- Morphisms of `Prof×`: a functor `𝒞 ⥤ 𝒞'`, a morphism of theories `𝒯 ⟶ 𝒯'` in `ATh`, and a
2-cell `M ⟶ (f, h)^* M'`. -/
structure ProfXHom (M N : ProfXObj.{u}) where
  /-- the functor on categories -/
  f : M.C ⥤ N.C
  /-- the theory morphism -/
  h : M.T ⟶ N.T
  /-- the cell `M ⟶ (f, h.F)^* N` -/
  cell : M.M ⟶ Prof.pull f h.F N.M

theorem ProfXHom.ext' {M N : ProfXObj.{u}} {a b : ProfXHom M N} (hf : a.f = b.f)
    (hg : a.h = b.h) (hc : HEq a.cell b.cell) : a = b := by
  cases a; cases b; cases hf; cases hg; cases hc; rfl

/-- The category `Prof×`. -/
instance ProfX.category : Category.{u, u + 1} ProfXObj.{u} where
  Hom := ProfXHom
  id M := ⟨𝟭 _, 𝟙 _, 𝟙 M.M⟩
  comp φ ψ := ⟨φ.f ⋙ ψ.f, φ.h ≫ ψ.h,
    φ.cell ≫ Prof.pullMap φ.f φ.h.F ψ.cell ≫ eqToHom (Prof.pull_comp φ.f ψ.f φ.h.F ψ.h.F _)⟩
  id_comp := by intros; apply ProfXHom.ext' rfl rfl; apply heq_of_eq; ext c d; simp [Prof.pullMap]
  comp_id := by intros; apply ProfXHom.ext' rfl rfl; apply heq_of_eq; ext c d; simp [Prof.pullMap]
  assoc := by intros; apply ProfXHom.ext' rfl rfl; apply heq_of_eq; ext c d; simp [Prof.pullMap]

/-- The projection `Prof× → ℙrof₁` (first leg of the pullback). -/
def ProfX.toProf1 : ProfXObj.{u} ⥤ Prof1Obj.{u} where
  obj M := ⟨M.C, List M.T.Srt, M.M⟩
  map φ := ⟨φ.f, φ.h.F, φ.cell⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The projection `Prof× → Cat × ATh` (second leg of the pullback). -/
def ProfX.toCatATh : ProfXObj.{u} ⥤ Cat.{u, u} × ATheory.{u} where
  obj M := (Cat.of M.C, M.T)
  map φ := (φ.f.toCatHom, φ.h)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The pullback square commutes: `(L,R) ∘ toProf1 = (id × toCat) ∘ toCatATh`. -/
theorem ProfX.pullback_commutes :
    ProfX.toProf1 ⋙ (Functor.prod' Prof1.L Prof1.R) =
      ProfX.toCatATh ⋙ Functor.prod (𝟭 _) ATheory.toCat := by
  rfl

end AlgDB
