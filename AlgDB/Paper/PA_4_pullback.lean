import AlgDB.Paper.PA_4_paper
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Proposition A.4, the pointwise pullback formula (PA.4 pullback, sibling of `PA_4_paper.lean`)

`ref/paper.txt` lines 6115-6147: "the entity component `(N ▷ P)_e` is computed by a pointwise
pullback, for any objects `s ∈ S_e`, `r ∈ R_e`:
`(N▷P)_e(r,s) → Set^{T_e}(N_e(s,–), P_e(r,–))`, `(N▷P)_e(r,s) → Type-Alg(N_t(s), P_t(r))`, over
`Set^{T_e}(N_e(s,–), Type-Alg(T_o(–), P_t(r))) ≅ Type-Alg((N_e ⊗ T_o)(s), P_t(r))`,
with the right map induced by `P_o` and the bottom map by `N_o`."
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S T : Schema 𝒯}

attribute [local instance] instance_hasColimits

open Bimodule

/-- Functoriality of a presheaf-valued functor on composites, pointwise. -/
theorem A4_mapComp {C : Type u} [Category C] (F : C ⥤ Type u) {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (x : F.obj X) : F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [Functor.map_comp]
  rfl

/-- `Type-Alg(T_o(–), A) : T_e ⥤ Set`, `e ↦ Hom(T_o(e,–), A)` for a type algebra `A`
(covariant in `e`: precompose with `T_o(f)`). -/
def pa4PullbackExp (T : Schema 𝒯) (A : 𝒯 ⥤ Type u) : T.E ⥤ Type u where
  obj e := (T.O.obj (op e) ⟶ A)
  map f := TypeCat.ofHom fun g => T.O.map f.op ≫ g
  map_id e := by
    ext g
    simp
  map_comp f g := by
    ext h
    simp [Functor.map_comp, Category.assoc]

/-- `P_o(r) : P_e(r,–) ⇒ Type-Alg(T_o(–), P_t(r))`, `p ↦ (o ↦ P(r)(attr o)(p))`. -/
def pa4Po (P : Bimodule R T) (r : R.E) :
    (restrictE T).obj (P.M.obj (op (R.ιE.obj r))) ⟶
      pa4PullbackExp T ((restrictT T).obj (P.M.obj (op (R.ιE.obj r)))) where
  app e := TypeCat.ofHom fun p =>
    { app := fun t => TypeCat.ofHom (fun o => (P.M.obj (op (R.ιE.obj r))).obj.map (T.attr o) p),
      naturality := by
        intro t t' g
        ext o
        exact A4_mapComp (P.M.obj (op (R.ιE.obj r))).obj (T.attr o) (T.ιT.map g) p }
  naturality := by
    intro e e' f
    ext p
    refine NatTrans.ext (funext fun t => ?_)
    ext o
    exact (A4_mapComp (P.M.obj (op (R.ιE.obj r))).obj (T.ιE.map f) (T.attr o) p).symm

/-- `N_o(s)` transported along `β : N_t(s) → P_t(r)`:
`Type-Alg(N_t(s), P_t(r)) → Set^{T_e}(N_e(s,–), Type-Alg(T_o(–), P_t(r)))`,
`β ↦ (n ↦ (o ↦ β(N(s)(attr o)(n))))`. -/
def pa4No (N : Bimodule S T) (P : Bimodule R T) (r : R.E) (s : S.E)
    (β : (restrictT T).obj (N.M.obj (op (S.ιE.obj s))) ⟶
      (restrictT T).obj (P.M.obj (op (R.ιE.obj r)))) :
    (restrictE T).obj (N.M.obj (op (S.ιE.obj s))) ⟶
      pa4PullbackExp T ((restrictT T).obj (P.M.obj (op (R.ιE.obj r)))) where
  app e := TypeCat.ofHom fun n =>
    { app := fun t => TypeCat.ofHom (fun o => β.app t ((N.M.obj (op (S.ιE.obj s))).obj.map (T.attr o) n)),
      naturality := by
        intro t t' g
        ext o
        exact (congrArg (β.app t') (A4_mapComp (N.M.obj (op (S.ιE.obj s))).obj
          (T.attr o) (T.ιT.map g) n)).trans (NatTrans.naturality_apply β g _) }
  naturality := by
    intro e e' f
    ext n
    refine NatTrans.ext (funext fun t => ?_)
    ext o
    exact congrArg (β.app t) (A4_mapComp (N.M.obj (op (S.ιE.obj s))).obj
      (T.ιE.map f) (T.attr o) n).symm

/-- Injectivity of the pair of restrictions on instance morphisms (`Instance` morphisms are
natural transformations on the collage, whose components are the entity and type parts). -/
theorem A4_inj {I J : Instance T} (x y : I ⟶ J)
    (hE : (restrictE T).map x = (restrictE T).map y)
    (hT : (restrictT T).map x = (restrictT T).map y) : x = y := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun X => ?_)
  rcases X with e | t
  · exact congrArg (fun F : (restrictE T).obj I ⟶ (restrictE T).obj J => F.app e) hE
  · exact congrArg (fun F : (restrictT T).obj I ⟶ (restrictT T).obj J => F.app t) hT

/-- Build an instance morphism from an entity part and a type part satisfying the attribute
compatibility `h`. -/
noncomputable def A4_homMk {I J : Instance T} (x₂ : (restrictE T).obj I ⟶ (restrictE T).obj J)
    (x₃ : (restrictT T).obj I ⟶ (restrictT T).obj J)
    (h : ∀ (e : T.E) (n : I.obj.obj (Schema.Collage.ent e)) (t : 𝒯) (o : (T.O.obj (op e)).obj t),
      x₃.app t (I.obj.map (T.attr o) n) = J.obj.map (T.attr o) (x₂.app e n)) : I ⟶ J :=
  ObjectProperty.homMk
    { app := fun X => match X with
        | .ent e => x₂.app e
        | .ty t => x₃.app t
      naturality := by
        rintro (a | a) (b | b) f
        · exact x₂.naturality f
        · ext n
          exact h a n b f
        · exact PEmpty.elim f
        · exact x₃.naturality f }

/-- The square commutes on the nose: `restrictE x ≫ P_o = N_o (restrictT x)`. -/
theorem A4_square (N : Bimodule S T) (P : Bimodule R T) (r : R.E) (s : S.E)
    (x : N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r))) :
    (restrictE T).map x ≫ pa4Po P r = pa4No N P r s ((restrictT T).map x) := by
  ext e n
  refine NatTrans.ext (funext fun t => ?_)
  ext o
  exact (NatTrans.naturality_apply x.hom (T.attr o) n).symm

/-- **A.4, pointwise pullback.** For `r ∈ R_e`, `s ∈ S_e`, the entity set
`(N ▷ P)_e(r,s) = ((N ▷ P).M (i_e r)).obj (i_e s)` of the actual `Bimodule.rightClosure`, with
`fst x = x_e` (restriction to entities, `restrictE`) and `snd x = x_t` (`restrictT`; here
`x : N(s) ⟶ P(r)` by the definition of `rightClosureTriple`), is the pullback of
`f ↦ P_o ∘ f` (right) and `β ↦ N_o-transport of β` (bottom). -/
theorem rightClosure_entity_isPullback (N : Bimodule S T) (P : Bimodule R T)
    (r : R.E) (s : S.E) :
    IsPullback
      (TypeCat.ofHom fun x : ((N ▷ P).M.obj (op (R.ιE.obj r))).obj.obj (S.ιE.obj s) =>
        (restrictE T).map (show N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r)) from x))
      (TypeCat.ofHom fun x : ((N ▷ P).M.obj (op (R.ιE.obj r))).obj.obj (S.ιE.obj s) =>
        (restrictT T).map (show N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r)) from x))
      (TypeCat.ofHom fun f : (restrictE T).obj (N.M.obj (op (S.ιE.obj s))) ⟶
          (restrictE T).obj (P.M.obj (op (R.ιE.obj r))) => f ≫ pa4Po P r)
      (TypeCat.ofHom (pa4No N P r s)) := by
  rw [CategoryTheory.Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext x e n
    exact congrArg (fun F => (F.app e) n) (A4_square N P r s x)
  · rintro x y ⟨hx, hy⟩
    exact A4_inj x y hx hy
  · intro x₂ x₃ hx
    have hx' : x₂ ≫ pa4Po P r = pa4No N P r s x₃ := hx
    have h : ∀ (e : T.E) (n : (N.M.obj (op (S.ιE.obj s))).obj.obj (Schema.Collage.ent e))
        (t : 𝒯) (o : (T.O.obj (op e)).obj t),
        x₃.app t ((N.M.obj (op (S.ιE.obj s))).obj.map (T.attr o) n) =
          (P.M.obj (op (R.ιE.obj r))).obj.map (T.attr o) (x₂.app e n) := by
      intro e n t o
      have h1 : ((x₂ ≫ pa4Po P r).app e n).app t o =
          ((pa4No N P r s x₃).app e n).app t o := by
        rw [hx']
      exact h1.symm
    refine ⟨A4_homMk x₂ x₃ h, ?_, ?_⟩
    · refine NatTrans.ext (funext fun e => ?_)
      ext n
      rfl
    · refine NatTrans.ext (funext fun t => ?_)
      ext n
      rfl

/-- Naturality of the square in `r ∈ R_e` and `s ∈ S_e`: the two projections commute with the
functorial action of `N ▷ P` (restriction along `f : r ⟶ r'` resp. `g : s ⟶ s'`). -/
theorem rightClosure_entity_isPullback_natural (N : Bimodule S T) (P : Bimodule R T) :
    (∀ (r r' : R.E) (f : r ⟶ r') (s : S.E)
      (x : ((N ▷ P).M.obj (op (R.ιE.obj r'))).obj.obj (S.ιE.obj s)),
      (restrictE T).map (show N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r)) from
          ((N ▷ P).M.map (R.ιE.map f).op).hom.app (S.ιE.obj s) x) =
        (restrictE T).map (show N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r')) from x) ≫
          (restrictE T).map (P.M.map (R.ιE.map f).op) ∧
      (restrictT T).map (show N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r)) from
          ((N ▷ P).M.map (R.ιE.map f).op).hom.app (S.ιE.obj s) x) =
        (restrictT T).map (show N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r')) from x) ≫
          (restrictT T).map (P.M.map (R.ιE.map f).op)) ∧
    (∀ (r : R.E) (s s' : S.E) (g : s ⟶ s')
      (x : ((N ▷ P).M.obj (op (R.ιE.obj r))).obj.obj (S.ιE.obj s)),
      (restrictE T).map (show N.M.obj (op (S.ιE.obj s')) ⟶ P.M.obj (op (R.ιE.obj r)) from
          ((N ▷ P).M.obj (op (R.ιE.obj r))).obj.map (S.ιE.map g) x) =
        (restrictE T).map (N.M.map (S.ιE.map g).op) ≫
          (restrictE T).map (show N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r)) from x) ∧
      (restrictT T).map (show N.M.obj (op (S.ιE.obj s')) ⟶ P.M.obj (op (R.ιE.obj r)) from
          ((N ▷ P).M.obj (op (R.ιE.obj r))).obj.map (S.ιE.map g) x) =
        (restrictT T).map (N.M.map (S.ιE.map g).op) ≫
          (restrictT T).map (show N.M.obj (op (S.ιE.obj s)) ⟶ P.M.obj (op (R.ιE.obj r)) from x)) := by
  refine ⟨fun r r' f s x => ⟨?_, ?_⟩, fun r s s' g x => ⟨?_, ?_⟩⟩
  · show (restrictE T).map (x ≫ P.M.map (R.ιE.map f).op) =
      (restrictE T).map x ≫ (restrictE T).map (P.M.map (R.ιE.map f).op)
    exact Functor.map_comp _ _ _
  · show (restrictT T).map (x ≫ P.M.map (R.ιE.map f).op) =
      (restrictT T).map x ≫ (restrictT T).map (P.M.map (R.ιE.map f).op)
    exact Functor.map_comp _ _ _
  · show (restrictE T).map (N.M.map (S.ιE.map g).op ≫ x) =
      (restrictE T).map (N.M.map (S.ιE.map g).op) ≫ (restrictE T).map x
    exact Functor.map_comp _ _ _
  · show (restrictT T).map (N.M.map (S.ιE.map g).op ≫ x) =
      (restrictT T).map (N.M.map (S.ιE.map g).op) ≫ (restrictT T).map x
    exact Functor.map_comp _ _ _

end AlgDB
