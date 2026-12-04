import AlgDB.Defs.Schema
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Algebras, instances and the pullback functor Δ (paper Def 3.3, Def 6.2, Def 7.1)

* `Alg 𝒯` : full subcategory of `𝒯 ⥤ Type u` on finite-product-preserving functors (Def 3.3).
* `Instance S` : full subcategory of `Ŝ ⥤ Type u` on functors `I` with `i_T ⋙ I` finite-product
  preserving (Def 6.2). (Prop 6.6 says this is a category of algebras; we use Def 6.2 directly.)
* `delta F : Instance T ⥤ Instance S` : precomposition with the collage functor `F̃` (Def 7.1).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

variable (𝒯) in
/-- `𝒯`-algebras: finite-product-preserving functors `𝒯 ⥤ Type u` (paper Def 3.3). -/
def IsAlg : ObjectProperty (𝒯 ⥤ Type u) := fun M => PreservesFiniteProducts M

variable (𝒯) in
/-- The category `𝒯-Alg` (paper Def 3.3). -/
abbrev Alg := (IsAlg 𝒯).FullSubcategory

variable (𝒯) in
/-- The Yoneda embedding `y : 𝒯ᵒᵖ → 𝒯-Alg`, `t ↦ 𝒯(t, -)` (paper Example 3.4). -/
def yAlg : 𝒯ᵒᵖ ⥤ Alg 𝒯 :=
  (IsAlg 𝒯).lift coyoneda (fun _ => (inferInstance : PreservesFiniteProducts _))

/-- `PreservesFiniteProducts` is invariant under natural isomorphism. -/
theorem preservesFiniteProducts_of_iso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (e : F ≅ G) [PreservesFiniteProducts F] : PreservesFiniteProducts G :=
  ⟨fun _ => preservesLimitsOfShape_of_natIso e⟩

/-- `I : Ŝ ⥤ Set` is an `S`-instance iff its type side `I_t = I ∘ i_T` preserves finite
products (paper Def 6.2). -/
def IsInstance (S : Schema 𝒯) : ObjectProperty (S.Collage ⥤ Type u) :=
  fun I => PreservesFiniteProducts (S.ιT ⋙ I)

/-- The category `S-Inst` of `S`-instances and transforms (paper Def 6.2). -/
abbrev Instance (S : Schema 𝒯) := (IsInstance S).FullSubcategory

/-- The pullback functor `Δ_F : T-Inst → S-Inst`, `I ↦ I ∘ F̃` (paper Def 7.1). -/
def delta {S T : Schema 𝒯} (F : SchemaMapping S T) : Instance T ⥤ Instance S :=
  (IsInstance S).lift ((IsInstance T).ι ⋙ (Functor.whiskeringLeft _ _ _).obj F.collage)
    (fun I => (I.property : PreservesFiniteProducts (T.ιT ⋙ I.obj)))

/-- Restriction of an instance to its entity side, `I ↦ I ∘ i_S`. -/
def restrictE (S : Schema 𝒯) : Instance S ⥤ (S.E ⥤ Type u) :=
  (IsInstance S).ι ⋙ (Functor.whiskeringLeft _ _ _).obj S.ιE

/-- The underlying type algebra of an instance, `I ↦ I_t = I ∘ i_T` (paper Example 7.2). -/
def restrictT (S : Schema 𝒯) : Instance S ⥤ (𝒯 ⥤ Type u) :=
  (IsInstance S).ι ⋙ (Functor.whiskeringLeft _ _ _).obj S.ιT

namespace Schema

variable (S : Schema 𝒯)

/-- Universal property of the collage, into `Type u`: a functor `Ŝ ⥤ Set` is given by an entity
part `E`, a type part `A`, and an action of observables `o ∈ S_o(c, t)` on rows `x ∈ E(c)`,
natural in `c` (`hE`) and in `t` (`hT`). Used to build concrete instances in `AlgDB/Tests`. -/
def liftCollage (E : S.E ⥤ Type u) (A : 𝒯 ⥤ Type u)
    (act : ∀ (c : S.E) (t : 𝒯), (S.O.obj (op c)).obj t → E.obj c → A.obj t)
    (hE : ∀ {c d : S.E} (f : c ⟶ d) (t : 𝒯) (o : (S.O.obj (op d)).obj t) (x : E.obj c),
      act d t o (E.map f x) = act c t ((S.O.map f.op).app t o) x)
    (hT : ∀ (c : S.E) {t t' : 𝒯} (g : t ⟶ t') (o : (S.O.obj (op c)).obj t) (x : E.obj c),
      act c t' ((S.O.obj (op c)).map g o) x = A.map g (act c t o x)) :
    S.Collage ⥤ Type u where
  obj
    | .ent c => E.obj c
    | .ty t => A.obj t
  map {X Y} f := match X, Y, f with
    | .ent _, .ent _, f => E.map f
    | .ent c, .ty t, o => TypeCat.ofHom (act c t o)
    | .ty _, .ty _, g => A.map g
    | .ty _, .ent _, f => PEmpty.elim f
  map_id := by
    rintro (c | t)
    · exact E.map_id c
    · exact A.map_id t
  map_comp := by
    rintro (a | s) (b | t) (c | t') f g <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    · exact E.map_comp f g
    · change a ⟶ b at f; change (S.O.obj (op b)).obj t' at g
      ext x; exact (hE f t' g x).symm
    · change t ⟶ t' at g; change (S.O.obj (op a)).obj t at f
      ext x; exact hT a g f x
    · exact A.map_comp f g

end Schema

/-- An `S`-instance from entity data, a `𝒯`-algebra `A`, and an attribute action. -/
def Instance.mk' (S : Schema 𝒯) (E : S.E ⥤ Type u) (A : 𝒯 ⥤ Type u) [PreservesFiniteProducts A]
    (act : ∀ (c : S.E) (t : 𝒯), (S.O.obj (op c)).obj t → E.obj c → A.obj t)
    (hE : ∀ {c d : S.E} (f : c ⟶ d) (t : 𝒯) (o : (S.O.obj (op d)).obj t) (x : E.obj c),
      act d t o (E.map f x) = act c t ((S.O.map f.op).app t o) x)
    (hT : ∀ (c : S.E) {t t' : 𝒯} (g : t ⟶ t') (o : (S.O.obj (op c)).obj t) (x : E.obj c),
      act c t' ((S.O.obj (op c)).map g o) x = A.map g (act c t o x)) : Instance S :=
  ⟨S.liftCollage E A act hE hT, (inferInstance : PreservesFiniteProducts A)⟩

end AlgDB
