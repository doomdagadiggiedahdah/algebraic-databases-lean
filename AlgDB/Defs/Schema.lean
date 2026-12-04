import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Types.Basic

/-!
# Schemas, collages and schema mappings (paper §3, §5)

* **Algebraic theory (Def 3.1).** We model `Type` (written `𝒯`) as a small category; the
  statements in `AlgDB/Statements.lean` additionally assume `[HasFiniteProducts 𝒯]`.
  DEVIATION: the paper asks for a *strict* cartesian monoidal category whose object monoid is
  free on a set of base sorts. That extra structure is dropped: no definition or statement in
  the pilot depends on it (algebras are defined by `PreservesFiniteProducts`, which does not
  depend on a choice of products).
* **Schema (Def 5.2).** An entity category `S.E` and an algebraic profunctor
  `S.O : S.Eᵒᵖ ⥤ 𝒯 ⥤ Type u`, i.e. each `S.O(c, -)` preserves finite products (Lemma 3.9, first
  bullet).
* **Collage (Remark 5.3, Example 2.19).** Mathlib has no collage of a profunctor (`Join` is the
  collage of the terminal profunctor only), so we define it: objects `ent c` and `ty t`,
  homs `ent a ⟶ ent b := a ⟶ b`, `ty s ⟶ ty t := s ⟶ t`, `ent a ⟶ ty t := S.O(a, t)`,
  and no homs `ty _ ⟶ ent _`.
* **Schema mapping (Def 5.10).** A functor `F.E : S.E ⥤ T.E` and a 2-cell
  `F.O : S.O ⟶ F.E.op ⋙ T.O`. Its collage functor `F.collage` (Remark 5.12) is the identity on
  the type side *definitionally*.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable (𝒯 : Type u) [SmallCategory 𝒯]

/-- A database schema over the typeside `𝒯` (paper Def 5.2). -/
structure Schema where
  /-- entity category `S_e` -/
  E : Type u
  [cat : SmallCategory E]
  /-- observables profunctor `S_o : S_e ⇸ 𝒯`, as a functor `S_eᵒᵖ ⥤ [𝒯, Set]` -/
  O : Eᵒᵖ ⥤ 𝒯 ⥤ Type u
  /-- `S_o` is algebraic: each `S_o(c, -)` is a `𝒯`-algebra (Def 3.10 / Lemma 3.9) -/
  alg : ∀ c, PreservesFiniteProducts (O.obj c)

attribute [instance] Schema.cat

variable {𝒯}

namespace Schema

variable (S : Schema 𝒯)

/-- Objects of the collage `Ŝ`. -/
inductive Collage : Type u
  | ent (c : S.E)
  | ty (t : 𝒯)

namespace Collage

variable {S}

/-- Homs of the collage. -/
def Hom : S.Collage → S.Collage → Type u
  | ent a, ent b => a ⟶ b
  | ty s, ty t => s ⟶ t
  | ent a, ty t => (S.O.obj (op a)).obj t
  | ty _, ent _ => PEmpty

/-- Identities of the collage. -/
def id : (X : S.Collage) → Hom X X
  | ent a => 𝟙 a
  | ty t => 𝟙 t

/-- Composition in the collage, using the two actions of the profunctor. -/
def comp : {X Y Z : S.Collage} → Hom X Y → Hom Y Z → Hom X Z
  | ent _, ent _, ent _, f, g => f ≫ g
  | ent _, ent _, ty t, f, o => (S.O.map f.op).app t o
  | ent a, ty _, ty _, o, h => (S.O.obj (op a)).map h o
  | ty _, ty _, ty _, f, g => f ≫ g
  | ty _, ent _, _, f, _ => PEmpty.elim f
  | _, ty _, ent _, _, g => PEmpty.elim g

instance category : SmallCategory S.Collage where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    rintro (a | s) (b | t) f
    · exact Category.id_comp (obj := S.E) f
    · change (S.O.obj (op a)).obj t at f
      show (S.O.map (𝟙 a).op).app t f = f
      rw [op_id, CategoryTheory.Functor.map_id]; rfl
    · exact PEmpty.elim f
    · exact Category.id_comp (obj := 𝒯) f
  comp_id := by
    rintro (a | s) (b | t) f
    · exact Category.comp_id (obj := S.E) f
    · change (S.O.obj (op a)).obj t at f
      show (S.O.obj (op a)).map (𝟙 t) f = f
      rw [CategoryTheory.Functor.map_id]; rfl
    · exact PEmpty.elim f
    · exact Category.comp_id (obj := 𝒯) f
  assoc := by
    rintro (a | s) (b | t) (c | t') (d | t'') f g h <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
    · exact Category.assoc (obj := S.E) f g h
    · change a ⟶ b at f; change b ⟶ c at g; change (S.O.obj (op c)).obj t'' at h
      show (S.O.map (f ≫ g).op).app t'' h = (S.O.map f.op).app t'' ((S.O.map g.op).app t'' h)
      rw [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app]; rfl
    · change a ⟶ b at f; change t' ⟶ t'' at h; change (S.O.obj (op b)).obj t' at g
      show (S.O.obj (op a)).map h ((S.O.map f.op).app t' g) =
        (S.O.map f.op).app t'' ((S.O.obj (op b)).map h g)
      exact (NatTrans.naturality_apply (S.O.map f.op) h g).symm
    · change t ⟶ t' at g; change t' ⟶ t'' at h; change (S.O.obj (op a)).obj t at f
      show (S.O.obj (op a)).map h ((S.O.obj (op a)).map g f) = (S.O.obj (op a)).map (g ≫ h) f
      rw [CategoryTheory.Functor.map_comp]; rfl
    · exact Category.assoc (obj := 𝒯) f g h

end Collage

/-- Inclusion `i_S : S_e → Ŝ` of the entity side. -/
def ιE : S.E ⥤ S.Collage where
  obj := .ent
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inclusion `i_T : 𝒯 → Ŝ` of the type side. -/
def ιT : 𝒯 ⥤ S.Collage where
  obj := .ty
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An attribute/observable `o ∈ S_o(c, t)` as an arrow `ent c ⟶ ty t` of the collage. -/
def attr {c : S.E} {t : 𝒯} (o : (S.O.obj (op c)).obj t) :
    (Collage.ent c : S.Collage) ⟶ Collage.ty t := o

end Schema

/-- A schema mapping `F : S → T` (paper Def 5.10): a functor on entities and a 2-cell of
profunctors `F_o : S_o ⇒ T_o ∘ F_e`. -/
structure SchemaMapping (S T : Schema 𝒯) where
  /-- `F_e : S_e → T_e` -/
  E : S.E ⥤ T.E
  /-- `F_o : S_o ⇒ T_o ∘ (F_e)ᵒᵖ` -/
  O : S.O ⟶ E.op ⋙ T.O

namespace SchemaMapping

variable {S T : Schema 𝒯} (F : SchemaMapping S T)

/-- The induced functor `F̃ : Ŝ → T̂` on collages (Remark 5.12); identity on the type side. -/
def collage : S.Collage ⥤ T.Collage where
  obj
    | .ent c => .ent (F.E.obj c)
    | .ty t => .ty t
  map {X Y} f := match X, Y, f with
    | .ent _, .ent _, f => F.E.map f
    | .ent a, .ty t, o => (F.O.app (op a)).app t o
    | .ty _, .ty _, f => f
    | .ty _, .ent _, f => PEmpty.elim f
  map_id := by
    rintro (a | t)
    · exact F.E.map_id a
    · rfl
  map_comp := by
    rintro (a | s) (b | t) (c | t') f g <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    · exact F.E.map_comp f g
    · change a ⟶ b at f; change (S.O.obj (op b)).obj t' at g
      exact types_congr_hom (congr_app (F.O.naturality f.op) t') g
    · change t ⟶ t' at g; change (S.O.obj (op a)).obj t at f
      exact NatTrans.naturality_apply (F.O.app (op a)) g f
    · rfl

/-- `F̃ ∘ i_T = i_T` (paper (24), right square); holds definitionally. -/
def collageιT : S.ιT ⋙ F.collage ≅ T.ιT := Iso.refl _

/-- `F̃ ∘ i_S = i_T ∘ F_e` (paper (24), middle square); holds definitionally. -/
def collageιE : S.ιE ⋙ F.collage ≅ F.E ⋙ T.ιE := Iso.refl _

end SchemaMapping

end AlgDB
