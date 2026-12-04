import AlgDB.Defs.Instance
import AlgDB.Tests.Typeside

/-!
# Builders for the paper's concrete schemas over the semantic typeside `Ty`

A schema presentation (paper Def 5.5) has entities, foreign keys with path equations, attributes,
and observable equations. We take the entity category `C` as given (written out by hand in the
examples), and encode the attribute part *semantically*:

* `Raw c`: a value for every attribute at the end of every path out of `c`;
* `V c ⊆ Raw c`: those satisfying the observable equations, imposed at every entity reachable
  from `c` (the paper's equations are universally quantified over rows, `e : Emp ⊢ ...`);
* `S_o(c, -) := Ty(V c, -)`, i.e. `ι ⋙ coyoneda (V c)`: observables are *all* functions of the
  observations. DEVIATION: the paper's `S_o(c, -)` is the free algebra of *terms*
  `κ[attributes]/(equations)`; ours is its semantic (set-function) counterpart. Both preserve
  finite products; ours has more observables.
-/

namespace AlgDB.Tests

open CategoryTheory Limits Opposite

/-- Attribute part of a schema presentation over the entity category `C`. -/
structure Pres (C : Type) [SmallCategory C] where
  /-- attributes of each entity -/
  Att : C → Type
  /-- sort of each attribute -/
  srt : ∀ {c}, Att c → Code
  /-- observable equations, as a predicate on observations from an entity -/
  Q : ∀ c, (∀ (d : C) (_ : c ⟶ d) (a : Att d), (srt a).denote) → Prop

namespace Pres

variable {C : Type} [SmallCategory C] (P : Pres C)

/-- Raw observations from `c`. -/
def Raw (c : C) : Type := ∀ (d : C) (_ : c ⟶ d) (a : P.Att d), (P.srt a).denote

/-- Move observations along a foreign-key path. -/
def shift {c c' : C} (f : c ⟶ c') (w : P.Raw c) : P.Raw c' := fun d p a => w d (f ≫ p) a

theorem shift_shift {c c' c'' : C} (f : c ⟶ c') (g : c' ⟶ c'') (w : P.Raw c) :
    P.shift g (P.shift f w) = P.shift (f ≫ g) w := by
  funext d p a; simp only [shift, Category.assoc]

theorem shift_id {c : C} (w : P.Raw c) : P.shift (𝟙 c) w = w := by
  funext d p a; simp only [shift, Category.id_comp]

/-- Observations satisfying the equations everywhere downstream. -/
def V : C ⥤ Type where
  obj c := {w : P.Raw c // ∀ d (p : c ⟶ d), P.Q d (P.shift p w)}
  map f := TypeCat.ofHom fun w => ⟨P.shift f w.1, fun d p => by
    rw [shift_shift]; exact w.2 d (f ≫ p)⟩
  map_id c := by ext w; exact P.shift_id w.1
  map_comp f g := by ext w; exact (P.shift_shift f g w.1).symm

/-- The schema: `S_o(c, -) = Ty(V c, -)`. -/
def schema : Schema Ty where
  E := C
  O := P.V.op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj ι
  alg _ := inferInstanceAs (PreservesFiniteProducts (ι ⋙ coyoneda.obj _))

/-- The observable "attribute `a` at the end of path `p`", i.e. `x.p.a`. -/
def obs {c d : C} (p : c ⟶ d) (a : P.Att d) : (P.schema.O.obj (op c)).obj (P.srt a) :=
  TypeCat.ofHom fun w => w.1 d p a

/-- Observations of a row `x ∈ E c`, given attribute values depending on a parameter `ξ : X`
(the type algebra will be `Ty(X, -)`: `X` is the space of values of the labelled nulls). -/
def rowObs (E : C ⥤ Type) {X : Type}
    (val : ∀ d (a : P.Att d), E.obj d → X → (P.srt a).denote)
    (hQ : ∀ c (x : E.obj c) (ξ : X), P.Q c (fun d p a => val d a (E.map p x) ξ))
    (c : C) (x : E.obj c) : X → P.V.obj c := fun ξ =>
  ⟨fun d p a => val d a (E.map p x) ξ, fun d p => by
    have e : (fun d' (q : d ⟶ d') a => val d' a (E.map (p ≫ q) x) ξ) =
        fun d' q a => val d' a (E.map q (E.map p x)) ξ := by
      funext d' q a; rw [Functor.map_comp, types_comp_apply]
    show P.Q d (fun d' q a => val d' a (E.map (p ≫ q) x) ξ)
    rw [e]; exact hQ d (E.map p x) ξ⟩

theorem rowObs_map (E : C ⥤ Type) {X : Type}
    (val : ∀ d (a : P.Att d), E.obj d → X → (P.srt a).denote)
    (hQ : ∀ c (x : E.obj c) (ξ : X), P.Q c (fun d p a => val d a (E.map p x) ξ))
    {c d : C} (f : c ⟶ d) (x : E.obj c) :
    TypeCat.ofHom (P.rowObs E val hQ d (E.map f x)) =
      TypeCat.ofHom (P.rowObs E val hQ c x) ≫ P.V.map f := by
  ext ξ; refine Subtype.ext ?_; funext d' q a
  show val d' a (E.map q (E.map f x)) ξ = val d' a (E.map (f ≫ q) x) ξ
  rw [Functor.map_comp, types_comp_apply]

/-- An instance from entity sets `E`, a null-space `X` (type algebra `Ty(X, -)`), and attribute
values satisfying the equations. -/
def inst (E : C ⥤ Type) (X : Type)
    (val : ∀ d (a : P.Att d), E.obj d → X → (P.srt a).denote)
    (hQ : ∀ c (x : E.obj c) (ξ : X), P.Q c (fun d p a => val d a (E.map p x) ξ)) :
    Instance P.schema :=
  Instance.mk' P.schema E (ι ⋙ coyoneda.obj (op X))
    (fun c _ o x => TypeCat.ofHom (P.rowObs E val hQ c x) ≫ o)
    (fun {c d} f _ o x =>
      (congrArg (· ≫ o) (P.rowObs_map E val hQ (c := c) (d := d) f x)).trans
        (Category.assoc _ _ _))
    (fun _ {_ _} _ _ _ => (Category.assoc _ _ _).symm)

/-- A schema mapping between presented schemas from a functor on entities and a natural map of
observation spaces backwards (`F_o` precomposes observables with `ρ`). -/
def map {D : Type} [SmallCategory D] (P' : Pres D) (φ : C ⥤ D) (ρ : φ ⋙ P'.V ⟶ P.V) :
    SchemaMapping P.schema P'.schema where
  E := φ
  O := Functor.whiskerRight (NatTrans.op ρ) (coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj ι)

end Pres

/-- Entity category extended by one new entity with foreign keys `i : ι` to `gens i`
(the shape of Example 5.13's `QR`). -/
inductive Ext (C : Type) (K : Type) (gens : K → C)
  | old (c : C)
  | new

namespace Ext

variable {C K : Type} [SmallCategory C] {gens : K → C}

/-- Homs: old ones, the identity of `new`, and `new ⟶ c` = a generator followed by an old path. -/
def Hom : Ext C K gens → Ext C K gens → Type
  | old a, old b => a ⟶ b
  | new, new => PUnit
  | new, old b => Σ i : K, (gens i ⟶ b)
  | old _, new => PEmpty

/-- Composition. -/
def comp : {X Y Z : Ext C K gens} → Hom X Y → Hom Y Z → Hom X Z
  | old _, old _, old _, f, g => f ≫ g
  | new, new, _, _, g => g
  | new, old _, old _, ⟨i, p⟩, g => ⟨i, p ≫ g⟩
  | old _, new, _, f, _ => PEmpty.elim f
  | new, old _, new, _, g => PEmpty.elim g

instance : SmallCategory (Ext C K gens) where
  Hom := Hom
  id | old a => (𝟙 a : a ⟶ a) | new => PUnit.unit
  comp := comp
  id_comp := by
    rintro (a | _) (b | _) f
    · exact Category.id_comp (obj := C) f
    · exact PEmpty.elim f
    · rfl
    · rfl
  comp_id := by
    rintro (a | _) (b | _) f
    · exact Category.comp_id (obj := C) f
    · exact PEmpty.elim f
    · rcases f with ⟨i, p⟩; exact congrArg (Sigma.mk i) (Category.comp_id p)
    · rfl
  assoc := by
    rintro (a | _) (b | _) (c | _) (d | _) f g h <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h | rfl
    · exact Category.assoc (obj := C) f g h
    · rcases f with ⟨i, p⟩; exact congrArg (Sigma.mk i) (Category.assoc p g h)

/-- The inclusion of the old entities. -/
def incl : C ⥤ Ext C K gens where
  obj := old
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The new foreign key `i : new ⟶ gens i`. -/
def fk (i : K) : (new : Ext C K gens) ⟶ old (gens i) :=
  show Σ j : K, (gens j ⟶ gens i) from ⟨i, 𝟙 _⟩

end Ext

end AlgDB.Tests
