import AlgDB.Defs.Instance

/-!
# Proposition/§6.19: decomposing instances (S6.19a)

Paper, Section 6.19, l.3224-3248 (paraphrased; `ref/paper.txt`). An instance I on a schema S is equivalently a
triple (I_e, I_t, I_o): I_e : {∗} ⇸ S_e is a profunctor (the entity side), I_t : {∗} ⇸ Type is an algebraic
profunctor (the type side), and I_o : I_e ⊗ S_o → I_t is a profunctor morphism (the values assignment).
Equivalently, I_e is a copresheaf on S_e, I_t is a Type-algebra, and I_o is a morphism of Type-algebras
∫^{s∈S_e} I_e(s)·S_o(s) → I_t. Likewise, a transform I → J is equivalently a pair (α_e, α_t) of entity and
type components, compatible with the values assignments.

Elementary form (S6.19a): `I_o` is a family `I_e(c) × S_o(c, t) → I_t(t)`, here
curried as `act c t o x`, natural in `c` (`hE`) and `t` (`hT`).

Faithful form: an **equivalence of categories** `Instance S ≌ InstTriple S`, together with
the compatibility that it restricts to `I ↦ I ∘ ιE` and `I ↦ I ∘ ιT` on the two sides.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- A triple `(I_e, I_t, I_o)` (paper 6.19). -/
structure InstTriple (S : Schema 𝒯) where
  /-- entity side `I_e : S_e ⥤ Set` -/
  E : S.E ⥤ Type u
  /-- type side `I_t`, a `𝒯`-algebra -/
  A : 𝒯 ⥤ Type u
  [alg : PreservesFiniteProducts A]
  /-- values assignment `I_o` -/
  act : ∀ (c : S.E) (t : 𝒯), (S.O.obj (op c)).obj t → E.obj c → A.obj t
  hE : ∀ {c d : S.E} (f : c ⟶ d) (t : 𝒯) (o : (S.O.obj (op d)).obj t) (x : E.obj c),
    act d t o (E.map f x) = act c t ((S.O.map f.op).app t o) x
  hT : ∀ (c : S.E) {t t' : 𝒯} (g : t ⟶ t') (o : (S.O.obj (op c)).obj t) (x : E.obj c),
    act c t' ((S.O.obj (op c)).map g o) x = A.map g (act c t o x)

namespace InstTriple

variable {S : Schema 𝒯}

/-- A transform of triples: `(α_e, α_t)` compatible with the values assignments. -/
@[ext]
structure Hom (X Y : InstTriple S) where
  αE : X.E ⟶ Y.E
  αT : X.A ⟶ Y.A
  comm : ∀ (c : S.E) (t : 𝒯) (o : (S.O.obj (op c)).obj t) (x : X.E.obj c),
    αT.app t (X.act c t o x) = Y.act c t o (αE.app c x)

instance : Category (InstTriple S) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, fun _ _ _ _ => rfl⟩
  comp f g := ⟨f.αE ≫ g.αE, f.αT ≫ g.αT, fun c t o x => by
    simp only [NatTrans.comp_app, types_comp_apply]
    rw [f.comm, g.comm]⟩
  id_comp _ := by ext <;> simp
  comp_id _ := by ext <;> simp
  assoc _ _ _ := by ext <;> simp

/-- Entity-side projection. -/
def projE : InstTriple S ⥤ (S.E ⥤ Type u) where
  obj X := X.E
  map f := f.αE

/-- Type-side projection. -/
def projT : InstTriple S ⥤ (𝒯 ⥤ Type u) where
  obj X := X.A
  map f := f.αT

end InstTriple

namespace InstTriple

variable {S : Schema 𝒯}

/-- Decompose an instance into a triple. -/
def ofInstance : Instance S ⥤ InstTriple S where
  obj I :=
    { E := S.ιE ⋙ I.obj
      A := S.ιT ⋙ I.obj
      alg := I.property
      act := fun c t o x => I.obj.map (S.attr o) x
      hE := fun {c d} f t o x => by
        have := congrArg (fun g => g x) (I.obj.map_comp (S.ιE.map f) (S.attr o))
        exact this.symm
      hT := fun c {t t'} g o x => by
        have := congrArg (fun k => k x) (I.obj.map_comp (S.attr o) (S.ιT.map g))
        exact this }
  map {I J} φ :=
    { αE := Functor.whiskerLeft S.ιE φ.hom
      αT := Functor.whiskerLeft S.ιT φ.hom
      comm := fun c t o x => by
        exact congrArg (fun k => k x) (φ.hom.naturality (S.attr o)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reassemble a triple into an instance. -/
def toInstance : InstTriple S ⥤ Instance S where
  obj X :=
    haveI := X.alg
    Instance.mk' S X.E X.A X.act X.hE X.hT
  map {X Y} f := ObjectProperty.homMk
    { app := fun
        | .ent c => f.αE.app c
        | .ty t => f.αT.app t
      naturality := by
        rintro (a | s) (b | t) g
        · exact f.αE.naturality g
        · ext x; exact f.comm a t g x
        · exact PEmpty.elim g
        · exact f.αT.naturality g }
  map_id _ := by
    apply (IsInstance S).ι.map_injective
    ext (a | s) <;> rfl
  map_comp _ _ := by
    apply (IsInstance S).ι.map_injective
    ext (a | s) <;> rfl

end InstTriple

/-- **§6.19 (S6.19a).** Instances are equivalent, as a category, to triples `(I_e, I_t, I_o)`,
compatibly with the entity-side and type-side restrictions. -/
theorem instance_equiv_triple (S : Schema 𝒯) :
    ∃ e : Instance S ≌ InstTriple S,
      Nonempty (e.functor ⋙ InstTriple.projE ≅ restrictE S) ∧
      Nonempty (e.functor ⋙ InstTriple.projT ≅ restrictT S) := by
  haveI : (InstTriple.ofInstance (S := S)).Faithful :=
    ⟨fun {I J} f g h => by
      apply (IsInstance S).ι.map_injective
      ext (a | s) x
      · have := congrArg (fun k => k.αE.app a) h
        exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x
      · have := congrArg (fun k => k.αT.app s) h
        exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x⟩
  haveI : (InstTriple.ofInstance (S := S)).Full :=
    ⟨fun {I J} ψ => ⟨ObjectProperty.homMk
      { app := fun
          | .ent c => ψ.αE.app c
          | .ty t => ψ.αT.app t
        naturality := by
          rintro (a | s) (b | t) g
          · exact ψ.αE.naturality g
          · ext x; exact ψ.comm a t g x
          · exact PEmpty.elim g
          · exact ψ.αT.naturality g }, rfl⟩⟩
  haveI : (InstTriple.ofInstance (S := S)).EssSurj :=
    ⟨fun X => ⟨InstTriple.toInstance.obj X, ⟨Iso.refl _⟩⟩⟩
  haveI : (InstTriple.ofInstance (S := S)).IsEquivalence := ⟨‹_›, ‹_›, ‹_›⟩
  exact ⟨(InstTriple.ofInstance (S := S)).asEquivalence, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

end AlgDB
