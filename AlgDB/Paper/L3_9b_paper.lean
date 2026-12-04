import AlgDB.Paper.L3_9b

/-!
# L3.9b (paper-faithful): Lemma 3.9 for an arbitrary profunctor

Paper `ref/paper.txt` lines 1806-1818 (Lemma 3.9): "Let 𝒯 be an algebraic theory and M : 𝒞 ⇸ 𝒯 a
profunctor. The following are equivalent: • for each c ∈ 𝒞, the functor M(c, –) : 𝒯 → Set preserves
finite products, ... • the inclusion i_𝒯 : 𝒯 → M̃ into the collage of M preserves finite products."

The locked `lemma_3_9b` is stated for a `Schema`, whose field `alg` is exactly the left-hand side,
so the iff is vacuous there. Here `M` is an arbitrary profunctor `Cᵒᵖ ⥤ 𝒯 ⥤ Type u` over an
arbitrary small category `C` and `𝒯`, and the collage `PCollage M` is built from `M` alone.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {C 𝒯 : Type u} [SmallCategory C] [SmallCategory 𝒯]

/-- Objects of the collage `M̃` of a bare profunctor `M : C ⇸ 𝒯`. -/
inductive PCollage (M : Cᵒᵖ ⥤ 𝒯 ⥤ Type u) : Type u
  | ent (c : C)
  | ty (t : 𝒯)

namespace PCollage

variable {M : Cᵒᵖ ⥤ 𝒯 ⥤ Type u}

/-- Homs of the collage. -/
def Hom : PCollage M → PCollage M → Type u
  | ent a, ent b => a ⟶ b
  | ty s, ty t => s ⟶ t
  | ent a, ty t => (M.obj (op a)).obj t
  | ty _, ent _ => PEmpty

/-- Identities of the collage. -/
def id : (X : PCollage M) → Hom X X
  | ent a => 𝟙 a
  | ty t => 𝟙 t

/-- Composition in the collage, using the two actions of the profunctor. -/
def comp : {X Y Z : PCollage M} → Hom X Y → Hom Y Z → Hom X Z
  | ent _, ent _, ent _, f, g => f ≫ g
  | ent _, ent _, ty t, f, o => (M.map f.op).app t o
  | ent a, ty _, ty _, o, h => (M.obj (op a)).map h o
  | ty _, ty _, ty _, f, g => f ≫ g
  | ty _, ent _, _, f, _ => PEmpty.elim f
  | _, ty _, ent _, _, g => PEmpty.elim g

instance category : SmallCategory (PCollage M) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    rintro (a | s) (b | t) f
    · exact Category.id_comp (obj := C) f
    · change (M.obj (op a)).obj t at f
      show (M.map (𝟙 a).op).app t f = f
      rw [op_id, CategoryTheory.Functor.map_id]; rfl
    · exact PEmpty.elim f
    · exact Category.id_comp (obj := 𝒯) f
  comp_id := by
    rintro (a | s) (b | t) f
    · exact Category.comp_id (obj := C) f
    · change (M.obj (op a)).obj t at f
      show (M.obj (op a)).map (𝟙 t) f = f
      rw [CategoryTheory.Functor.map_id]; rfl
    · exact PEmpty.elim f
    · exact Category.comp_id (obj := 𝒯) f
  assoc := by
    rintro (a | s) (b | t) (c | t') (d | t'') f g h <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
    · exact Category.assoc (obj := C) f g h
    · change a ⟶ b at f; change b ⟶ c at g; change (M.obj (op c)).obj t'' at h
      show (M.map (f ≫ g).op).app t'' h = (M.map f.op).app t'' ((M.map g.op).app t'' h)
      rw [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app]; rfl
    · change a ⟶ b at f; change t' ⟶ t'' at h; change (M.obj (op b)).obj t' at g
      show (M.obj (op a)).map h ((M.map f.op).app t' g) =
        (M.map f.op).app t'' ((M.obj (op b)).map h g)
      exact (NatTrans.naturality_apply (M.map f.op) h g).symm
    · change t ⟶ t' at g; change t' ⟶ t'' at h; change (M.obj (op a)).obj t at f
      show (M.obj (op a)).map h ((M.obj (op a)).map g f) = (M.obj (op a)).map (g ≫ h) f
      rw [CategoryTheory.Functor.map_comp]; rfl
    · exact Category.assoc (obj := 𝒯) f g h


/-- Inclusion `i_𝒯 : 𝒯 → M̃`. -/
def ιT : 𝒯 ⥤ PCollage M where
  obj := .ty
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

end PCollage

open PCollage in
/-- **Lemma 3.9 (last bullet), over arbitrary `M`.** For any profunctor `M : C ⇸ 𝒯`, every
`M(c, –)` preserves finite products iff `i_𝒯 : 𝒯 → M̃` does. Non-vacuous: no algebraicity of `M`
is assumed. -/
theorem lemma_3_9b_paper (M : Cᵒᵖ ⥤ 𝒯 ⥤ Type u) :
    (∀ c : Cᵒᵖ, PreservesFiniteProducts (M.obj c)) ↔ PreservesFiniteProducts (PCollage.ιT (M := M)) := by
  constructor
  · intro h
    refine ⟨fun n => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
    refine IsLimit.ofExistsUnique fun s => ?_
    obtain ⟨pt, π⟩ := s
    cases pt with
    | ent a =>
      haveI := h (op a)
      have hl : IsLimit ((M.obj (op a)).mapCone c) :=
        isLimitOfPreserves (M.obj (op a)) hc
      let cn : Cone (K ⋙ M.obj (op a)) :=
        { pt := PUnit.{u+1}
          π := { app := fun j => TypeCat.ofHom fun _ => (π.app j : (M.obj (op a)).obj (K.obj j))
                 naturality := by
                   rintro ⟨j⟩ ⟨j'⟩ ⟨⟨rfl⟩⟩
                   ext
                   simp } }
      refine ⟨(hl.lift cn).hom PUnit.unit, fun j => ?_, fun y hy => ?_⟩
      · exact congrArg (fun f => f.hom PUnit.unit) (hl.fac cn j)
      · have := hl.uniq cn (TypeCat.ofHom fun _ => y) (fun j => by
          ext
          exact hy j)
        exact congrArg (fun f => f.hom PUnit.unit) this
    | ty t =>
      let cn : Cone K :=
        { pt := t
          π := { app := fun j => π.app j
                 naturality := by
                   rintro ⟨j⟩ ⟨j'⟩ ⟨⟨rfl⟩⟩
                   refine (Category.id_comp (obj := 𝒯) _).trans ?_
                   exact (Category.comp_id (obj := 𝒯) _).symm.trans (congrArg _ (K.map_id _).symm) } }
      refine ⟨hc.lift cn, fun j => hc.fac cn j, fun y hy => hc.uniq cn y hy⟩
  · intro h c
    haveI : PreservesFiniteProducts ((PCollage.ιT (M := M)) ⋙ coyoneda.obj (op (PCollage.ent (M := M) c.unop))) :=
      inferInstance
    exact preservesFiniteProducts_of_iso
      (F := (PCollage.ιT (M := M)) ⋙ coyoneda.obj (op (PCollage.ent (M := M) c.unop))) (Iso.refl _)

end AlgDB
