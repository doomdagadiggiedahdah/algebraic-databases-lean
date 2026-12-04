import AlgDB.Paper.S8_19

/-!
# S8.28: the schema `Col(M)` of a bimodule collage

Paper, Section 8.28, l.5084 (summary; `ref/paper.txt`). Col(M)_e is defined as M̃_e, the collage
of M_e : R_e ⇸ S_e. The observables profunctor
Col(M)_o : M̃_e ⇸ Type is the one corresponding to the cocone [M_o : M_e ⊗ S_o ⇒ M_t]. Concretely,
Col(M)_o : M̃_eᵒᵖ × Type → Set is M_t on the R_e-side of M̃_e, S_o on the S_e-side, and M_o on the morphisms
between. It is algebraic, because M_t and S_o are.

`M_o` is the action of `M(r)` on the arrows `ent s ⟶ ty t` (`Bimodule.Mo`), so no equivalence
P8.20 is needed.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

namespace Bimodule

variable (M : Bimodule R S)

/-- Objects of the collage of the profunctor `M_e : R_e ⇸ S_e`. -/
inductive MCol (M : Bimodule R S) : Type u
  | inl (r : R.E)
  | inr (s : S.E)

namespace MCol

variable {M}

/-- Homs of the collage of `M_e`. -/
def Hom : MCol M → MCol M → Type u
  | inl a, inl b => a ⟶ b
  | inr a, inr b => a ⟶ b
  | inl r, inr s => ((Mee M).obj (op r)).obj s
  | inr _, inl _ => PEmpty

/-- Identities. -/
def id : (X : MCol M) → Hom X X
  | inl a => 𝟙 a
  | inr a => 𝟙 a

/-- Composition. -/
def comp : {X Y Z : MCol M} → Hom X Y → Hom Y Z → Hom X Z
  | inl _, inl _, inl _, f, g => f ≫ g
  | inl _, inl _, inr s, f, o => ((Mee M).map f.op).app s o
  | inl r, inr _, inr _, o, h => ((Mee M).obj (op r)).map h o
  | inr _, inr _, inr _, f, g => f ≫ g
  | inr _, inl _, _, f, _ => PEmpty.elim f
  | _, inr _, inl _, _, g => PEmpty.elim g

instance category : SmallCategory (MCol M) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    rintro (a | s) (b | t) f
    · exact Category.id_comp (obj := R.E) f
    · change ((Mee M).obj (op a)).obj t at f
      show ((Mee M).map (𝟙 a).op).app t f = f
      rw [op_id, CategoryTheory.Functor.map_id]; rfl
    · exact PEmpty.elim f
    · exact Category.id_comp (obj := S.E) f
  comp_id := by
    rintro (a | s) (b | t) f
    · exact Category.comp_id (obj := R.E) f
    · change ((Mee M).obj (op a)).obj t at f
      show ((Mee M).obj (op a)).map (𝟙 t) f = f
      rw [CategoryTheory.Functor.map_id]; rfl
    · exact PEmpty.elim f
    · exact Category.comp_id (obj := S.E) f
  assoc := by
    rintro (a | s) (b | t) (c | t') (d | t'') f g h <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
    · exact Category.assoc (obj := R.E) f g h
    · change a ⟶ b at f; change b ⟶ c at g; change ((Mee M).obj (op c)).obj t'' at h
      show ((Mee M).map (f ≫ g).op).app t'' h = ((Mee M).map f.op).app t'' (((Mee M).map g.op).app t'' h)
      rw [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app]; rfl
    · change a ⟶ b at f; change t' ⟶ t'' at h; change ((Mee M).obj (op b)).obj t' at g
      show ((Mee M).obj (op a)).map h (((Mee M).map f.op).app t' g) =
        ((Mee M).map f.op).app t'' (((Mee M).obj (op b)).map h g)
      exact (NatTrans.naturality_apply ((Mee M).map f.op) h g).symm
    · change t ⟶ t' at g; change t' ⟶ t'' at h; change ((Mee M).obj (op a)).obj t at f
      show ((Mee M).obj (op a)).map h (((Mee M).obj (op a)).map g f) =
        ((Mee M).obj (op a)).map (g ≫ h) f
      rw [CategoryTheory.Functor.map_comp]; rfl
    · exact Category.assoc (obj := S.E) f g h

end MCol

end Bimodule

end AlgDB

namespace AlgDB.Bimodule

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯} (M : Bimodule R S)

/-- `Mo x` as a natural transformation `S_o(s, -) ⟶ M_t(r, -)`. -/
def MoNat (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s) :
    S.O.obj (op s) ⟶ (Met M).obj (op r) where
  app t := TypeCat.ofHom (Mo M r s t x)
  naturality t t' g := by
    ext o
    have h : (M.M.obj (op (Schema.Collage.ent r))).obj.map
        (S.attr ((S.O.obj (op s)).map g o)) =
      (M.M.obj (op (Schema.Collage.ent r))).obj.map (S.attr o) ≫
        (M.M.obj (op (Schema.Collage.ent r))).obj.map (S.ιT.map g) :=
      (Functor.map_comp _ _ _ : (M.M.obj (op (Schema.Collage.ent r))).obj.map
        (S.attr o ≫ S.ιT.map g) = _)
    exact congrArg (fun k => k x) (congrArg ConcreteCategory.hom h)

/-- Objects of `Col(M)_o`. -/
def colO : MCol M → (𝒯 ⥤ Type u)
  | .inl r => (Met M).obj (op r)
  | .inr s => S.O.obj (op s)

/-- Morphisms of `Col(M)_o`. -/
def colOmap : {X Y : MCol M} → (X ⟶ Y) → (colO M Y ⟶ colO M X)
  | .inl _, .inl _, f => (Met M).map (f : _ ⟶ _).op
  | .inr _, .inr _, f => S.O.map (f : _ ⟶ _).op
  | .inl r, .inr s, x => MoNat M r s x
  | .inr _, .inl _, f => PEmpty.elim f

/-- The collage schema `Col(M)`: entities `MCol M`, observables `Met` on the R side,
`S.O` on the S side, `Mo` between. -/
noncomputable def colSchema : Schema 𝒯 where
  E := MCol M
  O :=
    { obj := fun X => colO M X.unop
      map := fun {X Y} f => colOmap M f.unop
      map_id := by
        rintro ⟨a | s⟩
        · exact (Met M).map_id (op a)
        · exact S.O.map_id (op s)
      map_comp := by
        rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ f g
        change colOmap M (g.unop ≫ f.unop) = colOmap M f.unop ≫ colOmap M g.unop
        generalize f.unop = f'
        generalize g.unop = g'
        clear f g
        rcases X with a | s <;> rcases Y with b | t <;> rcases Z with c | u <;>
          try first | exact PEmpty.elim f' | exact PEmpty.elim g'
        · exact (Met M).map_comp _ _
        · ext t o
          exact (NatTrans.naturality_apply
            ((M.M.map (R.ιE.map (g' : c ⟶ b)).op).hom) (S.attr o) f').symm
        · ext t o
          exact (ConcreteCategory.congr_hom
            (Functor.map_comp (M.M.obj (op (Schema.Collage.ent c))).obj
              (S.ιE.map (f' : _ ⟶ _)) (S.attr o)) g').symm
        · exact S.O.map_comp _ _ }
  alg := by
    rintro ⟨a | s⟩
    · exact (M.M.obj (op (Schema.Collage.ent a))).property
    · exact S.alg (op s)

end AlgDB.Bimodule
