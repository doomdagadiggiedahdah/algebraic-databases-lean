import AlgDB.Defs.Schema
import AlgDB.Paper.R5_3b

/-!
# R5.12b: schema mappings are the functors between collages over 2, identity on types

Paper `ref/paper.txt` line 2669 (Remark 5.12): by the collage universal property (Definition 2.16)
in Prof, a schema mapping F : S → T is the same as a functor F̃ between collages over 2, as in the
left-hand diagram (with F̃ the identity on the type side, i.e. the right-hand squares of (24)
commute).

Form chosen: an `Equiv` from `SchemaMapping S T` onto the subtype of functors
`G : S̃ ⥤ T̃` with `G ⋙ (T̃ → 2) = (S̃ → 2)` (over 2) and `i_T ⋙ G = i_T` (identity on the type
side). Both conditions are strict equalities of functors, which is the literal reading of the
paper's commuting diagram and is provable here because `i_T` and the maps to `2` are defined by
`Collage` pattern matching. The forward direction of the equivalence is required to be the
existing `SchemaMapping.collage`, so the statement says that `F ↦ F̃` is a bijection onto these
functors, not merely that some bijection exists.
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- Functors over `2`, identity on the type side. -/
def OverTwoId (S T : Schema 𝒯) : Type u :=
  {G : S.Collage ⥤ T.Collage // G ⋙ T.collageToTwo = S.collageToTwo ∧ S.ιT ⋙ G = T.ιT}

/-- An entity morphism as a collage morphism. -/
def entHom {S : Schema 𝒯} {c c' : S.E} (f : c ⟶ c') :
    (Schema.Collage.ent c : S.Collage) ⟶ Schema.Collage.ent c' := f

theorem entHom_id {S : Schema 𝒯} (c : S.E) :
    entHom (𝟙 c) = 𝟙 (Schema.Collage.ent c : S.Collage) := rfl

theorem entHom_comp {S : Schema 𝒯} {c c' c'' : S.E} (f : c ⟶ c') (g : c' ⟶ c'') :
    entHom (f ≫ g) = entHom f ≫ entHom g := rfl

/-- A type morphism as a collage morphism. -/
def tyHom {S : Schema 𝒯} {s t : 𝒯} (g : s ⟶ t) :
    (Schema.Collage.ty s : S.Collage) ⟶ Schema.Collage.ty t := g

namespace OverTwoId

variable {S T : Schema 𝒯} (G : OverTwoId S T)

/-- Underlying functor. -/
abbrev fn : S.Collage ⥤ T.Collage := G.1

theorem fn_over : G.fn ⋙ T.collageToTwo = S.collageToTwo := G.2.1

theorem fn_ty : S.ιT ⋙ G.fn = T.ιT := G.2.2

/-- The functor sends entity objects to entity objects (it is over 2). -/
theorem exists_ent (c : S.E) : ∃ d : T.E, G.fn.obj (Schema.Collage.ent c) = .ent d := by
  have h : T.collageToTwo.obj (G.fn.obj (Schema.Collage.ent c)) =
      S.collageToTwo.obj (Schema.Collage.ent c) := Functor.congr_obj G.fn_over _
  cases h' : G.fn.obj (Schema.Collage.ent c) with
  | ent d => exact ⟨d, rfl⟩
  | ty t =>
    rw [h'] at h
    exact absurd (show (1 : Fin 2) = 0 from h) (by decide)

/-- Entity part of the object map. -/
noncomputable def eo (c : S.E) : T.E := (G.exists_ent c).choose

theorem hEo (c : S.E) : G.fn.obj (Schema.Collage.ent c) = .ent (G.eo c) :=
  (G.exists_ent c).choose_spec

theorem hTo (t : 𝒯) : G.fn.obj (Schema.Collage.ty t) = .ty t :=
  Functor.congr_obj G.fn_ty t

/-- Entity part of the morphism map, as a morphism of the collage. -/
noncomputable def em {c c' : S.E} (f : c ⟶ c') :
    (Schema.Collage.ent (G.eo c) : T.Collage) ⟶ .ent (G.eo c') :=
  eqToHom (G.hEo c).symm ≫ G.fn.map (entHom f) ≫ eqToHom (G.hEo c')

/-- Observable part. -/
noncomputable def oa (c : S.E) (t : 𝒯) (o : (S.O.obj (Opposite.op c)).obj t) :
    (Schema.Collage.ent (G.eo c) : T.Collage) ⟶ .ty t :=
  eqToHom (G.hEo c).symm ≫ G.fn.map (S.attr o) ≫ eqToHom (G.hTo t)

theorem map_ty {s t : 𝒯} (g : s ⟶ t) :
    G.fn.map (S.ιT.map g) = eqToHom (G.hTo s) ≫ T.ιT.map g ≫ eqToHom (G.hTo t).symm := by
  exact Functor.congr_hom G.fn_ty g

theorem map_ty' {s t : 𝒯} (g : s ⟶ t) :
    G.fn.map (tyHom g) = eqToHom (G.hTo s) ≫ tyHom g ≫ eqToHom (G.hTo t).symm :=
  G.map_ty g

/-- The inverse map `OverTwoId S T → SchemaMapping S T`. -/
noncomputable def toMapping : SchemaMapping S T where
  E :=
    { obj := G.eo
      map := fun f => G.em f
      map_id := fun c => by
        show G.em (𝟙 c) = 𝟙 (Schema.Collage.ent (G.eo c) : T.Collage)
        simp only [em]
        rw [entHom_id, G.fn.map_id]
        simp
      map_comp := fun f g => by
        show G.em (f ≫ g) = G.em f ≫ G.em g
        simp only [em]
        rw [entHom_comp, G.fn.map_comp]
        simp }
  O :=
    { app := fun c =>
        { app := fun t => TypeCat.ofHom (G.oa c.unop t)
          naturality := fun {t t'} g => by
            ext o
            have key : G.oa c.unop t' ((S.O.obj c).map g o) =
                G.oa c.unop t o ≫ tyHom g := by
              have h : S.attr ((S.O.obj c).map g o) = S.attr o ≫ tyHom g := rfl
              simp only [oa]
              rw [h]
              rw [G.fn.map_comp, G.map_ty']
              simp only [Category.assoc]
              simp
            exact key }
      naturality := fun {c c'} f => by
        ext t o
        have key : G.oa c'.unop t ((S.O.map f).app t o) =
            G.em f.unop ≫ G.oa c.unop t o := by
          have h : S.attr ((S.O.map f).app t o) = entHom f.unop ≫ S.attr o := rfl
          simp only [oa, em]
          rw [h]
          rw [G.fn.map_comp]
          simp
        exact key }

end OverTwoId

namespace SchemaMapping

theorem ext' {S T : Schema 𝒯} {F F' : SchemaMapping S T} (hE : F.E = F'.E)
    (hO : ∀ (c : S.Eᵒᵖ) (t : 𝒯) (o : (S.O.obj c).obj t),
      HEq ((F.O.app c).app t o) ((F'.O.app c).app t o)) : F = F' := by
  obtain ⟨E, O⟩ := F
  obtain ⟨E', O'⟩ := F'
  cases hE
  have : O = O' := by
    ext c t o
    exact eq_of_heq (hO c t o)
  cases this
  rfl

end SchemaMapping

theorem _root_.AlgDB.Schema.ιE_map_injective (T : Schema 𝒯) {a b : T.E} :
    Function.Injective (T.ιE.map : (a ⟶ b) → _) := fun _ _ h => h

theorem collage_over (S T : Schema 𝒯) (F : SchemaMapping S T) :
    F.collage ⋙ T.collageToTwo = S.collageToTwo :=
  CategoryTheory.Functor.ext (fun X => by cases X <;> rfl)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- `F̃` as an element of `OverTwoId`. -/
def SchemaMapping.toOver {S T : Schema 𝒯} (F : SchemaMapping S T) : OverTwoId S T :=
  ⟨F.collage, collage_over S T F, CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)⟩

theorem heq_of_conj {T : Schema 𝒯} {a a' b b' : T.E} (pa : (Schema.Collage.ent a : T.Collage) = .ent a')
    (pb : (Schema.Collage.ent b : T.Collage) = .ent b') (f : a ⟶ b) (f' : a' ⟶ b')
    (h : eqToHom pa.symm ≫ entHom f ≫ eqToHom pb = entHom f') : HEq f f' := by
  have ha : a = a' := by injection pa
  have hb : b = b' := by injection pb
  subst ha hb
  simp at h
  exact heq_of_eq h

theorem heq_of_conj_ty {T : Schema 𝒯} {a a' : T.E} {t : 𝒯}
    (pa : (Schema.Collage.ent a : T.Collage) = .ent a') (pt : (Schema.Collage.ty t : T.Collage) = .ty t)
    (f : (Schema.Collage.ent a : T.Collage) ⟶ .ty t) (f' : (Schema.Collage.ent a' : T.Collage) ⟶ .ty t)
    (h : eqToHom pa.symm ≫ f ≫ eqToHom pt = f') : HEq f f' := by
  have ha : a = a' := by injection pa
  subst ha
  simp at h
  exact heq_of_eq h

theorem eo_collage {S T : Schema 𝒯} (F : SchemaMapping S T) (c : S.E) :
    (OverTwoId.eo (S := S) (T := T) (F.toOver) c) = F.E.obj c := by
  have h : Schema.Collage.ent (F.E.obj c) =
      Schema.Collage.ent (OverTwoId.eo (S := S) (T := T) (F.toOver) c) :=
    OverTwoId.hEo (S := S) (T := T) (F.toOver) c
  injection h with h
  exact h.symm

/-- `F ↦ F̃` is a bijection from schema mappings `S → T` onto functors `S̃ ⥤ T̃` over 2 that are
the identity on the type side. -/
theorem schemaMapping_equiv_overTwo (S T : Schema 𝒯) :
    ∃ e : SchemaMapping S T ≃ OverTwoId S T, ∀ F, (e F).1 = F.collage := by
  refine ⟨{ toFun := fun F => (F.toOver)
            invFun := fun G => G.toMapping
            left_inv := fun F => ?_
            right_inv := fun G => ?_ }, fun F => rfl⟩
  · have heo := eo_collage F
    refine SchemaMapping.ext' ?_ ?_
    · refine CategoryTheory.Functor.hext heo (fun c c' f => ?_)
      refine heq_of_conj (congrArg Schema.Collage.ent (heo c)) (congrArg Schema.Collage.ent (heo c')) _ _ ?_
      show _ ≫ OverTwoId.em F.toOver f ≫ _ = _
      simp only [OverTwoId.em, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · intro c t o
      refine heq_of_conj_ty (congrArg Schema.Collage.ent (heo c.unop)) rfl _ _ ?_
      show _ ≫ OverTwoId.oa F.toOver c.unop t o ≫ _ = _
      simp only [OverTwoId.oa, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
  · apply Subtype.ext
    refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
    · cases X with
      | ent c => exact (G.hEo c).symm
      | ty t => exact (G.hTo t).symm
    · cases X with
      | ent a =>
        cases Y with
        | ent b => rfl
        | ty t => rfl
      | ty s =>
        cases Y with
        | ent b => exact PEmpty.elim (show PEmpty from f)
        | ty t =>
          have h := G.map_ty' (S := S) (T := T) (s := s) (t := t) f
          change tyHom (S := T) f = eqToHom _ ≫ G.fn.map (tyHom f) ≫ eqToHom _
          rw [h]
          simp
          erw [eqToHom_trans, eqToHom_refl, Category.comp_id]

end AlgDB
