import AlgDB.Paper.DB_5

/-!
# Lemma B.6 (and Proposition 8.24): weak bimodules as triples (LB.6)

`ref/paper.txt` lines 6252-6262 (and 4984-5000 for the strict case, Prop 8.24):

Lemma B.6. A weak bimodule M : R ⇸ S is the same as the following data: M_o : R̃_eᵒᵖ → S-Inst, M_t : Typeᵒᵖ → S-Inst, M_r : R_o ⇒ S-Inst(M_t, M_o), and an isomorphism α_M : y ∘ i_Tᵒᵖ ≅ M_t. When the bimodule is strict, this reduces to Proposition 8.24.

Here `M_r` is curried: for `e ∈ R_e`, `t ∈ Type` and `o ∈ R_o(e, t)` an arrow
`M_r(o) : M_t(t) ⟶ M_o(e)` in `S-Inst`, natural in `e` and `t` (`hE`, `hT`). It is the image of
the arrow `o : e → t` of `R̃` under `M`. Faithful form: an equivalence of categories
`Bimodule R S ≌ BimTriple R S`, compatible with `M_o = M ∘ i_eᵒᵖ`. Prop 8.24 is the
special case where `α` is an identity (strict bimodules); not stated separately.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- The triple `(M_o, M_t, M_r)` with `α_M` of Lemma B.6. -/
structure BimTriple (R S : Schema 𝒯) where
  /-- `M_o : R_eᵒᵖ ⥤ S-Inst` -/
  Mo : R.Eᵒᵖ ⥤ Instance S
  /-- `M_t : Typeᵒᵖ ⥤ S-Inst` -/
  Mt : 𝒯ᵒᵖ ⥤ Instance S
  /-- `α_M : y ∘ i_Tᵒᵖ ≅ M_t` -/
  α : S.ιT.op ⋙ yInst S ≅ Mt
  /-- `M_r : R_o ⇒ S-Inst(M_t, M_o)` -/
  Mr : ∀ (e : R.E) (t : 𝒯), (R.O.obj (op e)).obj t → (Mt.obj (op t) ⟶ Mo.obj (op e))
  hE : ∀ {e e' : R.E} (f : e ⟶ e') (t : 𝒯) (o : (R.O.obj (op e')).obj t),
    Mr e t ((R.O.map f.op).app t o) = Mr e' t o ≫ Mo.map f.op
  hT : ∀ (e : R.E) {t t' : 𝒯} (g : t ⟶ t') (o : (R.O.obj (op e)).obj t),
    Mr e t' ((R.O.obj (op e)).map g o) = Mt.map g.op ≫ Mr e t o

namespace BimTriple

variable {R S : Schema 𝒯}

/-- A morphism of triples: `(φ_o, φ_t)` compatible with `α` and `M_r`. -/
@[ext]
structure Hom (X Y : BimTriple R S) where
  φo : X.Mo ⟶ Y.Mo
  φt : X.Mt ⟶ Y.Mt
  commα : X.α.hom ≫ φt = Y.α.hom
  commr : ∀ (e : R.E) (t : 𝒯) (o : (R.O.obj (op e)).obj t),
    X.Mr e t o ≫ φo.app (op e) = φt.app (op t) ≫ Y.Mr e t o

instance : Category (BimTriple R S) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, by simp, fun _ _ _ => by simp⟩
  comp f g := ⟨f.φo ≫ g.φo, f.φt ≫ g.φt, by rw [← Category.assoc, f.commα, g.commα],
    fun e t o => by
      simp only [NatTrans.comp_app]
      rw [← Category.assoc, f.commr, Category.assoc, g.commr, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The `M_o` component. -/
def projMo : BimTriple R S ⥤ (R.Eᵒᵖ ⥤ Instance S) where
  obj X := X.Mo
  map f := f.φo

end BimTriple

namespace BimTriple

variable {R S : Schema 𝒯}

/-- Decompose a weak bimodule into a triple. -/
def ofBimodule : Bimodule R S ⥤ BimTriple R S where
  obj M :=
    { Mo := R.ιE.op ⋙ M.M
      Mt := R.ιT.op ⋙ M.M
      α := M.α.symm
      Mr := fun e t o => M.M.map (R.attr o).op
      hE := fun {e e'} f t o => by
        exact M.M.map_comp (R.attr o).op (R.ιE.map f).op
      hT := fun e {t t'} g o => by
        exact M.M.map_comp (R.ιT.map g).op (R.attr o).op }
  map {M N} φ :=
    { φo := Functor.whiskerLeft R.ιE.op φ.φ
      φt := Functor.whiskerLeft R.ιT.op φ.φ
      commα := by
        show M.α.inv ≫ _ = N.α.inv
        rw [Iso.inv_comp_eq]
        exact ((Iso.comp_inv_eq N.α).2 φ.comm.symm).symm
      commr := fun e t o => φ.φ.naturality (R.attr o).op }
  map_id _ := rfl
  map_comp _ _ := rfl

end BimTriple

namespace BimTriple

variable {R S : Schema 𝒯}

/-- Reassemble a triple into a functor on the collage (opposite). -/
def toFun (X : BimTriple R S) : R.Collage ⥤ (Instance S)ᵒᵖ where
  obj
    | .ent e => op (X.Mo.obj (op e))
    | .ty t => op (X.Mt.obj (op t))
  map {A B} f := match A, B, f with
    | .ent _, .ent _, f => (X.Mo.map (f : _ ⟶ _).op).op
    | .ent a, .ty t, o => (X.Mr a t o).op
    | .ty _, .ty _, g => (X.Mt.map (g : _ ⟶ _).op).op
    | .ty _, .ent _, f => PEmpty.elim f
  map_id := by
    rintro (a | t)
    · exact congrArg Quiver.Hom.op (X.Mo.map_id (op a))
    · exact congrArg Quiver.Hom.op (X.Mt.map_id (op t))
  map_comp := by
    rintro (a | s) (b | t) (c | t') f g <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    · exact congrArg Quiver.Hom.op (X.Mo.map_comp (g : b ⟶ c).op (f : a ⟶ b).op)
    · change a ⟶ b at f; change (R.O.obj (op b)).obj t' at g
      exact congrArg Quiver.Hom.op (X.hE f t' g)
    · change t ⟶ t' at g; change (R.O.obj (op a)).obj t at f
      exact congrArg Quiver.Hom.op (X.hT a g f)
    · exact congrArg Quiver.Hom.op (X.Mt.map_comp (g : t ⟶ t').op (f : s ⟶ t).op)

/-- Reassemble a triple into a weak bimodule. -/
def toBimodule (X : BimTriple R S) : Bimodule R S where
  M := X.toFun.leftOp
  α := X.α.symm

end BimTriple

/-- **Lemma B.6.** Weak bimodules are equivalent to triples `(M_o, M_t, M_r)` with `α_M`,
compatibly with `M_o = i_eᵒᵖ ⋙ M`. -/
theorem bimodule_equiv_triple (R S : Schema 𝒯) :
    ∃ e : Bimodule R S ≌ BimTriple R S,
      Nonempty (e.functor ⋙ BimTriple.projMo ≅
        Bimodule.forget R S ⋙ (Functor.whiskeringLeft _ _ _).obj R.ιE.op) := by
  haveI : (BimTriple.ofBimodule (R := R) (S := S)).Faithful :=
    ⟨fun {M N} f g h => by
      apply Bimodule.hom_ext
      refine NatTrans.ext (funext fun X => ?_)
      obtain ⟨x⟩ := X
      cases x with
      | ent e => exact congrArg (fun k => k.φo.app (op e)) h
      | ty t => exact congrArg (fun k => k.φt.app (op t)) h⟩
  haveI : (BimTriple.ofBimodule (R := R) (S := S)).Full :=
    ⟨fun {M N} ψ => by
      let φ : M.M ⟶ N.M :=
        { app := fun X => match X with
            | ⟨.ent e⟩ => ψ.φo.app (op e)
            | ⟨.ty t⟩ => ψ.φt.app (op t)
          naturality := by
            rintro ⟨X⟩ ⟨Y⟩ f
            cases X with
            | ent a =>
              cases Y with
              | ent b => exact ψ.φo.naturality (f.unop : Schema.Collage.ent b ⟶ _).op
              | ty t => exact PEmpty.elim (show PEmpty from f.unop)
            | ty t =>
              cases Y with
              | ent b => exact ψ.commr b t (f.unop : Schema.Collage.ent b ⟶ _)
              | ty t' => exact ψ.φt.naturality (f.unop : Schema.Collage.ty t' ⟶ _).op }
      refine ⟨⟨φ, ?_⟩, ?_⟩
      · have h : M.α.inv ≫ ψ.φt = N.α.inv := ψ.commα
        have h2 := (Iso.inv_comp_eq M.α).1 h
        show ψ.φt ≫ N.α.hom = M.α.hom
        rw [h2]
        exact (Category.assoc M.α.hom N.α.inv N.α.hom).trans
          ((congrArg (M.α.hom ≫ ·) N.α.inv_hom_id).trans (Category.comp_id _))
      · exact BimTriple.Hom.ext rfl rfl⟩
  haveI : (BimTriple.ofBimodule (R := R) (S := S)).EssSurj :=
    ⟨fun X => ⟨X.toBimodule, ⟨
      { hom := ⟨𝟙 _, 𝟙 _, Category.comp_id _, fun e t o => by
          first | (simp; rfl) | simp | rfl⟩
        inv := ⟨𝟙 _, 𝟙 _, Category.comp_id _, fun e t o => by
          first | (simp; rfl) | simp | rfl⟩
        hom_inv_id := BimTriple.Hom.ext (Category.id_comp _) (Category.id_comp _)
        inv_hom_id := BimTriple.Hom.ext (Category.id_comp _) (Category.id_comp _) }⟩⟩⟩
  haveI : (BimTriple.ofBimodule (R := R) (S := S)).IsEquivalence := ⟨‹_›, ‹_›, ‹_›⟩
  exact ⟨(BimTriple.ofBimodule (R := R) (S := S)).asEquivalence, ⟨Iso.refl _⟩⟩

end AlgDB
