import AlgDB.Paper.S8_28
import AlgDB.Paper.LB_6

/-!
# S8.29: the collage inclusions `i_R : R → Col(M) ← S : i_S`

Paper, Section 8.29, l.5114-5160 (paraphrased; `ref/paper.txt`). The collage inclusions i_R : R → Col(M) ← S : i_S
are schema mappings in the sense of Definition 5.10: each is a functor between entity categories together with
a 2-cell. The entity functors are the collage inclusions, (i_R)_e := i_{R_e} and (i_S)_e := i_{S_e}. The 2-cells
are pastings (47): for i_S the cartesian cell S_o ⇒ Col(M)_o ∘ i_S, and for i_R the cell M_r : R_o ⇒ M_t followed
by the cartesian cell M_t ⇒ Col(M)_o ∘ i_R. These cells are cartesian by the definition of Col(M) as a lax colimit.

`M_r : R_o ⇒ M_t` is the action of `M` on attribute arrows `ent r ⟶ ty t` of `R̃`, applied to
`α⁻¹(id_t)`; cartesian = the cell is an isomorphism onto the corresponding part of `Col(M)_o`.
-/

universe u

namespace AlgDB.Bimodule

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯} (M : Bimodule R S)

/-- `(i_R)_e : R_e ⥤ M̃_e`. -/
def iRE : R.E ⥤ MCol M where
  obj r := .inl r
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `(i_S)_e : S_e ⥤ M̃_e`. -/
def iSE : S.E ⥤ MCol M where
  obj s := .inr s
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Naturality of `α` at the identity element. -/
theorem triple_key (X : BimTriple R S) {t t' : 𝒯} (g : t ⟶ t') :
    (X.Mt.map g.op).hom.app (Schema.Collage.ty t')
        ((X.α.hom.app (op t')).hom.app (Schema.Collage.ty t') (𝟙 (Schema.Collage.ty t'))) =
      (X.Mt.obj (op t)).obj.map (S.ιT.map g)
        ((X.α.hom.app (op t)).hom.app (Schema.Collage.ty t) (𝟙 (Schema.Collage.ty t))) := by
  have n := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (X.α.hom.naturality g.op))
      (Schema.Collage.ty t')) (𝟙 (Schema.Collage.ty t'))
  have m := ConcreteCategory.congr_hom
    ((X.α.hom.app (op t)).hom.naturality (S.ιT.map g)) (𝟙 (Schema.Collage.ty t))
  refine n.symm.trans (Eq.trans ?_ m)
  have h : g ≫ 𝟙 t' = 𝟙 t ≫ g := (Category.comp_id g).trans (Category.id_comp g).symm
  exact congrArg (fun x : t ⟶ t' =>
    ConcreteCategory.hom ((X.α.hom.app (op t)).hom.app (Schema.Collage.ty t'))
      (x : Schema.Collage.ty t ⟶ Schema.Collage.ty t')) h

/-- The element `M_r(o)(α⁻¹ id_t) ∈ M(e)(t)`, where `M_r` is the component of the triple
`(M_o, M_t, M_r)` of Lemma B.6 (`BimTriple.ofBimodule`). -/
def MrElt (r : R.E) (t : 𝒯) (o : (R.O.obj (op r)).obj t) : ((Met M).obj (op r)).obj t :=
  ((BimTriple.ofBimodule.obj M).Mr r t o).hom.app (Schema.Collage.ty t)
    (((BimTriple.ofBimodule.obj M).α.hom.app (op t)).hom.app (Schema.Collage.ty t)
      (𝟙 (Schema.Collage.ty t)))

/-- The 2-cell `M_r : R_o ⇒ M_t` of the paper, defined through the `M_r` of Lemma B.6. -/
noncomputable def Mr : R.O ⟶ Met M where
  app r :=
    { app := fun t => TypeCat.ofHom (MrElt M r.unop t)
      naturality := by
        intro t t' g
        ext o
        show MrElt M r.unop t' ((R.O.obj r).map g o) = ((Met M).obj r).map g (MrElt M r.unop t o)
        obtain ⟨r⟩ := r
        unfold MrElt
        rw [(BimTriple.ofBimodule.obj M).hT r g o]
        rw [show ((BimTriple.ofBimodule.obj M).Mt.map g.op ≫
            (BimTriple.ofBimodule.obj M).Mr r t o).hom.app (Schema.Collage.ty t') _ =
          ((BimTriple.ofBimodule.obj M).Mr r t o).hom.app (Schema.Collage.ty t')
            (((BimTriple.ofBimodule.obj M).Mt.map g.op).hom.app (Schema.Collage.ty t') _) from rfl]
        rw [triple_key]
        exact ConcreteCategory.congr_hom
          (((BimTriple.ofBimodule.obj M).Mr r t o).hom.naturality (S.ιT.map g)) _ }
  naturality := by
    intro r r' f
    ext t o
    show MrElt M r'.unop t ((R.O.map f).app t o) = ((Met M).map f).app t (MrElt M r.unop t o)
    obtain ⟨r⟩ := r
    obtain ⟨r'⟩ := r'
    obtain ⟨f, rfl⟩ : ∃ f' : r' ⟶ r, f = f'.op := ⟨f.unop, rfl⟩
    unfold MrElt
    rw [(BimTriple.ofBimodule.obj M).hE f t o]
    rfl

/-- The schema mapping `i_R : R → Col(M)`, with `(i_R)_o = M_r` (then the identity cartesian
cell `M_t ⇒ Col(M)_o ∘ i_R`). -/
noncomputable def iR : SchemaMapping R (colSchema M) := ⟨iRE M, Mr M⟩

/-- The schema mapping `i_S : S → Col(M)`, with `(i_S)_o` the identity cell. -/
noncomputable def iS : SchemaMapping S (colSchema M) := ⟨iSE M, 𝟙 S.O⟩

/-- **S8.29.** The cells of `i_S` and (the `M_t` part of) `i_R` are cartesian: `(i_S)_o` is an
isomorphism, and `Col(M)_o ∘ (i_R)_e ≅ M_et`. -/
theorem collage_inclusions_cartesian :
    IsIso (iS M).O ∧ Nonempty ((iR M).E.op ⋙ (colSchema M).O ≅ Met M) := by
  exact ⟨inferInstanceAs (IsIso (𝟙 S.O)), ⟨Iso.refl _⟩⟩

end AlgDB.Bimodule
