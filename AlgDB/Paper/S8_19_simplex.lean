import AlgDB.Paper.S8_19
import AlgDB.Paper.E2_27_paper
import AlgDB.Paper.E2_14_19_paper
import AlgDB.Double.Simplex
import AlgDB.Double.SimplexProp

/-!
# S8.19 (R6 sibling): the components of a bimodule form an `(R_o, S_o)`-simplex in ℙrof

`ref/paper.txt` lines 4727-4745 (§8.19), simplex in the sense of Def 2.21 (`AlgDB.Double.Simplex`).

Paper, Section 8.19, l.4727-4745 (paraphrased). M̃ : R̃ ⇸ S̃ determines an (R_o, S_o)-simplex in the sense
of Definition 2.21: four profunctors M_ee : R_e ⇸ S_e, M_et : R_e ⇸ Type, M_te : Type ⇸ S_e, M_tt : Type ⇸ Type,
obtained by restricting M along the evident inclusions, together with four 2-cells M_e*, M_t*, M_*e, M_*t.
Remark 8.4 forces M_te to be initial, M_tt to be the unit profunctor and M_et to be algebraic. Since M_te is
initial and tensor products of profunctors preserve colimits, the 2-cells M_t* and M_*e are unique.

Mapping to `Simplex (R.O) (S.O)` (`M : A₀ ⇸ A₁ = R_e ⇸ Type`, `N : B₀ ⇸ B₁ = S_e ⇸ Type`):
`X00 = M_ee`, `X01 = M_et`, `X10 = M_te`, `X11 = M_tt`;
`cell0S = M_e* = M_o`, `cell1S = M_t*`, `cellS0 = M_*e`, `cellS1 = M_*t = M_r`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite AlgDB.Double AlgDB.Double.ProfDouble AlgDB.Paper
  PseudoDoubleCat

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

namespace Bimodule

/-- Action of `M` along an arrow `f : c ⟶ c'` of `R̃`, componentwise:
`M(c')(x) → M(c)(x)`. -/
def S8_19_act (M : Bimodule R S) {c c' : R.Collage} (f : c ⟶ c') (x : S.Collage) :
    (M.M.obj (op c')).obj.obj x ⟶ (M.M.obj (op c)).obj.obj x :=
  (M.M.map f.op).hom.app x

theorem S8_19_act_comp (M : Bimodule R S) {c c' c'' : R.Collage} (f : c ⟶ c') (h : c' ⟶ c'')
    (x : S.Collage) (z : (M.M.obj (op c'')).obj.obj x) :
    S8_19_act M (f ≫ h) x z = S8_19_act M f x (S8_19_act M h x z) := by
  simp only [S8_19_act, op_comp, Functor.map_comp]
  rfl

theorem S8_19_act_nat (M : Bimodule R S) {c c' : R.Collage} (f : c ⟶ c') {x y : S.Collage}
    (g : x ⟶ y) (z : (M.M.obj (op c')).obj.obj x) :
    (M.M.obj (op c)).obj.map g (S8_19_act M f x z) =
      S8_19_act M f y ((M.M.obj (op c')).obj.map g z) :=
  (NatTrans.naturality_apply (M.M.map f.op).hom g z).symm

theorem S8_19_Mte_map (M : Bimodule R S) {t t' : 𝒯} (g : t ⟶ t') (s : S.E)
    (x : ((Mte M).obj (op t')).obj s) :
    ((Mte M).map g.op).app s x = S8_19_act M (R.ιT.map g) (Schema.Collage.ent s) x := rfl

theorem S8_19_Mtt_map (M : Bimodule R S) {t t' : 𝒯} (g : t ⟶ t') (e : 𝒯)
    (x : ((Mtt M).obj (op t')).obj e) :
    ((Mtt M).map g.op).app e x = S8_19_act M (R.ιT.map g) (Schema.Collage.ty e) x := rfl

theorem S8_19_Mee_map (M : Bimodule R S) {r r' : R.E} (f : r ⟶ r') (s : S.E)
    (x : ((Mee M).obj (op r')).obj s) :
    ((Mee M).map f.op).app s x = S8_19_act M (R.ιE.map f) (Schema.Collage.ent s) x := rfl

theorem S8_19_Met_map (M : Bimodule R S) {r r' : R.E} (f : r ⟶ r') (e : 𝒯)
    (x : ((Met M).obj (op r')).obj e) :
    ((Met M).map f.op).app e x = S8_19_act M (R.ιE.map f) (Schema.Collage.ty e) x := rfl

/-- Any element of `M_te(t, s)` is absurd: `M_te` is empty (paper l.4732-4733). -/
def S8_19_Mte_elim {α : Sort*} (M : Bimodule R S) (t : 𝒯ᵒᵖ) (s : S.E)
    (x : ((Mte M).obj t).obj s) : α :=
  have := (AlgDB.Bimodule.simplex M).1 t.unop s
  isEmptyElim x

theorem S8_19_map_comp_apply (F : S.Collage ⥤ Type u) {X Y Z : S.Collage} (f : X ⟶ Y)
    (g : Y ⟶ Z) (x : F.obj X) : F.map (f ≫ g) x = F.map g (F.map f x) :=
  by rw [F.map_comp]; rfl

/-- `M_*e : R_o ⊙ M_te ⇒ M_ee`, `(o, x) ↦ M(o)(x)` (paper lines 4727-4731, 2-cell `M_*e`). -/
noncomputable def S8_19_cellS0 (M : Bimodule R S) : tensor R.O (Mte M) ⟶ Mee M :=
  tdesc (fun r s t o x => S8_19_act M (R.attr o) (Schema.Collage.ent s) x)
    (by
      intro r s t t' g o x
      exact S8_19_act_comp M (R.attr o) (R.ιT.map g) (Schema.Collage.ent s) x)
    (by
      intro r r' f s t o x
      exact S8_19_act_comp M (R.ιE.map f) (R.attr o) (Schema.Collage.ent s) x)
    (by
      intro r s s' k t o x
      exact (S8_19_act_nat M (R.attr o) (S.ιE.map k) x).symm)

/-- `M_*t = M_r : R_o ⊙ M_tt ⇒ M_et`, `(o, x) ↦ M(o)(x)` (2-cell `M_*t`). -/
noncomputable def S8_19_cellS1 (M : Bimodule R S) : tensor R.O (Mtt M) ⟶ Met M :=
  tdesc (fun r e d o x => S8_19_act M (R.attr o) (Schema.Collage.ty e) x)
    (by
      intro r e d d' g o x
      exact S8_19_act_comp M (R.attr o) (R.ιT.map g) (Schema.Collage.ty e) x)
    (by
      intro r r' f e d o x
      exact S8_19_act_comp M (R.ιE.map f) (R.attr o) (Schema.Collage.ty e) x)
    (by
      intro r e e' k d o x
      exact (S8_19_act_nat M (R.attr o) (S.ιT.map k) x).symm)

/-- `M_e* = M_o : M_ee ⊙ S_o ⇒ M_et` (2-cell `M_e*`; cf. `Mo`). -/
noncomputable def S8_19_cell0S (M : Bimodule R S) : tensor (Mee M) S.O ⟶ Met M :=
  tdesc (fun r t s x o => Mo M r s t x o)
    (by
      intro r t s s' g x o
      exact (S8_19_map_comp_apply (M.M.obj (op (Schema.Collage.ent r))).obj
        (S.ιE.map g) (S.attr o) x).symm)
    (by
      intro r r' f t s x o
      exact (S8_19_act_nat M (R.ιE.map f) (S.attr o) x))
    (by
      intro r t t' k s x o
      exact (S8_19_map_comp_apply (M.M.obj (op (Schema.Collage.ent r))).obj
        (S.attr o) (S.ιT.map k) x))

/-- `M_t* : M_te ⊙ S_o ⇒ M_tt` (2-cell `M_t*`): action of `M(τ)` on attribute arrows. -/
noncomputable def S8_19_cell1S (M : Bimodule R S) : tensor (Mte M) S.O ⟶ Mtt M :=
  tdesc (fun t t' s x o =>
      (M.M.obj (op (Schema.Collage.ty t))).obj.map (S.attr o) x)
    (by
      intro t t' s s' g x o
      exact (S8_19_map_comp_apply (M.M.obj (op (Schema.Collage.ty t))).obj
        (S.ιE.map g) (S.attr o) x).symm)
    (by
      intro t t₂ f e s x o
      exact (S8_19_act_nat M (R.ιT.map f) (S.attr o) x))
    (by
      intro t e e' k s x o
      exact (S8_19_map_comp_apply (M.M.obj (op (Schema.Collage.ty t))).obj
        (S.attr o) (S.ιT.map k) x))

/-- **S8.19 (data).** The `(R_o, S_o)`-simplex in `ℙrof` determined by a bimodule
(Def 2.21, four profunctors and four 2-cells, paper lines 4727-4731). -/
noncomputable def S8_19_simplex (M : Bimodule R S) :
    Simplex (V := Cat.{u, u}) (H := ProfH.{u})
      (A₀ := Cat.of R.E) (A₁ := Cat.of 𝒯) (B₀ := Cat.of S.E) (B₁ := Cat.of 𝒯) R.O S.O where
  X00 := Mee M
  X01 := Met M
  X10 := Mte M
  X11 := Mtt M
  cellS0 := globular.symm (S8_19_cellS0 M)
  cellS1 := globular.symm (S8_19_cellS1 M)
  cell0S := globular.symm (S8_19_cell0S M)
  cell1S := globular.symm (S8_19_cell1S M)
  eq := by
    simp only [Equiv.apply_symm_apply]
    apply tensor_hom_ext
    intro c e d m n
    obtain ⟨d', o, y, rfl⟩ := tmk_surj R.O (Mte M) c d m
    exact S8_19_Mte_elim M (op d') d y

/-- The four components of the simplex are `M_ee, M_et, M_te, M_tt` (paper l.4728-4730). -/
theorem S8_19_simplex_components (M : Bimodule R S) :
    (S8_19_simplex M).X00 = Mee M ∧ (S8_19_simplex M).X01 = Met M ∧
    (S8_19_simplex M).X10 = Mte M ∧ (S8_19_simplex M).X11 = Mtt M := ⟨rfl, rfl, rfl, rfl⟩

theorem S8_19_Mte_isInitial (M : Bimodule R S) :
    Nonempty (IsInitial (S8_19_simplex M).X10) := by
  show Nonempty (IsInitial (Mte M))
  refine ⟨IsInitial.ofUniqueHom (fun Y =>
    { app := fun t =>
        { app := fun s => ConcreteCategory.ofHom
            (TypeCat.Fun.mk (fun x => S8_19_Mte_elim (α := (Y.obj t).obj s) M t s x))
          naturality := fun s s' g => by
            ext x
            exact S8_19_Mte_elim (α := _) M t s x }
      naturality := fun t t' f => by
        ext s x
        exact S8_19_Mte_elim (α := _) M t s x }) (fun Y f => by
    ext t s x
    exact S8_19_Mte_elim (α := _) M t s x)⟩

/-- `M_tt` is the unit profunctor `Typeᵒᵖ × Type → Set`: DATA, an iso with the hom functor
(l.4733-4734). -/
noncomputable def S8_19_Mtt_iso (M : Bimodule R S) : Mtt M ≅ homProf 𝒯 :=
  Functor.isoWhiskerRight M.α (restrictT S) ≪≫ Iso.refl _

/-- `M_et` is algebraic (l.4734). -/
theorem S8_19_Met_algebraic (M : Bimodule R S) :
    ∀ r : R.E, PreservesFiniteProducts ((Met M).obj (op r)) := by
  intro r
  exact (M.M.obj (op (Schema.Collage.ent r))).property

/-- Uniqueness of `M_*e` (l.4735-4737): `R_o ⊙ M_te` is initial since `M_te` is and `⊙` preserves
colimits, so any two 2-cells `R_o ⊙ M_te ⇒ M_ee` agree. -/
theorem S8_19_cellS0_unique (M : Bimodule R S) (f g : tensor R.O (Mte M) ⟶ Mee M) : f = g := by
  apply tensor_hom_ext
  intro c e d m n
  exact S8_19_Mte_elim M (op d) e n

/-- Uniqueness of `M_t*` (l.4735-4737): `M_te ⊙ S_o` is initial, so any two 2-cells
`M_te ⊙ S_o ⇒ M_tt` agree. -/
theorem S8_19_cell1S_unique (M : Bimodule R S) (f g : tensor (Mte M) S.O ⟶ Mtt M) : f = g := by
  apply tensor_hom_ext
  intro c e d m n
  exact S8_19_Mte_elim M (op c) d m

/-- The same uniqueness as globular `Cell`s of `ℙrof`, i.e. the simplex fields `cellS0`,
`cell1S` are the only possible ones. -/
theorem S8_19_cellS0_cell_unique (M : Bimodule R S) :
    ∀ c, c = (S8_19_simplex M).cellS0 := by
  intro c
  show c = globular.symm (S8_19_cellS0 M)
  exact (Equiv.eq_symm_apply _).2 (S8_19_cellS0_unique M _ _)

theorem S8_19_cell1S_cell_unique (M : Bimodule R S) :
    ∀ c, c = (S8_19_simplex M).cell1S := by
  intro c
  show c = globular.symm (S8_19_cell1S M)
  exact (Equiv.eq_symm_apply _).2 (S8_19_cell1S_unique M _ _)

end Bimodule

end AlgDB
