import AlgDB.Paper.S6_19a
import AlgDB.Paper.T3_5iii
import Mathlib.CategoryTheory.Elements

/-!
# §6.19, second half (S6.19b): `I_o` as a morphism of type algebras out of a coend

Paper, Section 6.19, l.3235-3238 (paraphrased; `ref/paper.txt`). The values assignment I_o is equivalent to a
morphism ∫^{s∈S_e} I_e(s)·S_o(s) → I_t of Type-algebras, where the coend is taken in Type-Alg (Theorem 3.5).

Faithful form. The project has no `Λ×` / tensor (S3.8, D3.11), so the coend is written as what it
is: the colimit in `Alg 𝒯` of the diagram `(c, x ∈ I_e(c)) ↦ S_o(c, –)` over the category of
elements of `I_e` (`opSchemaDiagram`). A values assignment `I_o` is exactly a legitimate `act`
(`IsAct`); the statement says that for any colimit cocone `Q` of that diagram there is a
bijection `{I_o} ≃ (Q ⟶ I_t)` in `Alg 𝒯`, characterised by `I_o(c, x, o) = (q ∘ ι_{(c,x)})(o)`.
Existence of the colimit is part of the statement (`HasColimit`; T3.5ii).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace Schema

variable (S : Schema 𝒯)

/-- `act` satisfies the naturality conditions of a values assignment (the `hE`, `hT` of
`InstTriple`). -/
def IsAct (E : S.E ⥤ Type u) (A : 𝒯 ⥤ Type u)
    (act : ∀ (c : S.E) (t : 𝒯), (S.O.obj (op c)).obj t → E.obj c → A.obj t) : Prop :=
  (∀ {c d : S.E} (f : c ⟶ d) (t : 𝒯) (o : (S.O.obj (op d)).obj t) (x : E.obj c),
      act d t o (E.map f x) = act c t ((S.O.map f.op).app t o) x) ∧
  (∀ (c : S.E) {t t' : 𝒯} (g : t ⟶ t') (o : (S.O.obj (op c)).obj t) (x : E.obj c),
      act c t' ((S.O.obj (op c)).map g o) x = A.map g (act c t o x))

/-- The diagram `(c, x) ↦ S_o(c, –)` of `𝒯`-algebras over the (opposite) category of elements
of the entity side `E`; its colimit is `∫^c E(c)·S_o(c)`. -/
def opSchemaDiagram (E : S.E ⥤ Type u) : E.Elementsᵒᵖ ⥤ Alg 𝒯 where
  obj p := ⟨S.O.obj (op p.unop.obj), S.alg _⟩
  map {p q} f := ObjectProperty.homMk (S.O.map f.unop.hom.op)
  map_id _ := by
    apply (IsAlg 𝒯).ι.map_injective
    simp
  map_comp _ _ := by
    apply (IsAlg 𝒯).ι.map_injective
    simp

end Schema

namespace Schema

variable (S : Schema 𝒯)

/-- Values assignments are the same as cocones from `opSchemaDiagram E` to `A`. -/
def actNatEquiv (E : S.E ⥤ Type u) (A : Alg 𝒯) :
    {act : ∀ (c : S.E) (t : 𝒯), (S.O.obj (op c)).obj t → E.obj c → A.obj.obj t //
        S.IsAct E A.obj act} ≃ (S.opSchemaDiagram E ⟶ (Functor.const _).obj A) where
  toFun a :=
    { app := fun p => ObjectProperty.homMk
        { app := fun t => TypeCat.ofHom (fun o => a.1 p.unop.obj t o p.unop.val)
          naturality := by
            intro t t' g
            ext o
            exact a.2.2 p.unop.obj g o p.unop.val }
      naturality := by
        intro p q m
        apply (IsAlg 𝒯).ι.map_injective
        ext t o
        have := a.2.1 m.unop.hom t o q.unop.val
        rw [m.unop.map_val] at this
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        exact this.symm }
  invFun τ := ⟨fun c t o x => ((τ.app (op (E.elementsMk c x))).hom.app t) o,
    fun {c d} f t o x => by
      have := τ.naturality
        (Quiver.Hom.op (X := E.elementsMk c x) (Y := E.elementsMk d (E.map f x)) ⟨f, rfl⟩)
      have h := congrArg (fun k => (k.hom.app t) o) this
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h
      exact h.symm,
    fun c {t t'} g o x => by
      exact NatTrans.naturality_apply (τ.app (op (E.elementsMk c x))).hom g o⟩
  left_inv a := by
    apply Subtype.ext
    rfl
  right_inv τ := by
    ext p t o
    rfl

end Schema

/-- **§6.19 (S6.19b).** For an entity side `E` and a type algebra `A`, values assignments
`I_o` correspond bijectively to morphisms `∫^c E(c)·S_o(c) → A` of `𝒯`-algebras. -/
theorem valuesAssignment_equiv_hom (S : Schema 𝒯) (E : S.E ⥤ Type u) :
    HasColimit (S.opSchemaDiagram E) ∧
    ∀ (Q : Cocone (S.opSchemaDiagram E)), Nonempty (IsColimit Q) →
    ∀ (A : Alg 𝒯),
      ∃ e : {act : ∀ (c : S.E) (t : 𝒯), (S.O.obj (op c)).obj t → E.obj c → A.obj.obj t //
              S.IsAct E A.obj act} ≃ (Q.pt ⟶ A),
        ∀ (a) (p : E.Elementsᵒᵖ) (t : 𝒯) (o : (S.O.obj (op p.unop.obj)).obj t),
          ((e a).hom.app t) (((Q.ι.app p).hom.app t) o) = a.1 p.unop.obj t o p.unop.val := by
  refine ⟨?_, fun Q hQ A => ?_⟩
  · haveI := alg_hasColimits 𝒯
    infer_instance
  · obtain ⟨hc⟩ := hQ
    refine ⟨(S.actNatEquiv E A).trans hc.homEquiv.symm, fun a p t o => ?_⟩
    have := congrArg (fun τ => (τ.app p).hom.app t o)
      (hc.homEquiv.apply_symm_apply (S.actNatEquiv E A a))
    exact this

end AlgDB
