import AlgDB.Paper.L3_9a

/-!
# Lemma 3.9, fourth bullet (L3.9b)

`ref/paper.txt` lines 1811-1818:

Lemma 3.9 lists equivalent conditions on M. One of them is that each M(c, –) preserves finite products. The last one is that the inclusion i_𝒯 : 𝒯 → M̃ into the collage of M preserves finite products.

Stated for a `Schema` (whose collage is `S.Collage`, `i_𝒯 = S.ιT`) with `M = S.O`, and the
first bullet of L3.9a as the left-hand side. (The left side holds by `S.alg`; the content is the
right-to-left direction's counterpart, i.e. that `ιT` preserves products, and that conversely
it forces each `S.O(c, -)` to.)
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- **Lemma 3.9 (last bullet).** For a schema `S`, each `S.O(c, -)` preserves finite products
iff `i_𝒯 = S.ιT : 𝒯 ⥤ Ŝ` does. -/
theorem lemma_3_9b (S : Schema 𝒯) :
    (∀ c : S.Eᵒᵖ, PreservesFiniteProducts (S.O.obj c)) ↔ PreservesFiniteProducts S.ιT := by
  constructor
  · intro h
    refine ⟨fun n => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
    refine IsLimit.ofExistsUnique fun s => ?_
    obtain ⟨pt, π⟩ := s
    cases pt with
    | ent a =>
      haveI := h (op a)
      have hl : IsLimit ((S.O.obj (op a)).mapCone c) :=
        isLimitOfPreserves (S.O.obj (op a)) hc
      let cn : Cone (K ⋙ S.O.obj (op a)) :=
        { pt := PUnit.{u+1}
          π := { app := fun j => TypeCat.ofHom fun _ => (π.app j : (S.O.obj (op a)).obj (K.obj j))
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
    haveI : PreservesFiniteProducts (S.ιT ⋙ coyoneda.obj (op (Schema.Collage.ent c.unop))) :=
      inferInstance
    exact preservesFiniteProducts_of_iso
      (F := S.ιT ⋙ coyoneda.obj (op (Schema.Collage.ent c.unop))) (Iso.refl _)

end AlgDB
