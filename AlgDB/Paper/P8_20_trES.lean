import AlgDB.Paper.P8_20_trFun

/-!
# P8.20, step 1: `trFun` is essentially surjective (sub-lemma)
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace P8_20

variable (R S : Schema 𝒯)

variable {R S}

/-- Inverse Yoneda element: the `M_r` component of the strict triple attached to `P`. -/
noncomputable def mrOf (P : BimPair R S) (e : R.E) (t : 𝒯) (o : (R.O.obj (op e)).obj t) :
    (yInst S).obj (op (S.ιT.obj t)) ⟶ P.right.obj (op e) :=
  (Bimodule.yE (X := P.right.obj (op e)) (op (S.ιT.obj t))).symm (P.hom.app (op e) |>.app t o)

/-- Yoneda inverts `mrOf`: the element `mrOf P e t o` evaluates back to `P.hom` at `o`. -/
theorem yE_mrOf (P : BimPair R S) (e : R.E) (t : 𝒯) (o : (R.O.obj (op e)).obj t) :
    Bimodule.yE (X := P.right.obj (op e)) (op (S.ιT.obj t)) (mrOf P e t o) =
      (P.hom.app (op e)).app t o :=
  Equiv.apply_symm_apply _ _

/-- The strict triple `(P.right, y ∘ i_Tᵒᵖ, Iso.refl, mrOf)` attached to `P : BimPair R S`. -/
noncomputable def triOf (P : BimPair R S) : BimTriple R S where
  Mo := P.right
  Mt := S.ιT.op ⋙ yInst S
  α := Iso.refl _
  Mr e t o := mrOf P e t o
  hE := fun {e e'} f t o => by
    apply (Bimodule.yE (X := P.right.obj (op e)) (op (S.ιT.obj t))).injective
    rw [yE_mrOf, Bimodule.yE_comp, yE_mrOf]
    exact ConcreteCategory.congr_hom (C := Type u) (congrArg (fun n => n.app t) (P.hom.naturality f.op)) o
  hT := fun e {t t'} g o => by
    apply (Bimodule.yE (X := P.right.obj (op e)) (op (S.ιT.obj t'))).injective
    change _ = Bimodule.yE _ ((yInst S).map (S.ιT.map g).op ≫ mrOf P e t o)
    rw [Bimodule.yE_naturality_left, yE_mrOf, yE_mrOf]
    exact ConcreteCategory.congr_hom (C := Type u) ((P.hom.app (op e)).naturality g) o

/-- The triple `triOf P` recovers `P.hom`. -/
theorem trHom_triOf (P : BimPair R S) : trHom (triOf P) = P.hom := by
  ext e t o
  change (Bimodule.yE (X := P.right.obj e) (op (S.ιT.obj t))) ((𝟙 _) ≫ mrOf P e.unop t o) = _
  rw [Category.id_comp]
  exact yE_mrOf P e.unop t o

/-- `trFun` is essentially surjective (sub-lemma). -/
theorem trFun_essSurj : (trFun R S).EssSurj where
  mem_essImage P := ⟨triOf P, ⟨StructuredArrow.isoMk (Iso.refl _)
    (congrArg (fun g => trHom (triOf P) ≫ g)
      (CategoryTheory.Functor.map_id (restrictTFun R S) (StructuredArrow.right P)) |>.trans
      ((Category.comp_id _).trans (trHom_triOf P)))⟩⟩

end P8_20

end AlgDB
