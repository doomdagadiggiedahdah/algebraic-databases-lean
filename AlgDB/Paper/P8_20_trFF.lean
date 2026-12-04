import AlgDB.Paper.P8_20_trFun

/-!
# P8.20, step 1: `trFun` is fully faithful (sub-lemmas)
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace P8_20

variable (R S : Schema 𝒯)

/-- `φ_t` of a triple morphism is forced by `commα`. -/
theorem phit_eq {X Y : BimTriple R S} (f : X ⟶ Y) : f.φt = X.α.inv ≫ Y.α.hom := by
  rw [← f.commα, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **Sub-lemma P8_20_trFF.faithful (easy).** `φ_t` is determined by `commα`
(`φ_t = α_X⁻¹ ≫ α_Y`), and `φ_o` is the image. -/
theorem trFun_faithful : (trFun R S).Faithful where
  map_injective {X Y f g} h := by
    have ho : f.φo = g.φo := by
      have h' : ((trFun R S).map f).right = ((trFun R S).map g).right := by rw [h]
      exact h'
    exact BimTriple.Hom.ext ho (by rw [phit_eq (R := R) (S := S) f, phit_eq (R := R) (S := S) g])

/-- Pointwise form of `ψ.w` for an arbitrary `ψo`. -/
theorem trHom_w_pt' {X Y : BimTriple R S} (ψo : X.Mo ⟶ Y.Mo)
    (hw : trHom X ≫ (restrictTFun R S).map ψo = trHom Y) (e : R.E) (t : 𝒯)
    (o : (R.O.obj (op e)).obj t) :
    (ψo.app (op e)).hom.app (S.ιT.obj t) (mrElt X e t o) = mrElt Y e t o := by
  have h := congrArg (fun n : R.O ⟶ (restrictTFun R S).obj Y.Mo =>
    ConcreteCategory.hom (C := Type u) ((n.app (op e)).app t) o) hw
  exact h

/-- **Sub-lemma P8_20_trFF.full (medium).** Given `ψ : trFun X ⟶ trFun Y`, take
`φ_o := ψ.right`, `φ_t := X.α.inv ≫ Y.α.hom`; `commr` follows from `ψ.w` by Yoneda
(`Bimodule.yE` is a bijection, so two maps out of `y(t)` agree iff their `yE` agree). -/
theorem trFun_full : (trFun R S).Full where
  map_surjective {X Y} ψ := by
    have hu : ∀ t : 𝒯, X.α.hom.app (op t) ≫ (X.α.inv ≫ Y.α.hom).app (op t) = Y.α.hom.app (op t) :=
      fun t => by simp
    refine ⟨⟨ψ.right, X.α.inv ≫ Y.α.hom, by rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp], ?_⟩, ?_⟩
    · intro e t o
      have hR : X.α.hom.app (op t) ≫ (X.α.inv ≫ Y.α.hom).app (op t) ≫ Y.Mr e t o =
          Y.α.hom.app (op t) ≫ Y.Mr e t o := by
        rw [← Category.assoc, hu t]
      have : IsIso (X.α.hom.app (op t)) := inferInstance
      apply (cancel_epi (X.α.hom.app (op t))).1
      apply (Bimodule.yE (X := Y.Mo.obj (op e)) (op (S.ιT.obj t))).injective
      rw [hR, ← Category.assoc, Bimodule.yE_comp]
      exact trHom_w_pt' (R := R) (S := S) ψ.right ψ.w e t o
    · ext
      rfl

end P8_20

end AlgDB
