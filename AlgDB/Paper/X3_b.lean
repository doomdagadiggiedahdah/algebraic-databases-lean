import AlgDB.Paper.S3_8

/-!
# X3.b: `Λ×_N` is a left adjoint and extends `N`

Blueprint row X3.b (paper §3.8, implicit; the "nerve–realisation" adjunction, reused for
Prop 8.6 and the coend formula of Prop 7.4). For `N : 𝒟ᵒᵖ → 𝒯-Alg`:
* `Λ×_N ⊣ A ↦ 𝒯-Alg(N –, A)`;
* `Λ×_N ∘ y ≅ N`, where `y : 𝒟ᵒᵖ → Set^𝒟` is co-Yoneda.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {𝒟 : Type u} [SmallCategory 𝒟]

attribute [local instance] alg_hasColimits

/-- The nerve `A ↦ 𝒯-Alg(N –, A) : 𝒯-Alg ⥤ Set^𝒟`. -/
def nerveAlg (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) : Alg 𝒯 ⥤ (𝒟 ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj N.rightOp

/-- **X3.b (adjunction).** `Λ×_N ⊣ 𝒯-Alg(N –, –)`. -/
theorem lambdaTimes_adj (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) : Nonempty (lambdaTimes N ⊣ nerveAlg N) := by
  -- `Λ×_N = Lan_y N` is pointwise, so `Λ×_N P` is the colimit of `N` over `y ↓ P`;
  -- maps out of it are cocones, i.e. families `P d → 𝒯-Alg(N d, A)`, natural in `d`.
  let K : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u := coyoneda
  let L := lambdaTimes N
  let α : N ⟶ K ⋙ L := K.leftKanExtensionUnit N
  let hP := fun P => Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit K N P
  -- elements of the nerve are algebra maps
  let up : ∀ {A d}, (N.obj (op d) ⟶ A) → ((nerveAlg N).obj A).obj d := fun f => f
  let dn : ∀ {A d}, ((nerveAlg N).obj A).obj d → (N.obj (op d) ⟶ A) := fun f => f
  have hmap : ∀ {A d d'} (f : d ⟶ d') (y : ((nerveAlg N).obj A).obj d),
      dn (((nerveAlg N).obj A).map f y) = N.map f.op ≫ dn y := fun _ _ => rfl
  have hmapR : ∀ {A A' d} (k : A ⟶ A') (y : ((nerveAlg N).obj A).obj d),
      dn (((nerveAlg N).map k).app d y) = dn y ≫ k := fun _ _ => rfl
  let toF : ∀ P A, (L.obj P ⟶ A) → (P ⟶ (nerveAlg N).obj A) := fun P A h =>
    { app := fun d => TypeCat.ofHom fun x => up (α.app (op d) ≫ L.map (coyonedaEquiv.symm x) ≫ h)
      naturality := fun d d' f => by
        ext x
        change up _ = ((nerveAlg N).obj A).map f (up _)
        apply (show Function.Injective (@dn A d') from fun _ _ h => h)
        rw [hmap]
        change α.app (op d') ≫ L.map (coyonedaEquiv.symm (P.map f x)) ≫ h =
          N.map f.op ≫ α.app (op d) ≫ L.map (coyonedaEquiv.symm x) ≫ h
        rw [coyonedaEquiv_symm_map, L.map_comp, ← Category.assoc (N.map f.op), α.naturality f.op]
        simp only [Category.assoc, Functor.comp_map]
        rfl }
  have htoF : ∀ P A h d x, dn ((toF P A h).app d x) =
      α.app (op d) ≫ L.map (coyonedaEquiv.symm x) ≫ h := fun _ _ _ _ _ => rfl
  let cc : ∀ P A, (P ⟶ (nerveAlg N).obj A) → Cocone (CostructuredArrow.proj K P ⋙ N) :=
    fun P A g =>
      { pt := A
        ι :=
          { app := fun j => dn (g.app j.left.unop (coyonedaEquiv j.hom))
            naturality := fun j j' m => by
              change N.map m.left ≫ dn (g.app j'.left.unop (coyonedaEquiv j'.hom)) =
                dn (g.app j.left.unop (coyonedaEquiv j.hom)) ≫ 𝟙 A
              rw [Category.comp_id, ← CostructuredArrow.w m]
              change _ = dn (g.app j.left.unop (coyonedaEquiv (K.map m.left ≫ j'.hom)))
              rw [show K.map m.left = coyoneda.map m.left.unop.op from rfl,
                ← coyonedaEquiv_naturality, NatTrans.naturality_apply, hmap]
              rfl } }
  let invF : ∀ P A, (P ⟶ (nerveAlg N).obj A) → (L.obj P ⟶ A) := fun P A g =>
    (hP P).desc (cc P A g)
  have hfac : ∀ P A (g : P ⟶ (nerveAlg N).obj A) (j : CostructuredArrow K P),
      α.app j.left ≫ L.map j.hom ≫ invF P A g = dn (g.app j.left.unop (coyonedaEquiv j.hom)) := by
    intro P A g j
    have := (hP P).fac (cc P A g) j
    rw [← Category.assoc]
    exact this
  have hleft : ∀ P A (h : L.obj P ⟶ A), invF P A (toF P A h) = h := by
    intro P A h
    refine (hP P).hom_ext fun j => ?_
    change (α.app j.left ≫ L.map j.hom) ≫ _ = (α.app j.left ≫ L.map j.hom) ≫ h
    rw [Category.assoc, hfac, htoF]
    simp
  have hright : ∀ P A (g : P ⟶ (nerveAlg N).obj A), toF P A (invF P A g) = g := by
    intro P A g
    ext d x
    apply (show Function.Injective (@dn A d) from fun _ _ h => h)
    change dn ((toF P A (invF P A g)).app d x) = dn (g.app d x)
    rw [htoF]
    have := hfac P A g (CostructuredArrow.mk (coyonedaEquiv.symm x))
    simpa using this
  let e : ∀ P A, (L.obj P ⟶ A) ≃ (P ⟶ (nerveAlg N).obj A) := fun P A =>
    ⟨toF P A, invF P A, hleft P A, hright P A⟩
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := fun {P' P A} f g => ?_
      homEquiv_naturality_right := fun {P A A'} h k => ?_ }⟩
  · rw [Equiv.symm_apply_eq]
    conv_lhs => rw [← (e P A).apply_symm_apply g]
    ext d x
    apply (show Function.Injective (@dn A d) from fun _ _ h => h)
    change dn ((toF P A _).app d (f.app d x)) = dn ((toF P' A _).app d x)
    rw [htoF, htoF]
    have hc : coyonedaEquiv.symm (f.app d x) = coyonedaEquiv.symm x ≫ f :=
      coyonedaEquiv.injective (by rw [coyonedaEquiv_comp]; simp)
    rw [hc, L.map_comp, Category.assoc]
  · ext d x
    apply (show Function.Injective (@dn A' d) from fun _ _ h => h)
    change dn ((toF P A' _).app d x) = dn (((nerveAlg N).map k).app d ((toF P A h).app d x))
    rw [hmapR, htoF, htoF]
    simp

/-- **X3.b (extension).** `Λ×_N ∘ y ≅ N`. -/
theorem coyoneda_comp_lambdaTimes (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) :
    Nonempty (coyoneda ⋙ lambdaTimes N ≅ N) :=
  -- `coyoneda` is fully faithful, so the unit of `Lan_y` is an isomorphism.
  ⟨(asIso ((coyoneda : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u).lanUnit.app N)).symm⟩

end AlgDB
