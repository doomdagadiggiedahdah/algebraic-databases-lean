import AlgDB.Paper.S8_5
import AlgDB.Paper.LanCoyoneda

/-!
# 8.5, formula (35): `Λ_M(I) ≅ ∫^r R-Inst(y r, I)·M(r) ≅ ∫^r I(r)·M(r)`

Paper, Section 8.5, display (35), l.4094-4101 (paraphrased; `ref/paper.txt`). Λ_M(I) is the coend
∫^{r∈R̃} R-Inst(y(r), I) · M(r), which is isomorphic to ∫^{r∈R̃} I(r) · M(r); here · is the set-theoretic
copower on S-Inst.

Mapping (paper -> Lean):
* `Λ_M`                -> `M.Lambda` (S8_5; pointwise Lan of `M.M` along `yInst R`)
* `I`                  -> `I : Instance R`
* `r ∈ R̃`              -> `r : R.Collage`;  `y(r)` -> `(yInst R).obj (op r)`
* `M(r)`               -> `M.M.obj (op r) : Instance S`  (weak bimodule, DB.5)
* `R-Inst(y r, I)`     -> `((yInst R).rightOp ⋙ yoneda.obj I).obj r : Type u`
* `I(r)`               -> `I.obj.obj r`
* copower `X · A`      -> `∐ (fun _ : X => A)` (via `sigmaConst`, as in `Paper.copowerIntegrand`)
* `∫^r F(r,r)`         -> Mathlib `Limits.coend F`, integrand `(r', r) ↦ X(r) · M(r')`
Everything lands in `Instance S`, the same category as `M.Lambda.obj I`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

attribute [local instance] instance_hasColimits

namespace Bimodule

variable {R S : Schema 𝒯} (M : Bimodule R S)

/-- The set-valued functor `r ↦ R-Inst(y r, I)` on `R̃` (first factor in (35)). -/
noncomputable def homYFun (R : Schema 𝒯) (I : Instance R) : R.Collage ⥤ Type u :=
  (yInst R).rightOp ⋙ yoneda.obj I


/-- Core of (35): if `X : R̃ ⥤ Set` has natural bijections `R-Inst(y r, I) ≃ X(r)` then
`Λ_M(I) ≅ ∫^r X(r) · M(r)`.  (Adaptation of `LanCoyo.coendIso` to `yInst`.) -/
noncomputable def coendIsoOf (I : Instance R) (X : R.Collage ⥤ Type u)
    (e : ∀ d : R.Collage, ((yInst R).obj (op d) ⟶ I) ≃ X.obj d)
    (he : ∀ {d d' : R.Collage} (g : d ⟶ d') (f : (yInst R).obj (op d) ⟶ I),
      e d' ((yInst R).map g.op ≫ f) = X.map g (e d f)) :
    M.Lambda.obj I ≅ coend (LanCoyo.integrand M.M X) := by
  let K := yInst R
  let N := M.M
  let L := M.Lambda
  let α : N ⟶ K ⋙ L := M.lambdaUnit
  let hP : IsColimit ((Functor.LeftExtension.mk L α).coconeAt I) :=
    (yInst R).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension M.M I
  let F := LanCoyo.integrand N X
  let ιs : ∀ (d : R.Collage) (x : X.obj d), N.obj (op d) ⟶ coend F := fun d x =>
    Sigma.ι (fun _ : X.obj d => N.obj (op d)) x ≫ coend.ι F d
  have hιs : ∀ {d d' : R.Collage} (g : d ⟶ d') (x : X.obj d),
      N.map g.op ≫ ιs d x = ιs d' (X.map g x) := by
    intro d d' g x
    have h := Sigma.ι (fun _ : X.obj d => N.obj (op d')) x ≫= coend.condition F g
    simp only [F, LanCoyo.integrand] at h
    simpa [ιs] using h
  let cφ : Cocone (CostructuredArrow.proj K I ⋙ N) :=
    { pt := coend F
      ι :=
        { app := fun j => ιs j.left.unop (e _ j.hom)
          naturality := fun j j' m => by
            change N.map m.left ≫ ιs j'.left.unop (e _ j'.hom) =
              ιs j.left.unop (e _ j.hom) ≫ 𝟙 _
            rw [Category.comp_id, ← CostructuredArrow.w m]
            change _ = ιs j.left.unop (e _ (K.map m.left ≫ j'.hom))
            rw [show K.map m.left = (yInst R).map m.left.unop.op from rfl,
              he m.left.unop j'.hom, ← hιs]
            rfl } }
  let φ : L.obj I ⟶ coend F := hP.desc cφ
  have hφ : ∀ j : CostructuredArrow K I,
      α.app j.left ≫ L.map j.hom ≫ φ = ιs j.left.unop (e _ j.hom) := by
    intro j
    have := hP.fac cφ j
    rw [← Category.assoc]
    exact this
  let leg : ∀ (d : R.Collage) (x : X.obj d), N.obj (op d) ⟶ L.obj I := fun d x =>
    α.app (op d) ≫ L.map ((e d).symm x)
  have hleg : ∀ {d d' : R.Collage} (g : d ⟶ d') (x : X.obj d),
      N.map g.op ≫ leg d x = leg d' (X.map g x) := by
    intro d d' g x
    simp only [leg]
    have : (e d').symm (X.map g x) = K.map g.op ≫ (e d).symm x := by
      apply (e d').injective
      rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
    rw [this, L.map_comp, ← Category.assoc (N.map g.op), α.naturality g.op]
    simp only [Category.assoc, Functor.comp_map]
  let ψ : coend F ⟶ L.obj I :=
    coend.desc (fun d => Sigma.desc (fun x => leg d x)) (fun d d' g => by
      apply Sigma.hom_ext
      intro x
      simp only [F, LanCoyo.integrand]
      simpa using hleg g x)
  have hψ : ∀ d x, ιs d x ≫ ψ = leg d x := by
    intro d x
    simp [ιs, ψ]
  refine ⟨φ, ψ, ?_, ?_⟩
  · refine hP.hom_ext fun j => ?_
    change (α.app j.left ≫ L.map j.hom) ≫ _ = (α.app j.left ≫ L.map j.hom) ≫ 𝟙 _
    have h := hφ j =≫ ψ
    simp only [Category.assoc] at h
    rw [Category.assoc, h, hψ]
    simp [leg]
  · refine coend.hom_ext (fun d => ?_)
    apply Sigma.hom_ext
    intro x
    have h1 := hψ d x
    have h2 := hφ (CostructuredArrow.mk ((e d).symm x))
    simp only [ιs] at h1 ⊢
    simp only [Category.assoc] at h1 ⊢
    rw [reassoc_of% h1, Category.comp_id]
    simpa [leg] using h2

/-- Yoneda for `y`, as an iso of functors on `R̃`: `R-Inst(y r, I) ≅ I(r)`. -/
noncomputable def homYIso (I : Instance R) : homYFun R I ≅ I.obj :=
  (yInstYoneda R).app I

/-- **(35), first iso.** `Λ_M(I) ≅ ∫^r R-Inst(y r, I) · M(r)`, coend in `S-Inst`
(Mathlib `Limits.coend`, integrand `(r', r) ↦ R-Inst(y r, I) · M(r')`). -/
noncomputable def lambda_coend_iso_hom (I : Instance R) :
    M.Lambda.obj I ≅ coend (LanCoyo.integrand M.M (homYFun R I)) :=
  M.coendIsoOf I (homYFun R I) (fun _ => Equiv.refl _) (fun _ _ => rfl)

/-- **(35), final form.** `Λ_M(I) ≅ ∫^r I(r) · M(r)`, coend in `S-Inst`
(Mathlib `Limits.coend`, integrand `(r', r) ↦ I(r) · M(r')`; `I(r)` is `I.obj.obj r`). -/
noncomputable def lambda_coend_iso (I : Instance R) :
    M.Lambda.obj I ≅ coend (LanCoyo.integrand M.M I.obj) :=
  M.coendIsoOf I I.obj (fun d => ((homYIso I).app d).toEquiv)
    (fun g f => NatTrans.naturality_apply (homYIso I).hom g f)

/-- The middle step of (35) (Yoneda: `R-Inst(y r, I) ≅ I(r)`), as an iso of coends. -/
noncomputable def coend_hom_iso (I : Instance R) :
    coend (LanCoyo.integrand M.M (homYFun R I)) ≅ coend (LanCoyo.integrand M.M I.obj) :=
  (M.lambda_coend_iso_hom I).symm ≪≫ M.lambda_coend_iso I

end Bimodule

end AlgDB
