import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.End

/-!
# Helper: left Kan extension along co-Yoneda (w-reflect, used by S2.2, S3.8, X3.c)

For a cocomplete `E` and `N : Jᵒᵖ ⥤ E`, the realisation `Lan_y N : Set^J ⥤ E`:
* is left adjoint to the nerve `e ↦ E(N –, e)`;
* sends `I` to the coend `∫^j I(j) · N(j)`.
-/

universe u u₁

namespace AlgDB.LanCoyo

open CategoryTheory Limits Opposite

variable {J : Type u} [SmallCategory J] {E : Type u₁} [Category.{u} E] [HasColimitsOfSize.{u, u} E]

/-- The nerve `e ↦ E(N –, e) : E ⥤ Set^J`. -/
def nerve (N : Jᵒᵖ ⥤ E) : E ⥤ (J ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj N.rightOp

/-- `Lan_y N ⊣ nerve N`. -/
noncomputable def adj (N : Jᵒᵖ ⥤ E) :
    (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj N ⊣ nerve N := by
  let K : Jᵒᵖ ⥤ J ⥤ Type u := coyoneda
  let L := K.lan.obj N
  let α : N ⟶ K ⋙ L := K.leftKanExtensionUnit N
  let hP := fun P => Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit K N P
  let up : ∀ {A d}, (N.obj (op d) ⟶ A) → ((nerve N).obj A).obj d := fun f => f
  let dn : ∀ {A d}, ((nerve N).obj A).obj d → (N.obj (op d) ⟶ A) := fun f => f
  have hmap : ∀ {A d d'} (f : d ⟶ d') (y : ((nerve N).obj A).obj d),
      dn (((nerve N).obj A).map f y) = N.map f.op ≫ dn y := fun _ _ => rfl
  have hmapR : ∀ {A A' d} (k : A ⟶ A') (y : ((nerve N).obj A).obj d),
      dn (((nerve N).map k).app d y) = dn y ≫ k := fun _ _ => rfl
  let toF : ∀ P A, (L.obj P ⟶ A) → (P ⟶ (nerve N).obj A) := fun P A h =>
    { app := fun d => TypeCat.ofHom fun x => up (α.app (op d) ≫ L.map (coyonedaEquiv.symm x) ≫ h)
      naturality := fun d d' f => by
        ext x
        change up _ = ((nerve N).obj A).map f (up _)
        apply (show Function.Injective (@dn A d') from fun _ _ h => h)
        rw [hmap]
        change α.app (op d') ≫ L.map (coyonedaEquiv.symm (P.map f x)) ≫ h =
          N.map f.op ≫ α.app (op d) ≫ L.map (coyonedaEquiv.symm x) ≫ h
        rw [coyonedaEquiv_symm_map, L.map_comp, ← Category.assoc (N.map f.op), α.naturality f.op]
        simp only [Category.assoc, Functor.comp_map]
        rfl }
  have htoF : ∀ P A h d x, dn ((toF P A h).app d x) =
      α.app (op d) ≫ L.map (coyonedaEquiv.symm x) ≫ h := fun _ _ _ _ _ => rfl
  let cc : ∀ P A, (P ⟶ (nerve N).obj A) → Cocone (CostructuredArrow.proj K P ⋙ N) :=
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
  let invF : ∀ P A, (P ⟶ (nerve N).obj A) → (L.obj P ⟶ A) := fun P A g =>
    (hP P).desc (cc P A g)
  have hfac : ∀ P A (g : P ⟶ (nerve N).obj A) (j : CostructuredArrow K P),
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
  have hright : ∀ P A (g : P ⟶ (nerve N).obj A), toF P A (invF P A g) = g := by
    intro P A g
    ext d x
    apply (show Function.Injective (@dn A d) from fun _ _ h => h)
    change dn ((toF P A (invF P A g)).app d x) = dn (g.app d x)
    rw [htoF]
    have := hfac P A g (CostructuredArrow.mk (coyonedaEquiv.symm x))
    simpa using this
  let e : ∀ P A, (L.obj P ⟶ A) ≃ (P ⟶ (nerve N).obj A) := fun P A =>
    ⟨toF P A, invF P A, hleft P A, hright P A⟩
  refine Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := fun {P' P A} f g => ?_
      homEquiv_naturality_right := fun {P A A'} h k => ?_ }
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
    change dn ((toF P A' _).app d x) = dn (((nerve N).map k).app d ((toF P A h).app d x))
    rw [hmapR, htoF, htoF]
    simp

instance preservesColimits (N : Jᵒᵖ ⥤ E) :
    PreservesColimitsOfSize.{u, u} ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj N) :=
  (adj N).leftAdjoint_preservesColimits

/-- `Lan_y N ∘ y ≅ N`. -/
noncomputable def unitIso (N : Jᵒᵖ ⥤ E) :
    (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u) ⋙ (coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj N ≅ N :=
  (asIso ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lanUnit.app N)).symm

/-- The copower integrand `(j', j) ↦ I(j) · N(j')`. -/
noncomputable abbrev integrand (N : Jᵒᵖ ⥤ E) (I : J ⥤ Type u) : Jᵒᵖ ⥤ J ⥤ E :=
  N ⋙ sigmaConst ⋙ (Functor.whiskeringLeft J (Type u) E).obj I

/-- `(Lan_y N) I ≅ ∫^j I(j) · N(j)`. -/
noncomputable def coendIso (N : Jᵒᵖ ⥤ E) (I : J ⥤ Type u) :
    ((coyoneda : Jᵒᵖ ⥤ J ⥤ Type u).lan.obj N).obj I ≅ coend (integrand N I) := by
  let K : Jᵒᵖ ⥤ J ⥤ Type u := coyoneda
  let L := K.lan.obj N
  let α : N ⟶ K ⋙ L := K.leftKanExtensionUnit N
  let hP := Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit K N I
  let F := integrand N I
  let ιs : ∀ (d : J) (x : I.obj d), N.obj (op d) ⟶ coend F := fun d x =>
    Sigma.ι (fun _ : I.obj d => N.obj (op d)) x ≫ coend.ι F d
  have hιs : ∀ {d d' : J} (g : d ⟶ d') (x : I.obj d),
      N.map g.op ≫ ιs d x = ιs d' (I.map g x) := by
    intro d d' g x
    have h := Sigma.ι (fun _ : I.obj d => N.obj (op d')) x ≫= coend.condition F g
    simp only [F, integrand] at h
    simpa [ιs] using h
  let cφ : Cocone (CostructuredArrow.proj K I ⋙ N) :=
    { pt := coend F
      ι :=
        { app := fun j => ιs j.left.unop (coyonedaEquiv j.hom)
          naturality := fun j j' m => by
            change N.map m.left ≫ ιs j'.left.unop (coyonedaEquiv j'.hom) =
              ιs j.left.unop (coyonedaEquiv j.hom) ≫ 𝟙 _
            rw [Category.comp_id, ← CostructuredArrow.w m]
            change _ = ιs j.left.unop (coyonedaEquiv (K.map m.left ≫ j'.hom))
            rw [show K.map m.left = coyoneda.map m.left.unop.op from rfl,
              ← coyonedaEquiv_naturality, ← hιs]
            rfl } }
  let φ : L.obj I ⟶ coend F := hP.desc cφ
  have hφ : ∀ j : CostructuredArrow K I,
      α.app j.left ≫ L.map j.hom ≫ φ = ιs j.left.unop (coyonedaEquiv j.hom) := by
    intro j
    have := hP.fac cφ j
    rw [← Category.assoc]
    exact this
  let leg : ∀ (d : J) (x : I.obj d), N.obj (op d) ⟶ L.obj I := fun d x =>
    α.app (op d) ≫ L.map (coyonedaEquiv.symm x)
  have hleg : ∀ {d d' : J} (g : d ⟶ d') (x : I.obj d),
      N.map g.op ≫ leg d x = leg d' (I.map g x) := by
    intro d d' g x
    simp only [leg]
    rw [coyonedaEquiv_symm_map, L.map_comp, ← Category.assoc (N.map g.op), α.naturality g.op]
    simp only [Category.assoc, Functor.comp_map]
    rfl
  let ψ : coend F ⟶ L.obj I :=
    coend.desc (fun d => Sigma.desc (fun x => leg d x)) (fun d d' g => by
      apply Sigma.hom_ext
      intro x
      simp only [F, integrand]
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
  · ext d
    apply Sigma.hom_ext
    intro x
    have h1 := hψ d x
    have h2 := hφ (CostructuredArrow.mk (coyonedaEquiv.symm x))
    simp only [ιs] at h1 ⊢
    simp only [Category.assoc] at h1 ⊢
    rw [reassoc_of% h1, Category.comp_id]
    simpa [leg] using h2


/-- The nerve `e ↦ E(N –, e) : E ⥤ Set^{Jᵒᵖ}` for `N : J ⥤ E`. -/
def nerve' (N : J ⥤ E) : E ⥤ (Jᵒᵖ ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj N.op

/-- `Lan_y N ⊣ nerve' N` (Yoneda version). -/
noncomputable def adj' (N : J ⥤ E) :
    (yoneda : J ⥤ Jᵒᵖ ⥤ Type u).lan.obj N ⊣ nerve' N := by
  let K : J ⥤ Jᵒᵖ ⥤ Type u := yoneda
  let L := K.lan.obj N
  let α : N ⟶ K ⋙ L := K.leftKanExtensionUnit N
  let hP := fun P => Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit K N P
  let up : ∀ {A d}, (N.obj (unop d) ⟶ A) → ((nerve' N).obj A).obj d := fun f => f
  let dn : ∀ {A d}, ((nerve' N).obj A).obj d → (N.obj (unop d) ⟶ A) := fun f => f
  have hmap : ∀ {A d d'} (f : d ⟶ d') (y : ((nerve' N).obj A).obj d),
      dn (((nerve' N).obj A).map f y) = N.map f.unop ≫ dn y := fun _ _ => rfl
  have hmapR : ∀ {A A' d} (k : A ⟶ A') (y : ((nerve' N).obj A).obj d),
      dn (((nerve' N).map k).app d y) = dn y ≫ k := fun _ _ => rfl
  let toF : ∀ P A, (L.obj P ⟶ A) → (P ⟶ (nerve' N).obj A) := fun P A h =>
    { app := fun d => TypeCat.ofHom fun x =>
        up (α.app (unop d) ≫ L.map (yonedaEquiv.symm x) ≫ h)
      naturality := fun d d' f => by
        ext x
        change up _ = ((nerve' N).obj A).map f (up _)
        apply (show Function.Injective (@dn A d') from fun _ _ h => h)
        rw [hmap]
        change α.app (unop d') ≫ L.map (yonedaEquiv.symm (P.map f x)) ≫ h =
          N.map f.unop ≫ α.app (unop d) ≫ L.map (yonedaEquiv.symm x) ≫ h
        rw [yonedaEquiv_symm_map, L.map_comp, ← Category.assoc (N.map f.unop),
          α.naturality f.unop]
        simp only [Category.assoc, Functor.comp_map]
        rfl }
  have htoF : ∀ P A h d x, dn ((toF P A h).app d x) =
      α.app (unop d) ≫ L.map (yonedaEquiv.symm x) ≫ h := fun _ _ _ _ _ => rfl
  let cc : ∀ P A, (P ⟶ (nerve' N).obj A) → Cocone (CostructuredArrow.proj K P ⋙ N) :=
    fun P A g =>
      { pt := A
        ι :=
          { app := fun j => dn (g.app (op j.left) (yonedaEquiv j.hom))
            naturality := fun j j' m => by
              change N.map m.left ≫ dn (g.app (op j'.left) (yonedaEquiv j'.hom)) =
                dn (g.app (op j.left) (yonedaEquiv j.hom)) ≫ 𝟙 A
              rw [Category.comp_id, ← CostructuredArrow.w m]
              change _ = dn (g.app (op j.left) (yonedaEquiv (K.map m.left ≫ j'.hom)))
              rw [show K.map m.left = yoneda.map m.left from rfl,
                ← yonedaEquiv_naturality, NatTrans.naturality_apply, hmap]
              rfl } }
  let invF : ∀ P A, (P ⟶ (nerve' N).obj A) → (L.obj P ⟶ A) := fun P A g =>
    (hP P).desc (cc P A g)
  have hfac : ∀ P A (g : P ⟶ (nerve' N).obj A) (j : CostructuredArrow K P),
      α.app j.left ≫ L.map j.hom ≫ invF P A g = dn (g.app (op j.left) (yonedaEquiv j.hom)) := by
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
  have hright : ∀ P A (g : P ⟶ (nerve' N).obj A), toF P A (invF P A g) = g := by
    intro P A g
    ext d x
    apply (show Function.Injective (@dn A d) from fun _ _ h => h)
    change dn ((toF P A (invF P A g)).app d x) = dn (g.app d x)
    rw [htoF]
    have := hfac P A g (CostructuredArrow.mk (yonedaEquiv.symm x))
    simpa using this
  let e : ∀ P A, (L.obj P ⟶ A) ≃ (P ⟶ (nerve' N).obj A) := fun P A =>
    ⟨toF P A, invF P A, hleft P A, hright P A⟩
  refine Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := fun {P' P A} f g => ?_
      homEquiv_naturality_right := fun {P A A'} h k => ?_ }
  · rw [Equiv.symm_apply_eq]
    conv_lhs => rw [← (e P A).apply_symm_apply g]
    ext d x
    apply (show Function.Injective (@dn A d) from fun _ _ h => h)
    change dn ((toF P A _).app d (f.app d x)) = dn ((toF P' A _).app d x)
    rw [htoF, htoF]
    have hc : yonedaEquiv.symm (f.app d x) = yonedaEquiv.symm x ≫ f :=
      yonedaEquiv.injective (by rw [yonedaEquiv_comp]; simp)
    rw [hc, L.map_comp, Category.assoc]
  · ext d x
    apply (show Function.Injective (@dn A' d) from fun _ _ h => h)
    change dn ((toF P A' _).app d x) = dn (((nerve' N).map k).app d ((toF P A h).app d x))
    rw [hmapR, htoF, htoF]
    simp

instance preservesColimits' (N : J ⥤ E) :
    PreservesColimitsOfSize.{u, u} ((yoneda : J ⥤ Jᵒᵖ ⥤ Type u).lan.obj N) :=
  (adj' N).leftAdjoint_preservesColimits

end AlgDB.LanCoyo
