import AlgDB.Paper.S8_29
import AlgDB.Paper.R8_15d
import AlgDB.Paper.DB_5
import AlgDB.Paper.P8_20
import AlgDB.Paper.X3_c
import AlgDB.Paper.LanCoyoneda
import AlgDB.Paper.E2_12_paper

/-!
# Example 8.21 (as printed): units, companions and conjoints as tuples

`ref/paper.txt` lines 4777-4833:

Paper, Example 8.21, as printed. The unit bimodule U_R : R ⇸ R has components (44): (U_R)_e = R̂_e (the hom profunctor), (U_R)_t = R_o, (U_R)_r = id, and (U_R)_o = id, the action R̂_e ⊙ R_o → R_o. For F = (F_e, F_o) : R → S, the companion has F̂_e = (F_e)^, F̂_t = F̂_e ⊙ S_o, F̂_r = F_o, F̂_o = id, and the conjoint has F̌_e = (F_e)ˇ, F̌_t = S_o, F̌_r = id, F̌_o the action (x,o) ↦ S_o(x)(F_o o). The 2-cells F̂_o and F̌_o are those of Section 2.11 for ℙrof.

Modelling: the printed tuples are `BimTuple` values (Prop 8.20, `P8_20_defs`):
`E8_21_paper_unitTuple`, `E8_21_paper_companionTuple`, `E8_21_paper_conjointTuple`.
Prop 8.20 only asserts an equivalence `e : Bimodule R S ≌ BimTuple R S` compatible with
`M_e = M_ee`, `M_t = M_et` (`bimodule_equiv_tuple`), so each statement is: for such an `e`
(`E8_21_paper_IsTupleEquiv`), `e` carries the bimodule to an object isomorphic (in `BimTuple`)
to the printed tuple.  The existence of such an `e` is `bimodule_equiv_tuple`.
The `t`-component of the companion is `leftTensor F̂_e S_o` (as printed), with the co-Yoneda iso
`E8_21_paper_coYonedaIso` a separate lemma.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite Bimodule Limits

attribute [local instance] alg_hasColimits

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

/-- `e` is an equivalence as in Prop 8.20 (same compatibility clauses as `bimodule_equiv_tuple`). -/
def E8_21_paper_IsTupleEquiv (R S : Schema 𝒯) (e : Bimodule R S ≌ BimTuple R S) : Prop :=
  Nonempty (e.functor ⋙ BimTuple.projMe ≅
    Bimodule.forget R S ⋙ (Functor.whiskeringLeft _ _ _).obj R.ιE.op ⋙
      (Functor.whiskeringRight _ _ _).obj (restrictE S)) ∧
  Nonempty (e.functor ⋙ BimTuple.projMt ⋙ (Functor.whiskeringRight _ _ _).obj (IsAlg 𝒯).ι ≅
    Bimodule.forget R S ⋙ (Functor.whiskeringLeft _ _ _).obj R.ιE.op ⋙
      (Functor.whiskeringRight _ _ _).obj (restrictT S))

/-- Prop 8.20 provides such an `e`. -/
theorem E8_21_paper_exists_tupleEquiv (R S : Schema 𝒯) :
    ∃ e : Bimodule R S ≌ BimTuple R S, E8_21_paper_IsTupleEquiv R S e :=
  bimodule_equiv_tuple R S

/-! ### Co-Yoneda -/

/-- **Co-Yoneda iso** `F̂_e ⊙ S_o ≅ F_eᵒᵖ ⋙ S_o` (as algebraic profunctors `R_e ⇸ Type`),
the whiskering by `F_eᵒᵖ` of `Lan_y N ∘ y ≅ N`. -/
noncomputable def E8_21_paper_coYonedaIso (F : SchemaMapping R S) :
    leftTensor (F.E.op ⋙ coyoneda) S.OAlg ≅ F.E.op ⋙ S.OAlg :=
  Functor.isoWhiskerLeft F.E.op (LanCoyo.unitIso S.OAlg)

/-- Co-Yoneda for the identity (`R̂_e ⊙ R_o ≅ R_o`). -/
noncomputable def E8_21_paper_coYonedaUnitIso (R : Schema 𝒯) :
    leftTensor (coyoneda : R.Eᵒᵖ ⥤ R.E ⥤ Type u) R.OAlg ≅ R.OAlg :=
  LanCoyo.unitIso R.OAlg

/-- The `t`-component of the companion is `F̂_e ⊙ S_o`, which co-Yoneda identifies with
`F_eᵒᵖ ⋙ S_o`. -/
theorem E8_21_paper_coYoneda (F : SchemaMapping R S) :
    Nonempty (leftTensor (Paper.repFrom F.E) S.OAlg ≅ F.E.op ⋙ S.OAlg) :=
  ⟨E8_21_paper_coYonedaIso F⟩

/-! ### The printed tuples -/

/-- `(U_R)` of (44): `(R̂_e, R_o, action R̂_e ⊙ R_o → R_o, id)`. -/
noncomputable def E8_21_paper_unitTuple (R : Schema 𝒯) : BimTuple R R where
  Me := coyoneda
  Mt := R.OAlg
  Mo := (E8_21_paper_coYonedaUnitIso R).hom
  Mr := eqToHom (by rfl)

/-- `F̂` of (⇓): `(F̂_e, F̂_e ⊙ S_o, id, F_o)`, with `F_o : R_o ⇒ F_eᵒᵖ ⋙ S_o` pushed along
the co-Yoneda iso into `F̂_e ⊙ S_o`. -/
noncomputable def E8_21_paper_companionTuple (F : SchemaMapping R S) : BimTuple R S where
  Me := Paper.repFrom F.E
  Mt := leftTensor (Paper.repFrom F.E) S.OAlg
  Mo := 𝟙 _
  Mr := F.O ≫ eqToHom (by rfl) ≫
    Functor.whiskerRight (E8_21_paper_coYonedaIso F).inv (IsAlg 𝒯).ι

/-- The insertion `N(r) → (M ⊗ N)(c)` of the generator `x ⊗ -` for `x ∈ M(c, r)`
(unit of `Lan_y N` followed by the map `y(r) → M(c, -)` classified by `x`). -/
noncomputable def E8_21_paper_ins {𝒞 𝒟 : Type u} [SmallCategory 𝒞] [SmallCategory 𝒟]
    (M : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u) (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) (c : 𝒞) (r : 𝒟)
    (x : (M.obj (op c)).obj r) : N.obj (op r) ⟶ (leftTensor M N).obj (op c) :=
  ((coyoneda : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u).lanUnit.app N).app (op r) ≫
    (lambdaTimes N).map (coyonedaEquiv.symm x)

/-- `F̌` of (⇑): `(F̌_e, S_o, action, id)` where the action `F̌_e ⊙ R_o → S_o` is the unique
map with `x ⊗ o ↦ S_o(x)(F_o o)`; here it is carried by `Mo` of a witness tuple `T`, see
`E8_21_paper_conjoint`. -/
def E8_21_paper_IsConjointAction (F : SchemaMapping R S)
    (μ : leftTensor (Paper.repTo F.E) R.OAlg ⟶ S.OAlg) : Prop :=
  ∀ (s : S.E) (r : R.E) (x : (((Paper.repTo F.E).obj (op s)).obj r)) (t : 𝒯)
    (o : (R.O.obj (op r)).obj t),
    (((IsAlg 𝒯).ι.map (E8_21_paper_ins (Paper.repTo F.E) R.OAlg s r x ≫ μ.app (op s))).app t) o =
      (S.O.map (show op (F.E.obj r) ⟶ op s from x.op)).app t ((F.O.app (op r)).app t o)


/-! ### Explicit equivalence of Prop 8.20 (replay with an explicit adjunction) -/

section Replay

open P8_20

/-- `Λ×_N ⊣ nerveAlg N` (copy of the proof of `lambdaTimes_adj`, as data, so that `homEquiv` is
computable). -/
noncomputable def E8_21p_adj {𝒟 : Type u} [SmallCategory 𝒟] (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) :
    lambdaTimes N ⊣ nerveAlg N := by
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
    change dn ((toF P A' _).app d x) = dn (((nerveAlg N).map k).app d ((toF P A h).app d x))
    rw [hmapR, htoF, htoF]
    simp

theorem E8_21p_adj_homEquiv {𝒟 : Type u} [SmallCategory 𝒟] (N : 𝒟ᵒᵖ ⥤ Alg 𝒯)
    (P : 𝒟 ⥤ Type u) (A : Alg 𝒯) (h : (lambdaTimes N).obj P ⟶ A) (d : 𝒟) (x : P.obj d) :
    (((E8_21p_adj N).homEquiv P A h).app d x : N.obj (op d) ⟶ A) =
      ((coyoneda : 𝒟ᵒᵖ ⥤ 𝒟 ⥤ Type u).lanUnit.app N).app (op d) ≫
        (lambdaTimes N).map (coyonedaEquiv.symm x) ≫ h := rfl

/-- Copy of the `BimTriple.ofBimodule` equivalence (proof inside `bimodule_equiv_triple`). -/
instance E8_21p_ofBim_isEq (R S : Schema 𝒯) :
    (BimTriple.ofBimodule (R := R) (S := S)).IsEquivalence := by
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
  exact ⟨‹_›, ‹_›, ‹_›⟩

noncomputable def E8_21p_e1 (R S : Schema 𝒯) : Bimodule R S ≌ BimTriple R S :=
  (BimTriple.ofBimodule (R := R) (S := S)).asEquivalence

noncomputable def E8_21p_e2 (R S : Schema 𝒯) : BimTriple R S ≌ BimPair R S := by
  have := trFun_faithful R S
  have := trFun_full R S
  have : (trFun R S).EssSurj := trFun_essSurj
  haveI : (trFun R S).IsEquivalence := { }
  exact (trFun R S).asEquivalence

noncomputable def E8_21p_eN (R S : Schema 𝒯) : (R.Eᵒᵖ ⥤ Instance S) ≌ NerveTriple R S := by
  have := nvFun_faithful R S
  have := nvFun_full R S
  have := nvFun_essSurj R S
  haveI : (nvFun R S).IsEquivalence := { }
  exact (nvFun R S).asEquivalence

universe v₁ v₂ v₃ u₁ u₂ u₃ in
/-- Explicit form of `structuredArrow_transport`. -/
noncomputable def E8_21p_transport {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {X : Type u₃} [Category.{v₃} X] (A : X) {P : C ⥤ X} {Q : D ⥤ X}
    (e : C ≌ D) (h : e.functor ⋙ Q ≅ P) : StructuredArrow A P ≌ StructuredArrow A Q :=
  haveI : (StructuredArrow.pre A e.functor Q).IsEquivalence := inferInstance
  (StructuredArrow.mapNatIso h.symm).trans (StructuredArrow.pre A e.functor Q).asEquivalence

/-- `Λ×_{S_o} ⊣ nerve`, whiskered over `R_eᵒᵖ`, explicit. -/
noncomputable abbrev E8_21p_adjW (R S : Schema 𝒯) :=
  (E8_21p_adj S.OAlg).whiskerRight R.Eᵒᵖ

noncomputable def E8_21p_toT {R S : Schema 𝒯} (X : NerveTriple R S) :
    leftTensor X.Me S.OAlg ⟶ X.Mt :=
  ((E8_21p_adjW R S).homEquiv X.Me X.Mt).symm X.Mo

noncomputable def E8_21p_toN {R S : Schema 𝒯} (X : TensorTriple R S) :
    X.Me ⟶ X.Mt ⋙ nerveAlg S.OAlg :=
  (E8_21p_adjW R S).homEquiv X.Me X.Mt X.Mo

theorem E8_21p_toT_comm {R S : Schema 𝒯} {X Y : NerveTriple R S} (f : X ⟶ Y) :
    E8_21p_toT X ≫ f.θt = leftTensorMapL f.θe S.OAlg ≫ E8_21p_toT Y := by
  have h1 := (E8_21p_adjW R S).homEquiv_naturality_right_symm (X := X.Me) (Y := X.Mt) (Y' := Y.Mt)
    X.Mo f.θt
  have h2 := (E8_21p_adjW R S).homEquiv_naturality_left_symm (X' := X.Me) (X := Y.Me) (Y := Y.Mt)
    f.θe Y.Mo
  have hc : X.Mo ≫ ((Functor.whiskeringRight R.Eᵒᵖ _ _).obj (nerveAlg S.OAlg)).map f.θt =
      f.θe ≫ Y.Mo := f.comm
  rw [hc] at h1
  exact h1.symm.trans h2

theorem E8_21p_toN_comm {R S : Schema 𝒯} {X Y : TensorTriple R S} (f : X ⟶ Y) :
    E8_21p_toN X ≫ Functor.whiskerRight f.θt (nerveAlg S.OAlg) = f.θe ≫ E8_21p_toN Y := by
  have h1 := (E8_21p_adjW R S).homEquiv_naturality_right (X := X.Me) (Y := X.Mt) (Y' := Y.Mt)
    X.Mo f.θt
  have h2 := (E8_21p_adjW R S).homEquiv_naturality_left (X' := X.Me) (X := Y.Me) (Y := Y.Mt)
    f.θe Y.Mo
  have hc : X.Mo ≫ f.θt =
      ((Functor.whiskeringRight R.Eᵒᵖ _ _).obj (lambdaTimes S.OAlg)).map f.θe ≫ Y.Mo := f.comm
  exact h1.symm.trans ((congrArg ((E8_21p_adjW R S).homEquiv X.Me Y.Mt) hc).trans h2)

noncomputable def E8_21p_fwd (R S : Schema 𝒯) : NerveTriple R S ⥤ TensorTriple R S where
  obj X := ⟨X.Me, X.Mt, E8_21p_toT X⟩
  map f := ⟨f.θe, f.θt, E8_21p_toT_comm f⟩
  map_id _ := TensorTriple.Hom.ext rfl rfl
  map_comp _ _ := TensorTriple.Hom.ext rfl rfl

noncomputable def E8_21p_bwd (R S : Schema 𝒯) : TensorTriple R S ⥤ NerveTriple R S where
  obj X := ⟨X.Me, X.Mt, E8_21p_toN X⟩
  map f := ⟨f.θe, f.θt, E8_21p_toN_comm f⟩
  map_id _ := NerveTriple.Hom.ext rfl rfl
  map_comp _ _ := NerveTriple.Hom.ext rfl rfl

noncomputable def E8_21p_eT (R S : Schema 𝒯) : NerveTriple R S ≌ TensorTriple R S :=
  CategoryTheory.Equivalence.mk (E8_21p_fwd R S) (E8_21p_bwd R S)
    (NatIso.ofComponents (fun X => TensorEquiv.nIsoMo (Me := X.Me) (Mt := X.Mt)
        (show X.Mo = E8_21p_toN ((E8_21p_fwd R S).obj X) from
          (Equiv.apply_symm_apply ((E8_21p_adjW R S).homEquiv X.Me X.Mt) X.Mo).symm))
      (fun f => NerveTriple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents (fun X => TensorEquiv.tIsoMo (Me := X.Me) (Mt := X.Mt)
        (show E8_21p_toT ((E8_21p_bwd R S).obj X) = X.Mo from
          Equiv.symm_apply_apply ((E8_21p_adjW R S).homEquiv X.Me X.Mt) X.Mo))
      (fun f => TensorTriple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))

open TupleEquiv in
noncomputable def E8_21p_e5 (R S : Schema 𝒯) :
    StructuredArrow R.O (TensorTriple.P2 R S) ≌ BimTuple R S :=
  CategoryTheory.Equivalence.mk toTuple fromTuple
    (NatIso.ofComponents (fun X => StructuredArrow.isoMk (Iso.refl _) (by
        show X.hom ≫ (TensorTriple.P2 R S).map (𝟙 X.right) = X.hom
        rw [CategoryTheory.Functor.map_id, Category.comp_id]))
      (fun f => StructuredArrow.hom_ext _ _ (TensorTriple.Hom.ext (by simp; rfl) (by simp; rfl))))
    (NatIso.ofComponents (fun B => Iso.refl _)
      (fun f => BimTuple.Hom.ext (by simp; rfl) (by simp; rfl)))

/-- The explicit equivalence of Prop 8.20. -/
noncomputable def E8_21p_e (R S : Schema 𝒯) : Bimodule R S ≌ BimTuple R S :=
  (E8_21p_e1 R S).trans ((E8_21p_e2 R S).trans
    ((E8_21p_transport R.O (E8_21p_eN R S) (nvFun_P1 R S)).trans
      ((E8_21p_transport R.O (E8_21p_eT R S) (Iso.refl _)).trans (E8_21p_e5 R S))))

end Replay

section Finish

open P8_20

theorem E8_21p_ins_Mo (M : Bimodule R S) (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s)
    (t : 𝒯) (o : (S.O.obj (op s)).obj t) :
    (((IsAlg 𝒯).ι.map (E8_21_paper_ins (Mee M) S.OAlg r s x ≫
      ((E8_21p_e R S).functor.obj M).Mo.app (op r))).app t) o = Bimodule.Mo M r s t x o := by
  have key : ((E8_21p_adjW R S).homEquiv _ _ (E8_21p_toT ((nvFun R S).obj (R.ιE.op ⋙ M.M)))) =
      ((nvFun R S).obj (R.ιE.op ⋙ M.M)).Mo :=
    Equiv.apply_symm_apply _ _
  have h3 : (((E8_21p_adjW R S).homEquiv _ _ (E8_21p_toT ((nvFun R S).obj (R.ιE.op ⋙ M.M)))).app (op r)).app s x
     = E8_21_paper_ins (Mee M) S.OAlg r s x ≫ ((E8_21p_e R S).functor.obj M).Mo.app (op r) := rfl
  rw [← h3, key]
  rfl


theorem E8_21p_lTML_comp {𝒞 𝒟 : Type u} [SmallCategory 𝒞] [SmallCategory 𝒟]
    {M₁ M₂ M₃ : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) :
    leftTensorMapL (f ≫ g) N = leftTensorMapL f N ≫ leftTensorMapL g N := by
  exact Functor.whiskerRight_comp f g _

theorem E8_21p_lTML_id {𝒞 𝒟 : Type u} [SmallCategory 𝒞] [SmallCategory 𝒟]
    (M : 𝒞ᵒᵖ ⥤ 𝒟 ⥤ Type u) (N : 𝒟ᵒᵖ ⥤ Alg 𝒯) :
    leftTensorMapL (𝟙 M) N = 𝟙 _ := by
  exact Functor.whiskerRight_id' _

/-- Build an iso of tuples from component isos. -/
noncomputable def E8_21p_tupIso {X Y : BimTuple R S} (θe : X.Me ≅ Y.Me) (θt : X.Mt ≅ Y.Mt)
    (commo : X.Mo ≫ θt.hom = leftTensorMapL θe.hom S.OAlg ≫ Y.Mo)
    (commr : X.Mr ≫ Functor.whiskerRight θt.hom (IsAlg 𝒯).ι = Y.Mr) : X ≅ Y where
  hom := ⟨θe.hom, θt.hom, commo, commr⟩
  inv := ⟨θe.inv, θt.inv, by
    have h1 : leftTensorMapL θe.inv S.OAlg ≫ X.Mo =
        Y.Mo ≫ θt.inv := by
      calc leftTensorMapL θe.inv S.OAlg ≫ X.Mo
          = leftTensorMapL θe.inv S.OAlg ≫ X.Mo ≫ θt.hom ≫ θt.inv := by simp
        _ = leftTensorMapL θe.inv S.OAlg ≫ (X.Mo ≫ θt.hom) ≫ θt.inv := by
            simp only [Category.assoc]
        _ = leftTensorMapL θe.inv S.OAlg ≫ (leftTensorMapL θe.hom S.OAlg ≫ Y.Mo) ≫ θt.inv := by
            rw [commo]
        _ = Y.Mo ≫ θt.inv := by
            simp only [← Category.assoc]
            rw [← E8_21p_lTML_comp, θe.inv_hom_id, E8_21p_lTML_id, Category.id_comp]
    exact h1.symm, by
    rw [← commr, Category.assoc, ← Functor.whiskerRight_comp, θt.hom_inv_id,
      Functor.whiskerRight_id', Category.comp_id]⟩
  hom_inv_id := BimTuple.Hom.ext θe.hom_inv_id θt.hom_inv_id
  inv_hom_id := BimTuple.Hom.ext θe.inv_hom_id θt.inv_hom_id

/-- Lift an iso of `ι`-composites to an iso of algebra-valued functors. -/
noncomputable def E8_21p_liftIso {C : Type*} [Category C] {F G : C ⥤ Alg 𝒯}
    (e : F ⋙ (IsAlg 𝒯).ι ≅ G ⋙ (IsAlg 𝒯).ι) : F ≅ G :=
  ((ObjectProperty.fullyFaithfulι (IsAlg 𝒯)).whiskeringRight C).preimageIso e

theorem E8_21p_liftIso_hom {C : Type*} [Category C] {F G : C ⥤ Alg 𝒯}
    (e : F ⋙ (IsAlg 𝒯).ι ≅ G ⋙ (IsAlg 𝒯).ι) :
    Functor.whiskerRight (E8_21p_liftIso e).hom (IsAlg 𝒯).ι = e.hom :=
  ((ObjectProperty.fullyFaithfulι (IsAlg 𝒯)).whiskeringRight C).map_preimage e.hom


theorem E8_21p_unit (R : Schema 𝒯) :
    Nonempty ((E8_21p_e R R).functor.obj (Bimodule.unit R) ≅ E8_21_paper_unitTuple R) := by
  let hMt : ((E8_21p_e R R).functor.obj (Bimodule.unit R)).Mt ⋙ (IsAlg 𝒯).ι ≅
      R.OAlg ⋙ (IsAlg 𝒯).ι := Iso.refl _
  have hθ := E8_21p_liftIso_hom hMt
  refine ⟨E8_21p_tupIso (Iso.refl _) (E8_21p_liftIso hMt) ?_ ?_⟩
  · have core : ((E8_21p_e R R).functor.obj (Bimodule.unit R)).Mo ≫ (E8_21p_liftIso hMt).hom =
        (E8_21_paper_coYonedaUnitIso R).hom := by
      haveI : IsIso ((coyoneda : R.Eᵒᵖ ⥤ R.E ⥤ Type u).lanUnit.app R.OAlg) := inferInstance
      refine (cancel_epi ((coyoneda : R.Eᵒᵖ ⥤ R.E ⥤ Type u).lanUnit.app R.OAlg)).1 ?_
      have hΨ : (E8_21_paper_coYonedaUnitIso R).hom =
          inv ((coyoneda : R.Eᵒᵖ ⥤ R.E ⥤ Type u).lanUnit.app R.OAlg) := rfl
      rw [hΨ, IsIso.hom_inv_id]
      ext c t x
      have hA := E8_21p_ins_Mo (Bimodule.unit R) c.unop c.unop (𝟙 c.unop) t x
      have hins : E8_21_paper_ins (Mee (Bimodule.unit R)) R.OAlg c.unop c.unop (𝟙 c.unop) =
          ((coyoneda : R.Eᵒᵖ ⥤ R.E ⥤ Type u).lanUnit.app R.OAlg).app (op c.unop) := by
        unfold E8_21_paper_ins
        have hc : (coyonedaEquiv.symm (𝟙 c.unop) : (coyoneda : R.Eᵒᵖ ⥤ R.E ⥤ Type u).obj (op c.unop) ⟶
            (coyoneda : R.Eᵒᵖ ⥤ R.E ⥤ Type u).obj (op c.unop)) = 𝟙 _ :=
          (Equiv.symm_apply_eq _).2 rfl
        erw [hc, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [hins] at hA
      have hθ' := congrArg (fun w => (w.app c).app t) hθ
      have h1 : (Bimodule.unit R).Mo c.unop c.unop t (𝟙 c.unop) x = x := by
        show (R.O.map (𝟙 c.unop).op).app t x = x
        simp
        rfl
      have hθid : ∀ y, ((E8_21p_liftIso hMt).hom.app c).hom.app t y = y := fun y =>
        congrArg (fun f => f y) hθ'
      exact (hθid _).trans (hA.trans h1)
    exact core.trans ((Category.id_comp _).symm.trans (congrArg (fun w => w ≫ _) (E8_21p_lTML_id _ _).symm))
  · refine (congrArg (fun w => ((E8_21p_e R R).functor.obj (Bimodule.unit R)).Mr ≫ w) hθ).trans ?_
    have h0 : hMt.hom = 𝟙 _ := rfl
    refine (congrArg (fun w => ((E8_21p_e R R).functor.obj (Bimodule.unit R)).Mr ≫ w) h0).trans ?_
    refine (Category.comp_id _).trans ?_
    ext r t o
    first
      | exact Category.comp_id (obj := R.Collage) (show Schema.Collage.ent r.unop ⟶ Schema.Collage.ty t from o)
      | (refine Eq.trans (Category.comp_id (obj := R.Collage) (show Schema.Collage.ent r.unop ⟶ Schema.Collage.ty t from o)) ?_; rfl)
      | (refine Eq.trans ?_ (Category.comp_id (obj := R.Collage) (show Schema.Collage.ent r.unop ⟶ Schema.Collage.ty t from o)).symm; rfl)

theorem E8_21p_iso_aux {C : Type*} [Category C] {A B : C} (W : A ≅ B) (m : B ⟶ A)
    (h : W.hom ≫ m = 𝟙 A) : m ≫ W.hom = 𝟙 B := by
  have : m = W.inv := by
    calc m = (W.inv ≫ W.hom) ≫ m := by rw [W.inv_hom_id, Category.id_comp]
      _ = W.inv := by rw [Category.assoc, h, Category.comp_id]
  rw [this, W.inv_hom_id]

theorem E8_21p_companion (F : SchemaMapping R S) :
    Nonempty ((E8_21p_e R S).functor.obj F.companion ≅ E8_21_paper_companionTuple F) := by
  let Wi := (E8_21_paper_coYonedaIso F).symm
  let hMt : ((E8_21p_e R S).functor.obj F.companion).Mt ⋙ (IsAlg 𝒯).ι ≅
      (leftTensor (Paper.repFrom F.E) S.OAlg) ⋙ (IsAlg 𝒯).ι :=
    Functor.isoWhiskerRight Wi (IsAlg 𝒯).ι
  have hθ := E8_21p_liftIso_hom hMt
  have hW : (E8_21p_liftIso hMt).hom = Wi.hom :=
    ((ObjectProperty.fullyFaithfulι (IsAlg 𝒯)).whiskeringRight _).map_injective hθ
  refine ⟨E8_21p_tupIso (Iso.refl _) (E8_21p_liftIso hMt) ?_ ?_⟩
  · have h1 : Wi.hom ≫ ((E8_21p_e R S).functor.obj F.companion).Mo = 𝟙 _ := by
      ext c t x
      have hA := E8_21p_ins_Mo F.companion c.unop (F.E.obj c.unop) (𝟙 _) t
        (show (S.O.obj (op (F.E.obj c.unop))).obj t from x)
      have hins : E8_21_paper_ins (Mee F.companion) S.OAlg c.unop (F.E.obj c.unop) (𝟙 _) =
          ((coyoneda : S.Eᵒᵖ ⥤ S.E ⥤ Type u).lanUnit.app S.OAlg).app (op (F.E.obj c.unop)) := by
        unfold E8_21_paper_ins
        have hc : (coyonedaEquiv.symm (𝟙 (F.E.obj c.unop)) :
            (coyoneda : S.Eᵒᵖ ⥤ S.E ⥤ Type u).obj (op (F.E.obj c.unop)) ⟶
            (coyoneda : S.Eᵒᵖ ⥤ S.E ⥤ Type u).obj (op (F.E.obj c.unop))) = 𝟙 _ :=
          (Equiv.symm_apply_eq _).2 rfl
        erw [hc, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [hins] at hA
      have h1 : F.companion.Mo c.unop (F.E.obj c.unop) t (𝟙 _) x = x := by
        show (S.O.map (𝟙 (F.E.obj c.unop)).op).app t x = x
        simp
        rfl
      exact hA.trans h1
    have h3 : ((E8_21p_e R S).functor.obj F.companion).Mo ≫ (E8_21p_liftIso hMt).hom = 𝟙 _ :=
      (congrArg (fun w => ((E8_21p_e R S).functor.obj F.companion).Mo ≫ w) hW).trans
        (E8_21p_iso_aux Wi _ h1)
    exact h3.trans ((Category.comp_id _).symm.trans (congrArg (fun w => w ≫ _) (E8_21p_lTML_id _ _).symm))
  · refine (congrArg (fun w => ((E8_21p_e R S).functor.obj F.companion).Mr ≫ w) hθ).trans ?_
    have hMr : ((E8_21p_e R S).functor.obj F.companion).Mr = F.O ≫ eqToHom (by rfl) := by
      ext r t o
      first
        | rfl
        | exact Category.comp_id (obj := S.Collage) (show Schema.Collage.ent (F.E.obj r.unop) ⟶ Schema.Collage.ty t from (F.O.app r).app t o)
    show _ = F.O ≫ _ ≫ _
    rw [hMr]
    rfl

theorem E8_21p_conjoint (F : SchemaMapping R S) :
    ∃ μ : leftTensor (Paper.repTo F.E) R.OAlg ⟶ S.OAlg, E8_21_paper_IsConjointAction F μ ∧
      Nonempty ((E8_21p_e S R).functor.obj F.conjoint ≅
        { Me := Paper.repTo F.E, Mt := S.OAlg, Mo := μ, Mr := eqToHom (by rfl) }) := by
  let X := (E8_21p_e S R).functor.obj F.conjoint
  let hMt : X.Mt ⋙ (IsAlg 𝒯).ι ≅ S.OAlg ⋙ (IsAlg 𝒯).ι := Iso.refl _
  have hθ := E8_21p_liftIso_hom hMt
  let θe : X.Me ≅ Paper.repTo F.E := Iso.refl _
  let μ : leftTensor (Paper.repTo F.E) R.OAlg ⟶ S.OAlg := X.Mo ≫ (E8_21p_liftIso hMt).hom
  have hθid : ∀ (c : S.Eᵒᵖ) (t : 𝒯) (y), ((E8_21p_liftIso hMt).hom.app c).hom.app t y = y := by
    intro c t y
    exact congrArg (fun f => f y) (congrArg (fun w => (w.app c).app t) hθ)
  refine ⟨μ, ?_, ⟨E8_21p_tupIso θe (E8_21p_liftIso hMt) ?_ ?_⟩⟩
  · intro s r x t o
    have hA := E8_21p_ins_Mo F.conjoint s r x t o
    exact (hθid (op s) t _).trans (hA.trans rfl)
  · exact (Category.id_comp μ).symm.trans (congrArg (fun w => w ≫ μ) (E8_21p_lTML_id _ _).symm)
  · refine (congrArg (fun w => X.Mr ≫ w) hθ).trans ?_
    have h0 : hMt.hom = 𝟙 _ := rfl
    refine (congrArg (fun w => X.Mr ≫ w) h0).trans ?_
    refine (Category.comp_id _).trans ?_
    ext r t o
    first
      | exact Category.comp_id (obj := S.Collage) (show Schema.Collage.ent r.unop ⟶ Schema.Collage.ty t from o)
      | (refine Eq.trans (Category.comp_id (obj := S.Collage) (show Schema.Collage.ent r.unop ⟶ Schema.Collage.ty t from o)) ?_; rfl)
      | (refine Eq.trans ?_ (Category.comp_id (obj := S.Collage) (show Schema.Collage.ent r.unop ⟶ Schema.Collage.ty t from o)).symm; rfl)

theorem E8_21p_isTE (R S : Schema 𝒯) : E8_21_paper_IsTupleEquiv R S (E8_21p_e R S) := by
  refine ⟨⟨NatIso.ofComponents (fun M => Iso.refl _) ?_⟩, ⟨NatIso.ofComponents (fun M => Iso.refl _) ?_⟩⟩
  · intro M N f
    first | exact (Category.comp_id _).trans (Category.id_comp _).symm | (simp; rfl)
  · intro M N f
    first | exact (Category.comp_id _).trans (Category.id_comp _).symm | (simp; rfl)

end Finish

/-! ### The three statements -/

/-- **8.21, (44).** Under the tuple equivalence of Prop 8.20, `U_R` is the tuple
`(R̂_e, R_o, R̂_e ⊙ R_o → R_o, id)` printed in (44). -/
theorem E8_21_paper_unit (R : Schema 𝒯) :
    ∃ e : Bimodule R R ≌ BimTuple R R, E8_21_paper_IsTupleEquiv R R e ∧
      Nonempty (e.functor.obj (Bimodule.unit R) ≅ E8_21_paper_unitTuple R) :=
  ⟨E8_21p_e R R, E8_21p_isTE R R, E8_21p_unit R⟩

/-- **8.21, companion.** `F̂` is the tuple `(F̂_e, F̂_e ⊙ S_o, id, F_o)`. -/
theorem E8_21_paper_companion (F : SchemaMapping R S) :
    ∃ e : Bimodule R S ≌ BimTuple R S, E8_21_paper_IsTupleEquiv R S e ∧
      Nonempty (e.functor.obj F.companion ≅ E8_21_paper_companionTuple F) :=
  ⟨E8_21p_e R S, E8_21p_isTE R S, E8_21p_companion F⟩

/-- **8.21, conjoint.** `F̌` is a tuple `(F̌_e, S_o, μ, id)` with `μ` the action
`x ⊗ o ↦ S_o(x)(F_o o)`. -/
theorem E8_21_paper_conjoint (F : SchemaMapping R S) :
    ∃ e : Bimodule S R ≌ BimTuple S R, E8_21_paper_IsTupleEquiv S R e ∧
      ∃ μ : leftTensor (Paper.repTo F.E) R.OAlg ⟶ S.OAlg, E8_21_paper_IsConjointAction F μ ∧
        Nonempty (e.functor.obj F.conjoint ≅
          { Me := Paper.repTo F.E, Mt := S.OAlg, Mo := μ, Mr := eqToHom (by rfl) }) := by
  obtain ⟨μ, h1, h2⟩ := E8_21p_conjoint F
  exact ⟨E8_21p_e S R, E8_21p_isTE S R, μ, h1, h2⟩

/-- **8.21, 2-cells (companion).** `F̂_e = (F_e)^` is the companion of `F_e` in ℙrof (Section
2.11 / Example 2.12): the unit tuple `(R̂_e, ..)` and the companion tuple share the profunctor
`Paper.repFrom F.E`, and the co-Yoneda iso of the `t`-component is the one induced by the
companion cell (restriction along `F_e`). -/
theorem E8_21_paper_companion_prof (F : SchemaMapping R S) :
    (∃ c : Double.Companion (V := Cat.{u, u}) (H := Double.ProfDouble.ProfH.{u})
        (show Cat.of R.E ⟶ Cat.of S.E from F.E.toCatHom),
      c.hat = Paper.repFrom F.E) ∧
    (E8_21_paper_companionTuple F).Me = Paper.repFrom F.E := by
  obtain ⟨c, hc⟩ := AlgDB.Double.ProfDouble.E2_12_companion (show Cat.of R.E ⟶ Cat.of S.E from F.E.toCatHom)
  exact ⟨⟨c, hc⟩, rfl⟩

/-- **8.21, 2-cells (conjoint).** `F̌_e = (F_e)ˇ` is the conjoint of `F_e` in ℙrof. -/
theorem E8_21_paper_conjoint_prof (F : SchemaMapping R S) :
    ∃ c : Double.Conjoint (V := Cat.{u, u}) (H := Double.ProfDouble.ProfH.{u})
        (show Cat.of R.E ⟶ Cat.of S.E from F.E.toCatHom),
      c.check = Paper.repTo F.E := by
  obtain ⟨c, hc⟩ := AlgDB.Double.ProfDouble.E2_12_conjoint (show Cat.of R.E ⟶ Cat.of S.E from F.E.toCatHom)
  exact ⟨c, hc⟩

end AlgDB
