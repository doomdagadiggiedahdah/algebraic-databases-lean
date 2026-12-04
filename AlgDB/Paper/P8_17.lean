import AlgDB.Bicat.Horizontal
import AlgDB.Paper.T8_10
import AlgDB.Paper.T8_10_LAdj
import AlgDB.Paper.T8_10_RAdj
import AlgDB.Paper.P8_6

/-!
# Proposition 8.17: Λ and Γ are pseudofunctors and local equivalences

`ref/paper.txt` lines 4627-4644:

Proposition 8.17: the pseudofunctors Λ₋ : H(𝔻ata) → LAdj_Type and Γ₋ : H(𝔻ata) → RAdj_Typeᵒᵖ, together with LAdj_Type ≃ RAdj_Typeᵒᵖ, form a commuting diagram of local equivalences. Proof idea: Λ₋ is as in Theorem 8.10 on objects (S ↦ y : Typeᵒᵖ → S-Inst), bimodules and 2-cells; Λ_{M⊙N} := Λ_{Λ_N ∘ M} ≅ Λ_N ∘ Λ_M and Λ_{U_S} := Λ_y ≅ id_{S-Inst} (Lemma 8.7), and coherence makes Λ₋ a pseudofunctor.

Phase-1 encoding. The 2-categories `LAdj_Type ⊆ Typeᵒᵖ/Cat` and `RAdj_Type ⊆ Cat/Type-Alg` are
only formalised hom-wise (`LAdjType R S`, `RAdjType S R`, T8.10), with no bicategory structure, so
The pseudofunctor is stated through explicit coherence data, and the commutative diagram hom-wise.
* `P8_17_lambda_pseudofunctor`: Λ₋ on 2-cells is `lambdaMap` (functorial), with structure isos
  `lambdaCompIso M N : Λ_{M⊙N} ≅ Λ_M ⋙ Λ_N` and `lambdaUnitIso S : Λ_{U_S} ≅ 𝟭`, natural in
  both arguments (whiskers), satisfying the associativity and both unit coherence axioms
  against `H(𝔻ata)`'s associator and unitors.
* `P8_17_gamma_pseudofunctor`: Γ₋ (contravariant on 2-cells, `gammaMap`) with chosen structure
  isos `gammaCompIso M N : Γ_{M⊙N} ≅ Γ_N ⋙ Γ_M`, `gammaUnitIso S : Γ_{U_S} ≅ 𝟭`, *derived from
  Λ's*: they are the conjugates (mates) of `lambdaCompIso`, `lambdaUnitIso` under the chosen
  adjunctions `lambdaGammaAdj M : Λ_M ⊣ Γ_M` (P8.6), composed resp. identity adjunctions. The
  statement is the full contravariant-pseudofunctor coherence, parallel to the Λ clause:
  functoriality of `gammaMap`, naturality of `gammaCompIso` in both whiskers, the associativity
  axiom and the two unit axioms.
* `P8_17_local`: each of Λ₋, Γ₋ is a local equivalence (hom-functors `R Bimod S ≌ LAdj_Type`,
  `≌ RAdj_Typeᵒᵖ` with underlying functors `Λ_M`, `Γ_M`), the third edge
  `LAdj_Type ≃ RAdj_Typeᵒᵖ` sends a left adjoint to a right adjoint of it, and the triangle
  commutes up to iso.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite Bimodule

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace Bimodule

/-- `Λ` sends the right unitor to the composite of the structure isos (helper for P8.17). -/
theorem lambdaMap_rightUnitor' {S T : Schema 𝒯} (N : Bimodule S T) :
    lambdaMap (rightUnitor N).hom =
      (lambdaCompIso N (unit T)).hom ≫ Functor.whiskerLeft N.Lambda (lambdaUnitIso T).hom ≫
        N.Lambda.rightUnitor.hom := by
  apply lambda_hom_ext
  apply NatTrans.ext; funext X
  simp only [Functor.whiskerLeft_comp, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app]
  erw [lambdaUnit_lambdaMap_app (rightUnitor N).hom X,
    lambdaUnit_lambdaCompIso_hom_app_assoc N (unit T) X, rightUnitor_hom_φ_app]
  erw [(lambdaUnitIso T).hom.naturality_assoc (N.lambdaUnit.app X)]
  simp only [Functor.id_map]
  rfl

end Bimodule

/-- **8.17, Λ₋ is a pseudofunctor.** Functoriality on 2-cells, naturality of the structure isos in
whiskers, the associativity axiom and the two unit axioms. -/
theorem P8_17_lambda_pseudofunctor :
    (∀ {S T : Schema 𝒯} (N : Bimodule S T), lambdaMap (𝟙 N) = 𝟙 N.Lambda) ∧
    (∀ {S T : Schema 𝒯} {N N' N'' : Bimodule S T} (η : N ⟶ N') (θ : N' ⟶ N''),
      lambdaMap (η ≫ θ) = lambdaMap η ≫ lambdaMap θ) ∧
    (∀ {S T U : Schema 𝒯} (N : Bimodule S T) {P P' : Bimodule T U} (η : P ⟶ P'),
      lambdaMap (whiskerLeft N η) ≫ (lambdaCompIso N P').hom =
        (lambdaCompIso N P).hom ≫ Functor.whiskerLeft N.Lambda (lambdaMap η)) ∧
    (∀ {S T U : Schema 𝒯} {N N' : Bimodule S T} (η : N ⟶ N') (P : Bimodule T U),
      lambdaMap (whiskerRight η P) ≫ (lambdaCompIso N' P).hom =
        (lambdaCompIso N P).hom ≫ Functor.whiskerRight (lambdaMap η) P.Lambda) ∧
    (∀ {S T U V : Schema 𝒯} (N : Bimodule S T) (P : Bimodule T U) (Q : Bimodule U V),
      lambdaMap (associator N P Q).hom ≫ (lambdaCompIso N (P.comp Q)).hom ≫
          Functor.whiskerLeft N.Lambda (lambdaCompIso P Q).hom =
        (lambdaCompIso (N.comp P) Q).hom ≫
          Functor.whiskerRight (lambdaCompIso N P).hom Q.Lambda ≫
          (Functor.associator N.Lambda P.Lambda Q.Lambda).hom) ∧
    (∀ {S T : Schema 𝒯} (N : Bimodule S T),
      lambdaMap (leftUnitor N).hom =
        (lambdaCompIso (unit S) N).hom ≫ Functor.whiskerRight (lambdaUnitIso S).hom N.Lambda ≫
          N.Lambda.leftUnitor.hom) ∧
    (∀ {S T : Schema 𝒯} (N : Bimodule S T),
      lambdaMap (rightUnitor N).hom =
        (lambdaCompIso N (unit T)).hom ≫ Functor.whiskerLeft N.Lambda (lambdaUnitIso T).hom ≫
          N.Lambda.rightUnitor.hom) := by
  refine ⟨fun N => lambdaMap_id N, fun η θ => lambdaMap_comp η θ,
    fun N _ _ η => lambdaMap_whiskerLeft N η, fun η P => lambdaMap_whiskerRight η P, ?_,
    fun N => lambdaMap_leftUnitor N, fun N => lambdaMap_rightUnitor' N⟩
  intro S T U V N P Q
  refine (lambdaMap_associator N P Q).trans ?_
  ext Y
  simp only [NatTrans.comp_app, Functor.associator_hom_app, Category.comp_id]

namespace Bimodule

/-- The chosen adjunction `Λ_M ⊣ Γ_M` of P8.6 (same construction as `lambda_adj_gamma`). -/
noncomputable def lambdaGammaAdj {R S : Schema 𝒯} (M : Bimodule R S) : M.Lambda ⊣ M.Gamma :=
  Adjunction.mkOfHomEquiv
    { homEquiv := lamHomEquiv M
      homEquiv_naturality_left_symm := fun f g => lamHomEquiv_naturality_left_symm M f g
      homEquiv_naturality_right := fun f g => lamHomEquiv_naturality_right M f g }

/-- `Γ_{M⊙N} ≅ Γ_N ⋙ Γ_M`: the conjugate of `lambdaCompIso M N : Λ_{M⊙N} ≅ Λ_M ⋙ Λ_N` under
`Λ_{M⊙N} ⊣ Γ_{M⊙N}` and the composite adjunction `Λ_M ⋙ Λ_N ⊣ Γ_N ⋙ Γ_M`. -/
noncomputable def gammaCompIso {R S T : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T) :
    (M.comp N).Gamma ≅ N.Gamma ⋙ M.Gamma :=
  conjugateIsoEquiv (lambdaGammaAdj (M.comp N)) ((lambdaGammaAdj M).comp (lambdaGammaAdj N))
    (lambdaCompIso M N).symm

/-- `Γ_{U_S} ≅ 𝟭`: the conjugate of `lambdaUnitIso S : Λ_{U_S} ≅ 𝟭` under `Λ_{U_S} ⊣ Γ_{U_S}`
and `𝟭 ⊣ 𝟭`. -/
noncomputable def gammaUnitIso (S : Schema 𝒯) : (unit S).Gamma ≅ 𝟭 (Instance S) :=
  conjugateIsoEquiv (lambdaGammaAdj (unit S)) Adjunction.id (lambdaUnitIso S).symm

end Bimodule

namespace Bimodule

variable {S T : Schema 𝒯}

theorem lamCocone_lambdaMap {N N' : Bimodule S T} (η : N ⟶ N') (I : Instance S)
    (k : CostructuredArrow (yInst S) I) :
    (lamCocone N I).ι.app k ≫ (lambdaMap η).app I = η.φ.app k.left ≫ (lamCocone N' I).ι.app k := by
  change (N.lambdaUnit.app k.left ≫ N.Lambda.map k.hom) ≫ _ =
    _ ≫ (N'.lambdaUnit.app k.left ≫ N'.Lambda.map k.hom)
  rw [Category.assoc, (lambdaMap η).naturality, ← Category.assoc, lambdaUnit_lambdaMap_app,
    Category.assoc]

theorem gammaMap_app_eq {N N' : Bimodule S T} (η : N ⟶ N') (J : Instance T) :
    (gammaMap η).app J = lamHomEquiv N _ J
      ((lambdaMap η).app (N'.Gamma.obj J) ≫ (lamHomEquiv N' _ J).symm (𝟙 _)) := by
  apply dense_hom_ext; intro k
  show _ = k.hom ≫ (denseIsColimit _).desc (toCocone N ((lambdaMap η).app (N'.Gamma.obj J) ≫
    (lamHomEquiv N' _ J).symm (𝟙 _)))
  rw [dense_fac]
  apply (yE k.left).injective
  show _ = yE k.left ((yE k.left).symm _)
  erw [Equiv.apply_symm_apply]
  have h := lamCocone_lambdaMap η (N'.Gamma.obj J) k
  erw [← Category.assoc, h, Category.assoc, (lamIsColimit N' _).fac _ k]
  change _ = η.φ.app k.left ≫ yE k.left (k.hom ≫ 𝟙 _)
  rw [Category.comp_id]
  rfl

theorem gammaMap_eq_conj {N N' : Bimodule S T} (η : N ⟶ N') :
    gammaMap η = conjugateEquiv (lambdaGammaAdj N') (lambdaGammaAdj N) (lambdaMap η) := by
  apply NatTrans.ext; funext J
  have hN : (lambdaGammaAdj N).homEquiv = lamHomEquiv N := Adjunction.mkOfHomEquiv_homEquiv _
  have hN' : (lambdaGammaAdj N').homEquiv = lamHomEquiv N' := Adjunction.mkOfHomEquiv_homEquiv _
  have h1 : (lamHomEquiv N' (N'.Gamma.obj J) J).symm (𝟙 _) = (lambdaGammaAdj N').counit.app J := by
    rw [← hN', Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [gammaMap_app_eq, h1, conjugateEquiv_apply_app, ← hN, Adjunction.homEquiv_unit,
    CategoryTheory.Functor.map_comp]

theorem gammaCompIso_hom_eq {R : Schema 𝒯} (M : Bimodule R S) (N : Bimodule S T) :
    (gammaCompIso M N).hom = conjugateEquiv (lambdaGammaAdj (M.comp N))
      ((lambdaGammaAdj M).comp (lambdaGammaAdj N)) (lambdaCompIso M N).inv := rfl

theorem gammaUnitIso_hom_eq (S : Schema 𝒯) :
    (gammaUnitIso S).hom = conjugateEquiv (lambdaGammaAdj (unit S)) Adjunction.id
      (lambdaUnitIso S).inv := rfl

end Bimodule

/-- **8.17, Γ₋ is a (contravariant-on-2-cells) pseudofunctor.** Functoriality of `gammaMap`,
naturality of `gammaCompIso` in whiskers, the associativity axiom and the two unit axioms. -/
theorem P8_17_gamma_pseudofunctor :
    (∀ {S T : Schema 𝒯} (N : Bimodule S T), gammaMap (𝟙 N) = 𝟙 N.Gamma) ∧
    (∀ {S T : Schema 𝒯} {N N' N'' : Bimodule S T} (η : N ⟶ N') (θ : N' ⟶ N''),
      gammaMap (η ≫ θ) = gammaMap θ ≫ gammaMap η) ∧
    (∀ {S T U : Schema 𝒯} (N : Bimodule S T) {P P' : Bimodule T U} (η : P ⟶ P'),
      gammaMap (whiskerLeft N η) ≫ (gammaCompIso N P).hom =
        (gammaCompIso N P').hom ≫ Functor.whiskerRight (gammaMap η) N.Gamma) ∧
    (∀ {S T U : Schema 𝒯} {N N' : Bimodule S T} (η : N ⟶ N') (P : Bimodule T U),
      gammaMap (whiskerRight η P) ≫ (gammaCompIso N P).hom =
        (gammaCompIso N' P).hom ≫ Functor.whiskerLeft P.Gamma (gammaMap η)) ∧
    (∀ {S T U V : Schema 𝒯} (N : Bimodule S T) (P : Bimodule T U) (Q : Bimodule U V),
      gammaMap (associator N P Q).hom ≫ (gammaCompIso (N.comp P) Q).hom ≫
          Functor.whiskerLeft Q.Gamma (gammaCompIso N P).hom =
        (gammaCompIso N (P.comp Q)).hom ≫
          Functor.whiskerRight (gammaCompIso P Q).hom N.Gamma ≫
          (Functor.associator Q.Gamma P.Gamma N.Gamma).hom) ∧
    (∀ {S T : Schema 𝒯} (N : Bimodule S T),
      gammaMap (leftUnitor N).hom ≫ (gammaCompIso (unit S) N).hom ≫
          Functor.whiskerLeft N.Gamma (gammaUnitIso S).hom ≫ N.Gamma.rightUnitor.hom =
        𝟙 N.Gamma) ∧
    (∀ {S T : Schema 𝒯} (N : Bimodule S T),
      gammaMap (rightUnitor N).hom ≫ (gammaCompIso N (unit T)).hom ≫
          Functor.whiskerRight (gammaUnitIso T).hom N.Gamma ≫ N.Gamma.leftUnitor.hom =
        𝟙 N.Gamma) := by
  refine ⟨fun N => T8_10_gammaMap_id N, fun η θ => T8_10_gammaMap_comp η θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro S T U N P P' η
    rw [gammaMap_eq_conj, gammaCompIso_hom_eq, gammaCompIso_hom_eq, gammaMap_eq_conj,
      ← conjugateEquiv_whiskerLeft _ _ (lambdaGammaAdj N), conjugateEquiv_comp,
      conjugateEquiv_comp]
    refine congrArg (conjugateEquiv _ _) ?_
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact lambdaMap_whiskerLeft N η
  · intro S T U N N' η P
    rw [gammaMap_eq_conj, gammaCompIso_hom_eq, gammaCompIso_hom_eq, gammaMap_eq_conj,
      ← conjugateEquiv_whiskerRight _ _ (lambdaGammaAdj P), conjugateEquiv_comp,
      conjugateEquiv_comp]
    refine congrArg (conjugateEquiv _ _) ?_
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact lambdaMap_whiskerRight η P
  · intro S T U V N P Q
    rw [gammaMap_eq_conj, gammaCompIso_hom_eq, gammaCompIso_hom_eq, gammaCompIso_hom_eq,
      gammaCompIso_hom_eq, ← conjugateEquiv_whiskerRight _ _ (lambdaGammaAdj Q),
      ← conjugateEquiv_whiskerLeft _ _ (lambdaGammaAdj N),
      ← conjugateEquiv_associator_hom (lambdaGammaAdj N) (lambdaGammaAdj P) (lambdaGammaAdj Q)]
    simp only [conjugateEquiv_comp]
    refine congrArg (conjugateEquiv _ _) ?_
    apply NatTrans.ext; funext Y
    simpa using lambdaMap_associator_inv N P Q Y
  · intro S T N
    rw [gammaMap_eq_conj, gammaCompIso_hom_eq, gammaUnitIso_hom_eq,
      ← conjugateEquiv_whiskerRight _ _ (lambdaGammaAdj N)]
    simp only [conjugateEquiv_comp_assoc]
    have hΛ : Functor.whiskerRight (lambdaUnitIso S).inv N.Lambda ≫
        (lambdaCompIso (unit S) N).inv ≫ lambdaMap (leftUnitor N).hom =
          N.Lambda.leftUnitor.hom := by
      rw [lambdaMap_leftUnitor]; ext Y; simp [← Functor.map_comp]
    rw [Category.assoc, hΛ, conjugateEquiv_leftUnitor_hom]
    exact Iso.inv_hom_id _
  · intro S T N
    rw [gammaMap_eq_conj, gammaCompIso_hom_eq, gammaUnitIso_hom_eq,
      ← conjugateEquiv_whiskerLeft _ _ (lambdaGammaAdj N)]
    simp only [conjugateEquiv_comp_assoc]
    have hΛ : Functor.whiskerLeft N.Lambda (lambdaUnitIso T).inv ≫
        (lambdaCompIso N (unit T)).inv ≫ lambdaMap (rightUnitor N).hom =
          N.Lambda.rightUnitor.hom := by
      rw [lambdaMap_rightUnitor']; ext Y; simp
    rw [Category.assoc, hΛ, conjugateEquiv_rightUnitor_hom]
    exact Iso.inv_hom_id _

namespace Bimodule

theorem lambdaMap_typeComm {R S : Schema 𝒯} {M M' : Bimodule R S} (f : M ⟶ M') :
    Functor.whiskerLeft (R.ιT.op ⋙ yInst R) (lambdaMap f) ≫ M'.lambdaTypeIso.hom =
      M.lambdaTypeIso.hom := by
  have := M.isIso_lambdaUnit; have := M'.isIso_lambdaUnit
  apply NatTrans.ext; funext t
  have h2 := congrArg (fun τ => NatTrans.app τ t) f.comm
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h2
  simp only [lambdaTypeIso, Iso.trans_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom, asIso_inv, Functor.comp_obj, NatIso.isIso_inv_app]
  erw [inv_lambdaUnit_app_assoc f (R.ιT.op.obj t)]
  rw [h2]

/-- `Λ₋ : R Bimod S ⥤ LAdj_Type(R-Inst, S-Inst)` (helper for P8.17). -/
noncomputable def lambdaLAdj (R S : Schema 𝒯) : Bimodule R S ⥤ LAdjType R S where
  obj M := ⟨⟨M.Lambda, M.lambdaTypeIso⟩,
    show M.Lambda.IsLeftAdjoint from (M.lambda_adj_gamma.some).isLeftAdjoint⟩
  map f := ObjectProperty.homMk (CosliceHom.Hom.mk (lambdaMap f) (lambdaMap_typeComm f))
  map_id M := ObjectProperty.hom_ext _ (CosliceHom.hom_ext (lambdaMap_id M))
  map_comp f g := ObjectProperty.hom_ext _ (CosliceHom.hom_ext (lambdaMap_comp f g))

/-- `Λ₋ ⋙ (– ∘ y) ≅ 𝟭` (helper for P8.17). -/
noncomputable def lambdaLAdjRestrictIso (R S : Schema 𝒯) :
    lambdaLAdj R S ⋙ LAdjType.restrictY R S ≅ 𝟭 (Bimodule R S) :=
  NatIso.ofComponents (fun M => by
    have hI := M.isIso_lambdaUnit
    let e : yInst R ⋙ M.Lambda ≅ M.M := (@asIso _ _ _ _ M.lambdaUnit hI).symm
    have he : M.lambdaTypeIso = Functor.isoWhiskerLeft R.ιT.op e ≪≫ M.α := rfl
    exact
      { hom := Bimodule.Hom.mk e.hom (by
          change Functor.whiskerLeft R.ιT.op e.hom ≫ M.α.hom = M.lambdaTypeIso.hom
          rw [he]; rfl)
        inv := Bimodule.Hom.mk e.inv (by
          change Functor.whiskerLeft R.ιT.op e.inv ≫ M.lambdaTypeIso.hom = M.α.hom
          rw [he, Iso.trans_hom, Functor.isoWhiskerLeft_hom, ← Category.assoc,
            ← Functor.whiskerLeft_comp, e.inv_hom_id, Functor.whiskerLeft_id', Category.id_comp])
        hom_inv_id := Bimodule.hom_ext e.hom_inv_id
        inv_hom_id := Bimodule.hom_ext e.inv_hom_id }) (fun {M M'} f => by
    have := M.isIso_lambdaUnit; have := M'.isIso_lambdaUnit
    apply Bimodule.hom_ext
    apply NatTrans.ext; funext X
    change (lambdaMap f).app ((yInst R).obj X) ≫ (inv M'.lambdaUnit).app X =
      (inv M.lambdaUnit).app X ≫ f.φ.app X
    rw [NatIso.isIso_inv_app, NatIso.isIso_inv_app]
    exact inv_lambdaUnit_app f X)

end Bimodule

/-- **8.17, local equivalences and the commuting triangle.** -/
theorem P8_17_local (R S : Schema 𝒯) :
    ∃ (Λ : Bimodule R S ⥤ LAdjType R S) (Γ : Bimodule R S ⥤ (RAdjType S R)ᵒᵖ)
      (E : LAdjType R S ≌ (RAdjType S R)ᵒᵖ),
      Λ.IsEquivalence ∧ Γ.IsEquivalence ∧
      (∀ M : Bimodule R S, (Λ.obj M).obj.H = M.Lambda) ∧
      (∀ {M M' : Bimodule R S} (f : M ⟶ M'),
        HEq ((IsLAdjType R S).ι.map (Λ.map f)).τ (lambdaMap f)) ∧
      (∀ M : Bimodule R S, (Γ.obj M).unop.obj.H = M.Gamma) ∧
      (∀ {M M' : Bimodule R S} (f : M ⟶ M'),
        HEq ((IsRAdjType S R).ι.map (Γ.map f).unop).τ (gammaMap f)) ∧
      -- the edge `LAdj_Type ≃ RAdj_Typeᵒᵖ` takes a left adjoint to a right adjoint of it
      (∀ X : LAdjType R S, Nonempty (X.obj.H ⊣ (E.functor.obj X).unop.obj.H)) ∧
      -- the triangle commutes
      Nonempty (Λ ⋙ E.functor ≅ Γ) := by
  have := LAdjType.T8_10_restrictY_faithful R S
  have := LAdjType.T8_10_restrictY_full R S
  have := LAdjType.T8_10_restrictY_essSurj R S
  have : (LAdjType.restrictY R S).IsEquivalence := ⟨‹_›, ‹_›, ‹_›⟩
  have := RAdjType.T8_10_gammaFunctor_faithful R S
  have := RAdjType.T8_10_gammaFunctor_full R S
  have := RAdjType.gammaFunctor_essSurj R S
  have hΓ : (RAdjType.gammaFunctor R S).IsEquivalence := ⟨‹_›, ‹_›, ‹_›⟩
  have : (lambdaLAdj R S ⋙ LAdjType.restrictY R S).IsEquivalence :=
    Functor.isEquivalence_of_iso (lambdaLAdjRestrictIso R S).symm
  have hΛ : (lambdaLAdj R S).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _ (LAdjType.restrictY R S)
  let Λ := lambdaLAdj R S
  let Γ := RAdjType.gammaFunctor R S
  refine ⟨Λ, Γ, Λ.asEquivalence.symm.trans Γ.asEquivalence, hΛ, hΓ, fun M => rfl,
    fun f => HEq.rfl, fun M => rfl, fun f => HEq.rfl, ?_, ?_⟩
  · intro X
    let i := Λ.asEquivalence.counitIso.app X
    let j : (Λ.inv.obj X).Lambda ≅ X.obj.H :=
      { hom := i.hom.hom.τ
        inv := i.inv.hom.τ
        hom_inv_id := congrArg (fun g => g.hom.τ) i.hom_inv_id
        inv_hom_id := congrArg (fun g => g.hom.τ) i.inv_hom_id }
    exact ⟨Adjunction.ofNatIsoLeft (lambdaGammaAdj (Λ.inv.obj X)) j⟩
  · exact ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Λ.asEquivalence.unitIso.symm Γ ≪≫ Γ.leftUnitor⟩

end AlgDB
