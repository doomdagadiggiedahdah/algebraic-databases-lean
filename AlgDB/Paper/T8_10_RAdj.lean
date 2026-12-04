import AlgDB.Paper.T8_10_Defs
import AlgDB.Paper.L8_7

/-!
# Theorem 8.10, part (1) ⇔ (5): `R Bimod S ≌ RAdj_Type(S-Inst, R-Inst)ᵒᵖ`

Sub-lemmas of T8.10 (architect: w-arch1). The paper goes (4) ⇔ (5) by mates; proof routes are
free, so we go (1) ⇔ (5) directly through `Γ_–` (S8.5 (37)), which is a right adjoint by P8.6:
`M ↦ (Γ_M, Γ_M preserves type-algebras)`, contravariant in `M` (`gammaMap φ` precomposes with
`φ`). It is fully faithful by Yoneda, and essentially surjective: for a right adjoint `G` with
left adjoint `L` and `γ : U_R ∘ G ≅ U_S`, take the bimodule `L ∘ y` with the type iso `β` built
from `γ` exactly as in the paper's proof of 4 ⇔ 5 (`T8_10_exists_typeIso`), then
`Γ_{L∘y} ≅ G` by the adjunction (`T8_10_exists_gammaIso`), compatibly (`T8_10_gammaIso_comm`).
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace Bimodule

variable {R S : Schema 𝒯}

/-- `Γ` on morphisms: for `φ : M ⟶ N`, `Γ_φ : Γ_N ⟶ Γ_M`, `x ↦ φ_r ≫ x`. -/
def gammaMap {M N : Bimodule R S} (φ : M ⟶ N) : N.Gamma ⟶ M.Gamma where
  app J := ObjectProperty.homMk
    ((Functor.whiskerLeft yoneda
      ((Functor.whiskeringLeft _ _ _).map (NatTrans.rightOp φ.φ))).app J)
  naturality _ _ f := ObjectProperty.hom_ext _
    ((Functor.whiskerLeft yoneda
      ((Functor.whiskeringLeft _ _ _).map (NatTrans.rightOp φ.φ))).naturality f)

/-- The type-algebra iso of `Γ_M` (paper (38)), as data: `U_R ∘ Γ_M ≅ U_S`. -/
noncomputable def gammaSliceIso (M : Bimodule R S) : M.Gamma ⋙ restrictAlg R ≅ restrictAlg S :=
  Functor.fullyFaithfulCancelRight (IsAlg 𝒯).ι M.gammaTypeIso

/-- **T8.10 sub-lemma.** [easy] `Γ` preserves identities. -/
theorem gammaMap_apply {M N : Bimodule R S} (φ : M ⟶ N) (J : Instance S) (r : R.Collage)
    (x : N.M.obj (op r) ⟶ J) : ((gammaMap φ).app J).hom.app r x = φ.φ.app (op r) ≫ x := rfl

theorem gammaSliceIso_hom_apply (M : Bimodule R S) (J : Instance S) (t : 𝒯)
    (x : M.M.obj (op (R.ιT.obj t)) ⟶ J) :
    (M.gammaSliceIso.hom.app J).hom.app t x =
      yE (R := S) (op (S.ιT.obj t)) (M.α.inv.app (op t) ≫ x) := by
  have h : (M.gammaSliceIso.hom.app J).hom = M.gammaTypeIso.hom.app J := by
    exact Functor.map_preimage (IsAlg 𝒯).ι (X := (M.Gamma ⋙ restrictAlg R).obj J)
      (Y := (restrictAlg S).obj J) (M.gammaTypeIso.hom.app J)
  change (M.gammaSliceIso.hom.app J).hom.app t x = _
  rw [h]
  rfl

theorem T8_10_gammaMap_id (M : Bimodule R S) : gammaMap (𝟙 M) = 𝟙 M.Gamma := by
  ext J r x
  exact Category.id_comp x

/-- **T8.10 sub-lemma.** [easy] `Γ` reverses composition. -/
theorem T8_10_gammaMap_comp {M N P : Bimodule R S} (φ : M ⟶ N) (ψ : N ⟶ P) :
    gammaMap (φ ≫ ψ) = gammaMap ψ ≫ gammaMap φ := by
  ext J r x
  exact Category.assoc _ _ _

/-- **T8.10 sub-lemma.** [medium] `Γ_φ` is a 2-cell of the slice `Cat/Type-Alg`: it commutes
with the type-algebra isos (unfold `gammaSliceIso`, `gammaTypeIso`, `alphaRightOp`, and use
`φ.comm`). -/
theorem T8_10_gammaMap_comm {M N : Bimodule R S} (φ : M ⟶ N) :
    Functor.whiskerRight (gammaMap φ) (restrictAlg R) ≫ M.gammaSliceIso.hom =
      N.gammaSliceIso.hom := by
  have key : ∀ (J : Instance S) (t : 𝒯) (x : N.M.obj (op (R.ιT.obj t)) ⟶ J),
      yE (R := S) (op (S.ιT.obj t)) (M.α.inv.app (op t) ≫ φ.φ.app (op (R.ιT.obj t)) ≫ x) =
        yE (R := S) (op (S.ιT.obj t)) (N.α.inv.app (op t) ≫ x) := by
    intro J t x
    have h0 := congrArg (fun f => NatTrans.app f (op t)) φ.comm
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h0
    change φ.φ.app (op (R.ιT.obj t)) ≫ N.α.hom.app (op t) = M.α.hom.app (op t) at h0
    have hc : M.α.inv.app (op t) ≫ φ.φ.app (op (R.ιT.obj t)) = N.α.inv.app (op t) := by
      rw [← cancel_mono (N.α.hom.app (op t)), Category.assoc, h0]; simp
    rw [← Category.assoc, hc]
  ext J t x
  exact (gammaSliceIso_hom_apply M J t (φ.φ.app (op (R.ιT.obj t)) ≫ x)).trans
    ((key J t x).trans (gammaSliceIso_hom_apply N J t x).symm)

end Bimodule

namespace RAdjType

variable (R S : Schema 𝒯)

/-- `Γ_– : R Bimod S ⥤ RAdj_Type(S-Inst, R-Inst)ᵒᵖ`, `M ↦ Γ_M` (right adjoint by P8.6). -/
noncomputable def gammaFunctor : Bimodule R S ⥤ (RAdjType S R)ᵒᵖ where
  obj M := op ⟨⟨M.Gamma, M.gammaSliceIso⟩,
    show M.Gamma.IsRightAdjoint from (M.lambda_adj_gamma.some).isRightAdjoint⟩
  map φ := (ObjectProperty.homMk
    (SliceHom.Hom.mk (Bimodule.gammaMap φ) (Bimodule.T8_10_gammaMap_comm φ))).op
  map_id M := by
    apply Quiver.Hom.unop_inj
    exact ObjectProperty.hom_ext _ (SliceHom.hom_ext (Bimodule.T8_10_gammaMap_id M))
  map_comp φ ψ := by
    apply Quiver.Hom.unop_inj
    exact ObjectProperty.hom_ext _ (SliceHom.hom_ext (Bimodule.T8_10_gammaMap_comp φ ψ))

/-- **T8.10 sub-lemma.** [easy-medium] `Γ_–` is faithful: evaluate `Γ_φ` at `J = N(r)` on
`𝟙 : N(r) ⟶ N(r)` (Yoneda). -/
theorem T8_10_gammaFunctor_faithful : (gammaFunctor R S).Faithful := by
  refine ⟨fun {M N} f g h => ?_⟩
  have h' : Bimodule.gammaMap f = Bimodule.gammaMap g := congrArg (fun k => k.unop.hom.τ) h
  refine Bimodule.hom_ext (NatTrans.ext (funext fun r => ?_))
  obtain ⟨r⟩ := r
  have := congrArg (fun k : N.Gamma ⟶ M.Gamma => (k.app (N.M.obj (op r))).hom.app r (𝟙 _)) h'
  simp only [Bimodule.gammaMap_apply, Category.comp_id] at this
  exact this

/-- **T8.10 sub-lemma.** [medium] `Γ_–` is full: a compatible `ψ : Γ_N ⟶ Γ_M` is `Γ_φ` for
`φ_r := ψ_{N(r)}(𝟙_{N(r)}) : M(r) ⟶ N(r)` (Yoneda); naturality of `φ` from naturality of `ψ`
in `J` and `r`; `φ.comm` from `ψ`'s slice compatibility (same unfolding as
`T8_10_gammaMap_comm`). -/
theorem T8_10_gammaFunctor_full : (gammaFunctor R S).Full := by
  refine ⟨fun {M N} ψ => ?_⟩
  let τ := ψ.unop.hom.τ
  have hc := ψ.unop.hom.comm
  let φr : ∀ r : R.Collageᵒᵖ, M.M.obj r ⟶ N.M.obj r :=
    fun r => (τ.app (N.M.obj r)).hom.app r.unop (𝟙 (N.M.obj r))
  have K : ∀ (J : Instance S) (r : R.Collage) (x : N.M.obj (op r) ⟶ J),
      (τ.app J).hom.app r x = φr (op r) ≫ x := by
    intro J r x
    have := congrArg (fun k => k.hom.app r (𝟙 (N.M.obj (op r)))) (τ.naturality x)
    change (τ.app J).hom.app r (𝟙 _ ≫ x) = (τ.app (N.M.obj (op r))).hom.app r (𝟙 _) ≫ x at this
    rwa [Category.id_comp] at this
  have nat : ∀ (J : Instance S) (r r' : R.Collage) (h : r ⟶ r') (y : N.M.obj (op r) ⟶ J),
      (τ.app J).hom.app r' (N.M.map h.op ≫ y) = M.M.map h.op ≫ (τ.app J).hom.app r y :=
    fun J r r' h y => NatTrans.naturality_apply (τ.app J).hom h y
  let φ : M.M ⟶ N.M :=
    { app := φr
      naturality := fun r r' h => by
        obtain ⟨r⟩ := r
        obtain ⟨r'⟩ := r'
        have h1 := nat (N.M.obj (op r')) r' r h.unop (𝟙 _)
        rw [K, Category.comp_id] at h1
        exact h1.symm }
  refine ⟨Bimodule.Hom.mk φ ?_, ?_⟩
  · refine NatTrans.ext (funext fun t => ?_)
    obtain ⟨t⟩ := t
    let J := (yInst S).obj (op (S.ιT.obj t))
    have h1 := congrArg (fun k : N.Gamma ⋙ restrictAlg R ⟶ restrictAlg S =>
      (k.app J).hom.app t (N.α.hom.app (op t))) hc
    have h1' : Bimodule.yE (R := S) (op (S.ιT.obj t))
        (M.α.inv.app (op t) ≫ φr (op (R.ιT.obj t)) ≫ N.α.hom.app (op t)) =
        Bimodule.yE (R := S) (op (S.ιT.obj t)) (N.α.inv.app (op t) ≫ N.α.hom.app (op t)) := by
      refine Eq.trans ?_ (h1.trans (Bimodule.gammaSliceIso_hom_apply N J t _))
      rw [← K]
      exact (Bimodule.gammaSliceIso_hom_apply M J t _).symm
    rw [Iso.inv_hom_id_app] at h1'
    have h2 := (Bimodule.yE _).injective h1'
    have h3 := (Iso.inv_comp_eq (M.α.app (op t))).mp h2
    rw [Category.comp_id] at h3
    exact h3
  · apply Quiver.Hom.unop_inj
    refine ObjectProperty.hom_ext _ (SliceHom.hom_ext ?_)
    ext J r x
    exact (K J r x).symm

variable {R S}

section typeIso

variable {L : Instance R ⥤ Instance S} {G : Instance S ⥤ Instance R}
  (adj : L ⊣ G) (γ : G ⋙ restrictAlg R ≅ restrictAlg S)

/-- `γ` at `J` and `τ`, with normalised types: `(G J)(τ) → J(τ)`. -/
def gA (J : Instance S) (t : 𝒯) (z : (G.obj J).obj.obj (R.ιT.obj t)) : J.obj.obj (S.ιT.obj t) :=
  (γ.hom.app J).hom.app t z

/-- `γ⁻¹` at `J` and `τ`: `J(τ) → (G J)(τ)`. -/
def gI (J : Instance S) (t : 𝒯) (z : J.obj.obj (S.ιT.obj t)) : (G.obj J).obj.obj (R.ιT.obj t) :=
  (γ.inv.app J).hom.app t z

theorem gA_natJ {J J' : Instance S} (f : J ⟶ J') (t : 𝒯) (z : (G.obj J).obj.obj (R.ιT.obj t)) :
    gA γ J' t ((G.map f).hom.app _ z) = f.hom.app _ (gA γ J t z) :=
  congrArg (fun k : (G ⋙ restrictAlg R).obj J ⟶ (restrictAlg S).obj J' => k.hom.app t z)
    (γ.hom.naturality f)

theorem gI_natJ {J J' : Instance S} (f : J ⟶ J') (t : 𝒯) (z : J.obj.obj (S.ιT.obj t)) :
    gI γ J' t (f.hom.app _ z) = (G.map f).hom.app _ (gI γ J t z) :=
  congrArg (fun k : (restrictAlg S).obj J ⟶ (G ⋙ restrictAlg R).obj J' => k.hom.app t z)
    (γ.inv.naturality f)

theorem gI_gA (J : Instance S) (t : 𝒯) (z : (G.obj J).obj.obj (R.ιT.obj t)) :
    gI γ J t (gA γ J t z) = z :=
  congrArg (fun k : (G ⋙ restrictAlg R).obj J ⟶ (G ⋙ restrictAlg R).obj J => k.hom.app t z)
    (γ.hom_inv_id_app J)

theorem gA_gI (J : Instance S) (t : 𝒯) (z : J.obj.obj (S.ιT.obj t)) :
    gA γ J t (gI γ J t z) = z :=
  congrArg (fun k : (restrictAlg S).obj J ⟶ (restrictAlg S).obj J => k.hom.app t z)
    (γ.inv_hom_id_app J)

theorem gA_natT (J : Instance S) {t t' : 𝒯} (k : t' ⟶ t) (z : (G.obj J).obj.obj (R.ιT.obj t')) :
    gA γ J t ((G.obj J).obj.map (R.ιT.map k) z) = J.obj.map (S.ιT.map k) (gA γ J t' z) :=
  NatTrans.naturality_apply (γ.hom.app J).hom k z

/-- `β⁻¹_τ : y(τ) ⟶ L y(τ)`, the Yoneda preimage of `J(τ) ≅ (G J)(τ) ≅ S-Inst(L y τ, J)`. -/
noncomputable def tyInv (t : 𝒯) :
    (yInst S).obj (op (S.ιT.obj t)) ⟶ L.obj ((yInst R).obj (op (R.ιT.obj t))) :=
  (Bimodule.yE (op (S.ιT.obj t))).symm
    (gA γ _ t (Bimodule.yE (op (R.ιT.obj t)) (adj.homEquiv _ _ (𝟙 _))))

/-- `β_τ : L y(τ) ⟶ y(τ)`. -/
noncomputable def tyHom (t : 𝒯) :
    L.obj ((yInst R).obj (op (R.ιT.obj t))) ⟶ (yInst S).obj (op (S.ιT.obj t)) :=
  (adj.homEquiv _ _).symm ((Bimodule.yE (op (R.ιT.obj t))).symm
    (gI γ _ t (Bimodule.yE (op (S.ιT.obj t)) (𝟙 _))))

theorem tyInv_spec (t : 𝒯) (J : Instance S) (f : L.obj ((yInst R).obj (op (R.ιT.obj t))) ⟶ J) :
    gA γ J t (Bimodule.yE (op (R.ιT.obj t)) (adj.homEquiv _ _ f)) =
      Bimodule.yE (op (S.ιT.obj t)) (tyInv adj γ t ≫ f) := by
  rw [Bimodule.yE_comp, tyInv, Equiv.apply_symm_apply, ← gA_natJ, ← Bimodule.yE_comp,
    ← Adjunction.homEquiv_naturality_right, Category.id_comp]

theorem tyHom_spec (t : 𝒯) (J : Instance S) (g : (yInst S).obj (op (S.ιT.obj t)) ⟶ J) :
    gI γ J t (Bimodule.yE (op (S.ιT.obj t)) g) =
      Bimodule.yE (op (R.ιT.obj t)) (adj.homEquiv _ _ (tyHom adj γ t ≫ g)) := by
  rw [Adjunction.homEquiv_naturality_right, Bimodule.yE_comp, tyHom, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, ← gI_natJ, ← Bimodule.yE_comp, Category.id_comp]

/-- `L y(τ) ≅ y(τ)` at one `τ`. -/
noncomputable def tyIsoApp (t : 𝒯) :
    L.obj ((yInst R).obj (op (R.ιT.obj t))) ≅ (yInst S).obj (op (S.ιT.obj t)) where
  hom := tyHom adj γ t
  inv := tyInv adj γ t
  hom_inv_id := by
    apply (adj.homEquiv _ _).injective
    apply (Bimodule.yE (op (R.ιT.obj t))).injective
    rw [← tyHom_spec, ← Category.comp_id (tyInv adj γ t), ← tyInv_spec, gI_gA]
  inv_hom_id := by
    apply (Bimodule.yE (op (S.ιT.obj t))).injective
    rw [← tyInv_spec, ← Category.comp_id (tyHom adj γ t), ← tyHom_spec, gA_gI]

theorem tyInv_nat {t t' : 𝒯} (k : t' ⟶ t) :
    (yInst S).map (S.ιT.map k).op ≫ tyInv adj γ t' =
      tyInv adj γ t ≫ L.map ((yInst R).map (R.ιT.map k).op) := by
  apply (Bimodule.yE (op (S.ιT.obj t))).injective
  rw [Bimodule.yE_naturality_left, ← tyInv_spec, ← Category.comp_id (tyInv adj γ t'),
    ← tyInv_spec, ← Category.comp_id (L.map ((yInst R).map (R.ιT.map k).op)),
    Adjunction.homEquiv_naturality_left, Bimodule.yE_naturality_left, Quiver.Hom.unop_op,
    Quiver.Hom.unop_op, gA_natT]

end typeIso

/-- **T8.10 sub-lemma.** [medium] The paper's proof of 5 ⇒ 4: from a right adjoint `G ⊣`-paired
with `L` and `γ : U_R ∘ G ≅ U_S`, `L y(τ) ≅ y(τ)` naturally in `τ`, via Yoneda applied to
`S-Inst(L y τ, J) ≅ R-Inst(y τ, G J) ≅ (G J)(τ) ≅ J(τ) ≅ S-Inst(y τ, J)`. The iso is pinned
down by the displayed equation (`β.inv` is the Yoneda preimage of that composite). -/
theorem T8_10_exists_typeIso {L : Instance R ⥤ Instance S} {G : Instance S ⥤ Instance R}
    (adj : L ⊣ G) (γ : G ⋙ restrictAlg R ≅ restrictAlg S) :
    ∃ β : R.ιT.op ⋙ yInst R ⋙ L ≅ S.ιT.op ⋙ yInst S,
      ∀ (J : Instance S) (t : 𝒯) (f : L.obj ((yInst R).obj (op (R.ιT.obj t))) ⟶ J),
        (γ.hom.app J).hom.app t (Bimodule.yE (op (R.ιT.obj t)) (adj.homEquiv _ _ f)) =
          Bimodule.yE (op (S.ιT.obj t)) (β.inv.app (op t) ≫ f) :=
  by
  let β' : S.ιT.op ⋙ yInst S ≅ R.ιT.op ⋙ yInst R ⋙ L :=
    NatIso.ofComponents (fun t => (tyIsoApp adj γ t.unop).symm) (fun {t t'} k => by
      change (yInst S).map (S.ιT.map k.unop).op ≫ tyInv adj γ t'.unop =
        tyInv adj γ t.unop ≫ L.map ((yInst R).map (R.ιT.map k.unop).op)
      exact tyInv_nat adj γ k.unop)
  refine ⟨β'.symm, fun J t f => ?_⟩
  have hb : β'.symm.inv.app (op t) = tyInv adj γ t := rfl
  rw [hb]
  exact tyInv_spec adj γ t J f

/-- **T8.10 sub-lemma.** [medium] `Γ_{L∘y} ≅ G` for `L ⊣ G`:
`(Γ_{L∘y} J)(r) = S-Inst(L y r, J) ≅ R-Inst(y r, G J) ≅ (G J)(r)`, naturally in `r` and `J`.
(Any type iso `β` works; `Γ` only sees the underlying functor.) -/
theorem T8_10_exists_gammaIso {L : Instance R ⥤ Instance S} {G : Instance S ⥤ Instance R}
    (adj : L ⊣ G) (β : R.ιT.op ⋙ yInst R ⋙ L ≅ S.ιT.op ⋙ yInst S) :
    ∃ e : ((Bimodule.unit R).postcomp L β).Gamma ≅ G,
      ∀ (J : Instance S) (r : R.Collage) (f : L.obj ((yInst R).obj (op r)) ⟶ J),
        (e.hom.app J).hom.app r f = Bimodule.yE (op r) (adj.homEquiv _ _ f) := by
  refine ⟨NatIso.ofComponents (fun J => ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun r => Equiv.toIso ((adj.homEquiv _ _).trans (Bimodule.yE (op r))))
    (fun {r r'} k => by
      have key : ∀ f : L.obj ((yInst R).obj (op r)) ⟶ J,
          Bimodule.yE (op r') (adj.homEquiv _ _ (L.map ((yInst R).map k.op) ≫ f)) =
            (G.obj J).obj.map k (Bimodule.yE (op r) (adj.homEquiv _ _ f)) := fun f => by
        rw [Adjunction.homEquiv_naturality_left, Bimodule.yE_naturality_left]
        rfl
      ext f
      exact key f)))
    (fun {J J'} g => by
      have key : ∀ (r : R.Collage) (f : L.obj ((yInst R).obj (op r)) ⟶ J),
          Bimodule.yE (op r) (adj.homEquiv _ _ (f ≫ g)) =
            (G.map g).hom.app r (Bimodule.yE (op r) (adj.homEquiv _ _ f)) := fun r f => by
        rw [Adjunction.homEquiv_naturality_right]
        rfl
      ext r f
      exact key r f), fun J r f => rfl⟩

/-- **T8.10 sub-lemma.** [medium-hard] With `β` and `e` as characterised above, `e` is a 2-cell
of the slice `Cat/Type-Alg`. Proof: `ext J t f`, unfold `gammaSliceIso` (Yoneda
`yInstYoneda` and `α` of `postcomp`, i.e. `β`), and use `hβ`, `he`. -/
theorem T8_10_gammaIso_comm {L : Instance R ⥤ Instance S} {G : Instance S ⥤ Instance R}
    (adj : L ⊣ G) (γ : G ⋙ restrictAlg R ≅ restrictAlg S)
    (β : R.ιT.op ⋙ yInst R ⋙ L ≅ S.ιT.op ⋙ yInst S)
    (hβ : ∀ (J : Instance S) (t : 𝒯) (f : L.obj ((yInst R).obj (op (R.ιT.obj t))) ⟶ J),
        (γ.hom.app J).hom.app t (Bimodule.yE (op (R.ιT.obj t)) (adj.homEquiv _ _ f)) =
          Bimodule.yE (op (S.ιT.obj t)) (β.inv.app (op t) ≫ f))
    (e : ((Bimodule.unit R).postcomp L β).Gamma ≅ G)
    (he : ∀ (J : Instance S) (r : R.Collage) (f : L.obj ((yInst R).obj (op r)) ⟶ J),
        (e.hom.app J).hom.app r f = Bimodule.yE (op r) (adj.homEquiv _ _ f)) :
    Functor.whiskerRight e.hom (restrictAlg R) ≫ γ.hom =
      ((Bimodule.unit R).postcomp L β).gammaSliceIso.hom := by
  ext J t f
  refine (congrArg (gA γ J t) (he J (R.ιT.obj t) f)).trans ((hβ J t f).trans ?_)
  refine Eq.trans ?_ (Bimodule.gammaSliceIso_hom_apply ((Bimodule.unit R).postcomp L β) J t f).symm
  congr 1
  simp [Bimodule.postcomp, Bimodule.unit]

/-- An iso in the slice hom-category from an iso of underlying functors compatible in one
direction. -/
def sliceIsoMk {𝒜 𝒞 𝒟 : Type*} [Category 𝒜] [Category 𝒞] [Category 𝒟]
    {P : 𝒞 ⥤ 𝒜} {Q : 𝒟 ⥤ 𝒜} {X Y : SliceHom P Q} (e : X.H ≅ Y.H)
    (h : Functor.whiskerRight e.hom Q ≫ Y.iso.hom = X.iso.hom) : X ≅ Y where
  hom := SliceHom.Hom.mk e.hom h
  inv := SliceHom.Hom.mk e.inv (by
    rw [← h, ← Category.assoc, ← Functor.whiskerRight_comp, e.inv_hom_id,
      Functor.whiskerRight_id', Category.id_comp])
  hom_inv_id := SliceHom.hom_ext e.hom_inv_id
  inv_hom_id := SliceHom.hom_ext e.inv_hom_id

variable (R S)

/-- `Γ_–` is essentially surjective (assembled from the three sub-lemmas above; no sorry). -/
theorem gammaFunctor_essSurj : (gammaFunctor R S).EssSurj := by
  refine ⟨fun X => ?_⟩
  haveI : X.unop.obj.H.IsRightAdjoint := X.unop.property
  let adj := Adjunction.ofIsRightAdjoint X.unop.obj.H
  obtain ⟨β, hβ⟩ := T8_10_exists_typeIso adj X.unop.obj.iso
  obtain ⟨e, he⟩ := T8_10_exists_gammaIso adj β
  have hc := T8_10_gammaIso_comm adj X.unop.obj.iso β hβ e he
  refine ⟨(Bimodule.unit R).postcomp _ β, ⟨?_⟩⟩
  exact (ObjectProperty.isoMk _ (sliceIsoMk (X := X.unop.obj) e.symm (by
    rw [Iso.symm_hom, ← hc, ← Category.assoc, ← Functor.whiskerRight_comp, e.inv_hom_id,
      Functor.whiskerRight_id', Category.id_comp]))).op

end RAdjType

/-- **T8.10 (1) ⇔ (5).** `R Bimod S ≌ RAdj_Type(S-Inst, R-Inst)ᵒᵖ` (assembled; no sorry). -/
theorem T8_10_bimodule_equiv_radj (R S : Schema 𝒯) :
    Nonempty (Bimodule R S ≌ (RAdjType S R)ᵒᵖ) := by
  haveI := RAdjType.T8_10_gammaFunctor_faithful R S
  haveI := RAdjType.T8_10_gammaFunctor_full R S
  haveI := RAdjType.gammaFunctor_essSurj R S
  haveI : (RAdjType.gammaFunctor R S).IsEquivalence := ⟨‹_›, ‹_›, ‹_›⟩
  exact ⟨(RAdjType.gammaFunctor R S).asEquivalence⟩

end AlgDB
