import AlgDB.Double.Extensive
import AlgDB.Paper.P2_25

/-!
# Lemma A.2: components of `L Res_N (P ⊙ Q)` by pushout

`ref/paper.txt` lines 6024-6053 (pushout square (51) on the following lines):

A.2 (Lemma). Take proarrows L : A₀ ⇸ A₁, M : B₀ ⇸ B₁ and N : C₀ ⇸ C₁ in an equipment 𝔻 with extensive collages and local finite colimits. Let X ∈ L Simp M and Y ∈ M Simp N be simplices, and let P : L̃ ⇸ M̃ and Q : M̃ ⇸ Ñ be proarrows with X ≅ L Res_M(P) and Y ≅ M Res_N(Q) (Section 2.22). Then the components of L Res_N(P ⊙ Q) are computed by a pushout, as follows:
    X_{i,0} ⊙ M ⊙ Y_{1,j} ----> X_{i,0} ⊙ Y_{0,j}
          |                            |
          v                            v
    X_{i,1} ⊙ Y_{1,j} ------> î_{A_i} ⊙ (P ⊙ Q) ⊙ ǐ_{C_j}            (51)
The 2-cells of L Res_N(P ⊙ Q) come from these pushouts in an informal way, which this file does not formalise.

## Symbol mapping
* `i, j : Bool` index the endpoints (`false ↦ 0`, `true ↦ 1`); `endpt A₀ A₁ i = A_i`.
* `⊙` is `≫` (diagrammatic); `H(𝔻)(A_i, C_j)` is `ob A_i ⟶ ob C_j`; "pushout" is `IsPushout`.
* Collages `L̃, M̃, Ñ` are chosen collages `cL cM cN : ChosenCollage _`; `L Res_M` is `simplexRes cL cM`.
  `î_{A_i}` is `cL.hat i`, `ǐ_{C_j}` is `cN.check j`.
* `X ≅ L Res_M(P)` is an iso `eX` in `Simplex L M`; likewise `eY`.
* `X_{i,k}` is `X.comp i k`; `X_{i,*} : X_{i,0} ⊙ M ⇒ X_{i,1}` is `X.cellI i`;
  `Y_{*,j} : M ⊙ Y_{1,j} ⇒ Y_{0,j}` is `Y.cellJ j` (as in `Simplex`, D2.21).
* Top arrow `X_{i,0} ⊙ Y_{*,j}`, left arrow `X_{i,*} ⊙ Y_{1,j}`.
* The right and bottom arrows to `î ⊙ (P ⊙ Q) ⊙ ǐ` are: transport along `eX`, `eY`, then insert the
  counit `ε : ǐ_{B_k} ⊙ î_{B_k} ⇒ U_{M̃}` of 2.11 (`adjCounit`) in the middle (`k = 0` for the right
  arrow, `k = 1` for the bottom arrow), and reassociate.  (The paper calls this step evident.)
* Hypotheses (equipment with extensive collages and local finite colimits): `HasExtensiveCollages V H` and
  `HasLocalFiniteColimits V H`.
* The closing remark about 2-cells (found from the pushouts) is not formalised (informal).
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat Limits

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]
  [PseudoDoubleCat.{w} V H]

/-- The endpoint `A_i` of a proarrow `A₀ ⇸ A₁` (`false ↦ A₀`, `true ↦ A₁`). -/
def LA_2_endpt (A₀ A₁ : V) : Bool → V
  | false => A₀
  | true => A₁

/-- `î_{A_i}` for a chosen collage. -/
noncomputable def LA_2_hat {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (c : ChosenCollage M) :
    (i : Bool) → ob (LA_2_endpt A₀ A₁ i) ⟶ ob c.X
  | false => c.c0.hat
  | true => c.c1.hat

/-- `ǐ_{A_i}` for a chosen collage. -/
noncomputable def LA_2_check {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (c : ChosenCollage M) :
    (i : Bool) → ob c.X ⟶ ob (LA_2_endpt A₀ A₁ i)
  | false => c.j0.check
  | true => c.j1.check

/-- The counit `ε_{i_{A_i}} : ǐ_{A_i} ⊙ î_{A_i} ⇒ U_{M̃}`. -/
noncomputable def LA_2_counit {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (c : ChosenCollage M) :
    (i : Bool) → LA_2_check c i ≫ LA_2_hat c i ⟶ 𝟙 (ob c.X)
  | false => adjCounit c.c0 c.j0
  | true => adjCounit c.c1 c.j1

/-- The component `X_{i,k}` of a simplex. -/
def LA_2_comp {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁} (X : Simplex M N) :
    (i k : Bool) → ob (LA_2_endpt A₀ A₁ i) ⟶ ob (LA_2_endpt B₀ B₁ k)
  | false, false => X.X00
  | false, true => X.X01
  | true, false => X.X10
  | true, true => X.X11

/-- `X_{*,k} : M ⊙ X_{1,k} ⇒ X_{0,k}` as a 2-cell of `H`. -/
noncomputable def LA_2_cellJ {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁}
    (X : Simplex M N) : (k : Bool) → M ≫ LA_2_comp X true k ⟶ LA_2_comp X false k
  | false => globular X.cellS0
  | true => globular X.cellS1

/-- `X_{i,*} : X_{i,0} ⊙ N ⇒ X_{i,1}` as a 2-cell of `H`. -/
noncomputable def LA_2_cellI {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁}
    (X : Simplex M N) : (i : Bool) → LA_2_comp X i false ≫ N ⟶ LA_2_comp X i true
  | false => globular X.cell0S
  | true => globular X.cell1S

/-- The component `α_{i,k} : X_{i,k} ⇒ î_{A_i} ⊙ P ⊙ ǐ_{B_k}` of a morphism of simplices
`X ⟶ L Res_M(P)` (components of `simplexRes`, D2.22). -/
noncomputable def LA_2_toRes {A₀ A₁ B₀ B₁ : V} {L : ob A₀ ⟶ ob A₁} {M : ob B₀ ⟶ ob B₁}
    {cL : ChosenCollage L} {cM : ChosenCollage M} {P : ob cL.X ⟶ ob cM.X} {X : Simplex L M}
    (f : X ⟶ (simplexRes cL cM).obj P) :
    (i k : Bool) → LA_2_comp X i k ⟶ LA_2_hat cL i ≫ (P ≫ LA_2_check cM k)
  | false, false => f.α00
  | false, true => f.α01
  | true, false => f.α10
  | true, true => f.α11

/-- Inserting the counit in the middle:
`h ⊙ (P ⊙ ǐ) ⊙ (î ⊙ (Q ⊙ j)) ⇒ h ⊙ ((P ⊙ Q) ⊙ j)`.  (The arrow into (51) that the paper calls evident.) -/
noncomputable def LA_2_merge {a b c d e f : H} (h : a ⟶ b) (P : b ⟶ c) (k : c ⟶ d) (k' : d ⟶ c)
    (Q : c ⟶ e) (j : e ⟶ f) (ε : k ≫ k' ⟶ 𝟙 c) :
    (h ≫ (P ≫ k)) ≫ (k' ≫ (Q ≫ j)) ⟶ h ≫ ((P ≫ Q) ≫ j) :=
  𝟙 _ ⊗≫ h ◁ P ◁ ε ▷ (Q ≫ j) ⊗≫ 𝟙 _

section LA_2_gen
variable {B : Type*} [Bicategory B]

/-- Abstract core: the `M`-square in `H(x,x)` is a pushout, given the counit square (17). -/
theorem LA_2_coreGen {a0 a1 x : B} {h0 : a0 ⟶ x} {r0 : x ⟶ a0} {h1 : a1 ⟶ x} {r1 : x ⟶ a1}
    (adj0 : Bicategory.Adjunction h0 r0) (adj1 : Bicategory.Adjunction h1 r1)
    {M : a0 ⟶ a1} (m : M ≅ h0 ≫ 𝟙 x ≫ r1)
    (hsq : IsPushout ((adj0.counit ▷ (r1 ≫ h1)) ≫ (λ_ (r1 ≫ h1)).hom)
      (((r0 ≫ h0) ◁ adj1.counit) ≫ (ρ_ (r0 ≫ h0)).hom) adj1.counit adj0.counit) :
    IsPushout
      (r0 ◁ (adj1.homEquiv₂.symm (m.hom ≫ (α_ h0 (𝟙 x) r1).inv) ≫ (ρ_ h0).hom))
      ((α_ r0 M h1).inv ≫ (adj0.homEquiv₁ m.hom ≫ (λ_ r1).hom) ▷ h1)
      adj0.counit adj1.counit := by
  have h := hsq.flip
  refine h.of_iso
    (α_ r0 h0 (r1 ≫ h1) ≪≫ whiskerLeftIso r0 ((α_ h0 r1 h1).symm ≪≫
      whiskerRightIso (whiskerLeftIso h0 (λ_ r1).symm ≪≫ m.symm) h1))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.id_comp, Category.comp_id, Adjunction.homEquiv₂_symm_apply,
      Adjunction.homEquiv₁_apply]
  all_goals
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  case refine_1 =>
    rw [← Bicategory.whiskerLeft_comp_assoc r0 (m.inv ▷ h1), ← Bicategory.comp_whiskerRight,
      m.inv_hom_id]
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
    bicategory
  case refine_2 =>
    rw [← associator_inv_naturality_middle_assoc,
      ← Bicategory.whiskerLeft_comp_assoc r0 (m.inv ▷ h1), ← Bicategory.comp_whiskerRight,
      m.inv_hom_id]
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
    bicategory


/-- Coherence transport of the whiskered core square to the shape of (51) for `resSimplex`. -/
theorem LA_2_stdGen {a xL xM xN b0 b1 c : B} (h : a ⟶ xL) (P : xL ⟶ xM) (k0 : xM ⟶ b0)
    (k1 : xM ⟶ b1) (h0 : b0 ⟶ xM) (h1 : b1 ⟶ xM) (Q : xM ⟶ xN) (j : xN ⟶ c) {M : b0 ⟶ b1}
    (resL : M ≫ h1 ⟶ h0) (resR : k0 ≫ M ⟶ k1)
    (ε0 : k0 ≫ h0 ⟶ 𝟙 xM) (ε1 : k1 ≫ h1 ⟶ 𝟙 xM)
    (hw : IsPushout ((h ≫ P) ◁ ((k0 ◁ resL) ▷ (Q ≫ j)))
      ((h ≫ P) ◁ (((α_ k0 M h1).inv ≫ resR ▷ h1) ▷ (Q ≫ j)))
      ((h ≫ P) ◁ (ε0 ▷ (Q ≫ j))) ((h ≫ P) ◁ (ε1 ▷ (Q ≫ j)))) :
    IsPushout
      ((h ≫ (P ≫ k0)) ◁ ((α_ M h1 (Q ≫ j)).inv ≫ resL ▷ (Q ≫ j)))
      ((α_ (h ≫ (P ≫ k0)) M (h1 ≫ (Q ≫ j))).inv ≫
        ((α_ h (P ≫ k0) M).hom ≫ h ◁ ((α_ P k0 M).hom ≫ P ◁ resR)) ▷ (h1 ≫ (Q ≫ j)))
      (LA_2_merge h P k0 h0 Q j ε0) (LA_2_merge h P k1 h1 Q j ε1) := by
  refine hw.of_iso'
    (⟨𝟙 _ ⊗≫ 𝟙 _, 𝟙 _ ⊗≫ 𝟙 _, by bicategory, by bicategory⟩)
    (⟨𝟙 _ ⊗≫ 𝟙 _, 𝟙 _ ⊗≫ 𝟙 _, by bicategory, by bicategory⟩)
    (⟨𝟙 _ ⊗≫ 𝟙 _, 𝟙 _ ⊗≫ 𝟙 _, by bicategory, by bicategory⟩)
    (⟨𝟙 _ ⊗≫ 𝟙 _, 𝟙 _ ⊗≫ 𝟙 _, by bicategory, by bicategory⟩) ?_ ?_ ?_ ?_
  all_goals
    simp only [LA_2_merge]
    bicategory


/-- Transport of the pushout (51) along isomorphisms of the components. -/
theorem LA_2_trGen {a b0 b1 c : B} {W : a ⟶ c} {M : b0 ⟶ b1} {X0 X'0 : a ⟶ b0} {X1 X'1 : a ⟶ b1}
    {Y1 Y'1 : b1 ⟶ c} {Y0 Y'0 : b0 ⟶ c}
    (aX0 : X0 ≅ X'0) (aX1 : X1 ≅ X'1) (bY1 : Y1 ≅ Y'1) (bY0 : Y0 ≅ Y'0)
    (gI : X0 ≫ M ⟶ X1) (gI' : X'0 ≫ M ⟶ X'1) (gJ : M ≫ Y1 ⟶ Y0) (gJ' : M ≫ Y'1 ⟶ Y'0)
    (hI : aX0.hom ▷ M ≫ gI' = gI ≫ aX1.hom) (hJ : M ◁ bY1.hom ≫ gJ' = gJ ≫ bY0.hom)
    {r0 : X'0 ≫ Y'0 ⟶ W} {r1 : X'1 ≫ Y'1 ⟶ W}
    (hp : IsPushout (X'0 ◁ gJ') ((α_ X'0 M Y'1).inv ≫ gI' ▷ Y'1) r0 r1) :
    IsPushout (X0 ◁ gJ) ((α_ X0 M Y1).inv ≫ gI ▷ Y1)
      ((aX0.hom ▷ Y0) ≫ X'0 ◁ bY0.hom ≫ r0) ((aX1.hom ▷ Y1) ≫ X'1 ◁ bY1.hom ≫ r1) := by
  refine hp.of_iso'
    (whiskerRightIso aX0 (M ≫ Y1) ≪≫ whiskerLeftIso X'0 (whiskerLeftIso M bY1))
    (whiskerRightIso aX0 Y0 ≪≫ whiskerLeftIso X'0 bY0)
    (whiskerRightIso aX1 Y1 ≪≫ whiskerLeftIso X'1 bY1) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← Bicategory.whiskerLeft_comp, hJ, Bicategory.whiskerLeft_comp,
      ← whisker_exchange_assoc]
  · simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [associator_inv_naturality_right_assoc, associator_inv_naturality_left_assoc,
      whisker_exchange gI' bY1.hom, ← Bicategory.comp_whiskerRight_assoc, hI,
      Bicategory.comp_whiskerRight_assoc]
  · simp
  · simp

end LA_2_gen

section LA_2_col

theorem LA_2_h2 (hext : HasExtensiveCollages V H) (hfin : HasLocalFiniteColimits.{w} V H) :
    Cond2.{w} V H (E2_25_hasLocalInitial hfin) :=
  fun M cM => hext.cond223 M cM

theorem LA_2_h3' (hext : HasExtensiveCollages V H) (hfin : HasLocalFiniteColimits.{w} V H) :
    Cond3'.{w} V H :=
  E2_25_three' hfin (LA_2_h2 hext hfin) hext.res_equiv

/-- The `M`-square in `H(M̃, M̃)` is a pushout. -/
theorem LA_2_core (hext : HasExtensiveCollages V H) (hfin : HasLocalFiniteColimits.{w} V H)
    {A₀ A₁ : V} {M : ob A₀ ⟶ ob A₁} (cM : ChosenCollage M) :
    IsPushout (cM.j0.check ◁ cM.resL)
      ((α_ cM.j0.check M cM.c1.hat).inv ≫ cM.resR ▷ cM.c1.hat)
      (adjCounit cM.c0 cM.j0) (adjCounit cM.c1 cM.j1) := by
  have := E2_25_muIso hfin (LA_2_h2 hext hfin) cM
  rw [E2_25_resL_eq, E2_25_resR_eq]
  exact LA_2_coreGen (companionAdjConjoint cM.c0 cM.j0) (companionAdjConjoint cM.c1 cM.j1)
    (asIso cM.E2_23_mu) (LA_2_h3' hext hfin M cM)

/-- Whiskering a pushout on both sides by 1-cells preserves it. -/
theorem LA_2_whisk (hfin : HasLocalFiniteColimits.{w} V H) {A X C : V} (u : ob A ⟶ ob X)
    (v : ob X ⟶ ob C) {Z S T R : ob X ⟶ ob X} {f : Z ⟶ S} {g : Z ⟶ T} {i1 : S ⟶ R} {i2 : T ⟶ R}
    (hp : IsPushout f g i1 i2) :
    IsPushout (u ◁ (f ▷ v)) (u ◁ (g ▷ v)) (u ◁ (i1 ▷ v)) (u ◁ (i2 ▷ v)) := by
  have := E2_25_postPres hfin X X C v
  have := E2_25_prePres hfin A X C u
  exact hp.map (Bicategory.postcomp (ob X) v ⋙ Bicategory.precomp (ob C) u)

end LA_2_col

section LA_2_tr

variable {A₀ A₁ B₀ B₁ : V} {M : ob A₀ ⟶ ob A₁} {N : ob B₀ ⟶ ob B₁}

/-- Components of a simplex morphism. -/
def LA_2_homc {X Y : Simplex M N} (f : X ⟶ Y) :
    (i k : Bool) → LA_2_comp X i k ⟶ LA_2_comp Y i k
  | false, false => f.α00
  | false, true => f.α01
  | true, false => f.α10
  | true, true => f.α11

/-- Components of an isomorphism of simplices. -/
def LA_2_compIso {X Y : Simplex M N} (e : X ≅ Y) (i k : Bool) :
    LA_2_comp X i k ≅ LA_2_comp Y i k where
  hom := LA_2_homc e.hom i k
  inv := LA_2_homc e.inv i k
  hom_inv_id := by
    cases i <;> cases k
    · exact congrArg SimplexHom.α00 e.hom_inv_id
    · exact congrArg SimplexHom.α01 e.hom_inv_id
    · exact congrArg SimplexHom.α10 e.hom_inv_id
    · exact congrArg SimplexHom.α11 e.hom_inv_id
  inv_hom_id := by
    cases i <;> cases k
    · exact congrArg SimplexHom.α00 e.inv_hom_id
    · exact congrArg SimplexHom.α01 e.inv_hom_id
    · exact congrArg SimplexHom.α10 e.inv_hom_id
    · exact congrArg SimplexHom.α11 e.inv_hom_id

theorem LA_2_homc_cellJ {X Y : Simplex M N} (f : X ⟶ Y) (k : Bool) :
    M ◁ LA_2_homc f true k ≫ LA_2_cellJ Y k = LA_2_cellJ X k ≫ LA_2_homc f false k := by
  cases k
  · exact f.comm_S0
  · exact f.comm_S1

theorem LA_2_homc_cellI {X Y : Simplex M N} (f : X ⟶ Y) (i : Bool) :
    LA_2_homc f i false ▷ N ≫ LA_2_cellI Y i = LA_2_cellI X i ≫ LA_2_homc f i true := by
  cases i
  · exact f.comm_0S
  · exact f.comm_1S

end LA_2_tr

variable (V H) in
/-- **Lemma A.2** (paper lines 6024-6053): for every `i, j`, the square (51) is a pushout in
`H(𝔻)(A_i, C_j)`. -/
theorem LA_2_pushout (hext : HasExtensiveCollages V H) (hfin : HasLocalFiniteColimits.{w} V H)
    {A₀ A₁ B₀ B₁ C₀ C₁ : V}
    (L : ob A₀ ⟶ ob A₁) (M : ob B₀ ⟶ ob B₁) (N : ob C₀ ⟶ ob C₁)
    (cL : ChosenCollage L) (cM : ChosenCollage M) (cN : ChosenCollage N)
    (X : Simplex L M) (Y : Simplex M N)
    (P : ob cL.X ⟶ ob cM.X) (Q : ob cM.X ⟶ ob cN.X)
    (eX : X ≅ (simplexRes cL cM).obj P) (eY : Y ≅ (simplexRes cM cN).obj Q)
    (i j : Bool) :
    IsPushout
      -- top: X_{i,0} ⊙ Y_{*,j}
      (LA_2_comp X i false ◁ LA_2_cellJ Y j)
      -- left: X_{i,*} ⊙ Y_{1,j}
      ((α_ (LA_2_comp X i false) M (LA_2_comp Y true j)).inv ≫
        LA_2_cellI X i ▷ LA_2_comp Y true j)
      -- right: X_{i,0} ⊙ Y_{0,j} → î_{A_i} ⊙ (P ⊙ Q) ⊙ ǐ_{C_j}
      ((LA_2_toRes eX.hom i false ▷ LA_2_comp Y false j) ≫
        (LA_2_hat cL i ≫ (P ≫ LA_2_check cM false)) ◁ LA_2_toRes eY.hom false j ≫
        LA_2_merge (LA_2_hat cL i) P (LA_2_check cM false) (LA_2_hat cM false) Q
          (LA_2_check cN j) (LA_2_counit cM false))
      -- bottom: X_{i,1} ⊙ Y_{1,j} → î_{A_i} ⊙ (P ⊙ Q) ⊙ ǐ_{C_j}
      ((LA_2_toRes eX.hom i true ▷ LA_2_comp Y true j) ≫
        (LA_2_hat cL i ≫ (P ≫ LA_2_check cM true)) ◁ LA_2_toRes eY.hom true j ≫
        LA_2_merge (LA_2_hat cL i) P (LA_2_check cM true) (LA_2_hat cM true) Q
          (LA_2_check cN j) (LA_2_counit cM true)) := by
  have hc := LA_2_core hext hfin cM
  cases i <;> cases j <;>
  refine LA_2_trGen (LA_2_compIso eX _ false) (LA_2_compIso eX _ true)
    (LA_2_compIso eY true _) (LA_2_compIso eY false _) (LA_2_cellI X _)
    (LA_2_cellI ((simplexRes cL cM).obj P) _) (LA_2_cellJ Y _)
    (LA_2_cellJ ((simplexRes cM cN).obj Q) _) (LA_2_homc_cellI eX.hom _)
    (LA_2_homc_cellJ eY.hom _) ?_
  · simp only [LA_2_cellI, LA_2_cellJ]
    erw [E2_25_gS0 cM cN Q, E2_25_g0S cL cM P]
    exact LA_2_stdGen cL.c0.hat P cM.j0.check cM.j1.check cM.c0.hat cM.c1.hat Q cN.j0.check cM.resL cM.resR (adjCounit cM.c0 cM.j0) (adjCounit cM.c1 cM.j1) (LA_2_whisk hfin (cL.c0.hat ≫ P) (Q ≫ cN.j0.check) hc)
  · simp only [LA_2_cellI, LA_2_cellJ]
    erw [E2_25_gS1 cM cN Q, E2_25_g0S cL cM P]
    exact LA_2_stdGen cL.c0.hat P cM.j0.check cM.j1.check cM.c0.hat cM.c1.hat Q cN.j1.check cM.resL cM.resR (adjCounit cM.c0 cM.j0) (adjCounit cM.c1 cM.j1) (LA_2_whisk hfin (cL.c0.hat ≫ P) (Q ≫ cN.j1.check) hc)
  · simp only [LA_2_cellI, LA_2_cellJ]
    erw [E2_25_gS0 cM cN Q, E2_25_g1S cL cM P]
    exact LA_2_stdGen cL.c1.hat P cM.j0.check cM.j1.check cM.c0.hat cM.c1.hat Q cN.j0.check cM.resL cM.resR (adjCounit cM.c0 cM.j0) (adjCounit cM.c1 cM.j1) (LA_2_whisk hfin (cL.c1.hat ≫ P) (Q ≫ cN.j0.check) hc)
  · simp only [LA_2_cellI, LA_2_cellJ]
    erw [E2_25_gS1 cM cN Q, E2_25_g1S cL cM P]
    exact LA_2_stdGen cL.c1.hat P cM.j0.check cM.j1.check cM.c0.hat cM.c1.hat Q cN.j1.check cM.resL cM.resR (adjCounit cM.c0 cM.j0) (adjCounit cM.c1 cM.j1) (LA_2_whisk hfin (cL.c1.hat ≫ P) (Q ≫ cN.j1.check) hc)

end AlgDB.Double
