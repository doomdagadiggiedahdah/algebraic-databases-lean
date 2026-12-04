import AlgDB.Paper.PA_3
import AlgDB.Paper.P8_22
import AlgDB.Double.DataH
import AlgDB.Double.DataHPaste

/-!
# Proposition A.3 (paper-faithful siblings of the locked phase-1 `PA_3`)

`ref/paper.txt` lines 6054-6100:

Proposition A.3. The horizontal composition of 2-cells in 𝔻ata, for θ : M ⇒ F M′ G over R ⇸ S and φ : N ⇒ G N′ H over S ⇸ T, is given by Proposition 8.22 as (θ ⊙ φ)_e = θ_e ⊙ φ_e, while (θ ⊙ φ)_t is induced by a diagram whose top row is M_t ←M_o− M_e ⊗ S_o −M_e⊗N_r→ M_e ⊗ N_t, whose bottom row is F̂_e ⊗ M′_t ← F̂_e ⊗ M′_e ⊗ S′_o → F̂_e ⊗ M′_e ⊗ N′_t, and whose vertical maps are θ_t, θ_e ⊗ G_o and θ_e ⊗ φ_t. Here (M ⊙ N)_t and (M′ ⊙ N′)_t are the pushouts of the top and bottom rows, by Proposition A.1.

Naming in `PA_3_framed`: the paper's `M, N` are `M, M'`; the paper's `M′, N′` are `P, P'`; the
cells are `θ : DataCell F G M P`, `φ : DataCell G H M' P'`, and `⊙` of cells is the phase-2
`HData.hcomp` (paper (41)).  `F̂_e ⊗ -` is restriction along `F_e` (`Bimodule.restrict`; on
`Mee`/`Met` it is definitionally `(Mee P).obj (F r)`); the `θ_e ⊗ G_o` leg shows up as the twist
`j2 (F r) (G s) (θ_e x)` in the second-leg equation.
-/

universe u

namespace AlgDB.Bimodule

open CategoryTheory Limits Opposite PA1 PA3

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S T : Schema 𝒯}

/-- The canonical A.1 iso `(M ⊙ N)_e ≅ M_e ⊙ N_e` (the one with `κ x y ↦ x ⊗ y`). -/
noncomputable def PA3eIso (M : Bimodule R S) (N : Bimodule S T) :
    Mee (M.comp N) ≅ Paper.tensor (Mee M) (Mee N) :=
  (tensor_iso_of_wedge (Mee M) (Mee N) (Mee (M.comp N))
    (fun r s u x y => kappa N (M.M.obj (op (R.ιE.obj r))) s u x y)
    (fun _ _ _ u g x y => kappa_dinat N _ u g x y)
    (fun _ s _ _ h x y => kappa_natU N _ s h x y)
    (fun _ _ g s u x y => kappa_natI N (M.M.map (R.ιE.map g).op) s u x y)
    (fun _ u Q f hf => lam_e_universal N _ u Q f hf)).choose

/-- The canonical iso sends `κ x y` to `x ⊗ y`. -/
theorem PA3eIso_kappa (M : Bimodule R S) (N : Bimodule S T) (r : R.E) (s : S.E) (u : T.E)
    (x : ((Mee M).obj (op r)).obj s) (y : ((Mee N).obj (op s)).obj u) :
    ((PA3eIso M N).hom.app (op r)).app u (kappa N (M.M.obj (op (R.ιE.obj r))) s u x y) =
      Paper.tensorIn (Mee M) (Mee N) x y :=
  (tensor_iso_of_wedge (Mee M) (Mee N) (Mee (M.comp N))
    (fun r s u x y => kappa N (M.M.obj (op (R.ιE.obj r))) s u x y)
    (fun _ _ _ u g x y => kappa_dinat N _ u g x y)
    (fun _ s _ _ h x y => kappa_natU N _ s h x y)
    (fun _ _ g s u x y => kappa_natI N (M.M.map (R.ιE.map g).op) s u x y)
    (fun _ u Q f hf => lam_e_universal N _ u Q f hf)).choose_spec r s u x y

/-! ### Phase B helpers: elementwise form of the framed composite `hcomp` -/

section helpers

variable {R' S' T' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
  {H : SchemaMapping T T'}

/-- A leg is the unit followed by `Λ` of the Yoneda map of its element. -/
theorem PA3_leg_eq_lu (N : Bimodule S T) (I : Instance S) (c : S.Collage) (z : I.obj.obj c) :
    leg N I c z = N.lambdaUnit.app (op c) ≫ N.Lambda.map ((Bimodule.yE (op c)).symm z) := by
  rfl

/-- The transpose of a map out of `y c` along `F̂ ⊣ Δ_F`, precomposed with the unit. -/
theorem PA3_lu_transpose (G : SchemaMapping S S') (K : Instance S') (c : S.Collage)
    (f : (yInst S).obj (op c) ⟶ (delta G).obj K) :
    G.companion.lambdaUnit.app (op c) ≫ ((HData.hatAdj G).homEquiv _ _).symm f =
      (Bimodule.yE (op (G.collage.obj c))).symm (Bimodule.yE (op c) f) := by
  apply (Bimodule.yE (op (G.collage.obj c))).injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  set ψ := ((HData.hatAdj G).homEquiv _ _).symm f with hψ
  have hf : f = (HData.hatAdj G).homEquiv _ _ ψ := by rw [hψ, Equiv.apply_symm_apply]
  rw [hf, HData.hatAdj_homEquiv, Bimodule.yE_comp]
  erw [HData.yE_lamHomEquiv, HData.lamCocone_mk_id]
  rfl

theorem PA3_leg_paste {M : HData.of R ⟶ HData.of S} {M' : HData.of S ⟶ HData.of T}
    {P : HData.of R' ⟶ HData.of S'} {P' : HData.of S' ⟶ HData.of T'} (θ : HData.DataCell F G M P) (φ : HData.DataCell G H M' P')
    (X : R.Collageᵒᵖ) (c : S.Collage) (x : (M.M.obj X).obj.obj c) :
    leg M' (M.M.obj X) c x ≫ (HData.hcomp θ φ).φ.app X =
      φ.φ.app (op c) ≫ (delta H).map
        (leg P' (P.M.obj (F.collage.op.obj X)) (G.collage.obj c) ((θ.φ.app X).hom.app c x)) := by
  refine Eq.trans (congrArg (leg M' (M.M.obj X) c x ≫ ·)
    (congrArg (fun t => t.app X) (HData.hcomp_eq_pasteHat θ φ))) ?_
  have e : (HData.pasteCell θ φ).app X = M'.Lambda.map (θ.φ.app X) ≫
      (HData.lambdaPhi φ).app ((delta G).obj (P.M.obj (F.collage.op.obj X))) ≫
      (delta H).map (P'.Lambda.map ((HData.hatAdj G).counit.app (P.M.obj (F.collage.op.obj X)))) :=
    rfl
  rw [e]
  set K := P.M.obj (F.collage.op.obj X) with hK
  set z := (θ.φ.app X).hom.app c x with hz
  have h1 : leg M' (M.M.obj X) c x ≫ M'.Lambda.map (θ.φ.app X) = leg M' ((delta G).obj K) c z :=
    (leg_nat M' (θ.φ.app X) c x).symm
  erw [← Category.assoc, h1]
  have hl : leg M' ((delta G).obj K) c z =
      M'.lambdaUnit.app (op c) ≫ M'.Lambda.map ((Bimodule.yE (op c)).symm z) :=
    PA3_leg_eq_lu M' _ c z
  have key := (HData.lambdaPhi φ).naturality ((Bimodule.yE (op c)).symm z)
  have hu := HData.lambdaPhi_unit φ (op c)
  have h2 := PA3_lu_transpose G K c ((Bimodule.yE (op c)).symm z)
  erw [Equiv.apply_symm_apply (Bimodule.yE (op c)) z, Adjunction.homEquiv_counit] at h2
  have step : M'.Lambda.map ((Bimodule.yE (op c)).symm z) ≫
      (HData.lambdaPhi φ).app ((delta G).obj K) ≫
        (delta H).map (P'.Lambda.map ((HData.hatAdj G).counit.app K)) =
      (HData.lambdaPhi φ).app ((yInst S).obj (op c)) ≫
        (delta H).map (P'.Lambda.map (G.companion.Lambda.map ((Bimodule.yE (op c)).symm z) ≫
          (HData.hatAdj G).counit.app K)) := by
    erw [← Category.assoc]
    erw [key]
    refine (Category.assoc _ _ _).trans (congrArg _ ?_)
    change (delta H).map _ ≫ (delta H).map _ = _
    erw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  erw [hl, Category.assoc]
  erw [step]
  erw [← Category.assoc, hu, Category.assoc]
  congr 1
  erw [← Functor.map_comp]
  congr 1
  erw [PA3_leg_eq_lu P' K _ z]
  refine (Category.assoc _ _ _).trans (congrArg (P'.lambdaUnit.app (op (G.collage.obj c)) ≫ ·) ?_)
  erw [← Functor.map_comp, h2]
  rfl

end helpers

/-- **A.3, `e` component (globular), canonical-iso form.**  The A.1 iso is pinned by
`κ x y ↦ x ⊗ y`, and `(θ ⊙ φ)_e = θ_e ⊙ φ_e` under it, naturally in both bimodules. -/
theorem PA_3_e_canonical :
    (∀ (M : Bimodule R S) (N : Bimodule S T) (r : R.E) (s : S.E) (u : T.E)
        (x : ((Mee M).obj (op r)).obj s) (y : ((Mee N).obj (op s)).obj u),
        ((PA3eIso M N).hom.app (op r)).app u (kappa N (M.M.obj (op (R.ιE.obj r))) s u x y) =
          Paper.tensorIn (Mee M) (Mee N) x y) ∧
    ∀ {M M' : Bimodule R S} {N N' : Bimodule S T} (θ : M ⟶ M') (φ : N ⟶ N'),
      eMap (hcomp θ φ) ≫ (PA3eIso M' N').hom =
        (PA3eIso M N).hom ≫ tensorMap (eMap θ) (eMap φ) := by
  refine ⟨fun M N r s u x y => PA3eIso_kappa M N r s u x y, ?_⟩
  intro M M' N N' θ φ
  apply NatTrans.ext; funext r
  apply NatTrans.ext; funext u
  obtain ⟨r⟩ := r
  let I := M.M.obj (op (R.ιE.obj r))
  let I' := M'.M.obj (op (R.ιE.obj r))
  let Q := ((Paper.tensor (Mee M') (Mee N')).obj (op r)).obj u
  let L : ((Mee (M.comp N)).obj (op r)).obj u → Q :=
    fun z => ((eMap (hcomp θ φ) ≫ (PA3eIso M' N').hom).app (op r)).app u z
  let Rt : ((Mee (M.comp N)).obj (op r)).obj u → Q :=
    fun z => (((PA3eIso M N).hom ≫ tensorMap (eMap θ) (eMap φ)).app (op r)).app u z
  have hk : ∀ s x y, L (kappa N I s u x y) =
      Paper.tensorIn (Mee M') (Mee N') (((eMap θ).app (op r)).app s x)
        (((eMap φ).app (op s)).app u y) := by
    intro s x y
    have e1 : ((eMap (hcomp θ φ)).app (op r)).app u (kappa N I s u x y) =
        kappa N' I' s u (((eMap θ).app (op r)).app s x) (((eMap φ).app (op s)).app u y) :=
      ((kappa_natN φ I' s u _ y).trans
        (congrArg (ConcreteCategory.hom (((lambdaMap φ).app I').hom.app _))
          (kappa_natI N (θ.φ.app (op (R.ιE.obj r))) s u x y))).symm
    exact (congrArg (ConcreteCategory.hom (((PA3eIso M' N').hom.app (op r)).app u)) e1).trans
      (PA3eIso_kappa M' N' r s u _ _)
  have hR : ∀ s x y, Rt (kappa N I s u x y) =
      Paper.tensorIn (Mee M') (Mee N') (((eMap θ).app (op r)).app s x)
        (((eMap φ).app (op s)).app u y) := by
    intro s x y
    exact (congrArg (ConcreteCategory.hom (((tensorMap (eMap θ) (eMap φ)).app (op r)).app u))
      (PA3eIso_kappa M N r s u x y)).trans (tensorMap_tensorIn _ _ _ _)
  obtain ⟨h0, -, huniq⟩ := lam_e_universal N I u Q (fun s x y => L (kappa N I s u x y))
    (fun s s' g x y => congrArg L (kappa_dinat N I u g x y))
  have hLR : L = Rt := (huniq L (fun _ _ _ => rfl)).trans
    (huniq Rt (fun s x y => (hR s x y).trans (hk s x y).symm)).symm
  ext z
  exact congrFun hLR z

theorem PA3_isTPushout (M : Bimodule R S) (N : Bimodule S T) :
    IsTPushout M N (compJ1 M N) (fun r s x => j2I N (M.M.obj (op (R.ιE.obj r))) s x) := by
  have hcoc : IsTCocone M N (Met (M.comp N)) (compJ1 M N)
      (fun r s x => j2I N (M.M.obj (op (R.ιE.obj r))) s x) := by
    refine ⟨?_, ?_, ?_⟩
    · intro r s s' g x; exact j2I_dinat N _ g x
    · intro r r' g s x; exact j2I_natI N (M.M.map (R.ιE.map g).op) s x
    · intro r s t x o; exact j1I_attr N _ s t x o
  refine ⟨hcoc, ?_⟩
  intro P hP i1 i2 hi
  obtain ⟨hdin, hnat, hatt⟩ := hi
  have U : ∀ r : R.E, ∃! w : (restrictT T).obj (N.Lambda.obj (M.M.obj (op (R.ιE.obj r)))) ⟶
      P.obj (op r), j1I N _ ≫ w = i1.app (op r) ∧ ∀ s x, j2I N _ s x ≫ w = i2 r s x := by
    intro r
    have := hP (op r)
    exact lam_t_universal N _ (P.obj (op r)) (i1.app (op r)) (i2 r) (hdin r) (hatt r)
  choose w hw hwu using U
  have wnat : ∀ (r r' : R.E) (g : r' ⟶ r),
      (restrictT T).map (N.Lambda.map (M.M.map (R.ιE.map g).op)) ≫ w r' = w r ≫ P.map g.op := by
    intro r r' g
    have := hP (op r')
    obtain ⟨v, -, uniq⟩ := lam_t_universal N (M.M.obj (op (R.ιE.obj r))) (P.obj (op r'))
      (i1.app (op r) ≫ P.map g.op) (fun s x => i2 r s x ≫ P.map g.op)
      (fun s s' g' x => by erw [hdin r s s' g' x]; rw [Category.assoc])
      (fun s t x o => congrArg (ConcreteCategory.hom ((P.map g.op).app t)) (hatt r s t x o))
    refine (uniq _ ⟨?_, ?_⟩).trans (uniq _ ⟨?_, ?_⟩).symm
    · rw [← Category.assoc, ← j1I_natI, Category.assoc, (hw r').1]
      exact i1.naturality g.op
    · intro s x
      rw [← Category.assoc]
      exact (congrArg (· ≫ w r') (j2I_natI N (M.M.map (R.ιE.map g).op) s x).symm).trans
        (((hw r').2 s _).trans (hnat r r' g s x))
    · rw [← Category.assoc, (hw r).1]
    · intro s x; rw [← Category.assoc, (hw r).2 s x]
  let W : Met (M.comp N) ⟶ P :=
    { app := fun r => w r.unop
      naturality := by
        rintro ⟨r⟩ ⟨r'⟩ ⟨g⟩
        exact wnat r r' g }
  refine ⟨W, ⟨?_, fun r s x => (hw r).2 s x⟩, ?_⟩
  · apply NatTrans.ext; funext r; exact (hw r.unop).1
  · rintro w' ⟨h1, h2⟩
    apply NatTrans.ext; funext r
    exact hwu r.unop (w'.app r) ⟨congrArg (fun f => f.app r) h1, h2 r.unop⟩

section framed

variable {R' S' T' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
  {H : SchemaMapping T T'}

/-- **A.3, framed (general F, G, H).**  For framed 2-cells `θ : M ⇒ F P G`, `φ : M' ⇒ G P' H`:
* `e`: `(θ ⊙ φ)_e = θ_e ⊙ φ_e`, i.e. under the canonical A.1 iso, `(θ ⊙ φ)_e (κ x y) =
  θ_e x ⊗ φ_e y` in `(P ⊙ P')_e(F r, H u)`;
* `t`, first leg: `j1 ≫ (θ ⊙ φ)_t = θ_t ≫ F̂_e-restricted j1′`;
* `t`, second leg (the `θ_e ⊗ G_o` / `θ_e ⊗ φ_t` twist):
  `j2 x ≫ (θ ⊙ φ)_t = φ_t ≫ j2′ (θ_e x)`, at entities `F r`, `G s`;
and `j1, j2` exhibit `(M ⊙ M')_t`, `(P ⊙ P')_t` as the A.1 pushouts. -/
theorem PA_3_framed
    {M : Bimodule R S} {M' : Bimodule S T} {P : Bimodule R' S'} {P' : Bimodule S' T'}
    (θ : HData.DataCell F G M P) (φ : HData.DataCell G H M' P') :
    (∀ (r : R.E) (s : S.E) (u : T.E) (x : ((Mee M).obj (op r)).obj s)
        (y : ((Mee M').obj (op s)).obj u),
        ((PA3eIso P P').hom.app (op (F.E.obj r))).app (H.E.obj u)
          (((HData.thetaE (HData.hcomp θ φ)).app (op r)).app u
            (kappa M' (M.M.obj (op (R.ιE.obj r))) s u x y)) =
          Paper.tensorIn (Mee P) (Mee P') (((HData.thetaE θ).app (op r)).app s x)
            (((HData.thetaE φ).app (op s)).app u y)) ∧
    (∀ r : R.E, (compJ1 M M').app (op r) ≫ (HData.thetaT (HData.hcomp θ φ)).app (op r) =
        (HData.thetaT θ).app (op r) ≫ (compJ1 P P').app (op (F.E.obj r))) ∧
    (∀ (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s),
        j2I M' (M.M.obj (op (R.ιE.obj r))) s x ≫ (HData.thetaT (HData.hcomp θ φ)).app (op r) =
          (HData.thetaT φ).app (op s) ≫
            j2I P' (P.M.obj (op (R'.ιE.obj (F.E.obj r)))) (G.E.obj s)
              (((HData.thetaE θ).app (op r)).app s x)) ∧
    IsTPushout M M' (compJ1 M M') (fun r s x => j2I M' (M.M.obj (op (R.ιE.obj r))) s x) ∧
    IsTPushout P P' (compJ1 P P') (fun r s x => j2I P' (P.M.obj (op (R'.ιE.obj r))) s x) := by
  refine ⟨?_, ?_, ?_, PA3_isTPushout M M', PA3_isTPushout P P'⟩
  · intro r s u x y
    have hp := PA3_leg_paste θ φ (op (R.ιE.obj r)) (.ent s) x
    have h2' := congrArg (fun k => k.hom.app (.ent u)) hp
    have h3 := congrArg (fun f => f y) h2'
    exact (congrArg (ConcreteCategory.hom (((PA3eIso P P').hom.app _).app _)) h3).trans
      (PA3eIso_kappa P P' _ _ _ _ _)
  · intro r
    ext t a
    have hp := PA3_leg_paste θ φ (op (R.ιE.obj r)) (.ty t) a
    have h2' := congrArg (fun k => k.hom.app (.ty t)
      ((M'.α.inv.app (op t)).hom.app (.ty t) (𝟙 (T.ιT.obj t)))) hp
    have hα : M'.α.inv ≫ Functor.whiskerLeft S.ιT.op φ.φ = (restrict P' G H).α.inv := by
      erw [Iso.inv_comp_eq, ← φ.comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl
    have h3 := congrArg (fun f => (f.app (op t)).hom.app (Schema.Collage.ty t) (𝟙 (T.ιT.obj t))) hα
    simp only at h2' h3
    refine h2'.trans ?_
    exact congrArg (fun y => ConcreteCategory.hom ((leg P' (P.M.obj (op (R'.ιE.obj (F.E.obj r))))
      (.ty t) (ConcreteCategory.hom ((θ.φ.app (op (R.ιE.obj r))).hom.app (.ty t)) a)).hom.app
      (.ty t)) y) h3
  · intro r s x
    have hp := PA3_leg_paste θ φ (op (R.ιE.obj r)) (.ent s) x
    apply NatTrans.ext; funext t
    exact congrArg (fun k => k.hom.app (.ty t)) hp

end framed

end AlgDB.Bimodule
