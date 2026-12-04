import AlgDB.Bicat.Equipment
import AlgDB.Paper.S8_29

/-!
# Proposition 8.22: decomposed form of a 2-cell of 𝔻ata

`ref/paper.txt` lines 4847-4972:

Proposition 8.22: a 2-cell θ of 𝔻ata (39) amounts to a pair of profunctor morphisms θ_e : M_e ⇒ M'_e (frames F_e, G_e) and θ_t : M_t ⇒ M'_t (frames F_e, id_Type) obeying (45): (45a) θ_e then M'_o along G_o equals M_o then θ_t; (45b) M_r then θ_t equals F_o then M'_r.

Phase-1 encoding. A 2-cell with frames `F, G`, top `M`, bottom `N` is `HData.DataCell F G M N`
(D8.13: a bimodule morphism `M ⟶ F N G`). A profunctor morphism `M_e ⇒ N_e` with frames
`F_e, G_e` is a natural transformation `M_e ⟶ N_e(F_e -, G_e -)`; the restricted profunctor
`N_e(F_e -, G_e -)` is `Mee (F N G)` (pointwise `N(F r)(G s)` by definition of `F N G`), and
likewise `N_t(F_e -, -)` is `Met (F N G)`. So `θ_e`, `θ_t` are the entity/type restrictions of
the components of `θ` at entity objects `r ∈ R_e` (`thetaE`, `thetaT`).
The components of `θ` at type objects are forced by the `α`-compatibility of bimodule morphisms
(identity components on Type, D8.13), which is why they do not appear.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

variable {R S R' S' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
  {M : Bimodule R S} {N : Bimodule R' S'}

/-- The entity component `θ_e : M_e ⇒ N_e(F_e -, G_e -)` of a 2-cell. -/
noncomputable def thetaE (θ : DataCell F G M N) : Bimodule.Mee M ⟶ Bimodule.Mee (Bimodule.restrict N F G) :=
  Functor.whiskerRight (Functor.whiskerLeft R.ιE.op θ.φ) (restrictE S)

/-- The type component `θ_t : M_t ⇒ N_t(F_e -, -)` of a 2-cell. -/
noncomputable def thetaT (θ : DataCell F G M N) : Bimodule.Met M ⟶ Bimodule.Met (Bimodule.restrict N F G) :=
  Functor.whiskerRight (Functor.whiskerLeft R.ιE.op θ.φ) (restrictT S)

variable (F G M N)

/-- Equation (45a): `θ_t (M_o(x, o)) = N_o(θ_e x, G_o o)` for `x ∈ M_e(r, s)`, `o ∈ S_o(s, t)`. -/
def Eq45a (θe : Bimodule.Mee M ⟶ Bimodule.Mee (Bimodule.restrict N F G))
    (θt : Bimodule.Met M ⟶ Bimodule.Met (Bimodule.restrict N F G)) : Prop :=
  ∀ (r : R.E) (s : S.E) (t : 𝒯) (x : ((Bimodule.Mee M).obj (op r)).obj s)
    (o : (S.O.obj (op s)).obj t),
    (θt.app (op r)).app t (Bimodule.Mo M r s t x o) =
      Bimodule.Mo N (F.E.obj r) (G.E.obj s) t ((θe.app (op r)).app s x) ((G.O.app (op s)).app t o)

/-- Equation (45b): `θ_t (M_r o) = N_r (F_o o)` for `o ∈ R_o(r, t)`. -/
def Eq45b (θt : Bimodule.Met M ⟶ Bimodule.Met (Bimodule.restrict N F G)) : Prop :=
  ∀ (r : R.E) (t : 𝒯) (o : (R.O.obj (op r)).obj t),
    (θt.app (op r)).app t (((Bimodule.Mr M).app (op r)).app t o) =
      ((Bimodule.Mr N).app (op (F.E.obj r))).app t ((F.O.app (op r)).app t o)

/-- Pairs `(θ_e, θ_t)` of profunctor morphisms satisfying (45). -/
def Decomp : Type u :=
  { p : (Bimodule.Mee M ⟶ Bimodule.Mee (Bimodule.restrict N F G)) ×
      (Bimodule.Met M ⟶ Bimodule.Met (Bimodule.restrict N F G)) //
    Eq45a F G M N p.1 p.2 ∧ Eq45b F G M N p.2 }


section aux

variable {F G M N}

/-- Entity component of the inverse: an instance morphism from `(θ_e, θ_t)` at `r`. -/
noncomputable def cellEnt
    (θe : Bimodule.Mee M ⟶ Bimodule.Mee (Bimodule.restrict N F G))
    (θt : Bimodule.Met M ⟶ Bimodule.Met (Bimodule.restrict N F G))
    (h : Eq45a F G M N θe θt) (r : R.E) :
    M.M.obj (op (Schema.Collage.ent r)) ⟶
      (Bimodule.restrict N F G).M.obj (op (Schema.Collage.ent r)) :=
  ObjectProperty.homMk
    { app := fun c => match c with
        | .ent s => (θe.app (op r)).app s
        | .ty t => (θt.app (op r)).app t
      naturality := by
        rintro (a | s) (b | t) f
        · exact (θe.app (op r)).naturality f
        · ext x
          exact h r a t x f
        · exact PEmpty.elim f
        · exact (θt.app (op r)).naturality f }



/-- `α_M` at `t`, with the type `M(ty t) ⟶ y(ty t)`. -/
noncomputable def aHom {R S : Schema 𝒯} (M : Bimodule R S) (t : 𝒯) :
    M.M.obj (op (Schema.Collage.ty t)) ⟶ (yInst S).obj (op (Schema.Collage.ty t)) :=
  M.α.hom.app (op t)

/-- `α_M⁻¹` at `t`. -/
noncomputable def aInv {R S : Schema 𝒯} (M : Bimodule R S) (t : 𝒯) :
    (yInst S).obj (op (Schema.Collage.ty t)) ⟶ M.M.obj (op (Schema.Collage.ty t)) :=
  M.α.inv.app (op t)

theorem aHom_aInv {R S : Schema 𝒯} (M : Bimodule R S) (t : 𝒯) : aHom M t ≫ aInv M t = 𝟙 _ :=
  M.α.hom_inv_id_app (op t)

@[reassoc (attr := simp)]
theorem aInv_aHom {R S : Schema 𝒯} (M : Bimodule R S) (t : 𝒯) : aInv M t ≫ aHom M t = 𝟙 _ :=
  M.α.inv_hom_id_app (op t)

instance aInv_isIso {R S : Schema 𝒯} (M : Bimodule R S) (t : 𝒯) : IsIso (aInv M t) :=
  inferInstanceAs (IsIso (M.α.inv.app (op t)))

theorem cell_obs
    (θe : Bimodule.Mee M ⟶ Bimodule.Mee (Bimodule.restrict N F G))
    (θt : Bimodule.Met M ⟶ Bimodule.Met (Bimodule.restrict N F G))
    (ha : Eq45a F G M N θe θt) (hb : Eq45b F G M N θt) (a : R.E) (t : 𝒯)
    (o : (R.O.obj (op a)).obj t) :
    M.M.map (R.attr o).op ≫ cellEnt θe θt ha a =
      (aHom M t ≫ aInv (Bimodule.restrict N F G) t) ≫
        (Bimodule.restrict N F G).M.map (R.attr o).op := by
  rw [← cancel_epi (aInv M t)]
  simp only [Category.assoc, aInv_aHom_assoc]
  apply (Bimodule.yE (op (Schema.Collage.ty t))).injective
  rw [Bimodule.yE_comp, Bimodule.yE_comp]
  exact hb a t o

/-- Inverse direction: the bimodule morphism determined by `(θ_e, θ_t)`. -/
noncomputable def cellOf
    (θe : Bimodule.Mee M ⟶ Bimodule.Mee (Bimodule.restrict N F G))
    (θt : Bimodule.Met M ⟶ Bimodule.Met (Bimodule.restrict N F G))
    (ha : Eq45a F G M N θe θt) (hb : Eq45b F G M N θt) :
    M ⟶ Bimodule.restrict N F G where
  φ :=
    { app := fun X => match X with
        | op (.ent r) => cellEnt θe θt ha r
        | op (.ty t) => aHom M t ≫ aInv (Bimodule.restrict N F G) t
      naturality := by
        rintro ⟨X⟩ ⟨Y⟩ f
        obtain ⟨f, rfl⟩ : ∃ f' : Y ⟶ X, f = f'.op := ⟨f.unop, rfl⟩
        rcases Y with a | t <;> rcases X with b | t'
        · apply ObjectProperty.hom_ext
          ext (s | t) x
          · exact ConcreteCategory.congr_hom (NatTrans.congr_app (θe.naturality f.op) s) x
          · exact ConcreteCategory.congr_hom (NatTrans.congr_app (θt.naturality f.op) t) x
        · exact cell_obs θe θt ha hb a t' f
        · exact PEmpty.elim f
        · have h1 := M.α.hom.naturality f.op
          have h2 := (Bimodule.restrict N F G).α.inv.naturality f.op
          change M.M.map f.op ≫ (M.α.hom.app (op t) ≫ _) =
            (M.α.hom.app (op t') ≫ _) ≫ (Bimodule.restrict N F G).M.map f.op
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (fun k => k ≫ (Bimodule.restrict N F G).α.inv.app (op t)) h1).trans ?_
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (fun k => M.α.hom.app (op t') ≫ k) h2).trans ?_
          exact (Category.assoc _ _ _).symm }
  comm := by
    refine NatTrans.ext (funext fun t => ?_)
    obtain ⟨t⟩ := t
    change (aHom M t ≫ aInv (Bimodule.restrict N F G) t) ≫ aHom (Bimodule.restrict N F G) t =
      aHom M t
    rw [Category.assoc, aInv_aHom, Category.comp_id]


theorem cell_ty (θ : M ⟶ Bimodule.restrict N F G) (t : 𝒯) :
    θ.φ.app (op (Schema.Collage.ty t)) = aHom M t ≫ aInv (Bimodule.restrict N F G) t := by
  have h := NatTrans.congr_app θ.comm (op t)
  change θ.φ.app (op (Schema.Collage.ty t)) ≫ aHom (Bimodule.restrict N F G) t = aHom M t at h
  calc θ.φ.app (op (Schema.Collage.ty t))
      = θ.φ.app (op (Schema.Collage.ty t)) ≫ aHom (Bimodule.restrict N F G) t ≫
          aInv (Bimodule.restrict N F G) t := by rw [aHom_aInv, Category.comp_id]
    _ = _ := by rw [← Category.assoc, h]

theorem cell_45a (θ : M ⟶ Bimodule.restrict N F G) :
    Eq45a F G M N (thetaE θ) (thetaT θ) := by
  intro r s t x o
  exact (NatTrans.naturality_apply (θ.φ.app (op (Schema.Collage.ent r))).hom
    (S.attr o) x)

theorem cell_45b (θ : M ⟶ Bimodule.restrict N F G) : Eq45b F G M N (thetaT θ) := by
  intro r t o
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun k => k.hom) (θ.φ.naturality (R.attr o).op))
      (Schema.Collage.ty t)) ((aInv M t).hom.app (Schema.Collage.ty t) (𝟙 (Schema.Collage.ty t)))
  have e0 : (aHom M t).hom.app (Schema.Collage.ty t)
      ((aInv M t).hom.app (Schema.Collage.ty t) (𝟙 (Schema.Collage.ty t))) = 𝟙 (Schema.Collage.ty t) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun k => k.hom) (aInv_aHom M t))
      (Schema.Collage.ty t)) (𝟙 (Schema.Collage.ty t))
  rw [cell_ty θ t] at h
  refine h.trans ?_
  change (((Bimodule.restrict N F G).M.map (R.attr o).op).hom.app (Schema.Collage.ty t))
      ((aInv (Bimodule.restrict N F G) t).hom.app (Schema.Collage.ty t)
        ((aHom M t).hom.app (Schema.Collage.ty t) ((aInv M t).hom.app (Schema.Collage.ty t) (𝟙 (Schema.Collage.ty t))))) = _
  rw [e0]
  rfl

/-- The equivalence of Proposition 8.22. -/
noncomputable def cellEquiv : (M ⟶ Bimodule.restrict N F G) ≃ Decomp F G M N where
  toFun θ := ⟨(thetaE θ, thetaT θ), cell_45a θ, cell_45b θ⟩
  invFun d := cellOf d.1.1 d.1.2 d.2.1 d.2.2
  left_inv θ := by
    refine Bimodule.hom_ext (NatTrans.ext (funext fun X => ?_))
    obtain ⟨X⟩ := X
    cases X with
    | ent r =>
      apply ObjectProperty.hom_ext
      ext (s | t) x <;> rfl
    | ty t => exact (cell_ty θ t).symm
  right_inv d := rfl

end aux

/-- **Proposition 8.22.** A 2-cell `θ` of 𝔻ata is equivalently a pair `(θ_e, θ_t)` of profunctor
morphisms satisfying (45), via `θ ↦ (θ_e, θ_t)`. -/
theorem P8_22 : ∃ e : DataCell F G M N ≃ Decomp F G M N,
    ∀ θ, (e θ).1 = (thetaE θ, thetaT θ) :=
  ⟨cellEquiv, fun _ => rfl⟩

end HData

end AlgDB
