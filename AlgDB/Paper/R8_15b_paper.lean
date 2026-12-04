import AlgDB.Paper.R8_15d
import AlgDB.Paper.T8_10
import AlgDB.Paper.S2_4
import AlgDB.Paper.S2_5
import AlgDB.Paper.PA_1_parts
import AlgDB.Paper.S2_5_coeq
import AlgDB.Bicat.Equipment

/-!
# 8.15 Remark, part (b)

Paper, Remark 8.15, l.4577-4581 (paraphrased; `ref/paper.txt`). Via Theorem 8.10, these bimodules are
equivalent to the companion and conjoint of the induced functor F̃ : R̃ → S̃ in the equipment ℙrof (3).
Moreover, by Remark 6.9, the composite F̂ ⊙ N ⊙ Ǧ in 𝔻ata agrees with the composite F̃^ ⊙ Ñ ⊙ G̃ˇ in
ℙrof, although the horizontal composites differ.

Bridge: the underlying-profunctor functor of Theorem 8.10 / Remark 8.4,
`ProfBimodule.ofBimodule : Bimodule R S ⥤ ProfBimodule R S` (`P = M ⋙ ι`), which is the
equivalence `bimodule_equiv_prof`.  In ℙrof the companion of `F̃` is `repFrom F̃ = 𝒮̃(F̃ –, –)`
and the conjoint is `repTo F̃ = 𝒮̃(–, F̃ –)`; `tensor` is `⊙` in ℙrof.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S R' S' : Schema 𝒯}

/-- 8.15(b)(i), companion: `F̂` corresponds under Thm 8.10 to the companion `F̃^` of
`F̃ : R̃ → S̃` in ℙrof. -/
noncomputable def R8_15b_companion_iso (F : SchemaMapping R S) :
    (ProfBimodule.ofBimodule.obj F.companion).P ≅ Paper.repFrom F.collage :=
  Iso.refl _

/-- 8.15(b)(i), conjoint: `F̌` corresponds under Thm 8.10 to the conjoint `F̃ˇ` of `F̃` in ℙrof. -/
noncomputable def R8_15b_conjoint_iso (F : SchemaMapping R S) :
    (ProfBimodule.ofBimodule.obj F.conjoint).P ≅ Paper.repTo F.collage :=
  Iso.refl _

section R8_15b_coyoneda

open Limits

variable {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]

theorem R8_15b_nat {J : Type u} [SmallCategory J] {P Q : J ⥤ Type u} (α : P ⟶ Q) {j j' : J}
    (h : j ⟶ j') (x : P.obj j) : α.app j' (P.map h x) = Q.map h (α.app j x) :=
  congr($(α.naturality h) x)

noncomputable def R8_15b_repDown (F : C ⥤ D) (c : C) (j : D)
    (x : ((Paper.repFrom F).obj (op c)).obj j) : F.obj c ⟶ j := by
  dsimp [Paper.repFrom] at x; exact x

noncomputable def R8_15b_repUp (F : C ⥤ D) (c : C) (j : D)
    (f : F.obj c ⟶ j) : ((Paper.repFrom F).obj (op c)).obj j := by
  dsimp [Paper.repFrom]; exact f

theorem R8_15b_repDown_up (F : C ⥤ D) (c : C) (j : D) (f : F.obj c ⟶ j) :
    R8_15b_repDown F c j (R8_15b_repUp F c j f) = f := rfl

theorem R8_15b_repUp_down (F : C ⥤ D) (c : C) (j : D)
    (x : ((Paper.repFrom F).obj (op c)).obj j) :
    R8_15b_repUp F c j (R8_15b_repDown F c j x) = x := rfl

theorem R8_15b_repDown_map (F : C ⥤ D) (c : C) {j j' : D} (g : j ⟶ j')
    (x : ((Paper.repFrom F).obj (op c)).obj j) :
    R8_15b_repDown F c j' (((Paper.repFrom F).obj (op c)).map g x) = R8_15b_repDown F c j x ≫ g := rfl

theorem R8_15b_repDown_mapC (F : C ⥤ D) {c c' : C} (g : c' ⟶ c) (d : D)
    (x : ((Paper.repFrom F).obj (op c)).obj d) :
    R8_15b_repDown F c' d (((Paper.repFrom F).map g.op).app d x) = F.map g ≫ R8_15b_repDown F c d x := rfl

theorem R8_15b_tensorIn_rel (A : Paper.Prof.{u} C D) (B : Paper.Prof.{u} D E) {c : C} {d d' : D}
    {t : E} (g : d ⟶ d') (x : (A.obj (op c)).obj d) (y : (B.obj (op d')).obj t) :
    Paper.tensorIn A B ((A.obj (op c)).map g x) y =
      Paper.tensorIn A B x ((B.map g.op).app t y) := by
  unfold Paper.tensorIn
  exact (Quot.sound (Types.coendRel.mk.{u, u, u} (F := Paper.cdiag A B c t) g.op (x, y)))

theorem R8_15b_key (F : C ⥤ D) (Y : Paper.Prof.{u} D E) (c : C) (e : E) {d d' : D} (g : d ⟶ d')
    (x : ((Paper.repFrom F).obj (op c)).obj d) (y : (Y.obj (op d')).obj e) :
    (Y.map (R8_15b_repDown F c d' (((Paper.repFrom F).obj (op c)).map g x)).op).app e y =
      (Y.map (R8_15b_repDown F c d x).op).app e ((Y.map g.op).app e y) := by
  rw [R8_15b_repDown_map, op_comp, Functor.map_comp]
  rfl

theorem R8_15b_tensor_surj (A : Paper.Prof.{u} C D) (B : Paper.Prof.{u} D E) (c : C) (e : E)
    (z : ((Paper.tensor A B).obj (op c)).obj e) :
    ∃ (d : D) (x : (A.obj (op c)).obj d) (y : (B.obj (op d)).obj e),
      z = Paper.tensorIn A B x y := by
  induction z using Quot.ind with
  | _ p => exact ⟨p.1.unop, p.2.1, p.2.2, rfl⟩

noncomputable def R8_15b_lcoFun (F : C ⥤ D) (Y : Paper.Prof.{u} D E) (c : C) (e : E) :
    ((Paper.tensor (Paper.repFrom F) Y).obj (op c)).obj e → ((F.op ⋙ Y).obj (op c)).obj e :=
  Quot.lift (fun p => (Y.map (R8_15b_repDown F c p.1.unop p.2.1).op).app e p.2.2) (by
    rintro a b ⟨g, z⟩
    obtain ⟨x, y⟩ := z
    first
    | exact R8_15b_key F Y c e g.unop x y
    | exact (R8_15b_key F Y c e g.unop x y).symm)

noncomputable def R8_15b_lcoInv (F : C ⥤ D) (Y : Paper.Prof.{u} D E) (c : C) (e : E) :
    ((F.op ⋙ Y).obj (op c)).obj e → ((Paper.tensor (Paper.repFrom F) Y).obj (op c)).obj e :=
  fun y => Paper.tensorIn (Paper.repFrom F) Y (R8_15b_repUp F c (F.obj c) (𝟙 _)) y

theorem R8_15b_lco_left (F : C ⥤ D) (Y : Paper.Prof.{u} D E) (c : C) (e : E)
    (y : ((F.op ⋙ Y).obj (op c)).obj e) :
    R8_15b_lcoFun F Y c e (R8_15b_lcoInv F Y c e y) = y := by
  change (Y.map (R8_15b_repDown F c (F.obj c) (R8_15b_repUp F c _ (𝟙 _))).op).app e y = y
  rw [R8_15b_repDown_up]
  simp

theorem R8_15b_lco_right (F : C ⥤ D) (Y : Paper.Prof.{u} D E) (c : C) (e : E)
    (z : ((Paper.tensor (Paper.repFrom F) Y).obj (op c)).obj e) :
    R8_15b_lcoInv F Y c e (R8_15b_lcoFun F Y c e z) = z := by
  obtain ⟨d, x, y, rfl⟩ := R8_15b_tensor_surj (Paper.repFrom F) Y c e z
  have hlc : R8_15b_lcoFun F Y c e (Paper.tensorIn (Paper.repFrom F) Y x y) =
      (Y.map (R8_15b_repDown F c d x).op).app e y := rfl
  rw [hlc]
  have h2 : ((Paper.repFrom F).obj (op c)).map (R8_15b_repDown F c d x)
      (R8_15b_repUp F c (F.obj c) (𝟙 _)) = x := by
    have e1 : R8_15b_repDown F c d (((Paper.repFrom F).obj (op c)).map (R8_15b_repDown F c d x)
        (R8_15b_repUp F c (F.obj c) (𝟙 _))) = R8_15b_repDown F c d x := by
      rw [R8_15b_repDown_map, R8_15b_repDown_up, Category.id_comp]
    calc _ = R8_15b_repUp F c d (R8_15b_repDown F c d (((Paper.repFrom F).obj (op c)).map
            (R8_15b_repDown F c d x) (R8_15b_repUp F c (F.obj c) (𝟙 _)))) :=
          (R8_15b_repUp_down _ _ _ _).symm
      _ = R8_15b_repUp F c d (R8_15b_repDown F c d x) := by rw [e1]
      _ = x := R8_15b_repUp_down _ _ _ _
  have h1 := R8_15b_tensorIn_rel (Paper.repFrom F) Y (c := c) (R8_15b_repDown F c d x)
    (R8_15b_repUp F c (F.obj c) (𝟙 _)) y
  rw [h2] at h1
  exact h1.symm


theorem R8_15b_lco_natE (F : C ⥤ D) (Y : Paper.Prof.{u} D E) (c : C) {e e' : E} (h : e ⟶ e')
    (z : ((Paper.tensor (Paper.repFrom F) Y).obj (op c)).obj e) :
    R8_15b_lcoFun F Y c e' (((Paper.tensor (Paper.repFrom F) Y).obj (op c)).map h z) =
      ((F.op ⋙ Y).obj (op c)).map h (R8_15b_lcoFun F Y c e z) := by
  obtain ⟨d, x, y, rfl⟩ := R8_15b_tensor_surj (Paper.repFrom F) Y c e z
  rw [Paper.tensorIn_mapE]
  exact R8_15b_nat (Y.map (R8_15b_repDown F c d x).op) h y

theorem R8_15b_lco_natC (F : C ⥤ D) (Y : Paper.Prof.{u} D E) {c c' : C} (g : c' ⟶ c) (e : E)
    (z : ((Paper.tensor (Paper.repFrom F) Y).obj (op c)).obj e) :
    R8_15b_lcoFun F Y c' e (((Paper.tensor (Paper.repFrom F) Y).map g.op).app e z) =
      ((F.op ⋙ Y).map g.op).app e (R8_15b_lcoFun F Y c e z) := by
  obtain ⟨d, x, y, rfl⟩ := R8_15b_tensor_surj (Paper.repFrom F) Y c e z
  rw [Paper.tensorIn_mapC]
  show (Y.map (R8_15b_repDown F c' d (((Paper.repFrom F).map g.op).app d x)).op).app e y =
    (Y.map (F.map g).op).app e ((Y.map (R8_15b_repDown F c d x).op).app e y)
  rw [R8_15b_repDown_mapC, op_comp, Functor.map_comp]
  rfl

/-- left co-Yoneda iso `F̃ ⊙ M ≅ F̃^op ⋙ M`. -/
noncomputable def R8_15b_lcoIso (F : C ⥤ D) (Y : Paper.Prof.{u} D E) :
    Paper.tensor (Paper.repFrom F) Y ≅ F.op ⋙ Y :=
  NatIso.ofComponents (fun c => NatIso.ofComponents (fun e => Equiv.toIso
    { toFun := R8_15b_lcoFun F Y c.unop e
      invFun := R8_15b_lcoInv F Y c.unop e
      left_inv := fun z => R8_15b_lco_right F Y c.unop e z
      right_inv := fun y => R8_15b_lco_left F Y c.unop e y })
    (fun {e e'} h => by ext z; exact R8_15b_lco_natE F Y c.unop h z))
    (fun {c c'} f => by ext e z; exact R8_15b_lco_natC F Y f.unop e z)

/-! ### right co-Yoneda: `M ⊙ Hom(–, G –) ≅ M ∘ G` -/

noncomputable def R8_15b_repToDown (G : E ⥤ D) (e : E) (d : D)
    (y : ((Paper.repTo G).obj (op d)).obj e) : d ⟶ G.obj e := by
  dsimp [Paper.repTo] at y; exact y

noncomputable def R8_15b_repToUp (G : E ⥤ D) (e : E) (d : D)
    (f : d ⟶ G.obj e) : ((Paper.repTo G).obj (op d)).obj e := by
  dsimp [Paper.repTo]; exact f

theorem R8_15b_repToDown_up (G : E ⥤ D) (e : E) (d : D) (f : d ⟶ G.obj e) :
    R8_15b_repToDown G e d (R8_15b_repToUp G e d f) = f := rfl

theorem R8_15b_repToUp_down (G : E ⥤ D) (e : E) (d : D)
    (y : ((Paper.repTo G).obj (op d)).obj e) :
    R8_15b_repToUp G e d (R8_15b_repToDown G e d y) = y := rfl

theorem R8_15b_repToDown_map (G : E ⥤ D) (e : E) {d d' : D} (g : d ⟶ d')
    (y : ((Paper.repTo G).obj (op d')).obj e) :
    R8_15b_repToDown G e d (((Paper.repTo G).map g.op).app e y) = g ≫ R8_15b_repToDown G e d' y := rfl

theorem R8_15b_repToDown_mapE (G : E ⥤ D) {e e' : E} (d : D) (h : e ⟶ e')
    (y : ((Paper.repTo G).obj (op d)).obj e) :
    R8_15b_repToDown G e' d (((Paper.repTo G).obj (op d)).map h y) =
      R8_15b_repToDown G e d y ≫ G.map h := rfl

theorem R8_15b_rkey (M : Paper.Prof.{u} C D) (G : E ⥤ D) (c : C) (e : E) {d d' : D} (g : d ⟶ d')
    (x : (M.obj (op c)).obj d) (y : ((Paper.repTo G).obj (op d')).obj e) :
    (M.obj (op c)).map (R8_15b_repToDown G e d' y) ((M.obj (op c)).map g x) =
      (M.obj (op c)).map (R8_15b_repToDown G e d (((Paper.repTo G).map g.op).app e y)) x := by
  rw [R8_15b_repToDown_map, Functor.map_comp]
  rfl

noncomputable def R8_15b_rcoFun (M : Paper.Prof.{u} C D) (G : E ⥤ D) (c : C) (e : E) :
    ((Paper.tensor M (Paper.repTo G)).obj (op c)).obj e →
      ((M ⋙ (Functor.whiskeringLeft E D (Type u)).obj G).obj (op c)).obj e :=
  Quot.lift (fun p => (M.obj (op c)).map (R8_15b_repToDown G e p.1.unop p.2.2) p.2.1) (by
    rintro a b ⟨g, z⟩
    obtain ⟨x, y⟩ := z
    first
    | exact (R8_15b_rkey M G c e g.unop x y).symm
    | exact R8_15b_rkey M G c e g.unop x y)

noncomputable def R8_15b_rcoInv (M : Paper.Prof.{u} C D) (G : E ⥤ D) (c : C) (e : E) :
    ((M ⋙ (Functor.whiskeringLeft E D (Type u)).obj G).obj (op c)).obj e →
      ((Paper.tensor M (Paper.repTo G)).obj (op c)).obj e :=
  fun m => Paper.tensorIn M (Paper.repTo G) m (R8_15b_repToUp G e (G.obj e) (𝟙 _))

theorem R8_15b_rco_left (M : Paper.Prof.{u} C D) (G : E ⥤ D) (c : C) (e : E)
    (m : ((M ⋙ (Functor.whiskeringLeft E D (Type u)).obj G).obj (op c)).obj e) :
    R8_15b_rcoFun M G c e (R8_15b_rcoInv M G c e m) = m := by
  change (M.obj (op c)).map (R8_15b_repToDown G e (G.obj e) (R8_15b_repToUp G e _ (𝟙 _))) m = m
  rw [R8_15b_repToDown_up]
  simp

theorem R8_15b_rco_right (M : Paper.Prof.{u} C D) (G : E ⥤ D) (c : C) (e : E)
    (z : ((Paper.tensor M (Paper.repTo G)).obj (op c)).obj e) :
    R8_15b_rcoInv M G c e (R8_15b_rcoFun M G c e z) = z := by
  obtain ⟨d, x, y, rfl⟩ := R8_15b_tensor_surj M (Paper.repTo G) c e z
  have hrc : R8_15b_rcoFun M G c e (Paper.tensorIn M (Paper.repTo G) x y) =
      (M.obj (op c)).map (R8_15b_repToDown G e d y) x := rfl
  rw [hrc]
  unfold R8_15b_rcoInv
  have h2 : ((Paper.repTo G).map (R8_15b_repToDown G e d y).op).app e
      (R8_15b_repToUp G e (G.obj e) (𝟙 _)) = y := by
    calc _ = R8_15b_repToUp G e d (R8_15b_repToDown G e d (((Paper.repTo G).map
            (R8_15b_repToDown G e d y).op).app e (R8_15b_repToUp G e (G.obj e) (𝟙 _)))) :=
          (R8_15b_repToUp_down _ _ _ _).symm
      _ = R8_15b_repToUp G e d (R8_15b_repToDown G e d y) := by
          rw [R8_15b_repToDown_map, R8_15b_repToDown_up, Category.comp_id]
      _ = y := R8_15b_repToUp_down _ _ _ _
  have h1 := R8_15b_tensorIn_rel M (Paper.repTo G) (c := c) (R8_15b_repToDown G e d y) x
    (R8_15b_repToUp G e (G.obj e) (𝟙 _))
  rw [h2] at h1
  exact h1

theorem R8_15b_rco_natE (M : Paper.Prof.{u} C D) (G : E ⥤ D) (c : C) {e e' : E} (h : e ⟶ e')
    (z : ((Paper.tensor M (Paper.repTo G)).obj (op c)).obj e) :
    R8_15b_rcoFun M G c e' (((Paper.tensor M (Paper.repTo G)).obj (op c)).map h z) =
      ((M ⋙ (Functor.whiskeringLeft E D (Type u)).obj G).obj (op c)).map h (R8_15b_rcoFun M G c e z) := by
  obtain ⟨d, x, y, rfl⟩ := R8_15b_tensor_surj M (Paper.repTo G) c e z
  rw [Paper.tensorIn_mapE]
  show (M.obj (op c)).map (R8_15b_repToDown G e' d (((Paper.repTo G).obj (op d)).map h y)) x =
    (M.obj (op c)).map (G.map h) ((M.obj (op c)).map (R8_15b_repToDown G e d y) x)
  rw [R8_15b_repToDown_mapE, Functor.map_comp]
  rfl

theorem R8_15b_rco_natC (M : Paper.Prof.{u} C D) (G : E ⥤ D) {c c' : C} (g : c' ⟶ c) (e : E)
    (z : ((Paper.tensor M (Paper.repTo G)).obj (op c)).obj e) :
    R8_15b_rcoFun M G c' e (((Paper.tensor M (Paper.repTo G)).map g.op).app e z) =
      ((M ⋙ (Functor.whiskeringLeft E D (Type u)).obj G).map g.op).app e (R8_15b_rcoFun M G c e z) := by
  obtain ⟨d, x, y, rfl⟩ := R8_15b_tensor_surj M (Paper.repTo G) c e z
  rw [Paper.tensorIn_mapC]
  show (M.obj (op c')).map (R8_15b_repToDown G e d y) ((M.map g.op).app d x) =
    (M.map g.op).app (G.obj e) ((M.obj (op c)).map (R8_15b_repToDown G e d y) x)
  exact (R8_15b_nat (M.map g.op) (R8_15b_repToDown G e d y) x).symm

/-- right co-Yoneda iso `M ⊙ repTo G ≅ M ⋙ G^*`. -/
noncomputable def R8_15b_rcoIso (M : Paper.Prof.{u} C D) (G : E ⥤ D) :
    Paper.tensor M (Paper.repTo G) ≅ M ⋙ (Functor.whiskeringLeft E D (Type u)).obj G :=
  NatIso.ofComponents (fun c => NatIso.ofComponents (fun e => Equiv.toIso
    { toFun := R8_15b_rcoFun M G c.unop e
      invFun := R8_15b_rcoInv M G c.unop e
      left_inv := fun z => R8_15b_rco_right M G c.unop e z
      right_inv := fun m => R8_15b_rco_left M G c.unop e m })
    (fun {e e'} h => by ext z; exact R8_15b_rco_natE M G c.unop h z))
    (fun {c c'} f => by ext e z; exact R8_15b_rco_natC M G f.unop e z)

end R8_15b_coyoneda

/-- 8.15(b)(ii): the Data composite `F̂ ⊙ (N ⊙ Ǧ)` (horizontal composition of bimodules, as in
`restrictIso`), seen as a profunctor, coincides with the ℙrof composite
`F̃^ ⊙ Ñ ⊙ G̃ˇ` of the representables and the underlying profunctor `Ñ` of `N`. -/
noncomputable def R8_15b_composite_iso (F : SchemaMapping R R') (G : SchemaMapping S S')
    (N : Bimodule R' S') :
    (ProfBimodule.ofBimodule.obj (F.companion.comp (N.comp G.conjoint))).P ≅
      Paper.tensor (Paper.repFrom F.collage)
        (Paper.tensor (ProfBimodule.ofBimodule.obj N).P (Paper.repTo G.collage)) :=
  ProfBimodule.projP.mapIso (ProfBimodule.ofBimodule.mapIso (HData.restrictIso F G N).symm) ≪≫
    Iso.refl _ ≪≫
    Functor.isoWhiskerLeft F.collage.op
      (R8_15b_rcoIso (ProfBimodule.ofBimodule.obj N).P G.collage).symm ≪≫
    (R8_15b_lcoIso F.collage
      (Paper.tensor (ProfBimodule.ofBimodule.obj N).P (Paper.repTo G.collage))).symm

end AlgDB
