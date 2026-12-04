import AlgDB.Paper.S2_5
import Mathlib.CategoryTheory.Limits.Chosen.End
import Mathlib.CategoryTheory.Limits.Types.End
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# S2.5 (faithful statements): coend (4), coequaliser (5), coYoneda (6), Hom units

Paper `ref/paper.txt` lines 289-372 (§2.5). Quoted:

* l.289-300: "Given two profunctors M : 𝒞 ⇸ 𝒟, N : 𝒟 ⇸ ℰ there is a tensor product M ⊙ N : 𝒞 ⇸ ℰ,
  given by the coend formula (M ⊙ N)(c, e) = ∫^{d∈𝒟} M(c, d) × N(d, e).  (4)"
* l.301-310: (M ⊙ N)(c, e) is also a coequalizer, of the two maps
  ⨆_{d1,d2∈𝒟} M(c,d1) × 𝒟(d1,d2) × N(d2,e)  ⇉  ⨆_{d∈𝒟} M(c,d) × N(d,e)  (5)
  given by the 𝒟-actions on M and on N.
* l.343-352: "For any functors F : 𝒞 → Set and G : 𝒞ᵒᵖ → Set, there are natural isomorphisms
  ∫^{c∈𝒞} F(c) × 𝒞(c, c′) ≅ F(c′),  ∫^{c∈𝒞} 𝒞(c′, c) × G(c) ≅ G(c′)  (6)
  a result sometimes referred to as the coYoneda lemma."
* l.360-366: hom profunctors are the tensor units, by (6): Hom_𝒞 ⊙ M ≅ M ≅ M ⊙ Hom_𝒟.

Encoding.  `Prof C D = Cᵒᵖ ⥤ D ⥤ Type`, so `M(c,d) = (M.obj (op c)).obj d` is contravariant in `c`
and covariant in `d`.  Mathlib's `coend F` wants `F : Jᵒᵖ ⥤ J ⥤ Type`; the integrand
`M(c,d) × N(d,e)` has `d` covariant in `M` and contravariant in `N`, so the contravariant slot is
filled by `N` and the covariant slot by `M` (`tensorDiagram`).  Hence `tensor M N` IS literally the
coend: `tensorCoendIso : tensor M N ≅ coendProf M N`, natural in `c` and `e` (an iso of
functors), with `coendProf` assembled from Mathlib's `chosenCoendFunctor` (the chosen coend in `Type`, an explicit quotient).  The paper's "right action
of 𝒟 on M" is the covariant action `M(c,d1) → M(c,d2)`, "left action on N" the contravariant
`N(d2,e) → N(d1,e)`.  Unit isos are not stated natural in `M`: the paper only says "natural" for
(6), and `tensor` is only defined on objects here.
-/

namespace AlgDB.Paper

open CategoryTheory Opposite Limits

universe u

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

variable {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]

/-! ### (4) coend -/

/-- Closing tactic for the routine naturality/functor laws of the diagrams below. -/
macro "dlaws" : tactic => `(tactic| (intros; ext <;> simp <;> rfl))

/-- Fixed `c`, `e`, `U`: `V ↦ M(c, V) × N(U, e)`. -/
def tensorDiagV (M : Prof.{u} C D) (N : Prof.{u} D E) (c : Cᵒᵖ) (e : E) (U : Dᵒᵖ) :
    D ⥤ Type u where
  obj V := ((M.obj c).obj V) × ((N.obj U).obj e)
  map f := TypeCat.ofHom (Prod.map ((M.obj c).map f) id)
  map_id := by dlaws
  map_comp := by dlaws

/-- Fixed `c`, `e`: `(U, V) ↦ M(c, V) × N(U, e)`. -/
def tensorDiagU (M : Prof.{u} C D) (N : Prof.{u} D E) (c : Cᵒᵖ) (e : E) :
    Dᵒᵖ ⥤ D ⥤ Type u where
  obj U := tensorDiagV M N c e U
  map g := { app V := TypeCat.ofHom (Prod.map id ((N.map g).app e))
             naturality := by dlaws }
  map_id := by dlaws
  map_comp := by dlaws

/-- Fixed `c`: functorial in `e`. -/
def tensorDiagE (M : Prof.{u} C D) (N : Prof.{u} D E) (c : Cᵒᵖ) :
    E ⥤ (Dᵒᵖ ⥤ D ⥤ Type u) where
  obj e := tensorDiagU M N c e
  map g := { app U := { app V := TypeCat.ofHom (Prod.map id ((N.obj U).map g))
                        naturality := by dlaws }
             naturality := by
               intros; ext V x <;> simp [tensorDiagU, tensorDiagV]
               refine Prod.ext rfl ?_
               exact (ConcreteCategory.congr_hom ((N.map _).naturality _) x.2).symm }
  map_id := by dlaws
  map_comp := by dlaws

/-- The integrand `(U, V) ↦ M(c, V) × N(U, e)` of the coend (4); functorial in `c` and `e` too. -/
def tensorDiagram (M : Prof.{u} C D) (N : Prof.{u} D E) :
    Cᵒᵖ ⥤ E ⥤ (Dᵒᵖ ⥤ D ⥤ Type u) where
  obj c := tensorDiagE M N c
  map f := { app e := { app U := { app V := TypeCat.ofHom (Prod.map ((M.map f).app V) id)
                                   naturality := by
                                     intros; ext V
                                     simp only [tensorDiagE, tensorDiagU, tensorDiagV]
                                     refine Prod.ext ?_ rfl
                                     exact ConcreteCategory.congr_hom
                                       ((M.map f).naturality _) V.1 }
                        naturality := by dlaws }
             naturality := by dlaws }
  map_id := by dlaws
  map_comp := by dlaws

/-- The functor `(c, e) ↦ ∫^d M(c,d) × N(d,e)`, built from Mathlib's `chosenCoendFunctor` (the chosen coend in `Type`, an explicit quotient). -/
noncomputable abbrev coendProf (M : Prof.{u} C D) (N : Prof.{u} D E) : Prof.{u} C E :=
  tensorDiagram M N ⋙ (Functor.whiskeringRight E (Dᵒᵖ ⥤ D ⥤ Type u) (Type u)).obj
      (chosenCoendFunctor (J := D) (C := Type u))

/-! #### helpers for (4): the carrier of `tensor` is a `Quot` over `Dᵒᵖ` -/

noncomputable abbrev cdiag (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) :=
  ((profEquiv C D).functor.obj M).compDiagram ((profEquiv D E).functor.obj N) (op c)
    (unop ((opOpEquivalence E).inverse.obj e))

/-- The carrier of `((M ⊙ N)(c, e))` as an explicit quotient. -/
noncomputable abbrev cquot (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) : Type u :=
  Quot (Types.coendRel.{u, u, u} (cdiag M N c e))

noncomputable def toCoend (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) :
    ((tensor M N).obj (op c)).obj e →
      chosenCoend (((tensorDiagram M N).obj (op c)).obj e) :=
  (Quot.lift (fun x => Quot.mk _ ⟨x.1.unop, (x.2.1, x.2.2)⟩) (by
    intro a b h
    cases h with
    | mk f x => exact (Quot.sound (Types.coendRel.mk.{u, u, u} (F := ((tensorDiagram M N).obj (op c)).obj e) f.unop x)).symm) :
    cquot M N c e → _)


noncomputable def fromCoend (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) :
    chosenCoend (((tensorDiagram M N).obj (op c)).obj e) →
      ((tensor M N).obj (op c)).obj e :=
  (Quot.lift (fun x => (Quot.mk _ ⟨op x.1, (x.2.1, x.2.2)⟩ :
      cquot M N c e)) (by
    intro a b h
    cases h with
    | mk f x => exact (Quot.sound (Types.coendRel.mk.{u, u, u} (F := cdiag M N c e) f.op x)).symm) :
    Quot (Types.coendRel (((tensorDiagram M N).obj (op c)).obj e)) → cquot M N c e)

lemma tensor_map_e (M : Prof.{u} C D) (N : Prof.{u} D E) (c : Cᵒᵖ) (e e' : E) (g : e ⟶ e')
    (x : (j : Dᵒᵖ) × ((cdiag M N c.unop e).obj (op j)).obj j) :
    ((tensor M N).obj c).map g (Quot.mk _ x : Quot (Types.coendRel (cdiag M N c.unop e))) =
     (Quot.mk _ ⟨x.1, (x.2.1, (N.obj x.1).map g x.2.2)⟩ :
       Quot (Types.coendRel (cdiag M N c.unop e'))) := by
  simp [tensor, Profunctor.comp, Profunctor.univComp, profEquiv]
  erw [Limits.chosenCoend.map_apply]
  dsimp only
  congr 1
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine Prod.ext ?_ rfl
  simp [Profunctor.compDiagramMap]

lemma tensor_map_c (M : Prof.{u} C D) (N : Prof.{u} D E) (c c' : Cᵒᵖ) (f : c ⟶ c') (e : E)
    (x : (j : Dᵒᵖ) × ((cdiag M N c.unop e).obj (op j)).obj j) :
    (((tensor M N).map f).app e) (Quot.mk _ x : Quot (Types.coendRel (cdiag M N c.unop e))) =
     (Quot.mk _ ⟨x.1, ((M.map f).app x.1.unop x.2.1, x.2.2)⟩ :
       Quot (Types.coendRel (cdiag M N c'.unop e))) := by
  simp [tensor, Profunctor.comp, Profunctor.univComp, profEquiv]
  erw [Limits.chosenCoend.map_apply]
  dsimp only
  congr 1
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine Prod.ext rfl ?_
  simp [Profunctor.compDiagramMap]

/-- **(4)**: `(M ⊙ N)(c,e) ≅ ∫^d M(c,d) × N(d,e)`, as a natural iso in `c`, `e`. -/
noncomputable def tensorCoendIso (M : Prof.{u} C D) (N : Prof.{u} D E) :
    tensor M N ≅ coendProf M N :=
  NatIso.ofComponents
    (fun c => NatIso.ofComponents
      (fun e => Equiv.toIso
        { toFun := toCoend M N c.unop e
          invFun := fromCoend M N c.unop e
          left_inv := by
            intro x
            induction x using Quot.ind with
            | _ x => rfl
          right_inv := by
            intro x
            induction x using Quot.ind with
            | _ x => rfl })
      (by
        intro e e' g; ext x
        induction x using Quot.ind with
        | _ x =>
          change toCoend M N c.unop e' (((tensor M N).obj c).map g (Quot.mk _ x)) =
            ((coendProf M N).obj c).map g (toCoend M N c.unop e (Quot.mk _ x))
          rw [tensor_map_e]
          erw [Limits.chosenCoend.map_apply]
          rfl))
    (by
      intro c c' f; ext e x
      induction x using Quot.ind with
      | _ x =>
        change toCoend M N c'.unop e ((((tensor M N).map f).app e) (Quot.mk _ x)) =
          (((coendProf M N).map f).app e) (toCoend M N c.unop e (Quot.mk _ x))
        rw [tensor_map_c]
        erw [Limits.chosenCoend.map_apply]
        rfl)


/-! ### (5) coequaliser presentation -/

/-- `Σ_{d1,d2} M(c,d1) × 𝒟(d1,d2) × N(d2,e)`. -/
def coeqSrc (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) : Type u :=
  (d1 : D) × (d2 : D) × ((M.obj (op c)).obj d1 × (d1 ⟶ d2) × (N.obj (op d2)).obj e)

/-- `Σ_d M(c,d) × N(d,e)`. -/
def coeqTgt (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) : Type u :=
  (d : D) × ((M.obj (op c)).obj d × (N.obj (op d)).obj e)

/-- First map of (5): the action of `𝒟` on `M`: `(m, f, n) ↦ (m·f, n)` at `d2`. -/
def coeqLeft (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) :
    coeqSrc M N c e ⟶ coeqTgt M N c e :=
  TypeCat.ofHom fun x => ⟨x.2.1, (M.obj (op c)).map x.2.2.2.1 x.2.2.1, x.2.2.2.2⟩

/-- Second map of (5): the action of `𝒟` on `N`: `(m, f, n) ↦ (m, f·n)` at `d1`. -/
def coeqRight (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) :
    coeqSrc M N c e ⟶ coeqTgt M N c e :=
  TypeCat.ofHom fun x => ⟨x.1, x.2.2.1, (N.map x.2.2.2.1.op).app e x.2.2.2.2⟩

/-- The coend injection `(m, n) ↦ m ⊗ n` at `d`. -/
noncomputable def coendInj (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) (d : D) :
    (M.obj (op c)).obj d × (N.obj (op d)).obj e ⟶ ((coendProf M N).obj (op c)).obj e :=
  chosenCoend.ι (((tensorDiagram M N).obj (op c)).obj e) d

/-- The cofork of (5), with apex `(M ⊙ N)(c, e)` and legs `(d, m, n) ↦ m ⊗ n`
(through `tensorCoendIso` and the coend injections). -/
noncomputable def tensorCofork (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) :
    Cofork (coeqLeft M N c e) (coeqRight M N c e) :=
  Cofork.ofπ (P := ((tensor M N).obj (op c)).obj e)
    (TypeCat.ofHom fun x =>
      (((tensorCoendIso M N).inv.app (op c)).app e)
        (coendInj M N c e x.1 (x.2.1, x.2.2)))
    (by
      ext ⟨d1, d2, m, f, n⟩
      change (Quot.mk _ ⟨op d2, (_, n)⟩ : cquot M N c e) =
        Quot.mk _ ⟨op d1, (m, _)⟩
      exact (Quot.sound (Types.coendRel.mk.{u, u, u} (F := cdiag M N c e) f.op (m, n))))

/-- **(5)**: `(M ⊙ N)(c,e)` is the coequaliser of the two actions. -/
noncomputable def tensorCoforkIsColimit (M : Prof.{u} C D) (N : Prof.{u} D E) (c : C) (e : E) :
    IsColimit (tensorCofork M N c e) :=
  Cofork.IsColimit.mk _
    (fun s => TypeCat.ofHom
      (show cquot M N c e → s.pt from Quot.lift (fun x : (j : Dᵒᵖ) × ((cdiag M N c e).obj (op j)).obj j =>
          s.π.hom (⟨x.1.unop, x.2.1, x.2.2⟩ : coeqTgt M N c e)) (by
        intro a b h
        cases h with
        | mk f x =>
          exact (ConcreteCategory.congr_hom (Cofork.condition s) (⟨_, _, x.1, f.unop, x.2⟩ :
            coeqSrc M N c e))) :
        ))
    (fun s => by ext ⟨d, m, n⟩; rfl)
    (fun s m hm => by
      ext x
      induction x using Quot.ind with
      | _ x => exact ConcreteCategory.congr_hom hm (⟨x.1.unop, x.2.1, x.2.2⟩ : coeqTgt M N c e))

/-! ### (6) coYoneda -/

/-- Integrand `(U, V) ↦ F(V) × 𝒞(U, c')` of the first coYoneda coend, functorial in `c'`. -/
def coYonedaDiagU (F : C ⥤ Type u) (c' : C) : Cᵒᵖ ⥤ C ⥤ Type u where
  obj U :=
    { obj V := F.obj V × (U.unop ⟶ c')
      map f := TypeCat.ofHom (Prod.map (F.map f) id)
      map_id := by dlaws
      map_comp := by dlaws }
  map g := { app V := TypeCat.ofHom (Prod.map id (fun h => g.unop ≫ h))
             naturality := by dlaws }
  map_id := by dlaws
  map_comp := by dlaws

/-- Functorial in `c'`. -/
def coYonedaDiag (F : C ⥤ Type u) : C ⥤ (Cᵒᵖ ⥤ C ⥤ Type u) where
  obj c' := coYonedaDiagU F c'
  map f := { app U := { app V := TypeCat.ofHom (Prod.map id (fun h => h ≫ f))
                        naturality := by intros; ext <;> simp [coYonedaDiagU] <;> first | rfl | (refine Prod.ext rfl ?_; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) | (refine Prod.ext ?_ rfl; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) }
             naturality := by intros; ext <;> simp [coYonedaDiagU] <;> first | rfl | (refine Prod.ext rfl ?_; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) | (refine Prod.ext ?_ rfl; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) }
  map_id := by intros; ext <;> simp [coYonedaDiagU] <;> first | rfl | (refine Prod.ext rfl ?_; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) | (refine Prod.ext ?_ rfl; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm)
  map_comp := by intros; ext <;> simp [coYonedaDiagU] <;> first | rfl | (refine Prod.ext rfl ?_; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) | (refine Prod.ext ?_ rfl; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm)

/-- **(6a)** `∫^c F(c) × 𝒞(c, c') ≅ F(c')`, natural in `c'`. -/
noncomputable def coYonedaIso (F : C ⥤ Type u) : coYonedaDiag F ⋙ chosenCoendFunctor (J := C) (C := Type u) ≅ F :=
  NatIso.ofComponents
    (fun c' => Equiv.toIso
      { toFun := fun q => (Quot.lift (fun x : (j : C) × ((coYonedaDiagU F c').obj (op j)).obj j =>
            F.map x.2.2 x.2.1) (by
          intro a b h
          cases h with
          | mk f y =>
            change F.map (f ≫ y.2) y.1 = F.map y.2 (F.map f y.1)
            rw [F.map_comp]; rfl) : chosenCoend (((coYonedaDiagU F c'))) → F.obj c') q
        invFun := fun x => Quot.mk _ ⟨c', (x, 𝟙 c')⟩
        left_inv := by
          intro q
          induction q using Quot.ind with
          | _ x =>
            obtain ⟨j, y, h⟩ := x
            have H : (Quot.mk (Types.coendRel (coYonedaDiagU F c')) ⟨j, (y, h ≫ 𝟙 c')⟩ :
                chosenCoend (coYonedaDiagU F c')) = Quot.mk _ ⟨c', (F.map h y, 𝟙 c')⟩ :=
              Quot.sound (Types.coendRel.mk.{u, u, u} (F := coYonedaDiagU F c') h (y, 𝟙 c'))
            rw [Category.comp_id] at H
            exact H.symm
        right_inv := by
          intro x
          show F.map (𝟙 c') x = x
          rw [F.map_id]; rfl })
    (by
      intro c' c'' f
      ext q
      induction q using Quot.ind with
      | _ x =>
        obtain ⟨j, y, h⟩ := x
        show F.map (h ≫ f) y = F.map f (F.map h y)
        rw [F.map_comp]; rfl)

/-- Integrand `(U, V) ↦ 𝒞(c', V) × G(U)` of the second coYoneda coend. -/
def coYonedaDiagU' (G : Cᵒᵖ ⥤ Type u) (c' : Cᵒᵖ) : Cᵒᵖ ⥤ C ⥤ Type u where
  obj U :=
    { obj V := (c'.unop ⟶ V) × G.obj U
      map f := TypeCat.ofHom (Prod.map (fun h => h ≫ f) id)
      map_id := by dlaws
      map_comp := by dlaws }
  map g := { app V := TypeCat.ofHom (Prod.map id (G.map g))
             naturality := by dlaws }
  map_id := by dlaws
  map_comp := by dlaws

/-- Functorial in `c'` (contravariantly). -/
def coYonedaDiag' (G : Cᵒᵖ ⥤ Type u) : Cᵒᵖ ⥤ (Cᵒᵖ ⥤ C ⥤ Type u) where
  obj c' := coYonedaDiagU' G c'
  map f := { app U := { app V := TypeCat.ofHom (Prod.map (fun h => f.unop ≫ h) id)
                        naturality := by intros; ext <;> simp [coYonedaDiagU'] <;> first | rfl | (refine Prod.ext rfl ?_; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) | (refine Prod.ext ?_ rfl; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) }
             naturality := by intros; ext <;> simp [coYonedaDiagU'] <;> first | rfl | (refine Prod.ext rfl ?_; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) | (refine Prod.ext ?_ rfl; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) }
  map_id := by intros; ext <;> simp [coYonedaDiagU'] <;> first | rfl | (refine Prod.ext rfl ?_; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) | (refine Prod.ext ?_ rfl; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm)
  map_comp := by intros; ext <;> simp [coYonedaDiagU'] <;> first | rfl | (refine Prod.ext rfl ?_; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm) | (refine Prod.ext ?_ rfl; first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm)

/-- **(6b)** `∫^c 𝒞(c', c) × G(c) ≅ G(c')`, natural in `c'`. -/
noncomputable def coYonedaIso' (G : Cᵒᵖ ⥤ Type u) : coYonedaDiag' G ⋙ chosenCoendFunctor (J := C) (C := Type u) ≅ G :=
  NatIso.ofComponents
    (fun c' => Equiv.toIso
      { toFun := fun q => (Quot.lift (fun x : (j : C) × ((coYonedaDiagU' G c').obj (op j)).obj j =>
            G.map x.2.1.op x.2.2) (by
          intro a b h
          cases h with
          | mk f y =>
            change G.map y.1.op (G.map f.op y.2) = G.map (y.1 ≫ f).op y.2
            rw [op_comp, G.map_comp]; rfl) : chosenCoend (coYonedaDiagU' G c') → G.obj c') q
        invFun := fun x => Quot.mk _ ⟨c'.unop, (𝟙 c'.unop, x)⟩
        left_inv := by
          intro q
          induction q using Quot.ind with
          | _ x =>
            obtain ⟨j, h, y⟩ := x
            have H : (Quot.mk (Types.coendRel (coYonedaDiagU' G c')) ⟨c'.unop, (𝟙 c'.unop, G.map h.op y)⟩ :
                chosenCoend (coYonedaDiagU' G c')) = Quot.mk _ ⟨j, (𝟙 c'.unop ≫ h, y)⟩ :=
              Quot.sound (Types.coendRel.mk.{u, u, u} (F := coYonedaDiagU' G c') h (𝟙 c'.unop, y))
            rw [Category.id_comp] at H
            exact H
        right_inv := by
          intro x
          show G.map (𝟙 c'.unop).op x = x
          rw [op_id, G.map_id]; rfl })
    (by
      intro c' c'' f
      ext q
      induction q using Quot.ind with
      | _ x =>
        obtain ⟨j, h, y⟩ := x
        show G.map (f.unop ≫ h).op y = G.map f (G.map h.op y)
        rw [op_comp, G.map_comp]; rfl)


/-- R6 sibling: the map of coYoneda integrands induced by `φ : F ⟶ F'`. -/
def coYonedaDiagMap {F F' : C ⥤ Type u} (φ : F ⟶ F') (c' : C) :
    coYonedaDiagU F c' ⟶ coYonedaDiagU F' c' where
  app U := { app V := TypeCat.ofHom (Prod.map (φ.app V) id)
             naturality := by
               intros; ext x
               refine Prod.ext ?_ rfl
               rename_i X Y f
               exact ConcreteCategory.congr_hom (φ.naturality f) x.1 }
  naturality := by dlaws

/-- R6 sibling: (6a) is natural in `F`. -/
theorem coYonedaIso_natural {F F' : C ⥤ Type u} (φ : F ⟶ F') (c' : C) :
    chosenCoendFunctor.map (coYonedaDiagMap φ c') ≫ (coYonedaIso F').hom.app c' =
      (coYonedaIso F).hom.app c' ≫ φ.app c' := by
  ext q
  induction q using Quot.ind with
  | _ x =>
    obtain ⟨j, y, h⟩ := x
    show F'.map h (φ.app j y) = φ.app c' (F.map h y)
    exact (ConcreteCategory.congr_hom (φ.naturality h) y).symm

/-- R6 sibling: the map of coYoneda' integrands induced by `ψ : G ⟶ G'`. -/
def coYonedaDiagMap' {G G' : Cᵒᵖ ⥤ Type u} (ψ : G ⟶ G') (c' : Cᵒᵖ) :
    coYonedaDiagU' G c' ⟶ coYonedaDiagU' G' c' where
  app U := { app V := TypeCat.ofHom (Prod.map id (ψ.app U))
             naturality := by intros; ext x; exact Prod.ext rfl rfl }
  naturality := by
    intros; ext V x
    refine Prod.ext rfl ?_
    rename_i X Y f
    exact ConcreteCategory.congr_hom (ψ.naturality f) x.2

/-- R6 sibling: (6b) is natural in `G`. -/
theorem coYonedaIso'_natural {G G' : Cᵒᵖ ⥤ Type u} (ψ : G ⟶ G') (c' : Cᵒᵖ) :
    chosenCoendFunctor.map (coYonedaDiagMap' ψ c') ≫ (coYonedaIso' G').hom.app c' =
      (coYonedaIso' G).hom.app c' ≫ ψ.app c' := by
  ext q
  induction q using Quot.ind with
  | _ x =>
    obtain ⟨j, h, y⟩ := x
    show G'.map h.op (ψ.app _ y) = ψ.app c' (G.map h.op y)
    exact (ConcreteCategory.congr_hom (ψ.naturality h.op) y).symm

/-! ### Hom units -/

/-- `Hom_𝒞 ⊙ M ≅ M` (data, reusing the proof of the old `S2_5`). -/
noncomputable def tensorHomLeft (M : Prof.{u} C D) : tensor (homProf C) M ≅ M := by
  exact (profEquiv C D).inverse.mapIso
    (compIsoLeft (homIso C) _ ≪≫ Profunctor.leftUnitor _) ≪≫
    ((profEquiv C D).unitIso.app M).symm

/-- `M ⊙ Hom_𝒟 ≅ M` (data). -/
noncomputable def tensorHomRight (M : Prof.{u} C D) : tensor M (homProf D) ≅ M := by
  exact (profEquiv C D).inverse.mapIso
    (compIsoRight _ (homIso D) ≪≫ Profunctor.rightUnitor _) ≪≫
    ((profEquiv C D).unitIso.app M).symm

end AlgDB.Paper
