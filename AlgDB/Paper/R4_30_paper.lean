import AlgDB.Paper.R4_27_adj
import AlgDB.Paper.D4_13_paper
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Remark 4.30: the Kleisli category of adjunction (22)

Paper, Remark 4.30, l.2263-2268 (summary; `ref/paper.txt`). The Kleisli category of adjunction (22)
is the opposite of Cxt-bar_Σ/E, the category of possibly infinite contexts (Definition 4.13); its
restriction to finite X → S_Σ in Set/S_Σ is (Cxt_Σ/E)^op. Put differently, Cxt_Σ/E is the dual of
its finitely generated free algebras, as for any algebraic theory (see [3, § 8]).

## Encodings (all documented here)

* `Set/S_Σ` is `S.Srt → Type u` with the pi category, as in `R4_27_adj` (so the monad is
  `(kappaAdj E).toMonad`, and the Kleisli category is Mathlib's `Kleisli`).
* `ICxtE E` is the category `Cxt-bar_Σ/E`: objects are sorted sets `Γ ∈ Set^{S_Σ}` (wrapped in a
  structure so the pi-category instance on `S.Srt → Type u` does not clash), morphisms `Γ → Θ`
  are, for each variable of `Θ`, a `≈_E`-class of terms over `Γ` (the same hom classes used for
  `κ[Γ](Θ)` in D4.26, extended to infinite codomain); composition is substitution.
  Definition 4.13 itself (`ICxt`) has no `E`; `ICxtE` is its `E`-quotient.
* "finite" objects `X → S_Σ` of Set/S_Σ: `Finite (Σ s, X s)` (finite total set of variables).
* "finitely generated free algebra": `κ[Γ]` for `Γ` a finite context (`Cxt S`).
* (a) is stated as a functor `kleisliToICxtE : Kleisli T ⥤ (ICxtE E)ᵒᵖ`, the identity on objects,
  together with `Functor.IsEquivalence` (full, faithful, and bijective on objects).
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

variable {S : Signature.{u}} (E : Set (Equation S))

/-- Possibly infinite contexts, modulo `E` (objects of `Cxt-bar_Σ/E`). -/
structure ICxtE (E : Set (Equation S)) where
  /-- the sorted set of variables -/
  G : S.Srt → Type u

variable {E}

/-- Substitution of classes: `t[x ≔ ⟦σ x⟧]`, using chosen representatives (well defined, see
`ICxtE.comp`). -/
noncomputable def ICxtE.substQ {Γ Θ : S.Srt → Type u} {s : S.Srt} (t : ITerm Θ s)
    (σ : ∀ ⦃s : S.Srt⦄, Θ s → Quotient (ITerm.setoid E Γ s)) : Quotient (ITerm.setoid E Γ s) :=
  Quotient.mk _ (t.subst fun s' x => (σ x).out)

variable (E) in
/-- `Cxt-bar_Σ/E`: a morphism `Γ → Θ` is a `≈_E`-class of term over `Γ` for each variable of `Θ`;
composition is substitution. -/
noncomputable instance ICxtE.category : Category.{u, u+1} (ICxtE E) where
  Hom Γ Θ := ∀ ⦃s : S.Srt⦄, Θ.G s → Quotient (ITerm.setoid E Γ.G s)
  id Γ := fun s x => Quotient.mk _ (.var x)
  comp σ τ := fun s y =>
    Quotient.lift (s := ITerm.setoid E _ s) (fun t => ICxtE.substQ t σ)
      (fun a b h => Quotient.sound (by
        -- substitution respects `≈_E` in the term and in the substituted classes
        exact IProvable.subst_closure h _)) (τ y)
  id_comp := by
    intro Γ Θ τ
    funext s y
    show Quotient.lift _ _ (τ y) = τ y
    generalize τ y = q
    induction q using Quotient.inductionOn with
    | _ t =>
      refine Quotient.sound ?_
      have h1 := ITerm.subst_congr (E := E) t
        (σ := fun s' x => (Quotient.mk (ITerm.setoid E Γ.G s') (.var x)).out)
        (σ' := fun s' x => .var x) (fun s' x => Quotient.mk_out (s := ITerm.setoid E Γ.G s') _)
      rw [ITerm.subst_var'] at h1
      exact h1
  comp_id := by
    intro Γ Θ σ
    funext s y
    show Quotient.lift _ _ (Quotient.mk _ (ITerm.var y)) = σ y
    exact Quotient.out_eq (σ y)
  assoc := by
    intro Γ Θ Ψ Ω σ τ ρ
    funext s z
    show Quotient.lift _ _ (ρ z) = Quotient.lift _ _ (Quotient.lift _ _ (ρ z))
    generalize ρ z = q
    induction q using Quotient.inductionOn with
    | _ r =>
      show Quotient.mk _ _ = Quotient.lift _ _ (Quotient.mk _ _)
      refine Quotient.sound ?_
      rw [ITerm.subst_subst]
      refine ITerm.subst_congr (E := E) r (fun s' x => ?_)
      beta_reduce
      generalize τ x = q'
      induction q' using Quotient.inductionOn with
      | _ t' =>
        exact IProvable.trans (Quotient.mk_out (s := ITerm.setoid E Γ.G s') _)
          (IProvable.subst_closure (IProvable.symm (Quotient.mk_out (s := ITerm.setoid E Θ.G s') t')) _)

/-- The functor `Cxt_Σ/E ⥤ Cxt-bar_Σ/E`: a finite context is the sorted set of its variables. -/
noncomputable def CxtE.toICxtE : CxtE E ⥤ ICxtE E where
  obj Γ := ⟨fun s => Var Γ.as.ctx s⟩
  map {Γ Θ} f := Quot.lift
    (fun τ : CtxHom Γ.as.ctx Θ.as.ctx => fun s y => Quotient.mk (ITerm.setoid E _ s) (τ y).toI)
    (fun a b h => by
      have h' : homRel E a b := (HomRel.compClosure_iff_self (homRel E) _ _).1 h
      funext s y
      exact Quotient.sound (h' y).toIProvable) f
  map_id := by
    intro Γ
    funext s y
    rfl
  map_comp := by
    intro Γ Θ Ψ f g
    induction f using Quot.inductionOn with
    | _ f =>
      induction g using Quot.inductionOn with
      | _ g =>
        funext s y
        show Quotient.mk _ _ = Quotient.lift _ _ (Quotient.mk _ (g y).toI)
        refine Quotient.sound ?_
        show IProvable E (Term.subst (g y) f).toI
          ((g y).toI.subst fun s' x => (Quotient.mk (ITerm.setoid E _ s') (f x).toI).out)
        rw [Term.toI_subst]
        exact ITerm.subst_congr (E := E) (g y).toI (fun s' x => IProvable.symm (Quotient.mk_out (s := ITerm.setoid E _ s') _))

instance E4_30_toICxtE_faithful : (CxtE.toICxtE (E := E)).Faithful where
  map_injective {Γ Θ} f g h := by
    induction f using Quot.inductionOn with
    | _ τ =>
      induction g using Quot.inductionOn with
      | _ τ' =>
        refine Quot.sound (HomRel.CompClosure.of (fun s y => ?_))
        have := Quotient.exact (congrFun (congrFun h s) y)
        have h2 := this.toProvable
        rwa [toT_toI, toT_toI] at h2

instance E4_30_toICxtE_full : (CxtE.toICxtE (E := E)).Full where
  map_surjective {Γ Θ} h := by
    refine ⟨Quot.mk _ (fun s y => (h y).out.toT), ?_⟩
    funext s y
    show Quotient.mk _ ((h y).out.toT.toI) = _
    exact (congrArg (Quotient.mk _) (toI_toT (Γ := Γ.as.ctx) (h y).out)).trans (Quotient.out_eq (h y))

/-- Helper: the value of a variable of the context `L.map Sigma.fst`. -/
def E4_30_varVal {X : S.Srt → Type u} :
    ∀ (L : List (Σ s, X s)) {s : S.Srt}, Var (L.map Sigma.fst) s → X s
  | [], _, v => nomatch v
  | ⟨_, y⟩ :: _, _, .zero => y
  | _ :: L, _, .succ v => E4_30_varVal L v

theorem E4_30_varVal_mem {X : S.Srt → Type u} :
    ∀ (L : List (Σ s, X s)) {s : S.Srt} (v : Var (L.map Sigma.fst) s),
      (⟨s, E4_30_varVal L v⟩ : Σ s, X s) ∈ L
  | [], _, v => nomatch v
  | ⟨_, y⟩ :: _, _, .zero => List.mem_cons_self
  | _ :: L, _, .succ v => List.mem_cons_of_mem _ (E4_30_varVal_mem L v)

theorem E4_30_varVal_inj {X : S.Srt → Type u} :
    ∀ (L : List (Σ s, X s)), L.Nodup → ∀ {s : S.Srt} (v w : Var (L.map Sigma.fst) s),
      E4_30_varVal L v = E4_30_varVal L w → v = w
  | [], _, _, v, _, _ => nomatch v
  | ⟨_, y⟩ :: L, hL, _, .zero, .zero, _ => rfl
  | ⟨_, y⟩ :: L, hL, _, .zero, .succ w, h => by
      exfalso
      have := E4_30_varVal_mem L w
      have h' : E4_30_varVal L w = y := h.symm
      rw [h'] at this
      exact (List.nodup_cons.1 hL).1 this
  | ⟨_, y⟩ :: L, hL, _, .succ v, .zero, h => by
      exfalso
      have := E4_30_varVal_mem L v
      have h' : E4_30_varVal L v = y := h
      rw [h'] at this
      exact (List.nodup_cons.1 hL).1 this
  | _ :: L, hL, _, .succ v, .succ w, h =>
      congrArg Var.succ (E4_30_varVal_inj L (List.nodup_cons.1 hL).2 v w h)

theorem E4_30_varVal_surj {X : S.Srt → Type u} :
    ∀ (L : List (Σ s, X s)) {s : S.Srt} (x : X s), (⟨s, x⟩ : Σ s, X s) ∈ L →
      ∃ v : Var (L.map Sigma.fst) s, E4_30_varVal L v = x
  | [], _, _, h => nomatch h
  | ⟨t, y⟩ :: L, s, x, h => by
      rcases List.mem_cons.1 h with h | h
      · obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 h
        exact ⟨.zero, (eq_of_heq hh).symm⟩
      · obtain ⟨v, hv⟩ := E4_30_varVal_surj L x h
        exact ⟨.succ v, hv⟩

theorem E4_30_exists_ctx (X : S.Srt → Type u) (hX : Finite (Σ s, X s)) :
    ∃ Γ : Ctx S, ∀ s, ∃ e : Var Γ s ≃ X s, True := by
  obtain ⟨L, hnd, hall⟩ := Finite.exists_univ_list (Σ s, X s)
  refine ⟨L.map Sigma.fst, fun s => ⟨Equiv.ofBijective (E4_30_varVal L)
    ⟨E4_30_varVal_inj L hnd, fun x => E4_30_varVal_surj L x (hall _)⟩, trivial⟩⟩

/-- Helper: the algebra map `κ[Y] → κ[Z]` induced by a term substitution `γ`. -/
noncomputable def E4_30_substAlg {Y Z : S.Srt → Type u} (γ : ∀ ⦃s : S.Srt⦄, Y s → ITerm Z s) :
    kappaAlg E Y ⟶ kappaAlg E Z :=
  ObjectProperty.homMk
    { app := fun X => TypeCat.ofHom (Quotient.lift (s := ICtxHom.setoid E Y X.as.ctx)
        (fun σ => Quotient.mk (ICtxHom.setoid E Z X.as.ctx) (fun _ y => (σ y).subst γ))
        (fun a b h => Quotient.sound (fun s y => IProvable.subst_closure (h y) γ)))
      naturality := by
        intro X Y' f
        ext q
        induction f using Quot.inductionOn with
        | _ τ =>
          obtain ⟨σ⟩ := q
          exact congrArg (Quotient.mk _) (funext fun _ => funext fun y => (ITerm.subst_subst _ _ _)) }

theorem E4_30_substAlg_gI {Y Z : S.Srt → Type u} (γ : ∀ ⦃s : S.Srt⦄, Y s → ITerm Z s) {s : S.Srt}
    (t : ITerm Y s) :
    (E4_30_substAlg (E := E) γ).hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩)
      (R427P.gI E t) = R427P.gI E (t.subst γ) :=
  congrArg (Quotient.mk _) (funext fun s' => funext fun y => match s', y with
    | _, .zero => rfl
    | _, .succ z => nomatch z)

theorem E4_30_kEE_gI {Z : S.Srt → Type u} {s : S.Srt} (t : ITerm Z s) :
    kappaElemEquiv E Z s (R427P.gI E t) = Quotient.mk _ t :=
  (kappaElemEquiv E Z s).apply_symm_apply (Quotient.mk _ t)

theorem E4_30_algOf_eq {Y Z : S.Srt → Type u} (γ : ∀ ⦃s : S.Srt⦄, Y s → ITerm Z s) :
    R427P.algOf E (kappaAlg E Z) (fun s y => R427P.gI E (γ y)) = E4_30_substAlg (E := E) γ := by
  apply R427P.inj
  funext s x
  refine (R427P.gen E _ _ x).trans ?_
  exact congrArg (Quotient.mk _) (funext fun s' => funext fun y => match s', y with
    | _, .zero => rfl
    | _, .succ z => nomatch z)

/-- Helper: the term substitution underlying a Kleisli morphism. -/
noncomputable def E4_30_gam {Y Z : S.Srt → Type u} (g : Y ⟶ (Ufunctor E).obj (kappaAlg E Z)) :
    ∀ ⦃s : S.Srt⦄, Y s → ITerm Z s :=
  fun s y => (kappaElemEquiv E Z s ((g s).hom y)).out

theorem E4_30_substAlg_kEE {Y Z : S.Srt → Type u} (γ : ∀ ⦃s : S.Srt⦄, Y s → ITerm Z s) (s : S.Srt)
    (a : (kappaAlg E Y).obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)) :
    kappaElemEquiv E Z s ((E4_30_substAlg (E := E) γ).hom.app _ a) =
      Quotient.mk _ ((kappaElemEquiv E Y s a).out.subst γ) := by
  obtain ⟨t, ht⟩ : ∃ t, kappaElemEquiv E Y s a = Quotient.mk _ t := by
    obtain ⟨t, ht⟩ := Quotient.exists_rep (kappaElemEquiv E Y s a)
    exact ⟨t, ht.symm⟩
  have ha : a = R427P.gI E t :=
    (kappaElemEquiv E Y s).injective (ht.trans (E4_30_kEE_gI t).symm)
  subst ha
  rw [ht, E4_30_substAlg_gI, E4_30_kEE_gI]
  exact Quotient.sound (IProvable.subst_closure (IProvable.symm (Quotient.mk_out (s := ITerm.setoid E Y s) t)) γ)

/-- (a) The Kleisli category of the monad of adjunction (22) maps to `(Cxt-bar_Σ/E)^op`:
identity on objects; `f : X ⟶ T Y` (a term-class over `Y` for each element of `X`) is read as the
`ICxtE`-morphism `Y → X` given by `x ↦ kappaElemEquiv f(x)`. -/
noncomputable def kleisliToICxtE :
    Kleisli (kappaAdj E).toMonad ⥤ (ICxtE E)ᵒᵖ where
  obj X := Opposite.op ⟨X.of⟩
  map {X Y} f := Quiver.Hom.op
    (fun s x => kappaElemEquiv E Y.of s ((f.of s).hom x) :
      (⟨Y.of⟩ : ICxtE E) ⟶ ⟨X.of⟩)
  map_id := by
    intro X
    show Quiver.Hom.op _ = Quiver.Hom.op _
    congr 1
  map_comp := by
    intro X Y Z f g
    refine congrArg Quiver.Hom.op ?_
    funext s x
    -- the Kleisli composite `T.map g ≫ μ` is `U (homEquiv.symm g)`
    have h1 : (kappaAdj E).toMonad.map g.of ≫ (kappaAdj E).toMonad.μ.app Z.of =
        (Ufunctor E).map (((kappaAdj E).homEquiv Y.of (kappaAlg E Z.of)).symm g.of) := by
      have e : ((kappaAdj E).homEquiv Y.of (kappaAlg E Z.of)).symm g.of =
          (kappaFunctor E).map g.of ≫ (kappaAdj E).counit.app (kappaAlg E Z.of) :=
          Adjunction.homEquiv_counit (kappaAdj E) _ _ _
      exact (Functor.map_comp (Ufunctor E) _ _).symm.trans (congrArg (Ufunctor E).map e.symm)
    have h2 : ((kappaAdj E).homEquiv Y.of (kappaAlg E Z.of)).symm g.of =
        E4_30_substAlg (E := E) (E4_30_gam g.of) := by
      rw [← E4_30_algOf_eq]
      refine (by unfold kappaAdj; rw [Adjunction.mkOfHomEquiv_homEquiv]; rfl : ((kappaAdj E).homEquiv Y.of (kappaAlg E Z.of)).symm g.of =
        R427P.algOf E (kappaAlg E Z.of) (fun s y => (g.of s).hom y)).trans ?_
      congr 1
      funext s y
      exact (kappaElemEquiv E Z.of s).injective
        (by rw [E4_30_kEE_gI]; exact (Quotient.out_eq _).symm)
    have key : ((f ≫ g).of s).hom x =
        ((E4_30_substAlg (E := E) (E4_30_gam g.of)).hom.app
          ((Quotient.functor (homRel E)).obj ⟨[s]⟩)) ((f.of s).hom x) := by
      show ((f.of ≫ ((kappaAdj E).toMonad.map g.of ≫ (kappaAdj E).toMonad.μ.app Z.of)) s).hom x = _
      rw [h1, h2]
      rfl
    show kappaElemEquiv E Z.of s (((f ≫ g).of s).hom x) = _
    rw [key]
    refine (E4_30_substAlg_kEE _ s _).trans ?_
    show Quotient.mk _ _ = Quotient.lift _ _ (kappaElemEquiv E Y.of s ((f.of s).hom x))
    generalize kappaElemEquiv E Y.of s ((f.of s).hom x) = q
    induction q using Quotient.inductionOn with
    | _ t => exact Quotient.sound (IProvable.subst_closure (Quotient.mk_out (s := ITerm.setoid E Y.of s) t) _)

instance kleisliToICxtE_full : (kleisliToICxtE (E := E)).Full where
  map_surjective {X Y} g := by
    refine ⟨⟨fun s => TypeCat.ofHom (fun x => (kappaElemEquiv E Y.of s).symm (g.unop x))⟩, ?_⟩
    refine Quiver.Hom.unop_inj ?_
    funext s x
    exact (kappaElemEquiv E Y.of s).apply_symm_apply _

instance kleisliToICxtE_faithful : (kleisliToICxtE (E := E)).Faithful where
  map_injective {X Y} f g h := by
    have h' := congrArg Quiver.Hom.unop h
    cases f; cases g
    congr 1
    funext s
    ext x
    exact (kappaElemEquiv E Y.of s).injective (congrFun (congrFun h' s) x)

instance kleisliToICxtE_essSurj : (kleisliToICxtE (E := E)).EssSurj where
  mem_essImage X := ⟨Kleisli.mk (kappaAdj E).toMonad X.unop.G, ⟨Iso.refl _⟩⟩

-- paper 2263-2265: Kleisli category of (22) = opposite of `Cxt-bar_Σ/E`
/-- (a) The Kleisli category of the adjunction (22) is equivalent (via the identity-on-objects
functor `kleisliToICxtE`) to `(Cxt-bar_Σ/E)^op`. -/
theorem R4_30_kleisli_isEquivalence : (kleisliToICxtE (E := E)).IsEquivalence := {}

/-- The objects of `Set/S_Σ` that are finite: finitely many variables in total. -/
def R4_30_finiteObj : ObjectProperty (S.Srt → Type u) := fun X => Finite (Σ s, X s)

/-- The full subcategory of the Kleisli category on the finite objects. -/
abbrev R4_30_FinKleisli (E : Set (Equation S)) :=
  ObjectProperty.FullSubcategory
    (fun A : Kleisli (kappaAdj E).toMonad => R4_30_finiteObj (S := S) A.of)

theorem E4_30_var_finite (Γ : Ctx S) : Finite (Σ s, Var Γ s) := by
  induction Γ with
  | nil =>
    haveI : IsEmpty (Σ s, Var ([] : Ctx S) s) := ⟨fun p => nomatch p.2⟩
    infer_instance
  | cons t Γ ih =>
    refine @Finite.of_surjective (Option (Σ s, Var Γ s)) _ (by haveI := ih; infer_instance)
      (fun o => match o with
        | none => (⟨t, Var.zero⟩ : Σ s, Var (t :: Γ) s)
        | some p => ⟨p.1, Var.succ p.2⟩) ?_
    rintro ⟨s, v⟩
    cases v with
    | zero => exact ⟨none, rfl⟩
    | succ v => exact ⟨some ⟨_, v⟩, rfl⟩

/-- Helper: an isomorphism in `Set^{S_Σ}` from a family of equivalences. -/
def E4_30_piIso {X Y : S.Srt → Type u} (e : ∀ s, X s ≃ Y s) : X ≅ Y where
  hom := fun s => TypeCat.ofHom (e s)
  inv := fun s => TypeCat.ofHom (e s).symm
  hom_inv_id := by funext s; ext x; exact (e s).symm_apply_apply x
  inv_hom_id := by funext s; ext x; exact (e s).apply_symm_apply x

/-- Helper: the functor `(Cxt_Σ/E)^op ⥤ Kleisli`, a lift of `CxtE.toICxtE` along the equivalence. -/
noncomputable def E4_30_Phi0 : (CxtE E)ᵒᵖ ⥤ Kleisli (kappaAdj E).toMonad where
  obj X := Kleisli.mk _ (fun s => Var X.unop.as.ctx s)
  map {X Y} f := (kleisliToICxtE (E := E)).preimage
    (show (kleisliToICxtE (E := E)).obj (Kleisli.mk _ (fun s => Var X.unop.as.ctx s)) ⟶
      (kleisliToICxtE (E := E)).obj (Kleisli.mk _ (fun s => Var Y.unop.as.ctx s)) from
      (CxtE.toICxtE (E := E)).op.map f)
  map_id X := by
    refine (kleisliToICxtE (E := E)).map_injective ?_
    rw [(kleisliToICxtE (E := E)).map_id]
    exact ((kleisliToICxtE (E := E)).map_preimage _).trans ((CxtE.toICxtE (E := E)).op.map_id X)
  map_comp {X Y Z} f g := by
    refine (kleisliToICxtE (E := E)).map_injective ?_
    rw [(kleisliToICxtE (E := E)).map_comp, (kleisliToICxtE (E := E)).map_preimage,
      (kleisliToICxtE (E := E)).map_preimage]
    refine ((CxtE.toICxtE (E := E)).op.map_comp f g).trans ?_
    have hg := (kleisliToICxtE (E := E)).map_preimage
      (show (kleisliToICxtE (E := E)).obj (Kleisli.mk _ (fun s => Var Y.unop.as.ctx s)) ⟶
        (kleisliToICxtE (E := E)).obj (Kleisli.mk _ (fun s => Var Z.unop.as.ctx s)) from
        (CxtE.toICxtE (E := E)).op.map g)
    exact congrArg ((CxtE.toICxtE (E := E)).op.map f ≫ ·) hg.symm

theorem E4_30_Phi0_map {X Y : (CxtE E)ᵒᵖ} (f : X ⟶ Y) :
    (kleisliToICxtE (E := E)).map ((E4_30_Phi0 (E := E)).map f) = (CxtE.toICxtE (E := E)).op.map f :=
  (kleisliToICxtE (E := E)).map_preimage _

-- paper 2265-2266: finite part of the Kleisli category is `(Cxt_Σ/E)^op`
/-- (b) The finite part of the Kleisli category of (22) is equivalent to `(Cxt_Σ/E)^op`. -/
theorem R4_30_finite_kleisli_equiv : Nonempty (R4_30_FinKleisli E ≌ (CxtE E)ᵒᵖ) := by
  have hfin : ∀ X, (fun A : Kleisli (kappaAdj E).toMonad => R4_30_finiteObj (S := S) A.of)
      ((E4_30_Phi0 (E := E)).obj X) := fun X => E4_30_var_finite X.unop.as.ctx
  let Φ : (CxtE E)ᵒᵖ ⥤ R4_30_FinKleisli E := ObjectProperty.lift _ (E4_30_Phi0 (E := E)) hfin
  have hfaith : (E4_30_Phi0 (E := E)).Faithful := ⟨fun {X Y} f g h => by
    have := congrArg (kleisliToICxtE (E := E)).map h
    rw [E4_30_Phi0_map, E4_30_Phi0_map] at this
    exact (CxtE.toICxtE (E := E)).op.map_injective this⟩
  have hfull : (E4_30_Phi0 (E := E)).Full := ⟨fun {X Y} g => by
    obtain ⟨f, hf⟩ := (CxtE.toICxtE (E := E)).op.map_surjective
      (show (CxtE.toICxtE (E := E)).op.obj X ⟶ (CxtE.toICxtE (E := E)).op.obj Y from
        (kleisliToICxtE (E := E)).map g)
    exact ⟨f, (kleisliToICxtE (E := E)).map_injective ((E4_30_Phi0_map f).trans hf)⟩⟩
  have : Φ.Faithful := Functor.Faithful.of_comp Φ (ObjectProperty.ι _)
  have : Φ.Full := Functor.Full.of_comp_faithful Φ (ObjectProperty.ι _)
  have : Φ.EssSurj := ⟨fun A => by
    have hA : Finite (Σ s, A.obj.of s) := A.property
    obtain ⟨Γ, hΓ⟩ := E4_30_exists_ctx A.obj.of hA
    choose e _ using hΓ
    refine ⟨Opposite.op ((Quotient.functor (homRel E)).obj ⟨Γ⟩), ⟨?_⟩⟩
    exact (ObjectProperty.fullyFaithfulι _).preimageIso
      ((Kleisli.Adjunction.toKleisli (kappaAdj E).toMonad).mapIso (E4_30_piIso e))⟩
  have : Φ.IsEquivalence := {}
  exact ⟨Φ.asEquivalence.symm⟩

/-- The finitely generated free algebras: `κ[Γ]` for `Γ` a finite context, up to isomorphism. -/
def R4_30_fgFree (E : Set (Equation S)) : ObjectProperty (Alg (CxtE E)) :=
  fun A => ∃ Γ : Cxt S, Nonempty (A ≅ kappaAlg E (fun s => Var Γ.ctx s))

/-- Helper: forward map `ICtxHomE → Hom`. -/
noncomputable def E4_30_fwd (Γ Θ : Ctx S) :
    ICtxHomE E (fun s => Var Γ s) Θ →
      ((Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ (Quotient.functor (homRel E)).obj ⟨Θ⟩) :=
  Quotient.lift (fun σ : ICtxHom (fun s => Var Γ s) Θ =>
      (Quot.mk _ (fun s x => (σ x).toT) :
        (Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ (Quotient.functor (homRel E)).obj ⟨Θ⟩))
      (fun a b h => Quot.sound (HomRel.CompClosure.of (fun s x => (h x).toProvable)))

/-- Helper: backward map `Hom → ICtxHomE`. -/
noncomputable def E4_30_bwd (Γ Θ : Ctx S) :
    ((Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ (Quotient.functor (homRel E)).obj ⟨Θ⟩) →
      ICtxHomE E (fun s => Var Γ s) Θ :=
  Quot.lift (fun σ : CtxHom Γ Θ => (Quotient.mk _ (fun s x => (σ x).toI) :
        ICtxHomE E (fun s => Var Γ s) Θ))
      (fun a b h => by
        have h' : homRel E a b := (HomRel.compClosure_iff_self (homRel E) _ _).1 h
        exact Quotient.sound (fun s x => (h' x).toIProvable))

theorem E4_30_bwd_fwd (Γ Θ : Ctx S) (q : ICtxHomE E (fun s => Var Γ s) Θ) :
    E4_30_bwd (E := E) Γ Θ (E4_30_fwd Γ Θ q) = q := by
  induction q using Quotient.inductionOn with
  | _ σ => exact Quotient.sound (fun s x => by rw [toI_toT]; exact .refl _)

theorem E4_30_fwd_bwd (Γ Θ : Ctx S)
    (q : (Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ (Quotient.functor (homRel E)).obj ⟨Θ⟩) :
    E4_30_fwd (E := E) Γ Θ (E4_30_bwd Γ Θ q) = q := by
  induction q using Quot.inductionOn with
  | _ σ => exact congrArg (Quot.mk _) (by funext s x; exact toT_toI _)

theorem E4_30_bwd_nat (Γ Θ Θ' : Ctx S) (ρ : CtxHom Θ Θ')
    (g : (Quotient.functor (homRel E)).obj ⟨Γ⟩ ⟶ (Quotient.functor (homRel E)).obj ⟨Θ⟩) :
    ICtxHomE.map ρ (E4_30_bwd (E := E) Γ Θ g) =
      E4_30_bwd (E := E) Γ Θ' (g ≫ (Quotient.functor (homRel E)).map (show (⟨Θ⟩ : Cxt S) ⟶ ⟨Θ'⟩ from ρ)) := by
  induction g using Quot.inductionOn with
  | _ σ =>
    refine Quotient.sound (fun s z => ?_)
    show IProvable E ((ρ z).toI.subst fun _ y => (σ y).toI) (((ρ z).subst σ).toI)
    rw [Term.toI_subst]
    exact .refl _

/-- `κ[Γ] ≅ y(Γ)` for a finite context (Example 3.4 / Definition 4.26). -/
noncomputable def R4_30_kappaAlg_iso_yAlg (Γ : Cxt S) :
    kappaAlg E (fun s => Var Γ.ctx s) ≅ (yAlg (CxtE E)).obj (Opposite.op ((Quotient.functor (homRel E)).obj Γ)) :=
  (ObjectProperty.fullyFaithfulι _).preimageIso
    (NatIso.ofComponents
      (fun X => (Equiv.toIso
        { toFun := E4_30_fwd (E := E) Γ.ctx X.as.ctx
          invFun := E4_30_bwd Γ.ctx X.as.ctx
          left_inv := E4_30_bwd_fwd _ _
          right_inv := E4_30_fwd_bwd _ _ } : _))
      (by
        intro X Y f
        ext q
        induction f using Quot.inductionOn with
        | _ ρ =>
          obtain ⟨g, rfl⟩ : ∃ g, E4_30_bwd (E := E) Γ.ctx X.as.ctx g = q :=
            ⟨_, E4_30_bwd_fwd _ _ q⟩
          show E4_30_fwd (E := E) Γ.ctx Y.as.ctx (ICtxHomE.map ρ (E4_30_bwd _ _ g)) =
            E4_30_fwd (E := E) Γ.ctx X.as.ctx (E4_30_bwd _ _ g) ≫ _
          rw [E4_30_bwd_nat, E4_30_fwd_bwd, E4_30_fwd_bwd]
          rfl))


-- paper 2266-2268: `Cxt_Σ/E` ≅ opposite of f.g. free algebras
/-- (c) The theory `Cxt_Σ/E` is equivalent to the opposite of the category of finitely generated
free `Cxt_Σ/E`-algebras (the full subcategory of `Alg` on the `κ[Γ]`, `Γ` finite). -/
theorem R4_30_theory_equiv_fgFree : Nonempty (CxtE E ≌ (R4_30_fgFree E).FullSubcategoryᵒᵖ) := by
  have hmem : ∀ X : (CxtE E)ᵒᵖ, R4_30_fgFree E ((yAlg (CxtE E)).obj X) := fun X =>
    ⟨X.unop.as, ⟨(R4_30_kappaAlg_iso_yAlg (E := E) X.unop.as).symm.trans (Iso.refl _)⟩⟩
  let Y' : (CxtE E)ᵒᵖ ⥤ (R4_30_fgFree E).FullSubcategory := (R4_30_fgFree E).lift (yAlg (CxtE E)) hmem
  have hcomp : Y' ⋙ (R4_30_fgFree E).ι = yAlg (CxtE E) := rfl
  let K : (R4_30_fgFree E).FullSubcategory ⥤ (CxtE E ⥤ Type u) :=
    (R4_30_fgFree E).ι ⋙ (IsAlg (CxtE E)).ι
  have hKf : (Y' ⋙ K).Full := inferInstanceAs (coyoneda (C := CxtE E)).Full
  have hKa : (Y' ⋙ K).Faithful := inferInstanceAs (coyoneda (C := CxtE E)).Faithful
  have : Y'.Faithful := Functor.Faithful.of_comp Y' K
  have : Y'.Full := Functor.Full.of_comp_faithful Y' K
  haveI : Y'.EssSurj := ⟨fun A => by
    obtain ⟨Γ, ⟨e⟩⟩ := A.property
    exact ⟨Opposite.op ((Quotient.functor (homRel E)).obj Γ),
      ⟨(R4_30_fgFree E).fullyFaithfulι.preimageIso
        ((R4_30_kappaAlg_iso_yAlg (E := E) Γ).symm ≪≫ e.symm)⟩⟩⟩
  have : Y'.IsEquivalence := {}
  exact ⟨(opOpEquivalence (CxtE E)).symm.trans Y'.asEquivalence.op⟩

end AlgDB.Syntax
