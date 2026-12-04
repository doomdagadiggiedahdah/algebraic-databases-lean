import AlgDB.Paper.R4_27_paper

/-!
# Remark 4.27 / 4.25: the functors `κ[–]`, `U` and the adjunction (22) as data

`Set^{S_Σ}` is modelled as `S.Srt → Type u` with Mathlib's pi category (`CategoryTheory.pi`):
a morphism `Γ ⟶ Γ'` is a family of (bundled) functions `Γ s ⟶ Γ' s`, one per sort.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

variable {S : Signature.{u}} (E : Set (Equation S))

/-- `κ[ρ] : κ[Γ] → κ[Γ']` as a morphism of algebras, for a sorted map `ρ`. -/
def kappaMap {Γ Γ' : S.Srt → Type u} (ρ : ∀ ⦃s⦄, Γ s → Γ' s) :
    kappaAlg E Γ ⟶ kappaAlg E Γ' :=
  ObjectProperty.homMk
    { app := fun X => TypeCat.ofHom (kappaRen E ρ X.as.ctx)
      naturality := by
        intro X Y f
        ext q
        induction f using Quot.inductionOn with
        | _ τ =>
          obtain ⟨σ⟩ := q
          exact congrArg (Quotient.mk _) (funext fun _ => funext fun y => ITerm.subst_subst _ _ _) }

-- paper 4.27 (lines 2250-2252): the functor `κ[–] : Set^{S_Σ} → (Cxt_Σ/E)-Alg` of (22)
/-- `κ[–]` on `Set^{S_Σ}` (pi category on `S.Srt → Type u`). -/
def kappaFunctor : (S.Srt → Type u) ⥤ Alg (CxtE E) where
  obj Γ := kappaAlg E Γ
  map {Γ Γ'} ρ := kappaMap E (fun s x => (ρ s).hom x)
  map_id Γ := by
    apply ObjectProperty.hom_ext
    ext X q
    obtain ⟨σ⟩ := q
    exact congrArg (Quotient.mk _) (funext fun _ => funext fun y => ITerm.subst_var' _)
  map_comp ρ ρ' := by
    apply ObjectProperty.hom_ext
    ext X q
    obtain ⟨σ⟩ := q
    exact congrArg (Quotient.mk _) (funext fun _ => funext fun y => (ITerm.subst_subst (σ y) (fun s x => ITerm.var ((ρ s).hom x)) (fun s x => ITerm.var ((ρ' s).hom x))).symm)

-- paper 4.25 (lines 2165-2170): `U : 𝒯-Alg → Set/S_Σ`, `(U A)_s = A(s)`
/-- The forgetful functor `U`, `(U A)_s = A((x : s))`. -/
def Ufunctor : Alg (CxtE E) ⥤ (S.Srt → Type u) where
  obj A := fun s => A.obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩)
  map {A B} α := fun s => TypeCat.ofHom (α.hom.app ((Quotient.functor (homRel E)).obj ⟨[s]⟩))
  map_id A := rfl
  map_comp α β := rfl

-- paper 4.27 (lines 2250-2252), adjunction (22): `κ[–] ⊣ U`
/-- The adjunction (22), built from `freeAlgIEval` (bijective by `freeAlgIEval_bijective_paper`). -/
noncomputable def kappaAdj : kappaFunctor E ⊣ Ufunctor E :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Γ A =>
        { toFun := fun α => fun s => TypeCat.ofHom (fun x => freeAlgIEval E α x)
          invFun := fun v => R427P.algOf E A (fun s x => (v s).hom x)
          left_inv := fun α => by
            apply R427P.inj
            funext s x
            exact R427P.gen E A _ x
          right_inv := fun v => by
            funext s
            ext x
            exact R427P.gen E A (fun s x => (v s).hom x) x }
      homEquiv_naturality_left_symm := by
        intro Γ' Γ A f g
        apply R427P.inj
        funext s x
        refine (R427P.gen E A _ x).trans ?_
        refine Eq.trans ?_ (freeAlgIEval_rename_paper E (fun s x => (f s).hom x)
          (kappaMap E (fun s x => (f s).hom x)) (fun _ _ => rfl) _ x).symm
        exact (R427P.gen E A (fun s x => (g s).hom x) ((f s).hom x)).symm
      homEquiv_naturality_right := by
        intro Γ A B α β
        funext s
        rfl }

-- paper 4.27 (22): the adjunction is the one given by the free-algebra evaluation `α ↦ (x ↦ α(x))`
/-- The hom-equivalence of `kappaAdj` sends `α` to `x ↦ α(x)` (= `freeAlgIEval`). -/
theorem kappaAdj_homEquiv_apply (Γ : S.Srt → Type u) (A : Alg (CxtE E))
    (α : (kappaFunctor E).obj Γ ⟶ A) (s : S.Srt) (x : Γ s) :
    (((kappaAdj E).homEquiv Γ A α) s).hom x = freeAlgIEval E (Γ := Γ) (A := A) α x := by
  rfl

/-- `≈_E` on terms `Γ ⊢ t : s` over an arbitrary `Γ`. -/
def ITerm.setoid (Γ : S.Srt → Type u) (s : S.Srt) : Setoid (ITerm Γ s) where
  r t t' := IProvable E t t'
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

-- paper 4.27 (line 2245): elements of κ[Γ] of sort s are ≈_E-classes of terms Γ ⊢ t : s
/-- `κ[Γ](y : s) ≃ {terms Γ ⊢ t : s}/≈_E`. -/
noncomputable def kappaElemEquiv (Γ : S.Srt → Type u) (s : S.Srt) :
    (kappaAlg E Γ).obj.obj ((Quotient.functor (homRel E)).obj ⟨[s]⟩) ≃
      Quotient (ITerm.setoid E Γ s) where
  toFun := Quotient.lift (s := ICtxHom.setoid E Γ [s])
    (fun σ => Quotient.mk (ITerm.setoid E Γ s) (σ Var.zero))
    (fun a b h => Quotient.sound (h Var.zero))
  invFun := Quotient.lift (s := ITerm.setoid E Γ s) (fun t => R427P.gI E t)
    (fun a b h => Quotient.sound (fun s' y => by
      match s', y with
      | _, .zero => exact h
      | _, .succ z => exact nomatch z))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ σ =>
      exact Quotient.sound (fun s' y => by
        match s', y with
        | _, .zero => exact IProvable.refl _
        | _, .succ z => exact nomatch z)
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ t => rfl

-- paper 4.27 (lines 2245-2247): `f` acts on a tuple of terms by `f(t₁,…,tₙ)`
/-- The action of the generic operation `f` on the class of a tuple `a` is the class of `f(a)`. -/
theorem kappaElemEquiv_tauf (Γ : S.Srt → Type u) (f : S.Sym)
    (a : ∀ ⦃s : S.Srt⦄, Var (S.dom f) s → ITerm Γ s) :
    kappaElemEquiv E Γ (S.cod f)
      ((kappaAlg E Γ).obj.map ((Quotient.functor (homRel E)).map (R427P.tauf f))
        (Quotient.mk (ICtxHom.setoid E Γ (S.dom f)) a)) =
      Quotient.mk (ITerm.setoid E Γ (S.cod f)) (ITerm.app f a) := by
  refine (congrArg (kappaElemEquiv E Γ (S.cod f)) (R427P.map_tauf E f a)).trans ?_
  rfl

end AlgDB.Syntax
