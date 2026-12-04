import AlgDB.Paper.R4_34_paper
import AlgDB.Pres.Instance
import AlgDB.Pres.Schema_R6_7_es

/-!
# Remark 6.15 (canonical presentation of an S-instance)

Paper, Remark 6.15, l.3083-3093 (paraphrased; `ref/paper.txt`). As in Remark 4.34, every instance I
has a canonical presentation: for each sort s ∈ S̃ and each x ∈ I(s) there is a generator x : s, and
for each arrow f : s → s' of S̃ with y = I(f)(x) there is an equation x : s ⊢ x.f = y. Thus the
presentation records every entry of every column of every table.

Formalisation.  `S̃` is the collage `(P.schema ES).Collage`; its sorts are `P.sig.Srt = V ⊕ S.Srt`
(entities and type sorts), `P.sortObj ES s` the collage object of a sort `s`.  `I(s)` is
`I.obj.obj (P.sortObj ES s)`.  Because `I(s)` is in general infinite, the context is an arbitrary
sorted set (`IAlgPres` of Remark 4.34, `ITerm` terms), over the theory `Etot` of `Cxt_Ξ̃/Etot`
(Remark 6.7).  Generators exist for ALL sorts `s`, including type sorts (so each value of an
attribute column, e.g. an `Int`, is a generator `x : Int`), and equations for ALL collage arrows
(entity arrows, attributes/observables `ent → ty`, and type-side arrows `ty → ty`).  The term
`x.f` is any term `t` over `Ξ̃` in the one-variable context `[s]` representing `f` in
`Cxt_Ξ̃/Etot`, with `x` substituted for the variable.  The presented instance `⟨Γ⟩/E_Γ` is the
algebra `κ[Γ]/E_Γ` (`IAlgPres.quotAlg`) restricted along the collage `Ŝ ⥤ Cxt_Ξ̃/Etot`
(Def 6.13, Remark 6.7), as `SchemaPres.instSem` does for finite contexts.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory Limits

namespace SchemaPres

variable {S : Signature.{u}} (ES : Set (Equation S)) (P : SchemaPres S)

/-- The substitution sending the single variable of the context `[s]` to the generator `x`. -/
def R6_15_single {Γ : P.sig.Srt → Type u} {s : P.sig.Srt} (x : Γ s) :
    ∀ ⦃s' : P.sig.Srt⦄, Var [s] s' → ITerm Γ s'
  | _, .zero => .var x
  | _, .succ v => nomatch v

/-- Canonical presentation of `I` (Remark 6.15): generators `x : s` for `x ∈ I(s)`, and equations
`x : s ⊢ x.f = y` for every arrow `f : s → s'` of `S̃`, `y = I(f)(x)`. -/
def R6_15_canonicalPres (I : Instance (P.schema ES)) : IAlgPres (P.Etot ES) where
  gens s := I.obj.obj (P.sortObj ES s)
  eqns := {e | ∃ (s s' : P.sig.Srt) (f : P.sortObj ES s ⟶ P.sortObj ES s')
      (x : I.obj.obj (P.sortObj ES s)) (t : Term P.sig [s] s'),
      (Quotient.functor (homRel (P.Etot ES))).map (R427P.sgl t) =
        eqToHom (P.collageObj_sortObj_aux ES s).symm ≫ P.collageMap ES f ≫
          eqToHom (P.collageObj_sortObj_aux ES s') ∧
      e = ⟨s', t.toI.subst (P.R6_15_single x), .var (I.obj.map f x)⟩}

/-- The S-instance `⟨Γ⟩/E_Γ` presented by an (arbitrary-context) presentation over `Ξ̃`. -/
noncomputable def R6_15_presInst (X : IAlgPres (P.Etot ES)) : Instance (P.schema ES) :=
  ⟨P.collageIncl ES ⋙ (IAlgPres.quotAlg (P.Etot ES) X).obj, by
    have h1 : PreservesFiniteProducts (P.ιTy ES) := CxtE.mapK_preservesFiniteProducts _ _
    have h2 : PreservesFiniteProducts (IAlgPres.quotAlg (P.Etot ES) X).obj :=
      (IAlgPres.quotAlg (P.Etot ES) X).property
    exact (inferInstance :
      PreservesFiniteProducts (P.ιTy ES ⋙ (IAlgPres.quotAlg (P.Etot ES) X).obj))⟩

/-- **Remark 6.15** (literal claim, stated as a `Prop`). The instance presented by the
canonical presentation of `I` is isomorphic to `I`, by an isomorphism sending each generator
`x : s` to `x ∈ I(s)`. FALSE in general: see `R6_15_canonical_iso_refuted`; the faithful repair is
`R6_15_canonical_iso_paper`. -/
def R6_15_canonical_iso (I : Instance (P.schema ES)) : Prop :=
    ∃ φ : P.R6_15_presInst ES (P.R6_15_canonicalPres ES I) ≅ I,
      ∀ (s : P.sig.Srt) (x : I.obj.obj (P.sortObj ES s)),
        φ.hom.hom.app (P.sortObj ES s)
          (cast (congrArg (IAlgPres.quotAlg (P.Etot ES) (P.R6_15_canonicalPres ES I)).obj.obj
              (P.collageObj_sortObj_aux ES s).symm)
            ((IAlgPres.presented (P.Etot ES) (P.R6_15_canonicalPres ES I)).gen x)) = x

/-! ### Amended presentation: the canonical presentation also records the type algebra

The earlier `R6_15_canonicalPres` only has equations for arrows `f : s → s'` out of the *one*
variable context `[s]`.  A multi-ary type operation `plus : Int × Int → Int` is then never
recorded: `plus(gen a, gen b)` is not identified with a generator.  Remark 6.15 says the presentation
is analogous to Remark 4.34, where all term pairs that evaluate equally in the algebra are equations.  The
sibling below adds, for the type side, the equations for all multi-variable contexts `Θ'` of type
sorts: for every term `t` over `Ξ̃` in `Θ'` representing a collage arrow `f : Θ' → s'`, and every
`z ∈ I(Θ')` (a tuple of values, `I` preserving finite products) with components `x_i = I(π_i) z`,
the equation `x⃗ ⊢ t(x⃗) = I(f)(z)`. -/

/-- `Var l a → Var (l.map g) (g a)`. -/
def R6_15_mapVar {α β : Type u} (g : α → β) :
    ∀ {l : List α} {a : α}, Var l a → Var (l.map g) (g a)
  | _, _, .zero => .zero
  | _, _, .succ v => .succ (R6_15_mapVar g v)

/-- Canonical presentation of `I`, amended per Remark 4.34: the equations of
`R6_15_canonicalPres`, plus `x⃗ ⊢ t(x⃗) = I(f)(z)` for every type-side context `Θ'` of sorts of
`S`, term `t` over `Ξ̃` in `Θ'`, collage arrow `f` representing `t`, and `z ∈ I(Θ')` with
components `x_i = I(π_i) z` (the substitution `σ` is forced by `hσ`).  Covers multi-ary type
operations (e.g. `plus(a, b) = c`). -/
def R6_15_canonicalPres_paper (I : Instance (P.schema ES)) : IAlgPres (P.Etot ES) where
  gens s := I.obj.obj (P.sortObj ES s)
  eqns := (P.R6_15_canonicalPres ES I).eqns ∪
    {e | ∃ (Θ' : List S.Srt) (s' : P.sig.Srt) (t : Term P.sig (Θ'.map Sum.inr) s')
      (f : ((.ty ((Quotient.functor (homRel ES)).obj ⟨Θ'⟩) : (P.schema ES).Collage) ⟶
        P.sortObj ES s'))
      (z : I.obj.obj (.ty ((Quotient.functor (homRel ES)).obj ⟨Θ'⟩)))
      (σ : ∀ ⦃s : P.sig.Srt⦄, Var (Θ'.map Sum.inr) s → ITerm (fun s => I.obj.obj (P.sortObj ES s)) s),
      (Quotient.functor (homRel (P.Etot ES))).map (R427P.sgl t) =
        P.collageMap ES f ≫
          eqToHom (P.collageObj_sortObj_aux ES s') ∧
      (∀ (τ : S.Srt) (v : Var Θ' τ), σ (R6_15_mapVar Sum.inr v) =
        .var (I.obj.map ((Quotient.functor (homRel ES)).map (R427P.sgl (Term.var v))) z)) ∧
      e = ⟨s', t.toI.subst σ, .var (I.obj.map f z)⟩}

/-! ### Proof of `R6_15_canonical_iso_paper`

Route: by Remark 6.7 (`R6_7_essSurj''`) `I ≅ R(A)` for an algebra `A` over `Cxt_Ξ̃/Etot`.  The
point `x ↦ ψ⁻¹(x)` of `A` satisfies the amended equations (`R6_15P_sat`), giving `α : κ[Γ]/E_Γ → A`.
Every term over the generators reduces to a generator modulo the equations (`R6_15P_reduce`), so
`α` is bijective on sorts, hence (both sides preserve products) an isomorphism of algebras. -/

/-- `F.map (eqToHom h)` is a cast. -/
theorem R6_15P_map_eqToHom {C : Type*} [Category C] (F : C ⥤ Type u) {X Y : C} (h : X = Y)
    (y : F.obj X) : F.map (eqToHom h) y = cast (congrArg F.obj h) y := by
  subst h
  simp

/-- Two casts that go there and back cancel. -/
theorem R6_15P_castcc {α β : Sort _} (h : α = β) (h' : β = α) (b : α) : cast h' (cast h b) = b := by
  subst h
  rfl

/-- Composing with `eqToHom h.symm ≫ eqToHom h` changes nothing. -/
theorem R6_15P_comp_eq {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (h : Z = Y) :
    f = (f ≫ eqToHom h.symm) ≫ eqToHom h := by
  simp

/-- Padding with identity `eqToHom`s. -/
theorem R6_15P_hm {C : Type*} [Category C] {X Y : C} (g f : X ⟶ Y) (h : Y = Y) (e : g = f) :
    g = eqToHom (rfl : X = X).symm ≫ f ≫ eqToHom h := by
  simp [e]

/-- Algebra maps commute with casts along equalities of objects. -/
theorem R6_15P_app_cast {B A : Alg (CxtE (P.Etot ES))} (α : B ⟶ A) {X Y : CxtE (P.Etot ES)}
    (h : X = Y) (q : B.obj.obj X) :
    α.hom.app Y (cast (congrArg B.obj.obj h) q) = cast (congrArg A.obj.obj h) (α.hom.app X q) := by
  subst h
  rfl

variable {ES P}

theorem R6_15P_nat {I : Instance (P.schema ES)} {A : Alg (CxtE (P.Etot ES))}
    (ψ : (P.R6_7_restr ES).obj A ≅ I) {c c' : (P.schema ES).Collage} (F : c ⟶ c')
    (x : I.obj.obj c) :
    (ψ.inv.hom.app c' (I.obj.map F x) : A.obj.obj (P.collageObj ES c')) =
      A.obj.map (P.collageMap ES F) (ψ.inv.hom.app c x) :=
  ConcreteCategory.congr_hom (ψ.inv.hom.naturality F) x

theorem R6_15P_inv_hom {I : Instance (P.schema ES)} {A : Alg (CxtE (P.Etot ES))}
    (ψ : (P.R6_7_restr ES).obj A ≅ I) (c : (P.schema ES).Collage) (x : I.obj.obj c) :
    ψ.hom.hom.app c (ψ.inv.hom.app c x) = x :=
  congrArg (fun F => F.hom.app c x) ψ.inv_hom_id

theorem R6_15P_hom_inv {I : Instance (P.schema ES)} {A : Alg (CxtE (P.Etot ES))}
    (ψ : (P.R6_7_restr ES).obj A ≅ I) (c : (P.schema ES).Collage)
    (y : A.obj.obj (P.collageObj ES c)) :
    ψ.inv.hom.app c (ψ.hom.hom.app c y) = y :=
  congrArg (fun F => F.hom.app c y) ψ.hom_inv_id

theorem R6_15P_castmap {I : Instance (P.schema ES)} {A : Alg (CxtE (P.Etot ES))}
    (ψ : (P.R6_7_restr ES).obj A ≅ I) {c c' : (P.schema ES).Collage} {d d' : CxtE (P.Etot ES)}
    (h : P.collageObj ES c = d) (h' : P.collageObj ES c' = d') (m : d ⟶ d') (F : c ⟶ c')
    (hm : m = eqToHom h.symm ≫ P.collageMap ES F ≫ eqToHom h') (x : I.obj.obj c) :
    A.obj.map m (cast (congrArg A.obj.obj h) (ψ.inv.hom.app c x : A.obj.obj (P.collageObj ES c))) =
      cast (congrArg A.obj.obj h') (ψ.inv.hom.app c' (I.obj.map F x) : A.obj.obj (P.collageObj ES c')) := by
  subst h h' hm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, cast_eq]
  exact (R6_15P_nat ψ F x).symm

theorem R6_15P_mapVar_eq {α β : Type u} (g : α → β) :
    ∀ {l : List α} {a : α} (v : Var l a), R6_15_mapVar g v = Var.map g v
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ v => congrArg Var.succ (R6_15P_mapVar_eq g v)

theorem R6_15P_var_cases : ∀ {Θ' : List S.Srt}
    (Pr : ∀ s : P.sig.Srt, Var (Θ'.map Sum.inr) s → Prop),
    (∀ τ (v : Var Θ' τ), Pr (Sum.inr τ) (R6_15_mapVar Sum.inr v)) → ∀ s y, Pr s y
  | [], _, _, _, y => nomatch y
  | τ0 :: rest, Pr, h, s, y => by
    cases y with
    | zero => exact h τ0 Var.zero
    | succ y' =>
      exact R6_15P_var_cases (Θ' := rest) (fun s y => Pr s (Var.succ y))
        (fun τ v => h τ (Var.succ v)) s y'

/-- The type-side projection `[sgl (var v)]` goes to the projection on the mapped variable. -/
theorem R6_15P_proj {Θ' : List S.Srt} {τ : S.Srt} (v : Var Θ' τ) :
    (P.collageMap ES (X := .ty ((Quotient.functor (homRel ES)).obj ⟨Θ'⟩))
        (Y := .ty ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩))
        ((Quotient.functor (homRel ES)).map (R427P.sgl (Term.var v)))) =
      (Quotient.functor (homRel (P.Etot ES))).map
        (Cxt.proj (S := P.sig) (Γ := Θ'.map Sum.inr) (R6_15_mapVar Sum.inr v)) := by
  rw [R6_15P_mapVar_eq]
  change (Quotient.functor (homRel (P.Etot ES))).map
    (CtxHom.translate (Signature.Hom.toKHom P.prof.sig.inclSig) (R427P.sgl (Term.var v))) = _
  refine congrArg _ ?_
  funext s y
  match s, y with
  | _, .zero => rfl
  | _, .succ z => exact nomatch z

variable (ES P)

/-- The point `x ↦ ψ⁻¹(x)` of `A` on the generators. -/
noncomputable def R6_15P_v (I : Instance (P.schema ES)) (A : Alg (CxtE (P.Etot ES)))
    (ψ : (P.R6_7_restr ES).obj A ≅ I) :
    envI (P.Etot ES) A (P.R6_15_canonicalPres_paper ES I).gens :=
  fun s x => cast (congrArg A.obj.obj (P.collageObj_sortObj_aux ES s))
    (ψ.inv.hom.app (P.sortObj ES s) x : A.obj.obj (P.collageObj ES (P.sortObj ES s)))

/-- The point `ψ⁻¹` satisfies the amended canonical equations. -/
theorem R6_15P_sat (I : Instance (P.schema ES)) (A : Alg (CxtE (P.Etot ES)))
    (ψ : (P.R6_7_restr ES).obj A ≅ I) :
    ISat (P.Etot ES) (P.R6_15_canonicalPres_paper ES I) A (P.R6_15P_v ES I A ψ) := by
  rintro e (⟨s, s', f, x, t, hf, rfl⟩ | ⟨Θ', s', t, f, z, σ, hf, hσ, rfl⟩)
  · refine (R427P.eval_subst (P.Etot ES) A (P.R6_15P_v ES I A ψ) t
      (P.R6_15_single (Γ := (P.R6_15_canonicalPres_paper ES I).gens) x)).trans ?_
    rw [R4_34_envInv_single _ A (P.R6_15P_v ES I A ψ x)
      (fun _ y => R427P.eval _ A (P.R6_15P_v ES I A ψ)
        (P.R6_15_single (Γ := (P.R6_15_canonicalPres_paper ES I).gens) x y)) rfl]
    exact R6_15P_castmap ψ (P.collageObj_sortObj_aux ES s) (P.collageObj_sortObj_aux ES s') _ f hf x
  · refine (R427P.eval_subst (P.Etot ES) A (P.R6_15P_v ES I A ψ) t σ).trans ?_
    have hz : R427P.envInv (P.Etot ES) A (Θ'.map Sum.inr)
        (fun _ y => R427P.eval (P.Etot ES) A (P.R6_15P_v ES I A ψ) (σ y)) =
        (ψ.inv.hom.app _ z : A.obj.obj (P.collageObj ES (.ty ((Quotient.functor (homRel ES)).obj ⟨Θ'⟩)))) := by
      apply (R427.envOf_bij (P.Etot ES) A _).1
      funext s y
      refine (R427P.envOf_envInv _ _ _ _ y).trans ?_
      revert s y
      refine R6_15P_var_cases (fun s y => R427P.eval (P.Etot ES) A (P.R6_15P_v ES I A ψ) (σ y) =
        R427.envOf (P.Etot ES) A _ _ y) ?_
      intro τ v
      rw [hσ τ v]
      have := R6_15P_castmap ψ (c := .ty ((Quotient.functor (homRel ES)).obj ⟨Θ'⟩))
        (c' := P.sortObj ES (Sum.inr τ : P.sig.Srt)) rfl
        (P.collageObj_sortObj_aux ES (Sum.inr τ : P.sig.Srt))
        ((Quotient.functor (homRel (P.Etot ES))).map (Cxt.proj (R6_15_mapVar Sum.inr v)))
        ((Quotient.functor (homRel ES)).map (R427P.sgl (Term.var v)))
        (R6_15P_hm _ _ _ (R6_15P_proj (ES := ES) (P := P) v).symm) z
      exact this.symm
    refine (congrArg (fun q => A.obj.map ((Quotient.functor (homRel (P.Etot ES))).map
      (R427P.sgl t)) q) hz).trans ?_
    exact R6_15P_castmap ψ rfl (P.collageObj_sortObj_aux ES s') _ f (by rw [hf]; simp) z

/-- Every term over the generators reduces, modulo the equations, to a generator. -/
theorem R6_15P_reduce (I : Instance (P.schema ES)) (A : Alg (CxtE (P.Etot ES)))
    (ψ : (P.R6_7_restr ES).obj A ≅ I) (B : Alg (CxtE (P.Etot ES)))
    (w : envI (P.Etot ES) B (P.R6_15_canonicalPres_paper ES I).gens)
    (hw : ISat (P.Etot ES) (P.R6_15_canonicalPres_paper ES I) B w) :
    ∀ {s : P.sig.Srt} (t : ITerm (P.R6_15_canonicalPres_paper ES I).gens s),
      ∃ x, R427P.eval (P.Etot ES) B w t = w x := by
  obtain ⟨FF⟩ := P.collageIncl_fullyFaithful ES
  -- unary symbols: the canonical equations
  have hun : ∀ {s0 s1 : P.sig.Srt} (t : Term P.sig [s0] s1) (x : I.obj.obj (P.sortObj ES s0)),
      ∃ y, B.obj.map ((Quotient.functor (homRel (P.Etot ES))).map (R427P.sgl t)) (w x) = w y := by
    intro s0 s1 t x
    let m : P.collageObj ES (P.sortObj ES s0) ⟶ P.collageObj ES (P.sortObj ES s1) :=
      eqToHom (P.collageObj_sortObj_aux ES s0) ≫
        (Quotient.functor (homRel (P.Etot ES))).map (R427P.sgl t) ≫
          eqToHom (P.collageObj_sortObj_aux ES s1).symm
    let F : P.sortObj ES s0 ⟶ P.sortObj ES s1 := FF.preimage m
    have hF : P.collageMap ES F = m := FF.map_preimage m
    have hf : (Quotient.functor (homRel (P.Etot ES))).map (R427P.sgl t) =
        eqToHom (P.collageObj_sortObj_aux ES s0).symm ≫ P.collageMap ES F ≫
          eqToHom (P.collageObj_sortObj_aux ES s1) := by
      rw [hF]
      simp [m]
    refine ⟨I.obj.map F x, ?_⟩
    have := hw ⟨s1, t.toI.subst (P.R6_15_single (Γ := (P.R6_15_canonicalPres_paper ES I).gens) x),
      .var (I.obj.map F x)⟩ (Or.inl ⟨s0, s1, F, x, t, hf, rfl⟩)
    refine Eq.trans ?_ ((R427P.eval_subst (P.Etot ES) B w t
      (P.R6_15_single (Γ := (P.R6_15_canonicalPres_paper ES I).gens) x)).symm.trans this)
    rw [R4_34_envInv_single _ B (w x)
      (fun _ y => R427P.eval _ B w
        (P.R6_15_single (Γ := (P.R6_15_canonicalPres_paper ES I).gens) x y)) rfl]
  intro s t
  induction t with
  | var x => exact ⟨x, rfl⟩
  | app f a ih =>
    choose xs hxs using ih
    have e0 : R427P.eval (P.Etot ES) B w (ITerm.app f a) =
        B.obj.map ((Quotient.functor (homRel (P.Etot ES))).map (R427P.tauf f))
          (R427P.envInv (P.Etot ES) B (P.sig.dom f) (fun _ y => w (xs y))) := by
      rw [R427P.eval_app]
      congr 2
      funext s y
      exact hxs y
    rcases f with e | att | f'
    · obtain ⟨y, hy⟩ := hun (Term.app (S := P.sig) (Γ := [Sum.inl e.1]) (Sum.inl e)
        (fun _ x => Term.var x)) (xs Var.zero)
      exact ⟨y, e0.trans ((congrArg _ (R4_34_envInv_single _ B _ _ rfl)).trans hy)⟩
    · obtain ⟨y, hy⟩ := hun (Term.app (S := P.sig) (Γ := [Sum.inl (P.prof.sig.src att)])
        (Sum.inr (Sum.inl att)) (fun _ x => Term.var x)) (xs Var.zero)
      exact ⟨y, e0.trans ((congrArg _ (R4_34_envInv_single _ B _ _ rfl)).trans hy)⟩
    · -- type-side operation: the amended equations
      let Θ' : List S.Srt := S.dom f'
      let t : Term P.sig (Θ'.map Sum.inr) (Sum.inr (S.cod f')) :=
        Term.app (S := P.sig) (Γ := Θ'.map Sum.inr) (Sum.inr (Sum.inr f')) (fun _ x => Term.var x)
      let c : (P.schema ES).Collage := .ty ((Quotient.functor (homRel ES)).obj ⟨Θ'⟩)
      let m : P.collageObj ES c ⟶ P.collageObj ES (P.sortObj ES (Sum.inr (S.cod f'))) :=
        (Quotient.functor (homRel (P.Etot ES))).map (R427P.sgl t) ≫
          eqToHom (P.collageObj_sortObj_aux ES (Sum.inr (S.cod f'))).symm
      let F : c ⟶ P.sortObj ES (Sum.inr (S.cod f')) := FF.preimage m
      have hF : P.collageMap ES F = m := FF.map_preimage m
      have hf : (Quotient.functor (homRel (P.Etot ES))).map (R427P.sgl t) =
          P.collageMap ES F ≫ eqToHom (P.collageObj_sortObj_aux ES (Sum.inr (S.cod f'))) := by
        rw [hF]
        exact R6_15P_comp_eq _ _
      let v := P.R6_15P_v ES I A ψ
      let z : I.obj.obj c := ψ.hom.hom.app c
        (R427P.envInv (P.Etot ES) A (Θ'.map Sum.inr) (fun _ y => v (xs y)))
      let σ : ∀ ⦃s : P.sig.Srt⦄, Var (Θ'.map Sum.inr) s →
          ITerm (fun s => I.obj.obj (P.sortObj ES s)) s := fun _ y => .var (xs y)
      have hσ : ∀ (τ : S.Srt) (v' : Var Θ' τ), σ (R6_15_mapVar Sum.inr v') =
          .var (I.obj.map ((Quotient.functor (homRel ES)).map (R427P.sgl (Term.var v'))) z) := by
        intro τ v'
        refine congrArg ITerm.var ?_
        apply (show Function.Injective (ψ.inv.hom.app (P.sortObj ES (Sum.inr τ : P.sig.Srt))) from
          fun a b h => (R6_15P_inv_hom ψ _ a).symm.trans ((congrArg _ h).trans (R6_15P_inv_hom ψ _ b)))
        have hp := R6_15P_proj (ES := ES) (P := P) v'
        have hi := R6_15P_hom_inv ψ c
          (R427P.envInv (P.Etot ES) A (Θ'.map Sum.inr) (fun _ y => v (xs y)))
        refine Eq.trans ?_ (R6_15P_nat ψ (c := c)
          (c' := .ty ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩))
          ((Quotient.functor (homRel ES)).map (R427P.sgl (Term.var v'))) z).symm
        refine Eq.trans ?_ (congrArg₂ (fun (g : (Quotient.functor (homRel (P.Etot ES))).obj
            ⟨Θ'.map Sum.inr⟩ ⟶ (Quotient.functor (homRel (P.Etot ES))).obj ⟨[Sum.inr τ]⟩) q =>
            A.obj.map g q) hp.symm hi.symm)
        exact (R427P.envOf_envInv (P.Etot ES) A _ (fun _ y => v (xs y)) (R6_15_mapVar Sum.inr v')).symm
      have := hw ⟨Sum.inr (S.cod f'), t.toI.subst σ, .var (I.obj.map F z)⟩
        (Or.inr ⟨Θ', Sum.inr (S.cod f'), t, F, z, σ, hf, hσ, rfl⟩)
      exact ⟨I.obj.map F z, e0.trans ((R427P.eval_subst (P.Etot ES) B w t σ).symm.trans this)⟩

/-- **Remark 6.15 (amended).** Same shape as `R6_15_canonical_iso`, for the amended presentation. -/
theorem R6_15_canonical_iso_paper (I : Instance (P.schema ES)) :
    ∃ φ : P.R6_15_presInst ES (P.R6_15_canonicalPres_paper ES I) ≅ I,
      ∀ (s : P.sig.Srt) (x : I.obj.obj (P.sortObj ES s)),
        φ.hom.hom.app (P.sortObj ES s)
          (cast (congrArg (IAlgPres.quotAlg (P.Etot ES) (P.R6_15_canonicalPres_paper ES I)).obj.obj
              (P.collageObj_sortObj_aux ES s).symm)
            ((IAlgPres.presented (P.Etot ES) (P.R6_15_canonicalPres_paper ES I)).gen x)) = x := by
  obtain ⟨A, ⟨ψ⟩⟩ := (P.R6_7_essSurj'' ES).mem_essImage I
  let X := P.R6_15_canonicalPres_paper ES I
  let PR := IAlgPres.presented (P.Etot ES) X
  let v := P.R6_15P_v ES I A ψ
  obtain ⟨α, hα, -⟩ := PR.isPres.exists_unique A v (P.R6_15P_sat ES I A ψ)
  have hαg : ∀ (s : P.sig.Srt) (x : X.gens s), α.hom.app _ (PR.gen x) = v x :=
    fun s x => congrFun (congrFun hα s) x
  have hred : ∀ {s : P.sig.Srt} (t : ITerm X.gens s), ∃ x, R427P.eval (P.Etot ES) PR.alg PR.gen t = PR.gen x :=
    fun t => P.R6_15P_reduce ES I A ψ PR.alg PR.gen PR.isPres.sat t
  have vinj : ∀ (s : P.sig.Srt) (x y : X.gens s), v x = v y → x = y := by
    intro s x y h
    have h1 := (cast_inj _).1 (show cast _ _ = cast _ _ from h)
    exact (R6_15P_inv_hom ψ _ x).symm.trans
      ((congrArg (ψ.hom.hom.app (P.sortObj ES s)) h1).trans (R6_15P_inv_hom ψ _ y))
  have bij1 : ∀ s : P.sig.Srt,
      Function.Bijective (α.hom.app ((Quotient.functor (homRel (P.Etot ES))).obj ⟨[s]⟩)) := by
    intro s
    constructor
    · intro b1 b2 h
      obtain ⟨t1, rfl⟩ := PR.gen_surj b1
      obtain ⟨t2, rfl⟩ := PR.gen_surj b2
      obtain ⟨x1, hx1⟩ := hred t1
      obtain ⟨x2, hx2⟩ := hred t2
      rw [hx1, hx2] at h ⊢
      rw [hαg, hαg] at h
      rw [vinj s x1 x2 h]
    · intro a
      refine ⟨PR.gen (ψ.hom.hom.app (P.sortObj ES s)
        (cast (congrArg A.obj.obj (P.collageObj_sortObj_aux ES s)).symm a)), ?_⟩
      refine (hαg s _).trans ?_
      have e := R6_15P_hom_inv ψ (P.sortObj ES s)
        (cast (congrArg A.obj.obj (P.collageObj_sortObj_aux ES s)).symm a)
      exact (congrArg (cast (congrArg A.obj.obj (P.collageObj_sortObj_aux ES s))) e).trans
        (R6_15P_castcc _ _ a)
  have bij : ∀ Θ : Ctx P.sig,
      Function.Bijective (α.hom.app ((Quotient.functor (homRel (P.Etot ES))).obj ⟨Θ⟩)) := by
    intro Θ
    have key : ∀ a, α.hom.app _ a = R427P.envInv (P.Etot ES) A Θ
        (fun _ y => α.hom.app _ (R427.envOf (P.Etot ES) PR.alg Θ a y)) := by
      intro a
      conv_lhs => rw [← R427P.envInv_envOf (P.Etot ES) PR.alg Θ a]
      exact R4_34_alpha_envInv _ α Θ _
    constructor
    · intro a1 a2 h
      apply (R427.envOf_bij (P.Etot ES) PR.alg Θ).1
      funext s y
      apply (bij1 s).1
      rw [key, key] at h
      have := congrArg (fun b => R427.envOf (P.Etot ES) A Θ b y) h
      exact (R427P.envOf_envInv _ _ _ _ y).symm.trans (this.trans (R427P.envOf_envInv _ _ _ _ y))
    · intro b
      choose c hc using fun s (y : Var Θ s) => (bij1 s).2 (R427.envOf (P.Etot ES) A Θ b y)
      refine ⟨R427P.envInv (P.Etot ES) PR.alg Θ (fun ⦃s⦄ y => c s y), ?_⟩
      refine (R4_34_alpha_envInv _ α Θ _).trans ?_
      refine Eq.trans ?_ (R427P.envInv_envOf (P.Etot ES) A Θ b)
      refine congrArg (R427P.envInv (P.Etot ES) A Θ) ?_
      funext s y
      exact hc s y
  have hiso : ∀ Xo, IsIso (α.hom.app Xo) := by
    rintro ⟨⟨Θ⟩⟩
    exact (isIso_iff_bijective _).2 (bij Θ)
  have : IsIso α.hom := NatIso.isIso_of_isIso_app _
  let αI : PR.alg ≅ A := (ObjectProperty.fullyFaithfulι _).preimageIso (asIso α.hom)
  refine ⟨(P.R6_7_restr ES).mapIso αI ≪≫ ψ, ?_⟩
  intro s x
  change ψ.hom.hom.app _ (α.hom.app (P.collageObj ES (P.sortObj ES s))
    (cast (congrArg PR.alg.obj.obj (P.collageObj_sortObj_aux ES s).symm) (PR.gen x))) = x
  rw [R6_15P_app_cast ES P α (P.collageObj_sortObj_aux ES s).symm]
  refine Eq.trans (congrArg (fun q => ψ.hom.hom.app (P.sortObj ES s)
    (cast (congrArg A.obj.obj (P.collageObj_sortObj_aux ES s).symm) q)) (hαg s x)) ?_
  exact (congrArg (ψ.hom.hom.app (P.sortObj ES s)) (R6_15P_castcc _ _ _)).trans
    (R6_15P_inv_hom ψ _ x)

/-! ### Helper block for `R6_15_literal_false` (witness: one type sort, left-projection `plus`) -/

noncomputable section
namespace R6_15_lit

/-- one type sort, one binary symbol -/
def litSig : Signature.{u} where
  Srt := PUnit
  Sym := PUnit
  dom _ := [PUnit.unit, PUnit.unit]
  cod _ := PUnit.unit

def litCat : CatPresentationSyn.{u} where
  V := PEmpty
  quiver := ⟨fun _ _ => PEmpty⟩
  eqns := ∅
  unary := fun e he => absurd he (Set.notMem_empty _)

def litProf : ProfPresentation litCat.{u} litSig.{u} where
  sig := { Att := PEmpty, src := fun a => (nomatch a), tgt := fun a => (nomatch a) }
  eqns := ∅
  isProf := fun e he => absurd he (Set.notMem_empty _)

def litP : SchemaPres litSig.{u} := ⟨litCat, litProf⟩

def litES : Set (Equation litSig.{u}) := ∅

theorem Etot_empty (e : Equation (litP.{u}.sig)) : e ∉ litP.{u}.Etot litES := by
  rintro ((⟨e0, h0, _⟩ | ⟨e0, h0, _⟩) | h)
  · exact h0
  · exact h0
  · exact h

/-- the models: binary op is the given binary function on Bool -/
def M (pr : Bool → Bool → Bool) : InterpE (litP.{u}.Etot litES) :=
  ⟨{ car := fun _ => ULift.{u} Bool
     op := fun f ρ => match f with
       | .inl e => nomatch e.1
       | .inr (.inl a) => nomatch a
       | .inr (.inr _) => ⟨pr (ρ (Var.zero)).down (ρ (Var.succ Var.zero)).down⟩ },
   fun e he => absurd he (Etot_empty e)⟩


def Bm (pr : Bool → Bool → Bool) : Alg (CxtE (litP.{u}.Etot litES)) := AobjE _ (M.{u} pr)
def Im (pr : Bool → Bool → Bool) : Instance (litP.{u}.schema litES) := (litP.{u}.R6_7_restr litES).obj (Bm pr)

example (pr : Bool → Bool → Bool) : (Im.{u} pr).obj = litP.{u}.collageIncl litES ⋙ (Bm pr).obj := rfl

abbrev C1 : (litP.{u}.schema litES).Collage := litP.{u}.sortObj litES (.inr PUnit.unit)
abbrev C2 : (litP.{u}.schema litES).Collage :=
  .ty ((Quotient.functor (homRel litES)).obj ⟨[PUnit.unit, PUnit.unit]⟩)

def plusC : C2.{u} ⟶ C1.{u} := (Quotient.functor (homRel litES)).map (R427P.tauf (S := litSig.{u}) PUnit.unit)
def pr1C : C2.{u} ⟶ C1.{u} :=
  (Quotient.functor (homRel litES)).map (show (⟨[PUnit.unit, PUnit.unit]⟩ : Cxt litSig.{u}) ⟶ ⟨[PUnit.unit]⟩ from CtxHom.proj Var.zero)
def pr2C : C2.{u} ⟶ C1.{u} :=
  (Quotient.functor (homRel litES)).map (show (⟨[PUnit.unit, PUnit.unit]⟩ : Cxt litSig.{u}) ⟶ ⟨[PUnit.unit]⟩ from CtxHom.proj (Var.succ Var.zero))

/-- the pair element -/
def pt (pr : Bool → Bool → Bool) (a b : Bool) : (Im.{u} pr).obj.obj C2.{u} :=
  (fun s y => match s, y with
    | _, .zero => ⟨a⟩
    | _, .succ .zero => ⟨b⟩ : Env (M.{u} pr).obj.car [(Sum.inr PUnit.unit : litP.{u}.sig.Srt), Sum.inr PUnit.unit])

def val1 (pr : Bool → Bool → Bool) (x : (Im.{u} pr).obj.obj C1.{u}) : Bool :=
  ((x : Env (M.{u} pr).obj.car [(Sum.inr PUnit.unit : litP.{u}.sig.Srt)]) Var.zero).down

example (pr : Bool → Bool → Bool) (a b : Bool) :
    val1.{u} pr ((Im.{u} pr).obj.map plusC (pt pr a b)) = pr a b := rfl
example (pr : Bool → Bool → Bool) (a b : Bool) :
    val1.{u} pr ((Im.{u} pr).obj.map pr1C (pt pr a b)) = a := rfl
example (pr : Bool → Bool → Bool) (a b : Bool) :
    val1.{u} pr ((Im.{u} pr).obj.map pr2C (pt pr a b)) = b := rfl


theorem unary_eval (pr : Bool → Bool → Bool) (hpr : ∀ a, pr a a = a)
    (ρ : Env (M.{u} pr).obj.car [(Sum.inr PUnit.unit : litP.{u}.sig.Srt)]) :
    ∀ {s : litP.{u}.sig.Srt} (t : Term litP.{u}.sig [Sum.inr PUnit.unit] s),
      Term.eval (M pr).obj ρ t = ρ Var.zero := by
  intro s t
  induction t with
  | var x => cases x with
    | zero => rfl
    | succ y => exact nomatch y
  | app f a ih =>
    rcases f with e | att | f
    · exact nomatch e.1
    · exact nomatch att
    · show (⟨pr (Term.eval _ ρ (a Var.zero)).down (Term.eval _ ρ (a (Var.succ Var.zero))).down⟩ : ULift Bool) = ρ Var.zero
      rw [ih Var.zero, ih (Var.succ Var.zero)]
      exact ULift.ext (hpr _)

theorem map_C1 (pr : Bool → Bool → Bool) (hpr : ∀ a, pr a a = a) (g : C1.{u} ⟶ C1.{u})
    (x : (Bm.{u} pr).obj.obj ((litP.{u}.collageIncl litES).obj C1.{u})) :
    (Bm.{u} pr).obj.map ((litP.{u}.collageIncl litES).map g) x = x := by
  obtain ⟨τ, rfl⟩ : ∃ τ : (⟨[PUnit.unit]⟩ : Cxt litSig.{u}) ⟶ ⟨[PUnit.unit]⟩,
      (Quotient.functor (homRel litES)).map τ = g := ⟨Quot.out g, Quot.out_eq g⟩
  funext s y
  cases y with
  | zero => exact unary_eval pr hpr x _
  | succ y => exact nomatch y


def pr0 : Bool → Bool → Bool := fun a _ => a
def pr1 : Bool → Bool → Bool := fun _ b => b

/-- single-variable env -/
def sg (pr : Bool → Bool → Bool) (b : Bool) : (Im.{u} pr).obj.obj C1.{u} :=
  (fun s y => match s, y with
    | _, .zero => ⟨b⟩ : Env (M.{u} pr).obj.car [(Sum.inr PUnit.unit : litP.{u}.sig.Srt)])

abbrev E0 : Set (Equation litP.{u}.sig) := litP.{u}.Etot litES
abbrev can : IAlgPres E0.{u} := litP.{u}.R6_15_canonicalPres litES (Im.{u} pr0)

def valB (pr : Bool → Bool → Bool) (x : (Bm.{u} pr).obj.obj ((litP.{u}.collageIncl litES).obj C1.{u})) : Bool :=
  ((x : Env (M.{u} pr).obj.car [(Sum.inr PUnit.unit : litP.{u}.sig.Srt)]) Var.zero).down

theorem valB_plus (pr : Bool → Bool → Bool) (u : (Bm.{u} pr).obj.obj ((litP.{u}.collageIncl litES).obj C2.{u})) :
    valB.{u} pr ((Bm.{u} pr).obj.map ((litP.{u}.collageIncl litES).map plusC) u) =
      pr (valB.{u} pr ((Bm.{u} pr).obj.map ((litP.{u}.collageIncl litES).map pr1C) u))
         (valB.{u} pr ((Bm.{u} pr).obj.map ((litP.{u}.collageIncl litES).map pr2C) u)) := rfl

theorem main (φ : litP.{u}.R6_15_presInst litES (can.{u}) ≅ Im.{u} pr0)
    (hφ : ∀ x : (Im.{u} pr0).obj.obj C1.{u},
      φ.hom.hom.app C1.{u} ((IAlgPres.presented E0.{u} can.{u}).gen (s := Sum.inr PUnit.unit) x) = x) : False := by
  have hinv : ∀ x : (Im.{u} pr0).obj.obj C1.{u}, φ.inv.hom.app C1.{u} x =
      (IAlgPres.presented E0.{u} can.{u}).gen (s := Sum.inr PUnit.unit) x := by
    intro x
    have h1 := congrArg (φ.inv.hom.app C1.{u}) (hφ x)
    have h2 : ∀ y, φ.inv.hom.app C1.{u} (φ.hom.hom.app C1.{u} y) = y := fun y => by
      have := congrArg (fun F => F.hom.app C1.{u} y) φ.hom_inv_id
      exact this
    exact ((h2 _).symm.trans h1).symm
  have hnat : ∀ {X Y : (litP.{u}.schema litES).Collage} (f : X ⟶ Y) (z : (Im.{u} pr0).obj.obj X),
      (litP.{u}.R6_15_presInst litES can.{u}).obj.map f (φ.inv.hom.app X z) =
        φ.inv.hom.app Y ((Im.{u} pr0).obj.map f z) :=
    fun f z => (ConcreteCategory.congr_hom (φ.inv.hom.naturality f) z).symm
  let v : envI E0.{u} (Bm.{u} pr1) can.{u}.gens := fun s => match s with
    | .inl a => nomatch a
    | .inr _ => fun x => (x : Env (M.{u} pr0).obj.car [Sum.inr PUnit.unit])
  have hsat : ISat E0.{u} can.{u} (Bm.{u} pr1) v := by
    rintro e ⟨s, s', f, x, t, hf, rfl⟩
    rcases s with a | τ
    · exact nomatch a
    obtain rfl : τ = PUnit.unit := rfl
    rcases s' with a' | τ'
    · exact nomatch a'
    obtain rfl : τ' = PUnit.unit := rfl
    change R427P.eval E0.{u} (Bm.{u} pr1) v ((t.toI).subst (litP.{u}.R6_15_single x)) =
      v ((Im.{u} pr0).obj.map f x)
    refine (R427P.eval_subst E0.{u} (Bm.{u} pr1) v t (litP.{u}.R6_15_single x)).trans ?_
    have e1 := R4_34_envInv_single E0.{u} (Bm.{u} pr1) (s := Sum.inr PUnit.unit) (v x)
      (fun _ y => R427P.eval E0.{u} (Bm.{u} pr1) v (litP.{u}.R6_15_single x y)) rfl
    rw [e1]
    have hl : (Bm.{u} pr1).obj.map ((Quotient.functor (homRel E0.{u})).map (R427P.sgl t)) (v x) = v x := by
      funext s y
      cases y with
      | zero => exact unary_eval pr1 (fun _ => rfl) (v x) t
      | succ y => exact nomatch y
    have hr : (Im.{u} pr0).obj.map f x = x := map_C1 pr0 (fun _ => rfl) f x
    rw [hl, hr]
  obtain ⟨α, hα, -⟩ := (IAlgPres.presented E0.{u} can.{u}).isPres.exists_unique (Bm.{u} pr1) v hsat
  have hα' : ∀ x : (Im.{u} pr0).obj.obj C1.{u},
      α.hom.app _ ((IAlgPres.presented E0.{u} can.{u}).gen (s := Sum.inr PUnit.unit) x) = x :=
    fun x => congrFun (congrFun hα (Sum.inr PUnit.unit)) x
  let z : (Im.{u} pr0).obj.obj C2.{u} := pt pr0 true false
  let w := φ.inv.hom.app C2.{u} z
  let u := α.hom.app ((litP.{u}.collageIncl litES).obj C2.{u}) w
  have hz1 : (Im.{u} pr0).obj.map pr1C z = sg pr0 true := by
    funext s y
    cases y with
    | zero => rfl
    | succ y => exact nomatch y
  have hz2 : (Im.{u} pr0).obj.map pr2C z = sg pr0 false := by
    funext s y
    cases y with
    | zero => rfl
    | succ y => exact nomatch y
  have hz3 : (Im.{u} pr0).obj.map plusC z = sg pr0 true := by
    funext s y
    cases y with
    | zero => rfl
    | succ y => exact nomatch y
  have k : ∀ (m : C2.{u} ⟶ C1.{u}) (y : (Im.{u} pr0).obj.obj C1.{u}), (Im.{u} pr0).obj.map m z = y →
      (Bm.{u} pr1).obj.map ((litP.{u}.collageIncl litES).map m) u = y := by
    intro m y hy
    have h1 := hnat m z
    rw [hy, hinv] at h1
    have h2 := R4_34_nat E0.{u} α ((litP.{u}.collageIncl litES).map m) w
    rw [← h2]
    exact (congrArg (α.hom.app _) h1).trans (hα' y)
  have e1 := congrArg (valB.{u} pr1) (k pr1C _ hz1)
  have e2 := congrArg (valB.{u} pr1) (k pr2C _ hz2)
  have e3 := congrArg (valB.{u} pr1) (k plusC _ hz3)
  rw [valB_plus, e1, e2] at e3
  exact absurd e3 (by decide)

end R6_15_lit
end

/-- The locked `R6_15_canonical_iso`, universally quantified, is false: take `plus : Int × Int → Int`
on `ℤ` (the unary-arrow equations never identify `plus(gen a, gen b)` with a generator). -/
theorem R6_15_literal_false :
    ¬ ∀ (S' : Signature.{u}) (ES' : Set (Equation S')) (P' : SchemaPres S')
      (I : Instance (P'.schema ES')),
    ∃ φ : P'.R6_15_presInst ES' (P'.R6_15_canonicalPres ES' I) ≅ I,
      ∀ (s : P'.sig.Srt) (x : I.obj.obj (P'.sortObj ES' s)),
        φ.hom.hom.app (P'.sortObj ES' s)
          (cast (congrArg (IAlgPres.quotAlg (P'.Etot ES') (P'.R6_15_canonicalPres ES' I)).obj.obj
              (P'.collageObj_sortObj_aux ES' s).symm)
            ((IAlgPres.presented (P'.Etot ES') (P'.R6_15_canonicalPres ES' I)).gen x)) = x := by
  intro H
  obtain ⟨φ, hφ⟩ := H R6_15_lit.litSig R6_15_lit.litES R6_15_lit.litP
    (R6_15_lit.Im R6_15_lit.pr0)
  exact R6_15_lit.main φ (fun x => hφ (Sum.inr PUnit.unit) x)

/-- The literal Remark 6.15 claim `R6_15_canonical_iso` does not hold for all schemas and instances. -/
theorem R6_15_canonical_iso_refuted :
    ¬ ∀ (S' : Signature.{u}) (ES' : Set (Equation S')) (P' : SchemaPres S')
      (I : Instance (P'.schema ES')), P'.R6_15_canonical_iso ES' I :=
  fun H => R6_15_literal_false (fun S' ES' P' I => H S' ES' P' I)


end SchemaPres

end AlgDB.Syntax
