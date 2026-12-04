import AlgDB.Paper.S8_29
import AlgDB.Paper.L8_7
import AlgDB.Paper.S2_5
import AlgDB.Paper.PA_1_parts

/-!
# Proposition A.1: the components of `M ⊙ N`

`ref/paper.txt` lines 5993-6016:

Proposition A.1. The composition M ⊙ N of bimodules R ⇸ S ⇸ T in 𝔻ata (40) is given equivalently in components: (M ⊙ N)_e = M_e ⊙ N_e in ℙrof, and the remaining components come from pushouts in [R_eᵒᵖ, Type-Alg]. The relevant maps are R_o --M_r--> M_t → (M⊙N)_t ← M_e⊗N_t, and M_e⊗S_o --M_o--> M_t together with M_e⊗S_o --M_e⊗N_r--> M_e⊗N_t, whose square is a pushout. (M⊙N)_r : R_o → (M⊙N)_t factors through M_t, and (M⊙N)_o : M_e⊗N_e⊗T_o → (M⊙N)_t factors through M_e⊗N_o : M_e⊗N_e⊗T_o → M_e⊗N_t.

Phase-1 encoding, components as in S8.19/S8.29 (`Mee`, `Met`, `Mo`, `Mr`).
* `PA_1_e`: `(M⊙N)_e ≅ M_e ⊙ N_e` (the ℙrof tensor `Paper.tensor`, S2.5).
* `PA_1`: the pushout and the induced `r`, `o` components, in element form. `M_e ⊗ X` for an
  algebra-valued `X` is the coend in `Type-Alg`, so a map `M_e ⊗ X → P(r)` in
  `[R_eᵒᵖ, Type-Alg]` is a family of algebra maps `X(s) → P(r)` indexed by `x ∈ M_e(r, s)`,
  dinatural in `s` and natural in `r` (`IsTCocone`). The statement gives
  - a universal coend wedge `κ : M_e(r,s) × N_e(s,u) → (M⊙N)_e(r,u)` (identifying `(M⊙N)_e`),
  - pushout legs `j1 : M_t → (M⊙N)_t` and `j2 x : N_t(s) → (M⊙N)_t(r)` forming a cocone that is
    universal among cocones into `P : R_eᵒᵖ ⥤ Type-Alg` (each `P r` finite-product-preserving),
  - `(M⊙N)_r = M_r ; j1` and `(M⊙N)_o(κ(x, y), o) = j2 x (N_o(y, o))`.
-/

universe u

namespace AlgDB.Bimodule

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S T : Schema 𝒯}

/-- **A.1, `e` component.** `(M ⊙ N)_e ≅ M_e ⊙ N_e` in ℙrof. -/
theorem PA_1_e (M : Bimodule R S) (N : Bimodule S T) :
    Nonempty (Mee (M.comp N) ≅ Paper.tensor (Mee M) (Mee N)) := by
  obtain ⟨κ, h1, h2, h3, h4⟩ := comp_e_wedge M N
  exact ⟨(tensor_iso_of_wedge (Mee M) (Mee N) (Mee (M.comp N)) κ h1 h2 h3 h4).choose⟩

/-- A cocone, in element form, on the span `M_t ← M_e ⊗ S_o → M_e ⊗ N_t` of A.1 with vertex
`P : R_eᵒᵖ ⥤ 𝒯 ⥤ Type`: legs `i1 : M_t ⟶ P` and `i2 x : N_t(s) ⟶ P(r)` for `x ∈ M_e(r, s)`,
dinatural in `s`, natural in `r`, and agreeing on `M_e ⊗ S_o`. -/
def IsTCocone (M : Bimodule R S) (N : Bimodule S T) (P : R.Eᵒᵖ ⥤ 𝒯 ⥤ Type u)
    (i1 : Met M ⟶ P)
    (i2 : ∀ (r : R.E) (s : S.E), ((Mee M).obj (op r)).obj s → ((Met N).obj (op s) ⟶ P.obj (op r))) :
    Prop :=
  (∀ (r : R.E) (s s' : S.E) (g : s ⟶ s') (x : ((Mee M).obj (op r)).obj s),
      i2 r s' (((Mee M).obj (op r)).map g x) = (Met N).map g.op ≫ i2 r s x) ∧
  (∀ (r r' : R.E) (g : r' ⟶ r) (s : S.E) (x : ((Mee M).obj (op r)).obj s),
      i2 r' s (((Mee M).map g.op).app s x) = i2 r s x ≫ P.map g.op) ∧
  (∀ (r : R.E) (s : S.E) (t : 𝒯) (x : ((Mee M).obj (op r)).obj s) (o : (S.O.obj (op s)).obj t),
      (i1.app (op r)).app t (Mo M r s t x o) = (i2 r s x).app t (((Mr N).app (op s)).app t o))

/-- **Proposition A.1.** The components of `M ⊙ N`: `(M⊙N)_e` is the coend `M_e ⊙ N_e` (universal
wedge `κ`), `(M⊙N)_t` is the pushout of `M_t ← M_e ⊗ S_o → M_e ⊗ N_t` in `[R_eᵒᵖ, Type-Alg]`
(legs `j1`, `j2`), `(M⊙N)_r = M_r ; j1`, and `(M⊙N)_o` is induced by `M_e ⊗ N_o`. -/
theorem PA_1 (M : Bimodule R S) (N : Bimodule S T) :
    ∃ (κ : ∀ (r : R.E) (s : S.E) (u : T.E), ((Mee M).obj (op r)).obj s →
          ((Mee N).obj (op s)).obj u → ((Mee (M.comp N)).obj (op r)).obj u)
      (j1 : Met M ⟶ Met (M.comp N))
      (j2 : ∀ (r : R.E) (s : S.E), ((Mee M).obj (op r)).obj s →
          ((Met N).obj (op s) ⟶ (Met (M.comp N)).obj (op r))),
      -- `κ` is a wedge, natural in `r` and `u`, dinatural in `s` ...
      (∀ (r : R.E) (s s' : S.E) (u : T.E) (g : s ⟶ s') (x : ((Mee M).obj (op r)).obj s)
          (y : ((Mee N).obj (op s')).obj u),
        κ r s' u (((Mee M).obj (op r)).map g x) y = κ r s u x (((Mee N).map g.op).app u y)) ∧
      (∀ (r : R.E) (s : S.E) (u u' : T.E) (h : u ⟶ u') (x : ((Mee M).obj (op r)).obj s)
          (y : ((Mee N).obj (op s)).obj u),
        κ r s u' x (((Mee N).obj (op s)).map h y) = ((Mee (M.comp N)).obj (op r)).map h (κ r s u x y)) ∧
      (∀ (r r' : R.E) (g : r' ⟶ r) (s : S.E) (u : T.E) (x : ((Mee M).obj (op r)).obj s)
          (y : ((Mee N).obj (op s)).obj u),
        κ r' s u (((Mee M).map g.op).app s x) y = ((Mee (M.comp N)).map g.op).app u (κ r s u x y)) ∧
      -- ... and it is a universal (coend) wedge: `(M⊙N)_e = M_e ⊙ N_e`;
      (∀ (r : R.E) (u : T.E) (Q : Type u)
          (f : ∀ s : S.E, ((Mee M).obj (op r)).obj s → ((Mee N).obj (op s)).obj u → Q),
        (∀ (s s' : S.E) (g : s ⟶ s') (x : ((Mee M).obj (op r)).obj s)
            (y : ((Mee N).obj (op s')).obj u),
          f s' (((Mee M).obj (op r)).map g x) y = f s x (((Mee N).map g.op).app u y)) →
        ∃! h : ((Mee (M.comp N)).obj (op r)).obj u → Q, ∀ s x y, h (κ r s u x y) = f s x y) ∧
      -- `(j1, j2)` is a pushout cocone in `[R_eᵒᵖ, Type-Alg]`;
      IsTCocone M N (Met (M.comp N)) j1 j2 ∧
      (∀ (P : R.Eᵒᵖ ⥤ 𝒯 ⥤ Type u), (∀ r, PreservesFiniteProducts (P.obj r)) →
        ∀ (i1 : Met M ⟶ P)
          (i2 : ∀ (r : R.E) (s : S.E), ((Mee M).obj (op r)).obj s →
            ((Met N).obj (op s) ⟶ P.obj (op r))),
          IsTCocone M N P i1 i2 →
          ∃! w : Met (M.comp N) ⟶ P, j1 ≫ w = i1 ∧ ∀ r s x, j2 r s x ≫ w.app (op r) = i2 r s x) ∧
      -- `(M⊙N)_r = M_r ; j1`;
      Mr (M.comp N) = Mr M ≫ j1 ∧
      -- `(M⊙N)_o ∘ (κ ⊗ T_o) = j2 ∘ (M_e ⊗ N_o)`.
      (∀ (r : R.E) (s : S.E) (u : T.E) (t : 𝒯) (x : ((Mee M).obj (op r)).obj s)
          (y : ((Mee N).obj (op s)).obj u) (o : (T.O.obj (op u)).obj t),
        Mo (M.comp N) r u t (κ r s u x y) o = (j2 r s x).app t (Mo N s u t y o)) := by
  refine ⟨fun r s u x y => PA1.kappa N (M.M.obj (op (.ent r))) s u x y, compJ1 M N,
    fun r s x => PA1.j2I N (M.M.obj (op (.ent r))) s x, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_,
    comp_Mr M N, ?_⟩
  · intro r s s' u g x y
    exact PA1.kappa_dinat N _ u g x y
  · intro r s u u' h x y
    exact PA1.kappa_natU N _ s h x y
  · intro r r' g s u x y
    exact PA1.kappa_natI N (M.M.map (R.ιE.map g).op) s u x y
  · intro r u Q f hf
    exact PA1.lam_e_universal N _ u Q f hf
  · intro r s s' g x
    exact PA1.j2I_dinat N _ g x
  · intro r r' g s x
    exact PA1.j2I_natI N (M.M.map (R.ιE.map g).op) s x
  · intro r s t x o
    exact PA1.j1I_attr N _ s t x o
  · intro P hP i1 i2 hi
    obtain ⟨hi1, hi2, hi3⟩ := hi
    have key : ∀ r : R.E, ∃! w : (Met (M.comp N)).obj (op r) ⟶ P.obj (op r),
        (compJ1 M N).app (op r) ≫ w = i1.app (op r) ∧
          ∀ s x, PA1.j2I N (M.M.obj (op (.ent r))) s x ≫ w = i2 r s x := by
      intro r
      have := hP (op r)
      exact PA1.lam_t_universal N _ (P.obj (op r)) (i1.app (op r)) (i2 r)
        (fun s s' g x => hi1 r s s' g x) (fun s t x o => hi3 r s t x o)
    choose w hw huniq using key
    refine ⟨{ app := fun r => w r.unop, naturality := ?_ }, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨r⟩ ⟨r'⟩ f
      obtain ⟨g, rfl⟩ : ∃ g : r' ⟶ r, f = g.op := ⟨f.unop, rfl⟩
      have hP' := hP (op r')
      obtain ⟨w0, -, hu⟩ := PA1.lam_t_universal N (M.M.obj (op (.ent r))) (P.obj (op r'))
        (i1.app (op r) ≫ P.map g.op) (fun s x => i2 r s x ≫ P.map g.op)
        (fun s s' g' x =>
          (congrArg (· ≫ P.map g.op) (hi1 r s s' g' x)).trans (Category.assoc _ _ _))
        (fun s t x o => congrArg (fun z => (P.map g.op).app t z) (hi3 r s t x o))
      change (Met (M.comp N)).map g.op ≫ w r' = w r ≫ P.map g.op
      refine (hu _ ⟨?_, ?_⟩).trans (hu _ ⟨?_, ?_⟩).symm
      · have n1 := (compJ1 M N).naturality g.op
        calc (compJ1 M N).app (op r) ≫ (Met (M.comp N)).map g.op ≫ w r'
            = ((compJ1 M N).app (op r) ≫ (Met (M.comp N)).map g.op) ≫ w r' :=
              (Category.assoc _ _ _).symm
          _ = ((Met M).map g.op ≫ (compJ1 M N).app (op r')) ≫ w r' := by rw [n1]
          _ = (Met M).map g.op ≫ i1.app (op r') := by rw [Category.assoc, (hw r').1]
          _ = i1.app (op r) ≫ P.map g.op := i1.naturality g.op
      · intro s x
        have n2 := PA1.j2I_natI N (M.M.map (R.ιE.map g).op) s x
        calc PA1.j2I N _ s x ≫ (Met (M.comp N)).map g.op ≫ w r'
            = (PA1.j2I N _ s x ≫ (restrictT T).map (N.Lambda.map (M.M.map (R.ιE.map g).op)))
                ≫ w r' := (Category.assoc _ _ _).symm
          _ = i2 r' s (((Mee M).map g.op).app s x) := 
              (congrArg (· ≫ w r') n2.symm).trans ((hw r').2 s _)
          _ = i2 r s x ≫ P.map g.op := hi2 r r' g s x
      · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.map g.op) (hw r).1))
      · intro s x
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.map g.op) ((hw r).2 s x)))
    · exact NatTrans.ext (funext fun r => (hw r.unop).1)
    · intro r s x
      exact (hw r).2 s x
    · intro w' ⟨hw1, hw2⟩
      exact NatTrans.ext (funext fun r => huniq r.unop (w'.app r)
        ⟨congrArg (fun f => NatTrans.app f r) hw1, hw2 r.unop⟩)
  · intro r s u t x y o
    exact comp_Mo M N r s u t x y o

end AlgDB.Bimodule
