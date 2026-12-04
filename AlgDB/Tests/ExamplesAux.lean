import AlgDB.Statements
import AlgDB.Tests.Presented
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Card

/-!
# Generic helpers for `AlgDB/Tests/Examples.lean` (proof agent `p-examples`)

* `Schema.yI X`: the representable instance `Ŝ(X, -)`.
* `piEquiv`: rows of a right adjoint `P J` at `Y` are maps `Δ_G (yI Y) ⟶ J` (Yoneda + adjunction),
  and `counit_app_map` reads the counit through that equivalence.
* `counit_isIso_of_fullyFaithful`: if the collage functor is fully faithful, the counit is an iso.
* `Tests.natEval`: a natural map `Ty(A, -) ⟶ Ty(B, -)` with `A` countable is precomposition with a
  function `B → A`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace Schema

variable (S : Schema 𝒯)

theorem isInstance_coyoneda (X : S.Collage) : IsInstance S (coyoneda.obj (op X)) := by
  cases X with
  | ent c =>
    have := S.alg (op c)
    exact preservesFiniteProducts_of_iso (F := S.O.obj (op c))
      (NatIso.ofComponents (fun t => Iso.refl _) (by intros; ext; rfl))
  | ty s =>
    exact preservesFiniteProducts_of_iso (F := coyoneda.obj (op s))
      (NatIso.ofComponents (fun t => Iso.refl _) (by intros; ext; rfl))

/-- The representable instance `Ŝ(X, -)`. -/
def yI (X : S.Collage) : Instance S := ⟨coyoneda.obj (op X), S.isInstance_coyoneda X⟩

/-- Yoneda for instances. -/
def yIEquiv (X : S.Collage) (I : Instance S) : (S.yI X ⟶ I) ≃ I.obj.obj X where
  toFun f := coyonedaEquiv f.hom
  invFun x := ObjectProperty.homMk (coyonedaEquiv.symm x)
  left_inv f := by ext1; exact coyonedaEquiv.symm_apply_apply f.hom
  right_inv x := coyonedaEquiv.apply_symm_apply x

end Schema

variable {S T : Schema 𝒯} (G : SchemaMapping S T)

/-- Rows of `P J` at `Y` are transforms `Δ_G (yI Y) ⟶ J`. -/
noncomputable def piEquiv {P : Instance S ⥤ Instance T} (adj : delta G ⊣ P) (J : Instance S)
    (Y : T.Collage) : (P.obj J).obj.obj Y ≃ ((delta G).obj (T.yI Y) ⟶ J) :=
  (T.yIEquiv Y (P.obj J)).symm.trans (adj.homEquiv _ _).symm

theorem counit_app_map {P : Instance S ⥤ Instance T} (adj : delta G ⊣ P) (J : Instance S)
    (Y : T.Collage) (X : S.Collage) (q : Y ⟶ G.collage.obj X) (k : (P.obj J).obj.obj Y) :
    (adj.counit.app J).hom.app X ((P.obj J).obj.map q k) =
      (piEquiv G adj J Y k).hom.app X q := by
  simp only [piEquiv, Equiv.trans_apply, Adjunction.homEquiv_counit]
  rfl

/-- The counit of `Δ_G ⊣ P` is an iso when the collage functor `G̃` is fully faithful. -/
theorem counit_isIso_of_fullyFaithful (hG : G.collage.FullyFaithful)
    {P : Instance S ⥤ Instance T} (adj : delta G ⊣ P) (J : Instance S) :
    IsIso (adj.counit.app J) := by
  rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
  intro X
  rw [isIso_iff_bijective]
  -- evaluation at the identity is a bijection `(Δ_G (yI (G̃ X)) ⟶ J) ≃ J X`
  let ev : ((delta G).obj (T.yI (G.collage.obj X)) ⟶ J) → J.obj.obj X :=
    fun α => α.hom.app X (𝟙 (G.collage.obj X))
  have nat : ∀ (γ : (delta G).obj (T.yI (G.collage.obj X)) ⟶ J) (Z : S.Collage) (q' : X ⟶ Z),
      γ.hom.app Z (G.collage.map q') = J.obj.map q' (ev γ) := by
    intro γ Z q'
    have h := types_congr_hom (γ.hom.naturality q') (𝟙 (G.collage.obj X))
    exact (congrArg (fun x : G.collage.obj X ⟶ G.collage.obj Z => γ.hom.app Z x)
      (Category.id_comp (G.collage.map q')).symm).trans h
  have hp : ∀ (j : J.obj.obj X) {Z Z' : S.Collage} (q : G.collage.obj X ⟶ G.collage.obj Z)
      (m : Z ⟶ Z'), J.obj.map (hG.preimage (q ≫ G.collage.map m)) j =
        J.obj.map m (J.obj.map (hG.preimage q) j) := by
    intros
    rw [hG.preimage_comp, hG.preimage_map, CategoryTheory.Functor.map_comp, types_comp_apply]
  have hev : Function.Bijective ev := by
    constructor
    · intro α β h
      ext Z q
      obtain ⟨q', rfl⟩ := hG.map_surjective (q : G.collage.obj X ⟶ G.collage.obj Z)
      exact (nat α Z q').trans ((congrArg _ h).trans (nat β Z q').symm)
    · intro j
      refine ⟨ObjectProperty.homMk
        { app := fun Z => TypeCat.ofHom fun q => J.obj.map (hG.preimage q) j
          naturality := ?_ }, ?_⟩
      · intro Z Z' m
        ext q
        exact hp j q m
      · change J.obj.map (hG.preimage (𝟙 _)) j = j
        rw [hG.preimage_id, CategoryTheory.Functor.map_id, types_id_apply]
  have key : ⇑((adj.counit.app J).hom.app X) = ev ∘ piEquiv G adj J (G.collage.obj X) := by
    funext k
    have e : (P.obj J).obj.map (𝟙 (G.collage.obj X)) k = k := by
      rw [CategoryTheory.Functor.map_id]; rfl
    exact (congrArg (fun y : (P.obj J).obj.obj (G.collage.obj X) => (adj.counit.app J).hom.app X y)
      e.symm).trans (counit_app_map G adj J (G.collage.obj X) X (𝟙 _) k)
  rw [key]
  exact hev.comp (piEquiv G adj J _).bijective

namespace Tests

/-- Every code denotes an inhabited type. -/
def Code.default : (t : Code) → t.denote
  | .int => (0 : ℤ)
  | .str => ("" : String)
  | .bool => false
  | .unit => PUnit.unit
  | .prod a b => (Code.default a, Code.default b)

/-- A Ty-morphism from a function. -/
def tyHom {t t' : Ty} (f : t.denote → t'.denote) : t ⟶ t' :=
  InducedCategory.homMk (TypeCat.ofHom f)

/-- A natural map `Ty(A, -) ⟶ Ty(B, -)` (as families of functions), with `A ↪ ℤ`, is
precomposition with a function `B → A`. -/
theorem natEval {A B : Type} (j : A → ℤ) (hj : Function.Injective j)
    (α : ∀ t : Code, (A → t.denote) → (B → t.denote))
    (nat : ∀ (t t' : Code) (g : t.denote → t'.denote) (o : A → t.denote),
      α t' (g ∘ o) = g ∘ α t o) :
    ∃ σ : B → A, ∀ t o, α t o = o ∘ σ := by
  classical
  let z : B → ℤ := α .int j
  have hz : ∀ b, ∃ a, j a = z b := by
    intro b
    let ind : ℤ → Bool := fun n => decide (∃ a, j a = n)
    have h1 : (ind ∘ j : A → Bool) = (fun _ : PUnit.{1} => true) ∘ (fun _ : A => PUnit.unit.{1}) := by
      funext a; simp [ind]
    have h2 := congrFun (nat .int .bool ind j) b
    have h3 := congrFun (nat .unit .bool (fun _ : PUnit.{1} => true) (fun _ : A => PUnit.unit.{1})) b
    have h4 : ind (z b) = true := by
      have e : α .bool (ind ∘ j) = α .bool ((fun _ : PUnit.{1} => true) ∘ (fun _ : A => PUnit.unit.{1})) :=
        congrArg _ h1
      exact h2.symm.trans ((congrFun e b).trans h3)
    simpa [ind] using h4
  refine ⟨fun b => Classical.choose (hz b), fun t o => ?_⟩
  let ext : ℤ → t.denote := fun n => if h : ∃ a, j a = n then o (Classical.choose h) else
    Code.default t
  have ho : ext ∘ j = o := by
    funext a
    have h : ∃ a', j a' = j a := ⟨a, rfl⟩
    simp only [Function.comp, ext, dif_pos h]
    exact congrArg o (hj (Classical.choose_spec h))
  funext b
  refine (congrFun (congrArg (α t) ho.symm) b).trans ?_
  refine (congrFun (nat .int t ext j) b).trans ?_
  show (if h : ∃ a, j a = z b then o (Classical.choose h) else Code.default t) =
    o (Classical.choose (hz b))
  rw [dif_pos (hz b)]

/-- Naturality against the projections: a natural family commutes with pairing. -/
theorem natPair {A B : Type} (α : ∀ t : Code, (A → t.denote) → (B → t.denote))
    (nat : ∀ (t t' : Code) (g : t.denote → t'.denote) (o : A → t.denote),
      α t' (g ∘ o) = g ∘ α t o)
    (t₁ t₂ : Code) (o₁ : A → t₁.denote) (o₂ : A → t₂.denote) (b : B) :
    α (.prod t₁ t₂) (fun a => (o₁ a, o₂ a)) b = (α t₁ o₁ b, α t₂ o₂ b) :=
  Prod.ext (congrFun (nat (.prod t₁ t₂) t₁ Prod.fst (fun a => (o₁ a, o₂ a))) b).symm
    (congrFun (nat (.prod t₁ t₂) t₂ Prod.snd (fun a => (o₁ a, o₂ a))) b).symm

/-- Strings are countable (via their lists of code points). -/
instance countableString : Countable String :=
  Function.Injective.countable (f := fun s : String => s.toList.map Char.toNat) (by
    intro s t h
    apply String.toList_injective
    exact List.map_injective_iff.mpr (fun a b e => Char.toNat_inj.mp e) h)

/-- Every code denotes a countable type. -/
instance Code.countable : (t : Code) → Countable t.denote
  | .int => inferInstanceAs (Countable ℤ)
  | .str => inferInstanceAs (Countable String)
  | .bool => inferInstanceAs (Countable Bool)
  | .unit => inferInstanceAs (Countable PUnit)
  | .prod a b =>
    haveI := Code.countable a
    haveI := Code.countable b
    inferInstanceAs (Countable (a.denote × b.denote))

end Tests

end AlgDB
