import AlgDB.Tests.Presented
import Mathlib.Logic.Equiv.List
import Mathlib.Basic.Countable.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Homs out of presented instances (`Pres.inst`)

Classification used by the concrete examples (6.17, 6.18): a hom
`P.inst E X val hQ ⟶ P.inst E' X' val' hQ'` is the same as an entity map `h : E ⟶ E'` for which
some (then unique) null map `k : X' → X` satisfies `val' (h x) = val x ∘ k` (`HomCond`), provided
`X` injects into a code (e.g. `X` countable) and is separated by the attribute values.

* `entC φ`, `tyC φ`: the entity / type-algebra components of a hom.
* `tyC_eq`: the type component is precomposition with `kOf φ τ` (naturality in `t`, through an
  indicator `P0 → Bool` of the range of `τ`).
* `mkHom`: existence. `homEquiv`, `card_hom`: the classification.
-/

/-- `Char` injects into `ℕ`. -/
theorem _root_.AlgDB.Tests.char_toNat_injective : Function.Injective Char.toNat := by
  intro a b h; exact Char.ext (UInt32.toNat_inj.mp h)

instance _root_.AlgDB.Tests.countableChar : Countable Char :=
  AlgDB.Tests.char_toNat_injective.countable

instance _root_.AlgDB.Tests.countableString : Countable String := by
  have := Encodable.ofCountable Char
  exact Function.Injective.countable (f := String.toList) fun _ _ h => String.ext h

namespace AlgDB.Tests.Pres

open CategoryTheory Limits Opposite

variable {C : Type} [SmallCategory C] (P : Pres C) {E E' : C ⥤ Type} {X X' : Type}
  {val : ∀ d (a : P.Att d), E.obj d → X → (P.srt a).denote}
  {hQ : ∀ c (x : E.obj c) (ξ : X), P.Q c (fun d p a => val d a (E.map p x) ξ)}
  {val' : ∀ d (a : P.Att d), E'.obj d → X' → (P.srt a).denote}
  {hQ' : ∀ c (x : E'.obj c) (ξ : X'), P.Q c (fun d p a => val' d a (E'.map p x) ξ)}

variable {P} in
/-- Entity component of a hom between presented instances. -/
def entC (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') : E ⟶ E' where
  app c := φ.hom.app (Schema.Collage.ent c)
  naturality c d f := φ.hom.naturality (X := Schema.Collage.ent c) (Y := Schema.Collage.ent d) f

variable {P} in
/-- Type component, on plain functions. -/
def tyC (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') (t : Ty) (f : X → t.denote) :
    X' → t.denote :=
  fun ξ' => ConcreteCategory.hom (show X' ⟶ ι.obj t from φ.hom.app (Schema.Collage.ty t)
    (show (P.inst E X val hQ).obj.obj (Schema.Collage.ty t) from TypeCat.ofHom f)) ξ'

variable {P} in
theorem tyC_comp (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') {t t' : Ty}
    (g : t.denote → t'.denote) (f : X → t.denote) :
    tyC φ t' (g ∘ f) = g ∘ tyC φ t f := by
  have := NatTrans.naturality_apply φ.hom (X := Schema.Collage.ty t) (Y := Schema.Collage.ty t')
    (InducedCategory.homMk (TypeCat.ofHom g) : t ⟶ t')
    (show (P.inst E X val hQ).obj.obj (Schema.Collage.ty t) from TypeCat.ofHom f)
  exact funext fun ξ' => congrArg (fun m => ConcreteCategory.hom (show X' ⟶ ι.obj t' from m) ξ') this

variable {P} in
theorem tyC_obs (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') {c : C} {t : Ty}
    (o : P.V.obj c → t.denote) (x : E.obj c) :
    tyC φ t (o ∘ P.rowObs E val hQ c x) = o ∘ P.rowObs E' val' hQ' c ((entC φ).app c x) := by
  have := NatTrans.naturality_apply φ.hom (X := Schema.Collage.ent c) (Y := Schema.Collage.ty t)
    (TypeCat.ofHom o : (P.schema.O.obj (op c)).obj t) x
  exact funext fun ξ' => congrArg (fun m => ConcreteCategory.hom (show X' ⟶ ι.obj t from m) ξ') this

variable {P} in
theorem tyC_val (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') {c : C} (a : P.Att c)
    (x : E.obj c) : tyC φ (P.srt a) (val c a x) = val' c a ((entC φ).app c x) := by
  have := tyC_obs φ (fun w => w.1 c (𝟙 c) a) x
  simpa [rowObs, Function.comp_def] using this

variable {P} in
theorem tyC_mem_range (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') {P0 : Ty}
    (τ : X → P0.denote) (ξ' : X') : ∃ ξ, τ ξ = tyC φ P0 τ ξ' := by
  classical
  let χ : P0.denote → (Code.bool).denote := fun p => decide (∃ ξ, τ ξ = p)
  let cst : P0.denote → (Code.bool).denote := fun _ => (show Code.bool.denote from true)
  have h1 : χ ∘ τ = cst ∘ τ := funext fun ξ => by
    show decide (∃ ξ0, τ ξ0 = τ ξ) = true
    exact decide_eq_true ⟨ξ, rfl⟩
  have h2 := congrFun ((tyC_comp φ χ τ).symm.trans ((congrArg (tyC φ _) h1).trans
    (tyC_comp φ cst τ))) ξ'
  exact of_decide_eq_true h2

variable {P} in
/-- The map of null spaces `X' → X` underlying a hom (`τ` any injection into a code). -/
noncomputable def kOf (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') {P0 : Ty}
    (τ : X → P0.denote) (ξ' : X') : X :=
  (tyC_mem_range φ τ ξ').choose

variable {P} in
theorem kOf_spec (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') {P0 : Ty}
    (τ : X → P0.denote) (ξ' : X') : τ (kOf φ τ ξ') = tyC φ P0 τ ξ' :=
  (tyC_mem_range φ τ ξ').choose_spec

variable {P} in
/-- The type component of a hom is precomposition with `kOf`. -/
theorem tyC_eq (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') {P0 : Ty}
    {τ : X → P0.denote} (hτ : Function.Injective τ) {t : Ty} (f : X → t.denote) :
    tyC φ t f = f ∘ kOf φ τ := by
  classical
  funext ξ'
  let g : P0.denote → t.denote := fun p =>
    if h : ∃ ξ, τ ξ = p then f h.choose else f (kOf φ τ ξ')
  have hg : g ∘ τ = f := funext fun ξ => by
    have h : ∃ ξ0, τ ξ0 = τ ξ := ⟨ξ, rfl⟩
    simp only [Function.comp, g]; simp only [h, ↓reduceDIte]
    exact congrArg f (hτ h.choose_spec)
  have := congrFun (tyC_comp φ g τ) ξ'
  rw [hg] at this
  rw [this, Function.comp_apply, ← kOf_spec]
  have h : ∃ ξ0, τ ξ0 = τ (kOf φ τ ξ') := ⟨_, rfl⟩
  simp only [g, Function.comp_apply]; simp only [h, ↓reduceDIte]
  exact congrArg f (hτ h.choose_spec)

/-- A hom's data: entity map `h` and null map `k : X' → X` agreeing on all attribute values. -/
def HomCond (h : E ⟶ E') (k : X' → X) : Prop :=
  ∀ c (a : P.Att c) (x : E.obj c) (ξ' : X'), val' c a (h.app c x) ξ' = val c a x (k ξ')

variable {P} in
theorem homCond_of (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') {P0 : Ty}
    {τ : X → P0.denote} (hτ : Function.Injective τ) :
    P.HomCond (val := val) (val' := val') (entC φ) (kOf φ τ) := fun c a x ξ' => by
  rw [← tyC_val φ a x, tyC_eq φ hτ]; rfl

variable {P} in
theorem rowObs_of_cond {h : E ⟶ E'} {k : X' → X} (hc : P.HomCond (val := val) (val' := val') h k)
    (c : C) (x : E.obj c) :
    P.rowObs E' val' hQ' c (h.app c x) = P.rowObs E val hQ c x ∘ k := by
  funext ξ'
  refine Subtype.ext ?_
  funext d p a
  show val' d a (E'.map p (h.app c x)) ξ' = val d a (E.map p x) (k ξ')
  rw [← hc d a (E.map p x) ξ']
  exact congrArg (fun y => val' d a y ξ') (NatTrans.naturality_apply h p x).symm

variable {P} in
/-- Build an instance hom from an entity map and a null map satisfying `HomCond`. -/
def mkHom (h : E ⟶ E') (k : X' → X) (hc : P.HomCond (val := val) (val' := val') h k) :
    P.inst E X val hQ ⟶ P.inst E' X' val' hQ' :=
  ObjectProperty.homMk
  { app := fun
      | .ent c => h.app c
      | .ty t => TypeCat.ofHom fun (m : X ⟶ ι.obj t) => (TypeCat.ofHom k ≫ m : X' ⟶ ι.obj t)
    naturality := by
      rintro (c | s) (d | t) f
      · exact h.naturality f
      · ext x
        show TypeCat.ofHom k ≫ TypeCat.ofHom (P.rowObs E val hQ c x) ≫ f =
          TypeCat.ofHom (P.rowObs E' val' hQ' c (h.app c x)) ≫ f
        exact (congrArg (fun r => TypeCat.ofHom r ≫ f)
          (rowObs_of_cond (hQ := hQ) (hQ' := hQ') hc (c := (c : C)) x)).symm
      · exact PEmpty.elim f
      · ext m
        exact (Category.assoc _ _ _).symm }

variable {P} in
@[simp] theorem entC_mkHom (h : E ⟶ E') (k : X' → X)
    (hc : P.HomCond (val := val) (val' := val') h k) :
    entC (mkHom (hQ := hQ) (hQ' := hQ') h k hc) = h := rfl

variable {P} in
/-- Every hom is `mkHom` of its entity component and its null map. -/
theorem eta (φ : P.inst E X val hQ ⟶ P.inst E' X' val' hQ') {P0 : Ty}
    {τ : X → P0.denote} (hτ : Function.Injective τ) :
    mkHom (entC φ) (kOf φ τ) (homCond_of φ hτ) = φ := by
  ext1
  refine NatTrans.ext (funext fun
    | .ent c => rfl
    | .ty t => ?_)
  ext m
  show TypeCat.ofHom (kOf φ τ) ≫ m = φ.hom.app (Schema.Collage.ty t) m
  have := tyC_eq φ hτ (t := t) (ConcreteCategory.hom (show X ⟶ ι.obj t from m))
  ext ξ'
  exact (congrFun this ξ').symm

/-- The null space is separated by the attribute values. -/
def Separated : Prop :=
  ∀ ξ₁ ξ₂ : X, (∀ c (a : P.Att c) (x : E.obj c), val c a x ξ₁ = val c a x ξ₂) → ξ₁ = ξ₂

variable {P} in
theorem homCond_unique (hs : P.Separated (val := val)) {h : E ⟶ E'} {k₁ k₂ : X' → X}
    (h₁ : P.HomCond (val := val) (val' := val') h k₁)
    (h₂ : P.HomCond (val := val) (val' := val') h k₂) : k₁ = k₂ :=
  funext fun ξ' => hs _ _ fun c a x => (h₁ c a x ξ').symm.trans (h₂ c a x ξ')

variable {P} in
/-- **Hom classification.** If the null space injects into some code and is separated by the
attribute values, homs of presented instances are exactly entity maps `h` admitting a null map
`k : X' → X` with `val' (h x) = val x ∘ k` (and then `k` is unique). -/
noncomputable def homEquiv {P0 : Ty} {τ : X → P0.denote} (hτ : Function.Injective τ)
    (hs : P.Separated (val := val)) :
    (P.inst E X val hQ ⟶ P.inst E' X' val' hQ') ≃
      {h : E ⟶ E' // ∃ k, P.HomCond (val := val) (val' := val') h k} where
  toFun φ := ⟨entC φ, _, homCond_of φ hτ⟩
  invFun p := mkHom p.1 p.2.choose p.2.choose_spec
  left_inv φ := by
    have e : (⟨entC φ, _, homCond_of φ hτ⟩ :
        {h : E ⟶ E' // ∃ k, P.HomCond (val := val) (val' := val') h k}).2.choose = kOf φ τ :=
      homCond_unique hs (Exists.choose_spec _) (homCond_of φ hτ)
    refine Eq.trans ?_ (eta φ hτ)
    simp only [e]
  right_inv p := rfl

theorem exists_injective_int (X : Type) [Countable X] :
    ∃ τ : X → Code.int.denote, Function.Injective τ := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
  exact ⟨fun ξ => (f ξ : ℤ), fun a b h => hf (Int.ofNat.inj h)⟩

variable {P} in
theorem card_hom [Countable X] (hs : P.Separated (val := val)) :
    Nat.card (P.inst E X val hQ ⟶ P.inst E' X' val' hQ') =
      Nat.card {h : E ⟶ E' // ∃ k, P.HomCond (val := val) (val' := val') h k} :=
  have ⟨_, hτ⟩ := exists_injective_int X
  Nat.card_congr (homEquiv hτ hs)

end AlgDB.Tests.Pres
