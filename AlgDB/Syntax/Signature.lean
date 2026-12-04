import Mathlib.CategoryTheory.Category.Basic

/-!
# Multisorted algebraic signatures (paper Def 4.2, Def 4.3)

* `Signature` : sorts `S_Σ`, function symbols `Φ_Σ`, each with a list of input sorts `dom f`
  and an output sort `cod f` (Def 4.2). Mathlib's `FirstOrder.Language` is one-sorted, so we
  define our own.
* `Signature.Hom` : the category `ASig` (Def 4.3): sorts to sorts and symbols to symbols,
  respecting `dom` and `cod`.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

/-- An algebraic signature `Σ = (S_Σ, Φ_Σ)` (paper Def 4.2). -/
structure Signature where
  /-- base sorts `S_Σ` -/
  Srt : Type u
  /-- function symbols `Φ_Σ` -/
  Sym : Type u
  /-- input sorts `dom f = (s₁, …, sₙ)` -/
  dom : Sym → List Srt
  /-- output sort `cod f` -/
  cod : Sym → Srt

namespace Signature

/-- A morphism of signatures `F : Σ → Σ'` in `ASig` (paper Def 4.3). -/
structure Hom (S T : Signature.{u}) where
  /-- `F_S : S_Σ → S_Σ'` -/
  onSrt : S.Srt → T.Srt
  /-- `F_Φ : Φ_Σ → Φ_Σ'` -/
  onSym : S.Sym → T.Sym
  /-- `dom (F_Φ f) = (F_S s₁, …, F_S sₙ)` -/
  map_dom : ∀ f, T.dom (onSym f) = (S.dom f).map onSrt
  /-- `cod (F_Φ f) = F_S (cod f)` -/
  map_cod : ∀ f, T.cod (onSym f) = onSrt (S.cod f)

/-- The category `ASig` of algebraic signatures (paper Def 4.3). -/
instance category : LargeCategory Signature.{u} where
  Hom := Hom
  id S := ⟨id, id, fun f => (List.map_id _).symm, fun _ => rfl⟩
  comp F G :=
    ⟨G.onSrt ∘ F.onSrt, G.onSym ∘ F.onSym,
      fun f => by simp [Function.comp_def, G.map_dom, F.map_dom, List.map_map],
      fun f => by simp [G.map_cod, F.map_cod]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end Signature

end AlgDB.Syntax
