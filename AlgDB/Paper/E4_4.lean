import AlgDB.Syntax.Signature

/-!
# Example 4.4 (the signature of monoid actions)

Paper, Example 4.4, summary: the signature Σ of monoid actions on a set has sorts S = {m, s} and symbols η : () → m (unit), μ : (m, m) → m (multiplication), α : (m, s) → s (action). The monoid signature Σ′ includes evidently into Σ.
(`ref/paper.txt`, lines 1934-1937)
-/

namespace AlgDB.Syntax

/-- The sorts `m` (monoid) and `s` (set acted on). -/
inductive MonActSort | m | s
  deriving DecidableEq

/-- The function symbols `η`, `μ`, `α`. -/
inductive MonActSym | η | μ | α
  deriving DecidableEq

/-- The signature `Σ` of monoid actions (paper Example 4.4). -/
def monActSig : Signature.{0} where
  Srt := MonActSort
  Sym := MonActSym
  dom
    | .η => []
    | .μ => [.m, .m]
    | .α => [.m, .s]
  cod
    | .η => .m
    | .μ => .m
    | .α => .s

/-- The function symbols `η`, `μ` of the signature of monoids. -/
inductive MonSym | η | μ
  deriving DecidableEq

/-- The signature `Σ′` of monoids: one sort, `η : () → ∗`, `μ : (∗, ∗) → ∗`. -/
def monSig : Signature.{0} where
  Srt := Unit
  Sym := MonSym
  dom
    | .η => []
    | .μ => [(), ()]
  cod _ := ()

/-- The evident inclusion `Σ′ → Σ` in `ASig` (paper Example 4.4). -/
def monToMonAct : monSig ⟶ monActSig where
  onSrt _ := .m
  onSym
    | .η => .η
    | .μ => .μ
  map_dom f := by cases f <;> rfl
  map_cod f := by cases f <;> rfl

/-- The inclusion is injective on sorts and on symbols. -/
theorem monToMonAct_injective :
    Function.Injective monToMonAct.onSrt ∧ Function.Injective monToMonAct.onSym := by
  refine ⟨fun a b _ => by first | rfl | exact Subsingleton.elim (α := Unit) a b, ?_⟩
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h | exact absurd h (by decide)

end AlgDB.Syntax
