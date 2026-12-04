import AlgDB.Syntax.Term

/-!
# D4.6 (paper-faithful additions): possibly infinite contexts

Paper ref/paper.txt lines 1944-1960 (Definition 4.6): a context is an object of Set/S_Sigma
(equivalently Set^{S_Sigma}); finite ones are encoded as lists. Here an S-sorted set is
`ICtx S := S.Srt → Type u`, with empty context and concatenation (sortwise disjoint union).
-/

universe u

namespace AlgDB.Syntax

variable {S : Signature.{u}}

variable (S) in
-- paper 1944-1951: a (possibly infinite) context is an object of Set^{S_Sigma}
abbrev ICtx := S.Srt → Type u

namespace ICtx

variable (S) in
-- paper 1958-1960: the empty context
def empty : ICtx S := fun _ => PEmpty

-- paper 1953-1958: concatenation Γ, Γ' (induced map on the disjoint union)
def append (Γ Δ : ICtx S) : ICtx S := fun s => Γ s ⊕ Δ s

end ICtx

-- paper 1944-1951: a finite context (list) as a sorted set of its variables
def Ctx.toI (Γ : Ctx S) : ICtx S := fun s => Var Γ s

-- paper 1958-1960: toI of the empty list is the empty context
def Ctx.toI_nil (s : S.Srt) : (Ctx.toI ([] : Ctx S)) s ≃ (ICtx.empty S) s where
  toFun x := nomatch x
  invFun x := nomatch x
  left_inv x := nomatch x
  right_inv x := nomatch x

-- paper 1953-1958: toI of a concatenation is the sortwise sum
def Ctx.toI_append (Γ Δ : Ctx S) (s : S.Srt) :
    (Ctx.toI (Γ ++ Δ)) s ≃ (ICtx.append (Ctx.toI Γ) (Ctx.toI Δ)) s where
  toFun x := Var.split Γ x
  invFun
    | .inl y => y.inl Δ
    | .inr y => y.inr Γ
  left_inv x := by
    induction x using Var.append_induction (Γ := Γ) (Δ := Δ) with
    | hl y => (show (match Var.split Γ (y.inl Δ) with | .inl y => y.inl Δ | .inr y => y.inr Γ) = y.inl Δ; rw [Var.split_inl])
    | hr y => (show (match Var.split Γ (y.inr Γ) with | .inl y => y.inl Δ | .inr y => y.inr Γ) = y.inr Γ; rw [Var.split_inr])
  right_inv
    | .inl y => by exact Var.split_inl (s := s) Δ y
    | .inr y => by exact Var.split_inr (s := s) Γ y

end AlgDB.Syntax
