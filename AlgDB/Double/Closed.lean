import AlgDB.Double.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Right/left closed and biclosed double categories (Definition 2.9)

Paper `ref/paper.txt`, D2.9 (lines 454-462):

Paper, Def 2.9, summary: 𝔻 is right (resp. left) closed if H(𝔻) is, meaning −⊙N (resp. M⊙−) has a left adjoint for each proarrow N (resp. M); the adjoints are written N ▷ − and − ◁ M, with bijections H(𝔻)(X ⊙ N, P) ≅ H(𝔻)(X, N ▷ P) and H(𝔻)(M ⊙ X, P) ≅ H(𝔻)(X, P ◁ M) natural in X, P. Biclosed means both exist.

**WORDING MISMATCH IN THE PAPER (flagged, not resolved).** The text says `(− ⊙ N)` "has a
left adjoint, denoted `(N ▷ −)`", but the displayed bijection `H(X ⊙ N, P) ≅ H(X, N ▷ P)` makes
`(− ⊙ N)` the LEFT adjoint and `(N ▷ −)` its RIGHT adjoint (`(−⊙N) ⊣ (N▷−)`). Here we follow the
displayed bijections (and the use in Prop 8.16 line 4600, `N ▷ P := Γ𝑁 ∘ 𝑃`, and Ex. 2.12 line 655,
where `▷` is an end/hom, i.e. a right adjoint to `⊙`).

Encoding: closedness is a `Prop` (the paper says "has", an existence statement); the chosen
adjoint and the hom-equivalence are extracted noncomputably (`rhom`, `rhomEquiv`, ...), natural by
virtue of being a Mathlib `Adjunction`. An arbitrary proarrow `X` is quantified over `X : ob C ⟶ ob A`
for every object `C` of the vertical category `V` (the objects of 𝔻); `H(𝔻)(−,−)` is hom in `H`,
i.e. globular 2-cells.  Horizontal composition is diagrammatic, `M ⊙ N = M ≫ N`.
-/

universe w v₁ u₁ w₂ v₂ u₂

namespace AlgDB.Double

open CategoryTheory Bicategory PseudoDoubleCat

variable {V : Type u₁} [Category.{v₁} V] {H : Type u₂} [Bicategory.{w₂, v₂} H]

variable (V H) in
/-- **Definition 2.9 (right closed).** For every proarrow `N : A ⇸ B` and object `C`, the functor
`(− ⊙ N) : H(𝔻)(C, A) ⥤ H(𝔻)(C, B)`, `X ↦ X ≫ N`, has a right adjoint `(N ▷ −)`
(see the module docstring for the paper's "left adjoint" wording). -/
def RightClosed [PseudoDoubleCat.{w} V H] : Prop :=
  ∀ (C : V) {A B : V} (N : ob A ⟶ ob B), (postcomp (ob C) N).IsLeftAdjoint

variable (V H) in
/-- **Definition 2.9 (left closed).** For every proarrow `M : A ⇸ B` and object `C`, the functor
`(M ⊙ −) : H(𝔻)(B, C) ⥤ H(𝔻)(A, C)`, `X ↦ M ≫ X`, has a right adjoint `(− ◁ M)`. -/
def LeftClosed [PseudoDoubleCat.{w} V H] : Prop :=
  ∀ (C : V) {A B : V} (M : ob A ⟶ ob B), (precomp (ob C) M).IsLeftAdjoint

variable (V H) in
/-- **Definition 2.9 (biclosed).** Both adjoints exist. -/
def Biclosed [PseudoDoubleCat.{w} V H] : Prop :=
  RightClosed.{w} V H ∧ LeftClosed.{w} V H

variable [PseudoDoubleCat.{w} V H]

namespace RightClosed

variable (h : RightClosed.{w} V H) {A B : V} (C : V) (N : ob A ⟶ ob B)

/-- The right adjoint `(N ▷ −) : H(𝔻)(C, B) ⥤ H(𝔻)(C, A)` (chosen). -/
noncomputable def rhomFunctor : (ob C ⟶ ob B) ⥤ (ob C ⟶ ob A) :=
  haveI := h C N; (postcomp (ob C) N).rightAdjoint

/-- The adjunction `(− ⊙ N) ⊣ (N ▷ −)`. -/
noncomputable def adj : postcomp (ob C) N ⊣ rhomFunctor h C N :=
  haveI := h C N; Adjunction.ofIsLeftAdjoint (postcomp (ob C) N)

/-- `N ▷ P` for `P : C ⇸ B`. -/
noncomputable def rhom (P : ob C ⟶ ob B) : ob C ⟶ ob A := (rhomFunctor h C N).obj P

/-- `H(𝔻)(X ⊙ N, P) ≃ H(𝔻)(X, N ▷ P)`, natural in `X` and `P`. -/
noncomputable def rhomEquiv (X : ob C ⟶ ob A) (P : ob C ⟶ ob B) :
    (X ≫ N ⟶ P) ≃ (X ⟶ rhom h C N P) :=
  (adj h C N).homEquiv X P

end RightClosed

namespace LeftClosed

variable (h : LeftClosed.{w} V H) {A B : V} (C : V) (M : ob A ⟶ ob B)

/-- The right adjoint `(− ◁ M) : H(𝔻)(A, C) ⥤ H(𝔻)(B, C)` (chosen). -/
noncomputable def lhomFunctor : (ob A ⟶ ob C) ⥤ (ob B ⟶ ob C) :=
  haveI := h C M; (precomp (ob C) M).rightAdjoint

/-- The adjunction `(M ⊙ −) ⊣ (− ◁ M)`. -/
noncomputable def adj : precomp (ob C) M ⊣ lhomFunctor h C M :=
  haveI := h C M; Adjunction.ofIsLeftAdjoint (precomp (ob C) M)

/-- `P ◁ M` for `P : A ⇸ C`. -/
noncomputable def lhom (P : ob A ⟶ ob C) : ob B ⟶ ob C := (lhomFunctor h C M).obj P

/-- `H(𝔻)(M ⊙ X, P) ≃ H(𝔻)(X, P ◁ M)`, natural in `X` and `P`. -/
noncomputable def lhomEquiv (X : ob B ⟶ ob C) (P : ob A ⟶ ob C) :
    (M ≫ X ⟶ P) ≃ (X ⟶ lhom h C M P) :=
  (adj h C M).homEquiv X P

end LeftClosed

end AlgDB.Double
