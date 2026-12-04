import AlgDB.Double.Prof
import AlgDB.Double.LocalColimits
import AlgDB.Double.Equipment
import AlgDB.Paper.E2_27_paper

/-!
# Examples 2.14 and 2.19: ℙrof has local colimits and normal collages

Paper `ref/paper.txt` lines 700-702 and 808-866.

Paper, Examples 2.14 and 2.19, paraphrased: ℙrof has local colimits, since each horizontal bicategory is a category of set-valued functors, its colimits exist, and horizontal composition preserves them (composition is defined by coends, which are colimits). ℙrof also has normal collages: for M : 𝒞 ⇸ 𝒟 the collage M̃ has M̃(x, y) built from the four pieces 𝒞(x, y), M(x, y), ∅ and 𝒟(x, y), with μ cartesian and the universal property (11).

Encoding: `HasLocalColimits` (Def 2.13, all small shapes `J : Type u`, matching the 2-cell universe
of `ProfH.{u}`) and `HasNormalCollages` (Def 2.18), both from `AlgDB.Double`, for `profDouble`.
-/

universe u

namespace AlgDB.Double.ProfDouble

open CategoryTheory AlgDB.Double

/-- **Example 2.14.** The equipment ℙrof has local colimits (of every small shape): colimits exist
in each hom-category and are preserved by `L ⊙ -` and `- ⊙ N`. -/
theorem E2_14 : HasLocalColimits.{u} Cat.{u, u} ProfH.{u} := fun J _ => E2_27_localColimitsOfShape J

/-- Example 2.14, the "Indeed" part: each horizontal hom-category `H(ℙrof)(A, B)` has colimits of
every small shape. -/
theorem E2_14_colimitsExist (J : Type u) [Category.{u} J] (A B : Cat.{u, u}) :
    Limits.HasColimitsOfShape J (PseudoDoubleCat.ob (V := Cat.{u, u}) (H := ProfH.{u}) A ⟶
      PseudoDoubleCat.ob B) :=
  (E2_27_localColimitsOfShape J).1 A B

/-- Example 2.14, the preservation clause: horizontal composition (on both sides) preserves these
colimits, for every small shape. -/
theorem E2_14_compPreserves (J : Type u) [Category.{u} J] :
    (∀ (A B C : Cat.{u, u}) (L : PseudoDoubleCat.ob (V := Cat.{u, u}) (H := ProfH.{u}) A ⟶
        PseudoDoubleCat.ob B),
      Limits.PreservesColimitsOfShape J (Bicategory.precomp (PseudoDoubleCat.ob C) L)) ∧
    (∀ (A B C : Cat.{u, u}) (N : PseudoDoubleCat.ob (V := Cat.{u, u}) (H := ProfH.{u}) B ⟶
        PseudoDoubleCat.ob C),
      Limits.PreservesColimitsOfShape J (Bicategory.postcomp (PseudoDoubleCat.ob A) N)) :=
  ⟨fun A B C L => (E2_27_localColimitsOfShape J).2.1 A B C L,
   fun A B C N => (E2_27_localColimitsOfShape J).2.2 A B C N⟩

/-- **Example 2.19.** The proarrow equipment ℙrof has normal collages: every profunctor has a
collage category with inclusions and a cartesian cell `μ` satisfying universal property (11). -/
theorem E2_19 : HasNormalCollages Cat.{u, u} ProfH.{u} := E2_27_normalCollages

end AlgDB.Double.ProfDouble
