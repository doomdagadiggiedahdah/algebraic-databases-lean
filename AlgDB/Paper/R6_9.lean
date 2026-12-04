import AlgDB.Defs.Instance
import AlgDB.Paper.C6_8

/-!
# Remark 6.9: pointwise colimits that are instances are colimits in `S-Inst`

Paper, Remark 6.9, l.3013-3020 (paraphrased; `ref/paper.txt`). As in Warning 3.6, colimits in S-Inst
need not agree with the pointwise colimits in [S̃, Set], which makes them awkward to work with. A simple
observation is nonetheless sometimes useful. Let X : 𝒟 → S-Inst be a diagram and U(X) its composite with
the inclusion S-Inst → [S̃, Set]. If the colimit colim(UX) in [S̃, Set] lies in S-Inst (that is, preserves
products in Type), then the canonical map colim(UX) → U(colim X) is an isomorphism, so colim X can be
computed pointwise. This uses only that S-Inst is a full subcategory of [S̃, Set].

Formalised as: a colimit cocone `c` of `U ∘ X` in `[S̃, Set]` whose vertex is an instance lifts
to a colimit cocone of `X` in `S-Inst`.
-/

universe v₁ u₁ u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {S : Schema 𝒯}
  {𝒟 : Type u₁} [Category.{v₁} 𝒟]

/-- Lift a cocone over `U ∘ X` whose vertex is an instance to a cocone over `X`. -/
def liftCoconeInstance (X : 𝒟 ⥤ Instance S) (c : Cocone (X ⋙ (IsInstance S).ι))
    (h : IsInstance S c.pt) : Cocone X where
  pt := ⟨c.pt, h⟩
  ι :=
    { app := fun j => ObjectProperty.homMk (c.ι.app j)
      naturality := fun j j' f => by
        apply (IsInstance S).ι.map_injective
        simpa using c.w f }

/-- **Remark 6.9.** If the pointwise colimit `c` of `U ∘ X` is an instance, then the lifted
cocone is a colimit in `S-Inst`. -/
theorem isColimit_liftCoconeInstance (X : 𝒟 ⥤ Instance S)
    (c : Cocone (X ⋙ (IsInstance S).ι)) (hc : IsColimit c) (h : IsInstance S c.pt) :
    Nonempty (IsColimit (liftCoconeInstance X c h)) := by
  have hmap : (IsInstance S).ι.mapCocone (liftCoconeInstance X c h) ≅ c :=
    Cocone.ext (Iso.refl _)
  exact ⟨isColimitOfReflects (IsInstance S).ι (IsColimit.ofIsoColimit hc hmap.symm)⟩

/-! ### Remark 6.9(a): coproducts in `S-Inst` are not pointwise

Paper, Remark 6.9(a), l.3013-3016 (`ref/paper.txt`): colimits in S-Inst need not agree with the
pointwise colimits in `[S̃, Set]`.  Formalised as: there is a schema `S` and instances `I, J`
such that `S-Inst` has the binary coproduct `I ⊔ J`, but the inclusion `U : S-Inst → [S̃, Set]`
does not preserve it, i.e. `U(I ⊔ J)` is not the pointwise coproduct `UI ⊔ UJ`.
`HasBinaryCoproduct` is included so that the non-preservation is not vacuous
(`PreservesColimit` holds trivially when no colimit exists).  Witness: the trivial typeside
(one object, one morphism) and the schema with one entity and one observable; the pointwise
coproduct would have two elements at the (unique, terminal) type `1`, so it is not even an
instance, whereas instances send `1` to a singleton.
Counterexample: `I` has 1 row, `J` has 2 rows (both with the unique observable value in the type
side `𝒯(pt,-) ≅ 1`).  Their coproduct in `S-Inst` has `1 + 2 = 3` rows over the type side `1`
(`HasBinaryCoproduct`, proved below), whereas the pointwise coproduct has 3 rows over a
type side of 2 elements, which violates the product condition, so is not an instance.  The proof is the Instance analogue of
`inclusion_not_preservesInitial` (Warning 3.6). -/

/-- Trivial typeside for the Remark 6.9(a) witness: the one-object, one-morphism category. -/
abbrev R6_9_Ty : Type := Discrete PUnit.{1}

/-- The unique object of `R6_9_Ty`. -/
abbrev R6_9_pt : R6_9_Ty := Discrete.mk PUnit.unit

/-- The (representable, hence product-preserving) algebra `𝒯(pt, -)`; it is a singleton. -/
abbrev R6_9_alg : R6_9_Ty ⥤ Type := coyoneda.obj (op R6_9_pt)

/-- Witness schema for Remark 6.9(a): one entity `pt` and one observable `pt → 1` (the unique
element of `𝒯(pt, pt)`), i.e. one entity with a single observable column of the unique type. -/
def R6_9_schema : Schema R6_9_Ty where
  E := Discrete PUnit.{1}
  O := (Functor.const _).obj R6_9_alg
  alg := fun _ => (inferInstance : PreservesFiniteProducts R6_9_alg)

/-- Witness instance `I` : one row, the observable takes the unique value. -/
def R6_9_I : Instance R6_9_schema :=
  Instance.mk' R6_9_schema ((Functor.const _).obj PUnit.{1}) R6_9_alg
    (fun _ _ o _ => o) (by intros; rfl) (by intros; rfl)

/-- Witness instance `J` : two rows, both with the unique observable value. -/
def R6_9_J : Instance R6_9_schema :=
  Instance.mk' R6_9_schema ((Functor.const _).obj Bool) R6_9_alg
    (fun _ _ o _ => o) (by intros; rfl) (by intros; rfl)

/-- The concrete witness for `remark_6_9a`. -/
theorem remark_6_9a_witness :
    HasBinaryCoproduct R6_9_I R6_9_J ∧
      ¬ PreservesColimit (pair R6_9_I R6_9_J) (IsInstance R6_9_schema).ι := by
  have := instance_hasColimits.{0} R6_9_schema
  refine ⟨inferInstance, fun hP => ?_⟩
  -- the coproduct in `S-Inst`
  let c := colimit.cocone (pair R6_9_I R6_9_J)
  have hc : IsColimit c := colimit.isColimit _
  -- its image in `[S̃, Set]` is a colimit, hence so is its component at the type `pt`
  have h1 := isColimitOfPreserves (IsInstance R6_9_schema).ι hc
  let ev := (evaluation R6_9_schema.Collage (Type)).obj (Schema.Collage.ty R6_9_pt)
  have h2 := isColimitOfPreserves ev h1
  -- the apex of `c` is an instance, so its value at the terminal type `pt` is a singleton
  have hpt : IsTerminal R6_9_pt :=
    IsTerminal.ofUniqueHom (fun _ => eqToHom (Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
  have hterm : IsTerminal (c.pt.obj.obj (Schema.Collage.ty R6_9_pt)) := by
    have hP' : PreservesFiniteProducts (R6_9_schema.ιT ⋙ c.pt.obj) := c.pt.property
    exact hpt.isTerminalObj (R6_9_schema.ιT ⋙ c.pt.obj) _
  have key : ∀ x y : c.pt.obj.obj (Schema.Collage.ty R6_9_pt), x = y := fun x y => by
    have := hterm.hom_ext (TypeCat.ofHom (fun _ : PUnit.{1} => x))
      (TypeCat.ofHom (fun _ : PUnit.{1} => y))
    exact types_congr_hom this PUnit.unit
  -- but the coproduct of two nonempty sets has two distinct elements
  let s : Cocone ((pair R6_9_I R6_9_J ⋙ (IsInstance R6_9_schema).ι) ⋙ ev) :=
    { pt := Bool
      ι :=
        { app := fun j => TypeCat.ofHom (fun _ => decide (j.as = WalkingPair.right))
          naturality := by
            rintro ⟨a⟩ ⟨b⟩ ⟨⟨⟨⟩⟩⟩
            rfl } }
  let T := ev.mapCocone ((IsInstance R6_9_schema).ι.mapCocone c)
  let a : R6_9_alg.obj R6_9_pt := 𝟙 R6_9_pt
  have e1 := types_congr_hom (h2.fac s ⟨WalkingPair.left⟩) a
  have e2 := types_congr_hom (h2.fac s ⟨WalkingPair.right⟩) a
  have e3 : T.ι.app ⟨WalkingPair.left⟩ a = T.ι.app ⟨WalkingPair.right⟩ a := key _ _
  have e4 := congrArg (h2.desc s) e3
  simp [s] at e1 e2
  exact absurd (e1.symm.trans (e4.trans e2)) (by decide)

/-- **Remark 6.9(a).** Colimits in `S-Inst` need not be pointwise: for some schema `S` and
instances `I, J`, the coproduct `I ⊔ J` exists in `S-Inst` but the inclusion `S-Inst → [S̃, Set]`
does not preserve it. -/
theorem remark_6_9a :
    ∃ (𝒯 : Type) (_ : SmallCategory 𝒯) (S : Schema 𝒯) (I J : Instance S),
      HasBinaryCoproduct I J ∧ ¬ PreservesColimit (pair I J) (IsInstance S).ι := by
  exact ⟨_, _, R6_9_schema, R6_9_I, R6_9_J, remark_6_9a_witness⟩

end AlgDB
