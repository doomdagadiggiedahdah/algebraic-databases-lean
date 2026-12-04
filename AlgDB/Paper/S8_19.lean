import AlgDB.Paper.DB_5
import AlgDB.Paper.S6_19a

/-!
# S8.19: decomposing bimodules

Paper, Section 8.19, l.4727-4745 (paraphrased; `ref/paper.txt`). For a bimodule M : R ⇸ S, the profunctor
M̃ : R̃ ⇸ S̃ determines an (R_o, S_o)-simplex with four profunctors: M_ee : R_e ⇸ S_e, M_et : R_e ⇸ Type,
M_te : Type ⇸ S_e and M_tt : Type ⇸ Type. The conditions of Remark 8.4 force M_te to be the initial profunctor
(constant at the empty set), M_tt to be the unit profunctor (the hom functor Typeᵒᵖ × Type → Set), and M_et
to be algebraic.

Concretely (no extensive collages): a bimodule is a functor `M : R̃ᵒᵖ ⥤ S-Inst`; the four pieces are
the restrictions of `M(r)(s)` to entity/type objects on either side.  The values assignment
`M_o : M_e ⊗ S_o ⇒ M_t` is the action of `M(r)` on the attribute arrows `ent s ⟶ ty t` of `S̃`.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯}

namespace Bimodule

/-- `M_ee : R_e ⇸ S_e`, `(r, s) ↦ M(r)(s)`. -/
def Mee (M : Bimodule R S) : R.Eᵒᵖ ⥤ S.E ⥤ Type u := R.ιE.op ⋙ M.M ⋙ restrictE S

/-- `M_et : R_e ⇸ Type`, `(r, t) ↦ M(r)(t)`. -/
def Met (M : Bimodule R S) : R.Eᵒᵖ ⥤ 𝒯 ⥤ Type u := R.ιE.op ⋙ M.M ⋙ restrictT S

/-- `M_te : Type ⇸ S_e`. -/
def Mte (M : Bimodule R S) : 𝒯ᵒᵖ ⥤ S.E ⥤ Type u := R.ιT.op ⋙ M.M ⋙ restrictE S

/-- `M_tt : Type ⇸ Type`. -/
def Mtt (M : Bimodule R S) : 𝒯ᵒᵖ ⥤ 𝒯 ⥤ Type u := R.ιT.op ⋙ M.M ⋙ restrictT S

/-- The values assignment `M_o : M_e ⊗ S_o ⇒ M_t`, curried: for `x ∈ M_e(r, s)` and an
observable `o ∈ S_o(s, t)`, the value `M(r)(o)(x) ∈ M_t(r, t)`. -/
def Mo (M : Bimodule R S) (r : R.E) (s : S.E) (t : 𝒯) (x : ((Mee M).obj (op r)).obj s)
    (o : (S.O.obj (op s)).obj t) : ((Met M).obj (op r)).obj t :=
  (M.M.obj (op (Schema.Collage.ent r))).obj.map (S.attr o) x

/-- **S8.19.** In the decomposition of a bimodule, `M_te` is initial (empty), `M_tt` is the
unit profunctor (the hom functor of `𝒯`), and `M_et` is algebraic. -/
theorem simplex (M : Bimodule R S) :
    (∀ (t : 𝒯) (s : S.E), IsEmpty (((Mte M).obj (op t)).obj s)) ∧
    Nonempty (Mtt M ≅ (coyoneda : 𝒯ᵒᵖ ⥤ 𝒯 ⥤ Type u)) ∧
    (∀ r : R.E, PreservesFiniteProducts ((Met M).obj (op r))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t s
    have e : ((IsInstance S).ι.obj (M.M.obj (R.ιT.op.obj (op t)))).obj (Schema.Collage.ent s) ≃
        (Schema.Collage.ty t ⟶ Schema.Collage.ent s) :=
      (((IsInstance S).ι.mapIso (M.α.app (op t))).app (Schema.Collage.ent s)).toEquiv
    exact ⟨fun x => PEmpty.elim (e x)⟩
  · exact ⟨Functor.isoWhiskerRight M.α (restrictT S) ≪≫ Iso.refl _⟩
  · intro r
    exact (M.M.obj (op (Schema.Collage.ent r))).property

end Bimodule

end AlgDB
