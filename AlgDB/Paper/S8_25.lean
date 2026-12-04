import AlgDB.Paper.P8_24
import AlgDB.Paper.L8_7
import AlgDB.Paper.E5_4

/-!
# 8.25: instances in terms of bimodules (S8.25)

Paper, Section 8.25, l.5032-5043 (paraphrased; `ref/paper.txt`). For the unit schema U = ({∗}, κ) of Example 5.4,
H(𝔻ata)(U, S) ≅ S-Inst. Moreover Λ_N is given by bimodule composition: for a bimodule N : S ⇸ T and an
S-instance J, viewed as a (U, S)-bimodule, Λ_N(J) ≅ J ⊙ N (46). Similarly Γ_N(I) ≅ J ▷ N.

Formalised for weak bimodules: an equivalence `Bimod(U, S) ≌ S-Inst` for every `S` (an
isomorphism is not available for weak bimodules, ), whose underlying instance is
`M(∗)` (evaluation at the unique entity), and under which `Λ_N` is bimodule composition
* closure `▷` is not defined in this development (PA.4), so the `▷` clause is not stated.
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

section helpers

variable [HasFiniteProducts 𝒯]

noncomputable def inst_one_unique {S : Schema 𝒯} (J : Instance S) :
    Unique (J.obj.obj (S.ιT.obj (⊤_ 𝒯))) := by
  haveI : PreservesFiniteProducts (S.ιT ⋙ J.obj) := J.property
  haveI : PreservesLimit (Functor.empty.{0} 𝒯) (S.ιT ⋙ J.obj) := inferInstance
  have h : IsTerminal ((S.ιT ⋙ J.obj).obj (⊤_ 𝒯)) :=
    IsTerminal.isTerminalObj (S.ιT ⋙ J.obj) (⊤_ 𝒯) terminalIsTerminal
  exact Types.isTerminalEquivUnique _ h

theorem inst_one_subsingleton {S : Schema 𝒯} (J : Instance S) :
    Subsingleton (J.obj.obj (S.ιT.obj (⊤_ 𝒯))) :=
  haveI := inst_one_unique J; inferInstance


variable {R S : Schema 𝒯}

/-- the unique entity of the unit schema -/
def ustar : (unitSchema 𝒯).E := Discrete.mk PUnit.unit

/-- Evaluate a triple over the unit schema at `∗`. -/
def tripleEval : BimTriple (unitSchema 𝒯) S ⥤ Instance S where
  obj X := X.Mo.obj (op ustar)
  map f := f.φo.app (op ustar)

theorem tripleEval_mr_comm (X Y : BimTriple (unitSchema 𝒯) S)
    (h : X.Mo.obj (op ustar) ⟶ Y.Mo.obj (op ustar)) (t : 𝒯)
    (o : ((unitSchema 𝒯).O.obj (op ustar)).obj t) :
    X.Mr ustar t o ≫ h = (X.α.inv ≫ Y.α.hom).app (op t) ≫ Y.Mr ustar t o := by
  let g : ⊤_ 𝒯 ⟶ t := o
  have eo : ((unitSchema 𝒯).O.obj (op ustar)).map g (𝟙 (⊤_ 𝒯)) = o :=
    Category.id_comp g
  have kX : X.Mr ustar t o = X.Mt.map g.op ≫ X.Mr ustar (⊤_ 𝒯) (𝟙 _) := by
    rw [← eo]; exact X.hT ustar g (𝟙 _)
  have kY : Y.Mr ustar t o = Y.Mt.map g.op ≫ Y.Mr ustar (⊤_ 𝒯) (𝟙 _) := by
    rw [← eo]; exact Y.hT ustar g (𝟙 _)
  have core : X.Mr ustar (⊤_ 𝒯) (𝟙 _) ≫ h =
      (X.α.inv ≫ Y.α.hom).app (op (⊤_ 𝒯)) ≫ Y.Mr ustar (⊤_ 𝒯) (𝟙 _) := by
    haveI := inst_one_subsingleton (S := S) (Y.Mo.obj (op ustar))
    rw [← cancel_epi (X.α.hom.app (op (⊤_ 𝒯)))]
    exact (yHom (Y.Mo.obj (op ustar)) (⊤_ 𝒯)).injective (Subsingleton.elim _ _)
  rw [kX, kY, Category.assoc, core, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (X.α.inv ≫ Y.α.hom).naturality g.op

theorem hom_φt_eq {X Y : BimTriple R S} (f : X ⟶ Y) : f.φt = X.α.inv ≫ Y.α.hom := by
  rw [← f.commα]; simp

instance : (tripleEval (𝒯 := 𝒯) (S := S)).Faithful :=
  ⟨fun {X Y} f g h => by
    refine BimTriple.Hom.ext ?_ ((hom_φt_eq f).trans (hom_φt_eq g).symm)
    exact NatTrans.ext (funext fun e => h)⟩

instance : (tripleEval (𝒯 := 𝒯) (S := S)).Full :=
  ⟨fun {X Y} h => by
    let φo : X.Mo ⟶ Y.Mo :=
      { app := fun e => h
        naturality := fun e e' f => by
          haveI : Subsingleton (unitSchema 𝒯).E := inferInstanceAs (Subsingleton (Discrete PUnit))
          obtain rfl : e' = e := Opposite.unop_injective (Subsingleton.elim _ _)
          haveI : ∀ a b : (unitSchema 𝒯).E, Subsingleton (a ⟶ b) := fun a b =>
            Discrete.instSubsingletonDiscreteHom (α := PUnit.{u + 1}) a b
          have : f = 𝟙 e' := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
          subst this
          rw [X.Mo.map_id, Y.Mo.map_id]
          exact (Category.id_comp h).trans (Category.comp_id h).symm }
    exact ⟨⟨φo, X.α.inv ≫ Y.α.hom, by simp,
      fun e t o => tripleEval_mr_comm X Y h t o⟩, rfl⟩⟩

/-- the pair `(const J, κ ⇒ J_t)` for an instance `J` -/
noncomputable def pairOfInstance (J : Instance S) : StrictPair (unitSchema 𝒯) S where
  Mo := (Functor.const _).obj J
  Mr :=
    { app := fun e =>
        { app := fun t => TypeCat.ofHom fun (o : ⊤_ 𝒯 ⟶ t) =>
            J.obj.map (S.ιT.map o) (inst_one_unique J).default
          naturality := fun t t' g => by
            ext (o : ⊤_ 𝒯 ⟶ t)
            change J.obj.map (S.ιT.map (o ≫ g)) _ = J.obj.map (S.ιT.map g) (J.obj.map (S.ιT.map o) _)
            rw [S.ιT.map_comp, J.obj.map_comp]; rfl }
      naturality := fun e e' f => by
        ext t o
        rfl }

theorem ofB_essSurj (X : BimTriple R S) :
    Nonempty (BimTriple.ofBimodule.obj (BimTriple.toBimodule X) ≅ X) :=
  ⟨{ hom := ⟨𝟙 _, 𝟙 _, Category.comp_id _, fun e t o => by
          first | (simp; rfl) | simp | rfl⟩
     inv := ⟨𝟙 _, 𝟙 _, Category.comp_id _, fun e t o => by
          first | (simp; rfl) | simp | rfl⟩
     hom_inv_id := BimTriple.Hom.ext (Category.id_comp _) (Category.id_comp _)
     inv_hom_id := BimTriple.Hom.ext (Category.id_comp _) (Category.id_comp _) }⟩


end helpers

attribute [local instance] instance_hasColimits

/-- **8.25.** `Bimod(U, S) ≌ S-Inst`, with `M ↦ M(∗)`, and `Λ_N(J) ≅ J ⊙ N`. -/
theorem instance_equiv_bimodule [HasFiniteProducts 𝒯] :
    ∃ e : ∀ S : Schema 𝒯, Bimodule (unitSchema 𝒯) S ≌ Instance S,
      (∀ S : Schema 𝒯, Nonempty ((e S).functor ⋙ (IsInstance S).ι ≅
        Bimodule.forget (unitSchema 𝒯) S ⋙
          (evaluation _ _).obj (op (Schema.Collage.ent ⟨PUnit.unit⟩)) ⋙ (IsInstance S).ι)) ∧
      ∀ (S T : Schema 𝒯) (N : Bimodule S T) (J : Bimodule (unitSchema 𝒯) S),
        Nonempty ((e T).functor.obj (J.comp N) ≅ N.Lambda.obj ((e S).functor.obj J)) := by
  let Φ : ∀ S : Schema 𝒯, Bimodule (unitSchema 𝒯) S ⥤ Instance S :=
    fun S => BimTriple.ofBimodule ⋙ tripleEval
  have hΦ : ∀ S : Schema 𝒯, (Φ S).IsEquivalence := fun S => by
    haveI := ofB_faithful (R := unitSchema 𝒯) (S := S)
    haveI := ofB_full (R := unitSchema 𝒯) (S := S)
    haveI : (Φ S).Faithful := inferInstanceAs (BimTriple.ofBimodule ⋙ tripleEval).Faithful
    haveI : (Φ S).Full := inferInstanceAs (BimTriple.ofBimodule ⋙ tripleEval).Full
    haveI : (Φ S).EssSurj := ⟨fun J => by
      let X := tripleOfPair (pairOfInstance J)
      obtain ⟨i⟩ := ofB_essSurj X
      exact ⟨BimTriple.toBimodule X, ⟨tripleEval.mapIso i⟩⟩⟩
    exact { }
  haveI := hΦ
  exact ⟨fun S => (Φ S).asEquivalence, fun S => ⟨Iso.refl _⟩, fun S T N J => ⟨Iso.refl _⟩⟩

end AlgDB
