import AlgDB.Paper.R8_32

/-!
# Remark 8.32, paper-exact "not strong" (sibling of `R8_32_not_strong`, ruling R6)

Paper l.5363-5380 (Remark 8.32) with Remark 6.9: the lax functor of 8.32 is in general not strong.
The witness typeside is the two-element lattice `𝒯₂ = {⊥ < ⊤}` (as `ULift Bool`), which has finite
products (it is a finite lattice). Its finite-product-preserving functors `F` have `F ⊤ = PUnit`
and `F ⊥` a subsingleton. The single entity `c` has observables `O(c) = 𝒯₂(⊤, -)`, which is empty at
`⊥`. The bimodule `B` is terminal on the entity and `y` on types. The coend at `(c, ⊥)` has two
classes (through the entity and through the type `⊥`), while `(B ⊙ B)~(c, ⊥)` is a subsingleton.
-/

universe u

namespace AlgDB

open CategoryTheory CategoryTheory.Limits Opposite Double Double.ProfDouble

/-! ### The typeside `𝒯₂ = {⊥ < ⊤}` -/

/-- The two-element typeside (a finite lattice, so it has finite products). -/
abbrev E8P_Ty : Type u := ULift.{u} Bool

instance E8P_hasFiniteProducts : HasFiniteProducts E8P_Ty.{u} :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- The bottom object `⊥`. -/
abbrev E8P_bot : E8P_Ty.{u} := ULift.up false

/-- The top object `⊤`. -/
abbrev E8P_top : E8P_Ty.{u} := ULift.up true

/-- The single-entity schema: `O(c) = 𝒯₂(⊤, -)`, which is empty at `⊥`. -/
noncomputable def E8P_S : Schema E8P_Ty.{u} where
  E := Discrete PUnit.{u + 1}
  O := (Functor.const _).obj (coyoneda.obj (op E8P_top.{u}))
  alg := fun _ => (inferInstance : PreservesFiniteProducts (coyoneda.obj (op E8P_top.{u})))

/-- `𝒯₂(⊥, -)` is the constant `PUnit` functor. -/
noncomputable def E8P_punitIso :
    coyoneda.obj (op E8P_bot.{u}) ≅ (Functor.const E8P_Ty.{u}).obj PUnit.{u + 1} :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => homOfLE bot_le
      left_inv := fun _ => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (E8P_bot ⟶ _))) _ _
      right_inv := fun _ => rfl }) (fun _ => rfl)

theorem E8P_punit_alg : PreservesFiniteProducts ((Functor.const E8P_Ty.{u}).obj PUnit.{u + 1}) :=
  preservesFiniteProducts_of_iso E8P_punitIso

/-- The terminal `E8P_S`-instance. -/
noncomputable def E8P_term : Instance E8P_S.{u} :=
  ⟨(Functor.const E8P_S.{u}.Collage).obj PUnit.{u + 1}, E8P_punit_alg⟩

/-- Every morphism into the terminal instance is unique. -/
instance E8P_term_subsingleton (X : Instance E8P_S.{u}) : Subsingleton (X ⟶ E8P_term) :=
  ⟨fun f g => by
    apply ObjectProperty.hom_ext
    ext c x
    exact PUnit.ext _ _⟩

/-- The unique map `X ⟶ term`. -/
noncomputable def E8P_toTerm (X : Instance E8P_S.{u}) : X ⟶ E8P_term :=
  ObjectProperty.homMk { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }

/-- The objects of the bimodule `B`: terminal on the entity, `y` on types. -/
noncomputable def E8P_objU : (E8P_S.{u}).Collage → Instance E8P_S.{u}
  | .ent _ => E8P_term
  | .ty t => (yInst E8P_S.{u}).obj (op (.ty t))

/-- The action of a collage morphism `A ⟶ B` on the objects of `B`, as a map `objU B ⟶ objU A`. -/
noncomputable def E8P_Bmap : ∀ (A B : (E8P_S.{u}).Collage), (A ⟶ B) → (E8P_objU B ⟶ E8P_objU A)
  | .ent _, .ent _, _ => 𝟙 _
  | .ent _, .ty _, _ => E8P_toTerm _
  | .ty _, .ent _, g => (show PEmpty from g).elim
  | .ty _, .ty _, g => (yInst E8P_S.{u}).map g.op

theorem E8P_Bmap_id : ∀ X : (E8P_S.{u}).Collage, E8P_Bmap X X (𝟙 X) = 𝟙 _
  | .ent _ => rfl
  | .ty _ => (yInst E8P_S.{u}).map_id _

theorem E8P_Bmap_comp (P Q R : (E8P_S.{u}).Collage) (p : P ⟶ Q) (q : Q ⟶ R) :
    E8P_Bmap P R (p ≫ q) = E8P_Bmap Q R q ≫ E8P_Bmap P Q p := by
  cases P with
  | ent a => exact @Subsingleton.elim _ (E8P_term_subsingleton _) _ _
  | ty s =>
    cases Q with
    | ent b => exact (show PEmpty from p).elim
    | ty t =>
      cases R with
      | ent c => exact (show PEmpty from q).elim
      | ty r =>
        show (yInst E8P_S.{u}).map (p ≫ q).op = (yInst E8P_S.{u}).map q.op ≫ (yInst E8P_S.{u}).map p.op
        rw [op_comp, Functor.map_comp]

/-- The bimodule's underlying functor: terminal on the entity, `y` on types. -/
noncomputable def E8P_Bfun : (E8P_S.{u}).Collageᵒᵖ ⥤ Instance E8P_S.{u} where
  obj X := E8P_objU X.unop
  map {X Y} f := E8P_Bmap _ _ f.unop
  map_id X := E8P_Bmap_id X.unop
  map_comp {X Y Z} f g := E8P_Bmap_comp _ _ _ g.unop f.unop

/-- The bimodule `B : S ⇸ S` (terminal on the entity, `y` on types). -/
noncomputable def E8P_B : Bimodule E8P_S.{u} E8P_S.{u} where
  M := E8P_Bfun
  α := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- A functor out of `𝒯₂` preserving finite products has subsingleton values. -/
theorem E8P_sub (F : E8P_Ty.{u} ⥤ Type u) [PreservesFiniteProducts F] (x : E8P_Ty.{u}) :
    Subsingleton (F.obj x) := by
  have hl : Limits.IsLimit (Limits.BinaryFan.mk (𝟙 x) (𝟙 x)) :=
    Limits.BinaryFan.isLimitMk (fun s => s.fst) (fun s => by simp)
      (fun s => Subsingleton.elim _ _) (fun s m _ _ => Subsingleton.elim _ _)
  have hF := Limits.isLimitOfPreserves F hl
  refine ⟨fun p q => ?_⟩
  let s : Limits.Cone (Limits.pair x x ⋙ F) :=
    { pt := PUnit.{u + 1}
      π := Discrete.natTrans (fun j => match j with
        | ⟨Limits.WalkingPair.left⟩ => TypeCat.ofHom (fun _ => p)
        | ⟨Limits.WalkingPair.right⟩ => TypeCat.ofHom (fun _ => q)) }
  have h1 := ConcreteCategory.congr_hom (hF.fac s ⟨Limits.WalkingPair.left⟩) PUnit.unit
  have h2 := ConcreteCategory.congr_hom (hF.fac s ⟨Limits.WalkingPair.right⟩) PUnit.unit
  simp at h1 h2
  exact h1.symm.trans h2

/-- The entity/type indicator on the collage. -/
def E8P_isEnt : (E8P_S.{u}).Collage → Bool
  | .ent _ => true
  | .ty _ => false

/-- No morphism `⊤ ⟶ ⊥` in the two-element lattice. -/
theorem E8P_noTopBot : IsEmpty (E8P_top.{u} ⟶ E8P_bot.{u}) :=
  ⟨fun h => absurd (leOfHom h) (by first | decide | simp)⟩

/-- The separating function on the coend at `(c, ⊥)`: it records the sort of the middle variable. -/
noncomputable def E8P_sep :
    ((Paper.tensor (E8_32_mapH E8P_B.{u}) (E8_32_mapH E8P_B.{u})).obj (op (.ent ⟨PUnit.unit⟩ : (E8P_S.{u}).Collage))).obj (.ty E8P_bot.{u}) → Bool :=
  Quot.lift (fun x => E8P_isEnt x.1.unop) (by
    rintro ⟨j, x⟩ ⟨j', x'⟩ ⟨g, y⟩
    dsimp only [E8P_isEnt]
    rcases j with ⟨a⟩
    rcases j' with ⟨b⟩
    cases a <;> cases b
    · rfl
    · exact (show PEmpty from g.unop).elim
    · rename_i t c
      rcases t with ⟨_ | _⟩
      · exact (E8P_noTopBot.false (g.unop : E8P_top.{u} ⟶ E8P_bot.{u})).elim
      · exact (E8P_noTopBot.false (y.2 : E8P_top.{u} ⟶ E8P_bot.{u})).elim
    · rfl)

theorem E8P_notIso : ¬ IsIso (E8_32_compH (E8P_B.{u}) E8P_B.{u}) := by
  intro hI
  let c : (E8P_S.{u}).Collage := .ent ⟨PUnit.unit⟩
  let a : (E8P_S.{u}).Collage := .ty E8P_bot.{u}
  have h2 : IsIso (((E8_32_compH (E8P_B.{u}) E8P_B.{u}).app (op c)).app a) := inferInstance
  have hb := (isIso_iff_bijective _).1 h2
  let x1 := tmk (E8_32_mapH (E8P_B.{u})) (E8_32_mapH E8P_B.{u}) c a c PUnit.unit PUnit.unit
  let x2 := tmk (E8_32_mapH (E8P_B.{u})) (E8_32_mapH E8P_B.{u}) c a a PUnit.unit (𝟙 a)
  have hsub : Subsingleton (((E8_32_mapH ((E8P_B.{u}).comp E8P_B.{u})).obj (op c)).obj a) := by
    have hp : PreservesFiniteProducts
        ((E8P_S.{u}).ιT ⋙ (((E8P_B.{u}).comp E8P_B.{u}).M.obj (op c)).obj) :=
      (((E8P_B.{u}).comp E8P_B.{u}).M.obj (op c)).property
    exact @E8P_sub _ hp E8P_bot
  have he : x1 = x2 := hb.1 (a₁ := x1) (a₂ := x2) (Subsingleton.elim _ _)
  have := congrArg E8P_sep he
  exact absurd this (by decide)

/-- **Remark 8.32, part 2 (only lax), paper-exact "not strong".** -/
theorem R8_32_not_strong_paper :
    ∃ (𝒯 : Type u) (_ : SmallCategory 𝒯) (_ : HasFiniteProducts 𝒯) (R S T : Schema 𝒯)
      (M : Bimodule R S) (N : Bimodule S T), ¬ IsIso (E8_32_compH M N) :=
  ⟨E8P_Ty.{u}, inferInstance, E8P_hasFiniteProducts, E8P_S.{u}, E8P_S.{u}, E8P_S.{u},
    E8P_B.{u}, E8P_B.{u}, E8P_notIso⟩

end AlgDB
