import AlgDB.Defs.Instance
import AlgDB.FunctorialSemantics.Equivalence
import Mathlib.CategoryTheory.Monoidal.Types.Basic


/-!
# Proposition 6.6: `S-Inst` is a category of algebras for an algebraic theory

`ref/paper.txt` lines 2992-2993:

Proposition 6.6: S-Inst is equivalent to the algebras of some algebraic theory.

Proof idea (paper): view the collage `Ŝ` as a finite-product sketch, with the finite products of
the type theory `𝒯` as its product cones. Its models are the instances of `S`, and models of
such a sketch are the algebras of the theory it generates (Adamek-Rosicky, [5, 4.3]).

Encoding choices.
* Schema `S : Schema 𝒯` over a small typeside `𝒯` with finite products (the paper's `𝒯` is an
  algebraic theory; `Schema` itself does not need `HasFiniteProducts`, we assume it as the paper does).
* The category of algebras is `AlgDB.Alg T` (Def 3.3: finite-product-preserving functors
  `T ⥤ Type u`, full subcategory), equivalence is `≌`, and an algebraic theory is an
  existential over `T`.  Universe: `T : Type u` so that `Alg T` lives where `Instance S` does.
* Non-vacuity: `Alg T` for `T` with finite products is the real category of models; the claim is
  genuinely informative since `T` must be found (it is not `𝒯`: it adds the entity sorts).
  The equivalence is between `Instance S` (functors `Ŝ ⥤ Type u` with `ιT ⋙ I` finite-product
  preserving) and `Alg T`, not an identity trick.
* `prop_6_6` uses any small category with finite products as an algebraic theory.  The paper's Def 3.1
  is a strict cartesian monoidal category free on base sorts; `prop_6_6_paper` states that literal
  form via the repo's presented theories `Cxt_Σ/E` (`Syntax.CxtE`), Def 4.18, which are the
  paper's free-on-sorts theories (objects = contexts = lists of sorts, i.e. free monoid on sorts).
-/


universe u

namespace AlgDB.Paper.P6_6

noncomputable section

open CategoryTheory Limits AlgDB

/-! Proof: the sketch signature `P6_6Sg S` has the objects of the collage as sorts, the collage
morphisms as unary operations, binary tupling into the chosen products of `𝒯` and the unit into
the chosen terminal object; its equations are functoriality and the product laws.  Its models in
`Type u` are exactly the `S`-instances (`P6_6equiv`); `modelEquivalence` then gives
`Alg (CxtE E)`. -/

/-- Binary fans in `Type`: limit iff the pairing map is bijective. -/
theorem P6_6_binFan_isLimit_iff {P A B : Type u} (f : P ⟶ A) (g : P ⟶ B) :
    Nonempty (IsLimit (BinaryFan.mk f g)) ↔ Function.Bijective (fun p : P => (f p, g p)) := by
  constructor
  · rintro ⟨hl⟩
    constructor
    · intro p q h
      have h1 : f p = f q := congrArg Prod.fst h
      have h2 : g p = g q := congrArg Prod.snd h
      have := hl.hom_ext (f := TypeCat.ofHom fun _ : PUnit => p) (f' := TypeCat.ofHom fun _ : PUnit => q)
        (by rintro ⟨_ | _⟩
            · exact ConcreteCategory.hom_ext _ _ fun _ => h1  
            · exact ConcreteCategory.hom_ext _ _ fun _ => h2)
      exact ConcreteCategory.congr_hom this PUnit.unit
    · rintro ⟨a, b⟩
      refine ⟨hl.lift (BinaryFan.mk (P := PUnit) (TypeCat.ofHom fun _ => a) (TypeCat.ofHom fun _ => b)) PUnit.unit, ?_⟩
      have h1 := hl.fac (BinaryFan.mk (P := PUnit) (TypeCat.ofHom fun _ => a) (TypeCat.ofHom fun _ => b)) ⟨.left⟩
      have h2 := hl.fac (BinaryFan.mk (P := PUnit) (TypeCat.ofHom fun _ => a) (TypeCat.ofHom fun _ => b)) ⟨.right⟩
      have h1' := ConcreteCategory.congr_hom h1 PUnit.unit
      have h2' := ConcreteCategory.congr_hom h2 PUnit.unit
      exact Prod.ext (by simpa using h1') (by simpa using h2')
  · intro h
    refine ⟨BinaryFan.IsLimit.mk _ (fun {T} a b => TypeCat.ofHom fun x =>
        (Equiv.ofBijective _ h).symm (a x, b x)) ?_ ?_ ?_⟩
    · intro T a b
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      have := (Equiv.ofBijective _ h).apply_symm_apply (a x, b x)
      exact congrArg Prod.fst this
    · intro T a b
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      have := (Equiv.ofBijective _ h).apply_symm_apply (a x, b x)
      exact congrArg Prod.snd this
    · intro T a b m h1 h2
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      refine ((Equiv.ofBijective _ h).eq_symm_apply).2 ?_
      exact Prod.ext (by simpa using ConcreteCategory.congr_hom h1 x)
        (by simpa using ConcreteCategory.congr_hom h2 x)

variable {𝒯 : Type u} [SmallCategory 𝒯] [HasFiniteProducts 𝒯]

theorem P6_6_preserves_iff (G : 𝒯 ⥤ Type u) :
    PreservesFiniteProducts G ↔
      ((∀ a b : 𝒯, Function.Bijective
          (fun z : G.obj (a ⨯ b) => (G.map prod.fst z, G.map prod.snd z))) ∧
        Nonempty (Unique (G.obj (⊤_ 𝒯)))) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, ⟨?_⟩⟩
    · exact (P6_6_binFan_isLimit_iff _ _).1 ⟨isLimitOfHasBinaryProductOfPreservesLimit G a b⟩
    · exact (Types.isTerminalEquivUnique _) (IsTerminal.isTerminalObj G _ terminalIsTerminal)
  · rintro ⟨hb, ⟨hu⟩⟩
    have h1 : PreservesLimitsOfShape (Discrete WalkingPair) G := by
      refine ⟨fun {K} => ?_⟩
      have : PreservesLimit (pair (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)) G := by
        refine preservesLimit_of_preserves_limit_cone (prodIsProd _ _) ?_
        refine (isLimitMapConeBinaryFanEquiv _ _ _).symm ?_
        exact ((P6_6_binFan_isLimit_iff _ _).2 (hb _ _)).some
      exact preservesLimit_of_iso_diagram G (diagramIsoPair K).symm
    have h2 : PreservesLimit (Functor.empty.{0} 𝒯) G := by
      refine preservesLimit_of_preserves_limit_cone terminalIsTerminal ?_
      exact (isLimitMapConeEmptyConeEquiv G _).symm ((Types.isTerminalEquivUnique _).symm hu)
    have := preservesLimitsOfShape_pempty_of_preservesTerminal G
    exact PreservesFiniteProducts.of_preserves_binary_and_terminal G

open AlgDB.Syntax AlgDB.FunctorialSemantics

/-- Function symbols of the sketch signature of a schema `S`. -/
inductive P6_6Sym (S : Schema 𝒯) : Type u
  | mor {X Y : S.Collage} (f : X ⟶ Y) : P6_6Sym S
  | pair (a b : 𝒯) : P6_6Sym S
  | unit : P6_6Sym S

/-- The sketch signature: sorts are objects of the collage, operations are collage morphisms,
binary tupling into the chosen products of `𝒯`, and the unit into the chosen terminal. -/
def P6_6Sg (S : Schema 𝒯) : Signature.{u} where
  Srt := S.Collage
  Sym := P6_6Sym S
  dom
    | .mor (X := X) _ => [X]
    | .pair a b => [.ty a, .ty b]
    | .unit => []
  cod
    | .mor (Y := Y) _ => Y
    | .pair a b => .ty (a ⨯ b)
    | .unit => .ty (⊤_ 𝒯)

section Terms
variable {S : Schema 𝒯} {Γ : Ctx (P6_6Sg S)}

def P6_6app1 {X Y : S.Collage} (f : X ⟶ Y) (t : Term (P6_6Sg S) Γ X) : Term (P6_6Sg S) Γ Y :=
  Term.app (S := P6_6Sg S) (.mor f) (fun _ x => match x with
    | .zero => t
    | .succ y => nomatch y)

def P6_6app2 (a b : 𝒯) (t₁ : Term (P6_6Sg S) Γ (.ty a)) (t₂ : Term (P6_6Sg S) Γ (.ty b)) :
    Term (P6_6Sg S) Γ (.ty (a ⨯ b)) :=
  Term.app (S := P6_6Sg S) (.pair a b) (fun _ x => match x with
    | .zero => t₁
    | .succ .zero => t₂
    | .succ (.succ y) => nomatch y)

def P6_6app0 : Term (P6_6Sg S) Γ (.ty (⊤_ 𝒯)) :=
  Term.app (S := P6_6Sg S) .unit (fun _ x => nomatch x)

end Terms

variable (S : Schema 𝒯)

/-- first projection of the chosen product, as a collage morphism -/
def P6_6pr1 (a b : 𝒯) : (Schema.Collage.ty (a ⨯ b) : S.Collage) ⟶ .ty a :=
  S.ιT.map (prod.fst : a ⨯ b ⟶ a)
def P6_6pr2 (a b : 𝒯) : (Schema.Collage.ty (a ⨯ b) : S.Collage) ⟶ .ty b :=
  S.ιT.map (prod.snd : a ⨯ b ⟶ b)

def P6_6eqId (X : S.Collage) : Equation (P6_6Sg S) :=
  ⟨[X], X, P6_6app1 (𝟙 X) (.var .zero), .var .zero⟩

def P6_6eqComp {X Y Z : S.Collage} (f : X ⟶ Y) (g : Y ⟶ Z) : Equation (P6_6Sg S) :=
  ⟨[X], Z, P6_6app1 g (P6_6app1 f (.var .zero)), P6_6app1 (f ≫ g) (.var .zero)⟩

def P6_6eqFst (a b : 𝒯) : Equation (P6_6Sg S) :=
  ⟨[.ty a, .ty b], .ty a,
    P6_6app1 (P6_6pr1 S a b) (P6_6app2 a b (.var .zero) (.var (.succ .zero))), .var .zero⟩

def P6_6eqSnd (a b : 𝒯) : Equation (P6_6Sg S) :=
  ⟨[.ty a, .ty b], .ty b,
    P6_6app1 (P6_6pr2 S a b) (P6_6app2 a b (.var .zero) (.var (.succ .zero))), .var (.succ .zero)⟩

def P6_6eqEta (a b : 𝒯) : Equation (P6_6Sg S) :=
  ⟨[.ty (a ⨯ b)], .ty (a ⨯ b),
    P6_6app2 a b (P6_6app1 (P6_6pr1 S a b) (.var .zero)) (P6_6app1 (P6_6pr2 S a b) (.var .zero)),
    .var .zero⟩

def P6_6eqUnit : Equation (P6_6Sg S) :=
  ⟨[.ty (⊤_ 𝒯)], .ty (⊤_ 𝒯), .var .zero, P6_6app0⟩

/-- The equations of the sketch theory. -/
inductive P6_6Eqs : Equation (P6_6Sg S) → Prop
  | id (X : S.Collage) : P6_6Eqs (P6_6eqId S X)
  | comp {X Y Z : S.Collage} (f : X ⟶ Y) (g : Y ⟶ Z) : P6_6Eqs (P6_6eqComp S f g)
  | fst (a b : 𝒯) : P6_6Eqs (P6_6eqFst S a b)
  | snd (a b : 𝒯) : P6_6Eqs (P6_6eqSnd S a b)
  | eta (a b : 𝒯) : P6_6Eqs (P6_6eqEta S a b)
  | unit : P6_6Eqs (P6_6eqUnit S)

/-- The set of equations as a `Set`. -/
def P6_6E : Set (Equation (P6_6Sg S)) := {e | P6_6Eqs S e}

section Elem
variable {S}
variable (M : (P6_6Sg S).Structure (Type u))

def P6_6mop1 {X Y : S.Collage} (f : X ⟶ Y) (a : M.sort X) : M.sort Y :=
  M.op (.mor f) (a, PUnit.unit)

def P6_6mop2 (a b : 𝒯) (x : M.sort (.ty a)) (y : M.sort (.ty b)) : M.sort (.ty (a ⨯ b)) :=
  M.op (.pair a b) (x, y, PUnit.unit)

def P6_6mop0 : M.sort (.ty (⊤_ 𝒯)) := M.op .unit PUnit.unit

end Elem

section Facts
variable {S} (M : (P6_6Sg S).Structure (Type u)) (hM : Signature.Structure.IsModel (P6_6E S) M)
include hM

theorem P6_6fact_id (X : S.Collage) (a : M.sort X) : P6_6mop1 M (𝟙 X) a = a := by
  have := ConcreteCategory.congr_hom (hM _ (P6_6Eqs.id (S := S) X))
    ((a, PUnit.unit) : ctxObj M.sort [X])
  exact this

theorem P6_6fact_comp {X Y Z : S.Collage} (f : X ⟶ Y) (g : Y ⟶ Z) (a : M.sort X) :
    P6_6mop1 M g (P6_6mop1 M f a) = P6_6mop1 M (f ≫ g) a := by
  have := ConcreteCategory.congr_hom (hM _ (P6_6Eqs.comp (S := S) f g))
    ((a, PUnit.unit) : ctxObj M.sort [X])
  exact this

theorem P6_6fact_fst (a b : 𝒯) (x : M.sort (.ty a)) (y : M.sort (.ty b)) :
    P6_6mop1 M (P6_6pr1 S a b) (P6_6mop2 M a b x y) = x := by
  have := ConcreteCategory.congr_hom (hM _ (P6_6Eqs.fst (S := S) a b))
    ((x, y, PUnit.unit) : ctxObj M.sort [.ty a, .ty b])
  exact this

theorem P6_6fact_snd (a b : 𝒯) (x : M.sort (.ty a)) (y : M.sort (.ty b)) :
    P6_6mop1 M (P6_6pr2 S a b) (P6_6mop2 M a b x y) = y := by
  have := ConcreteCategory.congr_hom (hM _ (P6_6Eqs.snd (S := S) a b))
    ((x, y, PUnit.unit) : ctxObj M.sort [.ty a, .ty b])
  exact this

theorem P6_6fact_eta (a b : 𝒯) (z : M.sort (.ty (a ⨯ b))) :
    P6_6mop2 M a b (P6_6mop1 M (P6_6pr1 S a b) z) (P6_6mop1 M (P6_6pr2 S a b) z) = z := by
  have := ConcreteCategory.congr_hom (hM _ (P6_6Eqs.eta (S := S) a b))
    ((z, PUnit.unit) : ctxObj M.sort [.ty (a ⨯ b)])
  exact this

theorem P6_6fact_unit (u : M.sort (.ty (⊤_ 𝒯))) : u = P6_6mop0 M := by
  have := ConcreteCategory.congr_hom (hM _ (P6_6Eqs.unit (S := S)))
    ((u, PUnit.unit) : ctxObj M.sort [.ty (⊤_ 𝒯)])
  exact this

end Facts

section Back
variable {S}

section Pair
variable (I : S.Collage ⥤ Type u) (hI : PreservesFiniteProducts (S.ιT ⋙ I))
include hI

theorem P6_6bij (a b : 𝒯) : Function.Bijective
    (fun z : I.obj (.ty (a ⨯ b)) => (I.map (P6_6pr1 S a b) z, I.map (P6_6pr2 S a b) z)) :=
  ((P6_6_preserves_iff (S.ιT ⋙ I)).1 hI).1 a b

omit hI in
/-- the inverse of the pairing comparison map -/
def P6_6pairI (hb : ∀ a b : 𝒯, Function.Bijective
    (fun z : I.obj (.ty (a ⨯ b)) => (I.map (P6_6pr1 S a b) z, I.map (P6_6pr2 S a b) z)))
    (a b : 𝒯) (p : I.obj (.ty a) × I.obj (.ty b)) : I.obj (.ty (a ⨯ b)) :=
  (Equiv.ofBijective _ (hb a b)).symm p

end Pair

section Str
variable (I : S.Collage ⥤ Type u)
  (hb : ∀ a b : 𝒯, Function.Bijective
    (fun z : I.obj (.ty (a ⨯ b)) => (I.map (P6_6pr1 S a b) z, I.map (P6_6pr2 S a b) z)))
  (hu : Unique (I.obj (.ty (⊤_ 𝒯))))

theorem P6_6pairI_fst (a b : 𝒯) (p : I.obj (.ty a) × I.obj (.ty b)) :
    I.map (P6_6pr1 S a b) (P6_6pairI I hb a b p) = p.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ (hb a b)).apply_symm_apply p)

theorem P6_6pairI_snd (a b : 𝒯) (p : I.obj (.ty a) × I.obj (.ty b)) :
    I.map (P6_6pr2 S a b) (P6_6pairI I hb a b p) = p.2 :=
  congrArg Prod.snd ((Equiv.ofBijective _ (hb a b)).apply_symm_apply p)

theorem P6_6pairI_eta (a b : 𝒯) (z : I.obj (.ty (a ⨯ b))) :
    P6_6pairI I hb a b (I.map (P6_6pr1 S a b) z, I.map (P6_6pr2 S a b) z) = z :=
  (Equiv.ofBijective _ (hb a b)).symm_apply_apply z

/-- The structure on the sorts `I.obj` of a functor with product-preservation data. -/
def P6_6strOf : (P6_6Sg S).Structure (Type u) where
  sort := I.obj
  op f := match f with
    | .mor g => TypeCat.ofHom fun (p : I.obj _ × PUnit) => I.map g p.1
    | .pair a b => TypeCat.ofHom fun (p : I.obj _ × I.obj _ × PUnit) =>
        P6_6pairI I hb a b (p.1, p.2.1)
    | .unit => TypeCat.ofHom fun _ => hu.default

theorem P6_6strOf_isModel : Signature.Structure.IsModel (P6_6E S) (P6_6strOf I hb hu) := by
  intro e he
  change P6_6Eqs S e at he
  cases he with
  | id X =>
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨a, ⟨⟩⟩ := p
    show I.map (𝟙 X) a = a
    rw [I.map_id]; rfl
  | comp f g =>
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨a, ⟨⟩⟩ := p
    show I.map g (I.map f a) = I.map (f ≫ g) a
    rw [I.map_comp]; rfl
  | fst a b =>
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨x, y, ⟨⟩⟩ := p
    exact P6_6pairI_fst I hb a b (x, y)
  | snd a b =>
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨x, y, ⟨⟩⟩ := p
    exact P6_6pairI_snd I hb a b (x, y)
  | eta a b =>
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨z, ⟨⟩⟩ := p
    exact P6_6pairI_eta I hb a b z
  | unit =>
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨u, ⟨⟩⟩ := p
    exact hu.uniq u

end Str

/-- Data from an instance. -/
theorem P6_6inst_data (J : Instance S) :
    (∀ a b : 𝒯, Function.Bijective
      (fun z : J.obj.obj (.ty (a ⨯ b)) =>
        (J.obj.map (P6_6pr1 S a b) z, J.obj.map (P6_6pr2 S a b) z))) ∧
      Nonempty (Unique (J.obj.obj (.ty (⊤_ 𝒯)))) :=
  (P6_6_preserves_iff (S.ιT ⋙ J.obj)).1 J.property

section Functor
variable {J K : Instance S}

theorem P6_6pairI_nat (α : J ⟶ K) (a b : 𝒯) (p : J.obj.obj (.ty a) × J.obj.obj (.ty b)) :
    α.hom.app _ (P6_6pairI J.obj (P6_6inst_data J).1 a b p) =
      P6_6pairI K.obj (P6_6inst_data K).1 a b (α.hom.app _ p.1, α.hom.app _ p.2) := by
  refine ((Equiv.ofBijective _ ((P6_6inst_data K).1 a b)).eq_symm_apply).2 ?_
  refine Prod.ext ?_ ?_
  · exact (ConcreteCategory.congr_hom (α.hom.naturality (P6_6pr1 S a b)) _).symm.trans
      (congrArg _ (P6_6pairI_fst J.obj (P6_6inst_data J).1 a b p))
  · exact (ConcreteCategory.congr_hom (α.hom.naturality (P6_6pr2 S a b)) _).symm.trans
      (congrArg _ (P6_6pairI_snd J.obj (P6_6inst_data J).1 a b p))

abbrev P6_6hu (J : Instance S) : Unique (J.obj.obj (.ty (⊤_ 𝒯))) :=
  Classical.choice (P6_6inst_data J).2

/-- The model of the sketch theory attached to an instance. -/
def P6_6strJ (J : Instance S) : (P6_6Sg S).Structure (Type u) :=
  P6_6strOf J.obj (P6_6inst_data J).1 (P6_6hu J)

theorem P6_6strJ_comm {J K : Instance S} (α : J ⟶ K) (f : (P6_6Sg S).Sym) :
    (P6_6strJ J).op f ≫ α.hom.app ((P6_6Sg S).cod f) =
      ctxMap (A := (P6_6strJ J).sort) (B := (P6_6strJ K).sort)
        (fun s => α.hom.app s) ((P6_6Sg S).dom f) ≫ (P6_6strJ K).op f := by
  cases f with
  | mor g =>
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨a, ⟨⟩⟩ := p
    exact ConcreteCategory.congr_hom (α.hom.naturality g) a
  | pair a b =>
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨x, y, ⟨⟩⟩ := p
    exact P6_6pairI_nat α a b (x, y)
  | unit =>
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact (P6_6hu K).uniq _ |>.trans ((P6_6hu K).uniq _).symm

/-- The comparison functor `Instance S ⥤ Model`. -/
def P6_6F : Instance S ⥤ Signature.Model (Type u) (P6_6E S) where
  obj J := ⟨P6_6strJ J, P6_6strOf_isModel J.obj (P6_6inst_data J).1 (P6_6hu J)⟩
  map {J K} α := ObjectProperty.homMk (⟨fun s => α.hom.app s, P6_6strJ_comm α⟩ :
    P6_6strJ J ⟶ P6_6strJ K)
  map_id J := by
    refine ObjectProperty.hom_ext _ (Signature.Structure.hom_ext fun s => ?_)
    rfl
  map_comp α β := by
    refine ObjectProperty.hom_ext _ (Signature.Structure.hom_ext fun s => ?_)
    rfl

instance P6_6F_faithful : (P6_6F (S := S)).Faithful where
  map_injective {J K} α β h := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun s => ?_))
    exact congrArg (fun γ => Signature.Structure.Hom.app γ.hom s) h

instance P6_6F_full : (P6_6F (S := S)).Full where
  map_surjective {J K} h := by
    refine ⟨ObjectProperty.homMk
      ({ app := fun X => h.hom.app X
         naturality := fun X Y g => ?_ } : J.obj ⟶ K.obj), ?_⟩
    · exact ConcreteCategory.hom_ext _ _ fun a =>
        ConcreteCategory.congr_hom (h.hom.comm (.mor g))
          ((a, PUnit.unit.{u+1}) : J.obj.obj X × PUnit.{u+1})
    · refine ObjectProperty.hom_ext _ (Signature.Structure.hom_ext fun s => ?_)
      rfl

section EssSurj
variable (N : Signature.Model (Type u) (P6_6E S))

/-- The functor on the collage underlying a model. -/
def P6_6inv : S.Collage ⥤ Type u where
  obj := N.obj.sort
  map f := TypeCat.ofHom (P6_6mop1 N.obj f)
  map_id X := ConcreteCategory.hom_ext _ _ fun a => P6_6fact_id N.obj N.property X a
  map_comp f g :=
    ConcreteCategory.hom_ext _ _ fun a => (P6_6fact_comp N.obj N.property f g a).symm

theorem P6_6inv_prop : PreservesFiniteProducts (S.ιT ⋙ P6_6inv N) := by
  refine (P6_6_preserves_iff _).2 ⟨fun a b => ⟨?_, ?_⟩, ⟨⟨⟨P6_6mop0 N.obj⟩, fun u => ?_⟩⟩⟩
  · intro z z' h
    have h1 : P6_6mop1 N.obj (P6_6pr1 S a b) z = P6_6mop1 N.obj (P6_6pr1 S a b) z' :=
      congrArg Prod.fst h
    have h2 : P6_6mop1 N.obj (P6_6pr2 S a b) z = P6_6mop1 N.obj (P6_6pr2 S a b) z' :=
      congrArg Prod.snd h
    rw [← P6_6fact_eta N.obj N.property a b z, ← P6_6fact_eta N.obj N.property a b z', h1, h2]
  · rintro ⟨x, y⟩
    exact ⟨P6_6mop2 N.obj a b x y, Prod.ext (P6_6fact_fst N.obj N.property a b x y)
      (P6_6fact_snd N.obj N.property a b x y)⟩
  · exact P6_6fact_unit N.obj N.property u

def P6_6invI : Instance S := ⟨P6_6inv N, P6_6inv_prop N⟩

def P6_6iso : P6_6F.obj (P6_6invI N) ≅ N :=
  ObjectProperty.isoMk _ (structureIsoMk (fun s => Iso.refl _) (fun f => by
    cases f with
    | mor g => exact ConcreteCategory.hom_ext _ _ fun p => by obtain ⟨a, ⟨⟩⟩ := p; rfl
    | pair a b =>
      refine ConcreteCategory.hom_ext _ _ fun p => ?_
      obtain ⟨x, y, ⟨⟩⟩ := p
      refine ((Equiv.ofBijective _ ((P6_6inst_data (P6_6invI N)).1 a b)).symm_apply_eq).2 ?_
      exact Prod.ext (P6_6fact_fst N.obj N.property a b x y).symm
        (P6_6fact_snd N.obj N.property a b x y).symm
    | unit =>
      refine ConcreteCategory.hom_ext _ _ fun p => ?_
      exact ((P6_6hu (P6_6invI N)).uniq _).symm))

end EssSurj

instance P6_6F_essSurj : (P6_6F (S := S)).EssSurj where
  mem_essImage N := ⟨P6_6invI N, ⟨P6_6iso N⟩⟩

/-- `Instance S` is equivalent to the models of the sketch theory in `Type u`. -/
def P6_6equiv : Instance S ≌ Signature.Model (Type u) (P6_6E S) :=
  haveI : (P6_6F (S := S)).IsEquivalence := {}
  (P6_6F (S := S)).asEquivalence

end Functor

end Back

open AlgDB.Syntax in
/-- Proposition 6.6 at the paper's literal generality: the theory is a (multi-sorted) algebraic
theory in the sense of Def 3.1, presented as `Cxt_Σ/E` for a signature `Σ` and equations `E`. -/
theorem prop_6_6_paper (S : Schema 𝒯) :
    ∃ (Sg : Syntax.Signature.{u}) (E : Set (Syntax.Equation Sg)),
      Nonempty (Instance S ≌ Alg (Syntax.CxtE E)) :=
  ⟨P6_6Sg S, P6_6E S, ⟨P6_6equiv.trans
    (FunctorialSemantics.modelEquivalence (C := Type u) (E := P6_6E S))⟩⟩

/-- Proposition 6.6 (general form): `S-Inst ≌ T-Alg` for some small category `T` with finite
products. -/
theorem prop_6_6 (S : Schema 𝒯) :
    ∃ (T : Type u) (_ : SmallCategory T) (_ : HasFiniteProducts T),
      Nonempty (Instance S ≌ Alg T) := by
  obtain ⟨Sg, E, ⟨e⟩⟩ := prop_6_6_paper S
  exact ⟨Syntax.CxtE E, inferInstance, Syntax.CxtE.hasFiniteProducts E, ⟨e⟩⟩

end

end AlgDB.Paper.P6_6
