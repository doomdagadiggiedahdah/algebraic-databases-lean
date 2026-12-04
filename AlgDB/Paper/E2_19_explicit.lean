import AlgDB.Paper.E2_27_paper

/-!
# Example 2.19 (explicit collage), DRAFT statements

Paper `ref/paper.txt` lines 808-866. The explicit collage `M̃` of (12) is the one built in
`E2_27_paper.lean` (`E2_27_Coll`, `E2_27_inlF`, `E2_27_inrF`, `E2_27_μ`); this file states the
claims of Example 2.19 about it. (13) `ℙrof₁ ≃ Cat/2` is NOT here (lane R2_26).
Proofs filled in (DRAFT statements locked).
-/

universe u

namespace AlgDB.Double.ProfDouble

open CategoryTheory AlgDB.Double AlgDB.Paper Opposite PseudoDoubleCat

variable {A B : Cat.{u, u}}

/-- l.810-811 "`Ob(M̃) := Ob(𝒞) ⊔ Ob(𝒟)`". -/
def E2_19_objEquiv (M : Prof.{u} A B) : E2_27_Coll M ≃ (A ⊕ B) := Equiv.refl _

/-- (12), case `x ∈ 𝒞, y ∈ 𝒞` (l.813): `M̃(x,y) = 𝒞(x,y)`, via the evident map. -/
theorem E2_19_hom_CC (M : Prof.{u} A B) (x y : A) :
    Function.Bijective (fun f : x ⟶ y => (f : E2_27_cl M x ⟶ E2_27_cl M y)) := Function.bijective_id

/-- (12), case `x ∈ 𝒞, y ∈ 𝒟` (l.814): `M̃(x,y) = M(x,y)`, via `m ↦ m`. -/
theorem E2_19_hom_CD (M : Prof.{u} A B) (x : A) (y : B) :
    Function.Bijective (fun m : (M.obj (op x)).obj y => E2_27_mor M m) := Function.bijective_id

/-- (12), case `x ∈ 𝒟, y ∈ 𝒞` (l.815): `M̃(x,y) = ∅`. -/
theorem E2_19_hom_DC (M : Prof.{u} A B) (x : B) (y : A) :
    IsEmpty (E2_27_cr M x ⟶ E2_27_cl M y) := ⟨fun f => PEmpty.elim f⟩

/-- (12), case `x ∈ 𝒟, y ∈ 𝒟` (l.816): `M̃(x,y) = 𝒟(x,y)`. -/
theorem E2_19_hom_DD (M : Prof.{u} A B) (x y : B) :
    Function.Bijective (fun f : x ⟶ y => (f : E2_27_cr M x ⟶ E2_27_cr M y)) := Function.bijective_id

/-- l.817-818 "evident functors `i_𝒞`, `i_𝒟`": identity on the summands, fully faithful. -/
theorem E2_19_iC (M : Prof.{u} A B) :
    (E2_27_inlF M).Full ∧ (E2_27_inlF M).Faithful ∧ ∀ a, (E2_27_inlF M).obj a = E2_27_cl M a :=
  ⟨⟨fun {X Y} => (E2_19_hom_CC M X Y).2⟩, ⟨fun {X Y} => (E2_19_hom_CC M X Y).1⟩, fun _ => rfl⟩

theorem E2_19_iD (M : Prof.{u} A B) :
    (E2_27_inrF M).Full ∧ (E2_27_inrF M).Faithful ∧ ∀ b, (E2_27_inrF M).obj b = E2_27_cr M b :=
  ⟨⟨fun {X Y} => (E2_19_hom_DD M X Y).2⟩, ⟨fun {X Y} => (E2_19_hom_DD M X Y).1⟩, fun _ => rfl⟩

/-- l.818-821 "`μ : M ⇒ U_{M̃}` sends `m ∈ M(c,d)` to `m ∈ M̃(i_𝒞 c, i_𝒟 d)`". -/
theorem E2_19_mu_apply (M : Prof.{u} A B) (c : A) (d : B) (m : (M.obj (op c)).obj d) :
    (((E2_27_μ M).app (op c)).app d) m = E2_27_mor M m := rfl

/-- l.822 "`μ` is cartesian". -/
theorem E2_19_cartesian (M : Prof.{u} A B) :
    IsCartesian (f := (E2_27_inlF M).toCatHom) (g := (E2_27_inrF M).toCatHom) (M := M)
      (N := 𝟙 (ob (E2_27_collCat M)))
      (E2_27_μ M : Cell _ _ M (𝟙 (ob (E2_27_collCat M)))) := E2_27_isCartesian_of_bijective (E2_27_μ M) fun a b => Function.bijective_id

/-- l.823-829 "satisfies the universal property (11)": `(M̃, i_𝒞, i_𝒟, μ)` is a collage. -/
theorem E2_19_isCollage (M : Prof.{u} A B) :
    IsCollage (A := A) (B := B) M (E2_27_inlF M).toCatHom (E2_27_inrF M).toCatHom
      (E2_27_μ M : Cell _ _ M (𝟙 (ob (E2_27_collCat M)))) := E2_27_isCollage M

/-- Example 2.19 (conclusion): the explicit collage witnesses normal collages for every `M`. -/
theorem E2_19_explicit (M : Prof.{u} A B) :
    IsCollage (A := A) (B := B) M (E2_27_inlF M).toCatHom (E2_27_inrF M).toCatHom
      (E2_27_μ M : Cell _ _ M (𝟙 (ob (E2_27_collCat M)))) ∧
    IsCartesian (f := (E2_27_inlF M).toCatHom) (g := (E2_27_inrF M).toCatHom) (M := M)
      (N := 𝟙 (ob (E2_27_collCat M)))
      (E2_27_μ M : Cell _ _ M (𝟙 (ob (E2_27_collCat M)))) :=
  ⟨E2_19_isCollage M, E2_19_cartesian M⟩

/-- Non-vacuity: for the point profunctor `1 ⇸ 1` (all homs `PUnit`), the collage is the free
arrow category `2`: a morphism `0 → 1` exists and there is none `1 → 0`. -/
theorem E2_19_nonvacuous :
    ∃ M : Prof.{u} (Cat.of (Discrete PUnit.{u+1})) (Cat.of (Discrete PUnit.{u+1})),
      Nonempty (E2_27_cl M ⟨⟨⟩⟩ ⟶ E2_27_cr M ⟨⟨⟩⟩) ∧ IsEmpty (E2_27_cr M ⟨⟨⟩⟩ ⟶ E2_27_cl M ⟨⟨⟩⟩) :=
  ⟨(Functor.const _).obj ((Functor.const _).obj PUnit.{u+1}), ⟨(PUnit.unit : PUnit.{u+1})⟩, ⟨fun f => PEmpty.elim f⟩⟩

end AlgDB.Double.ProfDouble
