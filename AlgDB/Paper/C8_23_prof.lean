import AlgDB.Double.DataDoubleRows
import AlgDB.Paper.E2_27_paper

/-!
# Corollary 8.23 with the paper's right-hand side, in the ℙrof equipment

`ref/paper.txt` lines 4974-4975:

Paper, Cor 8.23 (ref/paper.txt lines 4974-4975), paraphrased: a 2-cell θ in 𝔻ata is cartesian if and only if its component 2-cells θ_e and θ_t, as in Proposition 8.22, are cartesian in ℙrof.

Here "cartesian" on both sides is `Double.IsCartesian` (Def 2.10): on the left in the double
category `dataDouble`, on the right in `profDouble` (horizontal bicategory `ProfH`), with
`θ_e : M_e ⇒ N_e` over `(F_e, G_e)` and `θ_t : M_t ⇒ N_t` over `(F_e, 𝟙_𝒯)` built as ℙrof cells
from the components of `thetaE θ`, `thetaT θ`.
-/

universe u

namespace AlgDB

open CategoryTheory Bicategory Opposite AlgDB.Double AlgDB.Double.ProfDouble AlgDB.Paper

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace HData

attribute [local instance] dataDouble

variable {R S R' S' : Schema 𝒯} {F : SchemaMapping R R'} {G : SchemaMapping S S'}
  {M : Bimodule R S} {N : Bimodule R' S'}

/-- `θ_e` as a cell of the equipment ℙrof: `M_e ⇒ N_e` over `(F_e, G_e)`, components
`M_e(r, s) → N_e(F_e r, G_e s)` those of `thetaE θ`. -/
noncomputable def C8_23_thetaEProf (θ : DataCell F G M N) :
    PCell F.E.toCatHom G.E.toCatHom
      (Bimodule.Mee M : Prof.{u} (Cat.of R.E) (Cat.of S.E))
      (Bimodule.Mee N : Prof.{u} (Cat.of R'.E) (Cat.of S'.E)) where
  app r :=
    { app := fun s => TypeCat.ofHom (((thetaE θ).app r).app s)
      naturality := fun {s s'} k => by
        ext x
        exact ConcreteCategory.congr_hom (((thetaE θ).app r).naturality k) x }
  naturality := fun {r r'} u => by
    ext s x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((thetaE θ).naturality u) s) x

/-- `θ_t` as a cell of the equipment ℙrof: `M_t ⇒ N_t` over `(F_e, 𝟙_𝒯)`. -/
noncomputable def C8_23_thetaTProf (θ : DataCell F G M N) :
    PCell F.E.toCatHom (𝟙 (Cat.of 𝒯))
      (Bimodule.Met M : Prof.{u} (Cat.of R.E) (Cat.of 𝒯))
      (Bimodule.Met N : Prof.{u} (Cat.of R'.E) (Cat.of 𝒯)) where
  app r :=
    { app := fun t => TypeCat.ofHom (((thetaT θ).app r).app t)
      naturality := fun {t t'} k => by
        ext x
        exact ConcreteCategory.congr_hom (((thetaT θ).app r).naturality k) x }
  naturality := fun {r r'} u => by
    ext t x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((thetaT θ).naturality u) t) x

/-- Helper: a cell of ℙrof is cartesian (Def 2.10, `Double.IsCartesian` for `profDouble`) iff
its components are bijective. (`←` is `E2_27_isCartesian_of_bijective`.) -/
theorem C8_23_prof_isCartesian_iff {A B C D : Cat.{u, u}} {f : A ⟶ C} {g : B ⟶ D}
    {P : Prof.{u} A B} {Q : Prof.{u} C D} (θ : PCell f g P Q) :
    Double.IsCartesian (V := Cat.{u, u}) (H := ProfH.{u}) (f := f) (g := g)
        (M := P) (N := Q) θ ↔
      ∀ (a : A) (b : B), Function.Bijective ((θ.app (op a)).app b) := by
  constructor
  · intro h
    -- factor `𝟙_K` through θ, where K = θ's target restricted along the identities
    obtain ⟨ψ, hψ, -⟩ := h (A' := A) (B' := B) (𝟙 A) (𝟙 B) ((restrictFun f g).obj Q)
      (show PCell (𝟙 A ≫ f) (𝟙 B ≫ g) ((restrictFun f g).obj Q) Q from 𝟙 _)
    have hsec : ∀ (a : A) (b : B) (y : ((restrictFun f g).obj Q).obj (op a) |>.obj b),
        (θ.app (op a)).app b ((ψ.app (op a)).app b y) = y := by
      intro a b y
      exact congrArg (fun χ => (χ.app (op a)).app b y) hψ
    -- uniqueness for φ = θ over the identities
    obtain ⟨χ, hχ, hχu⟩ := h (A' := A) (B' := B) (𝟙 A) (𝟙 B) P θ
    let ψ' : PCell (𝟙 A) (𝟙 B) P P := θ ≫ ψ
    have hψ'eq : pvcomp ψ' θ = θ := by
      ext a' b z
      exact hsec a'.unop b ((θ.app a').app b z)
    let ψ0 : PCell (𝟙 A) (𝟙 B) P P := 𝟙 P
    have hid : pvcomp ψ0 θ = θ := by
      ext a' b z
      rfl
    have hinj : ∀ (a : A) (b : B) (z : (P.obj (op a)).obj b),
        (ψ.app (op a)).app b ((θ.app (op a)).app b z) = z := by
      intro a b z
      have h1 : ψ' = ψ0 := (hχu ψ' hψ'eq).trans (hχu ψ0 hid).symm
      exact congrArg (fun χ' => (χ'.app (op a)).app b z) h1
    intro a b
    refine ⟨fun x y hxy => ?_, fun y => ⟨(ψ.app (op a)).app b y, hsec a b y⟩⟩
    exact (hinj a b x).symm.trans ((congrArg ((ψ.app (op a)).app b) hxy).trans (hinj a b y))
  · intro h
    exact E2_27_isCartesian_of_bijective θ h

/-- **Corollary 8.23.** A 2-cell `θ` in 𝔻ata is cartesian iff `θ_e` and `θ_t` are cartesian
2-cells in the equipment ℙrof. -/
theorem C8_23_prof (θ : DataCell F G M N) :
    Double.IsCartesian (V := Schema 𝒯) (H := HData 𝒯) θ ↔
      Double.IsCartesian (V := Cat.{u, u}) (H := ProfH.{u}) (f := F.E.toCatHom)
        (g := G.E.toCatHom) (M := (Bimodule.Mee M : Prof.{u} (Cat.of R.E) (Cat.of S.E)))
        (N := (Bimodule.Mee N : Prof.{u} (Cat.of R'.E) (Cat.of S'.E))) (C8_23_thetaEProf θ) ∧
      Double.IsCartesian (V := Cat.{u, u}) (H := ProfH.{u}) (f := F.E.toCatHom)
        (g := 𝟙 (Cat.of 𝒯)) (M := (Bimodule.Met M : Prof.{u} (Cat.of R.E) (Cat.of 𝒯)))
        (N := (Bimodule.Met N : Prof.{u} (Cat.of R'.E) (Cat.of 𝒯))) (C8_23_thetaTProf θ) := by
  refine (C8_23_dataDouble θ).trans (and_congr ?_ ?_)
  · exact (C8_23_prof_isCartesian_iff (C8_23_thetaEProf θ)).symm
  · exact (C8_23_prof_isCartesian_iff (C8_23_thetaTProf θ)).symm

end HData

end AlgDB
