import AlgDB.Paper.D4_6_paper
import AlgDB.Paper.D4_26_paper

/-!
# D4.13 (paper-faithful additions): the category of possibly infinite contexts

Paper ref/paper.txt lines 2022-2025 (Definition 4.13): "the category of possibly infinite
contexts, denoted Cxt-bar_Sigma, to be the obvious extension" of Cxt_Sigma. Morphisms
Γ → Θ are a term over Γ for each variable of Θ (same direction as finite `CtxHom`),
composition by substitution.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

variable {S : Signature.{u}}

variable (S) in
-- paper 2023-2025: objects of the category of possibly infinite contexts
structure ICxt where
  G : ICtx S

-- paper 2023-2025 (extending Def 4.11): morphisms Γ → Θ of possibly infinite contexts
def IHom (Γ Θ : ICxt S) : Type u := ∀ ⦃s : S.Srt⦄, Θ.G s → ITerm Γ.G s

-- paper 2023-2025: category of possibly infinite contexts, composition by substitution
instance ICxt.category : Category.{u, u+1} (ICxt S) where
  Hom Γ Θ := IHom Γ Θ
  id Γ := fun _ x => .var x
  comp σ τ := fun _ y => (τ y).subst σ
  id_comp τ := funext fun _ => funext fun y => ITerm.subst_var' (τ y)
  comp_id _ := rfl
  assoc ρ σ τ := funext fun _ => funext fun z => (ITerm.subst_subst (τ z) σ ρ).symm

-- paper 2023-2025: finite contexts are particular possibly infinite contexts
def Cxt.toICxt : Cxt S ⥤ ICxt S where
  obj Γ := ⟨Ctx.toI Γ.ctx⟩
  map σ := fun _ x => (σ x).toI
  map_id _ := rfl
  map_comp {Γ Θ Ψ} σ τ := funext fun s => funext fun y => by
    show (Term.subst (τ y) σ).toI = ((τ y).toI).subst (fun _ x => (σ x).toI)
    exact Term.toI_subst (τ y) σ

-- paper 2022-2025: the inclusion of finite contexts is fully faithful
instance : (Cxt.toICxt (S := S)).Full where
  map_surjective {Γ Θ} f :=
    ⟨fun s y => (f y).toT, funext fun s => funext fun y => toI_toT (f y)⟩

instance : (Cxt.toICxt (S := S)).Faithful where
  map_injective {Γ Θ} a b h := funext fun s => funext fun y => by
    have := congrFun (congrFun h s) y
    simpa [Cxt.toICxt, toT_toI] using congrArg ITerm.toT this

end AlgDB.Syntax
