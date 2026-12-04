import AlgDB.Paper.D4_46
import AlgDB.Defs.Instance
import AlgDB.Pres.Schema_R6_7
import AlgDB.FunctorialSemantics.Interpretation
import AlgDB.FunctorialSemantics.Restriction

/-!
# Proposition 4.47 (presented profunctors: `Cxt_Υ̃/E_Υ̃` is a free completion of the collage)

Proposition 4.47. Let 𝒞 have presentation (G, E_G), let 𝒯 be an algebraic theory with presentation (Σ, E_Σ), and let P : 𝒞 ⇸ 𝒯 be an algebraic profunctor with presentation (Υ, E_Υ). Then Cxt_Υ̃/E_Υ̃ is the free completion of the collage P̃ under finite products that preserve the existing products of 𝒯. Consequently, the category of finite-product-preserving functors (Cxt_Υ̃/E_Υ̃) → Set is equivalent to the category of functors P̃ → Set whose restriction to 𝒯 preserves finite products.
(`ref/paper.txt`, lines 2410-2418; setting: Def 4.46, lines 2392-2404.)

Encoding choices.
* `𝒞 = Fr(G)/E_G` is `PG.Presented` (D4.41), `𝒯 = Cxt_Σ/E_Σ` is `CxtE ES`, and
  `P = κ[Υ]/E_Υ` is `ProfPresentation.prof` (D4.46).
* **Collage `P̃`.** We reuse the project's collage of an algebraic profunctor
  (`Schema.Collage`, Remark 5.3 / Example 2.19): objects `ent a` (`a ∈ 𝒞`) and `ty Γ` (`Γ ∈ 𝒯`),
  homs `𝒞(a,b)`, `𝒯(Γ,Δ)`, `P(a,Γ)`, none from `𝒯` to `𝒞`. To do so we package `(𝒞, P)` as a
  schema over `𝒯` (`presSchema`); this is pure repackaging (`O := prof`, `alg := prof_isAlgebraic`).
  The paper (l. 2404) also views `P̃` as a full subcategory of `Cxt_Υ̃/E_Υ̃`; that is
  `collageIncl` together with `collageIncl_fullyFaithful`.
* **Free completion under finite products that preserve the products of 𝒯.** Encoded as the usual
  2-categorical universal property: for every category `C` with finite products, restriction along
  `collageIncl : P̃ ⥤ Cxt_Υ̃/E_Υ̃` is an equivalence from finite-product-preserving functors
  `Cxt_Υ̃/E_Υ̃ ⥤ C` onto functors `P̃ ⥤ C` whose restriction to `𝒯` preserves finite products
  (`P4_47_free`). Essential surjectivity = existence of the extension, fully-faithfulness =
  uniqueness up to unique iso. (`HasFiniteProducts C` is part of "completion under finite
  products": the targets of the universal property are categories with finite products.)
* **The second claim.** `P4_47_alg : Alg (Cxt_Υ̃/E_Υ̃) ≌ Instance (presSchema ES P)`, the instance
  of `P4_47_free` at `C = Type u`; `Instance S` (Def 6.2) is literally the full subcategory of
  `P̃ ⥤ Type u` on functors whose restriction along `ιT` preserves finite products.
-/

universe u v w

namespace AlgDB.Syntax

open CategoryTheory CategoryTheory.Limits Opposite

namespace ProfPresentation

variable {PG : CatPresentationSyn.{u}} {S : Signature.{u}} (ES : Set (Equation S))
  (P : ProfPresentation PG S)

/-- Paper l. 2410-2412: the algebraic profunctor `P = κ[Υ]/E_Υ : 𝒞 ⇸ 𝒯` packaged as a schema over
`𝒯 = Cxt_Σ/E_Σ` with entity category `𝒞 = Fr(G)/E_G`, so that its collage is `Schema.Collage`. -/
def presSchema : Schema (CxtE ES) where
  E := PG.Presented
  O := prof ES P
  alg := prof_isAlgebraic ES P

/-- Paper l. 2414: the collage `P̃` of the presented profunctor. -/
abbrev Collage := (presSchema ES P).Collage

/-- Paper l. 2404: the comparison `P̃ ⥤ Cxt_Υ̃/E_Υ̃`: `a ↦ (x : a)`, `Γ ↦ Γ`, and a heteromorphism
`o ∈ P(a, Γ) = (Cxt_Υ̃/E_Υ̃)((x : a), Γ)` goes to itself. -/
def collageIncl : Collage ES P ⥤ CxtE (fullEqns ES P) where
  obj
    | .ent a => (nodeIncl ES P).obj a
    | .ty Γ => (sigIncl ES P).obj Γ
  map {X Y} f := match X, Y, f with
    | .ent _, .ent _, f => (nodeIncl ES P).map f
    | .ent _, .ty _, o => o
    | .ty _, .ty _, g => (sigIncl ES P).map g
    | .ty _, .ent _, f => PEmpty.elim f
  map_id := by
    rintro (a | t)
    · exact (nodeIncl ES P).map_id a
    · exact (sigIncl ES P).map_id t
  map_comp := by
    rintro (a | s) (b | t) (c | t') f g <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    · exact (nodeIncl ES P).map_comp f g
    · rfl
    · rfl
    · exact (sigIncl ES P).map_comp f g

/-- `collageIncl` restricted to the type side is `Cxt_Σ/E_Σ ⥤ Cxt_Υ̃/E_Υ̃`. -/
theorem ιT_collageIncl : (presSchema ES P).ιT ⋙ collageIncl ES P = sigIncl ES P := rfl

/-- `collageIncl` restricted to the entity side is `Fr(G)/E_G ⥤ Cxt_Υ̃/E_Υ̃`. -/
theorem ιE_collageIncl : (presSchema ES P).ιE ⋙ collageIncl ES P = nodeIncl ES P := rfl

/-- The products of `𝒯` are preserved by `P̃ ⥤ Cxt_Υ̃/E_Υ̃`. -/
instance ιT_collageIncl_preservesFiniteProducts :
    PreservesFiniteProducts ((presSchema ES P).ιT ⋙ collageIncl ES P) :=
  CxtE.mapK_preservesFiniteProducts _ (inclSig_resp ES P)

/-- Paper l. 2404: "the collage of the profunctor κ[Υ]/E_Υ is a full subcategory of
Cxt_Υ̃/E_Υ̃" (`collageIncl` is fully faithful). -/
theorem collageIncl_fullyFaithful :
    (collageIncl ES P).Full ∧ (collageIncl ES P).Faithful := by
  obtain ⟨⟨hnf, hnF⟩, ⟨hsf, hsF⟩⟩ := collage_full_paper ES P
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · rintro (a | s) (b | t) f
    · obtain ⟨g, hg⟩ := hnf.map_surjective f
      exact ⟨g, hg⟩
    · exact ⟨f, rfl⟩
    · exact ((SchemaPres.ty_ent_isEmpty ES (⟨PG, P⟩ : SchemaPres S) s b).false f).elim
    · obtain ⟨g, hg⟩ := hsf.map_surjective f
      exact ⟨g, hg⟩
  · rintro (a | s) (b | t) f g h
    · exact hnF.map_injective h
    · exact h
    · exact PEmpty.elim f
    · exact hsF.map_injective h

/-! ### Helpers: products of contexts under a finite-product-preserving functor -/

theorem P4_47_map_proj_zero {T : Signature.{u}} {D : Type*} [Category D] (G : Cxt T ⥤ D)
    (s : T.Srt) (Γ : Ctx T) :
    G.map (show (⟨s :: Γ⟩ : Cxt T) ⟶ ⟨[s]⟩ from CtxHom.proj Var.zero) =
      G.map (Cxt.fst ⟨[s]⟩ ⟨Γ⟩) := by
  have h := fst_comp_proj [s] Γ (Var.zero : Var [s] s)
  have hid : (show (⟨[s]⟩ : Cxt T) ⟶ ⟨[s]⟩ from CtxHom.proj (Var.zero : Var [s] s)) = 𝟙 _ :=
    proj_zero_eq s
  rw [hid, Category.comp_id] at h
  exact congrArg G.map h.symm

theorem P4_47_map_proj_succ {T : Signature.{u}} {D : Type*} [Category D] (G : Cxt T ⥤ D)
    (s : T.Srt) (Γ : Ctx T) {t : T.Srt} (v : Var Γ t) :
    G.map (show (⟨s :: Γ⟩ : Cxt T) ⟶ ⟨[t]⟩ from CtxHom.proj (Var.succ v)) =
      G.map (Cxt.snd ⟨[s]⟩ ⟨Γ⟩) ≫ G.map (show (⟨Γ⟩ : Cxt T) ⟶ ⟨[t]⟩ from CtxHom.proj v) := by
  rw [← G.map_comp]
  exact congrArg G.map (snd_comp_proj [s] Γ v).symm

/-- Maps into `G⟨Γ⟩` are determined by their projections (`G` preserves finite products). -/
theorem P4_47_jm {T : Signature.{u}} {D : Type*} [Category D] (G : Cxt T ⥤ D)
    [PreservesFiniteProducts G] : ∀ (Γ : Ctx T) {X : D} (u u' : X ⟶ G.obj ⟨Γ⟩),
    (∀ (s : T.Srt) (v : Var Γ s),
      u ≫ G.map (show (⟨Γ⟩ : Cxt T) ⟶ ⟨[s]⟩ from CtxHom.proj v) =
        u' ≫ G.map (show (⟨Γ⟩ : Cxt T) ⟶ ⟨[s]⟩ from CtxHom.proj v)) → u = u'
  | [], _, _, _, _ => (IsTerminal.isTerminalObj G _ Cxt.nilIsTerminal).hom_ext _ _
  | s :: Γ, X, u, u', h => by
    refine (isLimitOfPreserves G (Cxt.concatIsLimit ⟨[s]⟩ ⟨Γ⟩)).hom_ext ?_
    rintro ⟨⟨⟩⟩
    · have h0 := h s Var.zero
      rw [P4_47_map_proj_zero] at h0
      exact h0
    · show u ≫ G.map (Cxt.snd ⟨[s]⟩ ⟨Γ⟩) = u' ≫ G.map (Cxt.snd ⟨[s]⟩ ⟨Γ⟩)
      refine P4_47_jm G Γ _ _ fun t v => ?_
      have h1 := h t (Var.succ v)
      rw [P4_47_map_proj_succ] at h1
      simpa only [Category.assoc] using h1

/-- Maps into `G⟨Γ⟩` exist for every family of projections (`G` preserves finite products). -/
theorem P4_47_ex {T : Signature.{u}} {D : Type*} [Category D] (G : Cxt T ⥤ D)
    [PreservesFiniteProducts G] : ∀ (Γ : Ctx T) {X : D}
    (f : ∀ (s : T.Srt), Var Γ s → (X ⟶ G.obj ⟨[s]⟩)),
    ∃ u : X ⟶ G.obj ⟨Γ⟩, ∀ (s : T.Srt) (v : Var Γ s),
      u ≫ G.map (show (⟨Γ⟩ : Cxt T) ⟶ ⟨[s]⟩ from CtxHom.proj v) = f s v
  | [], X, _ => ⟨(IsTerminal.isTerminalObj G _ Cxt.nilIsTerminal).from X, fun _ v => nomatch v⟩
  | s :: Γ, X, f => by
    obtain ⟨u2, h2⟩ := P4_47_ex G Γ (fun t v => f t (Var.succ v))
    have hl := isLimitMapConeBinaryFanEquiv G _ _
      (isLimitOfPreserves G (Cxt.concatIsLimit ⟨[s]⟩ ⟨Γ⟩))
    obtain ⟨l, hl1, hl2⟩ := BinaryFan.IsLimit.lift' hl (f s Var.zero) u2
    refine ⟨l, fun t v => ?_⟩
    cases v with
    | zero => rw [P4_47_map_proj_zero]; exact hl1
    | succ v =>
      rw [P4_47_map_proj_succ, ← Category.assoc]
      erw [hl2]
      exact h2 _ v

theorem P4_47_eqToHom_cancel {D E : Type*} [Category D] [Category E] (F : D ⥤ E) {W : E}
    {Y Z : D} (x : W ⟶ F.obj Y) (h : Y = Z) :
    (x ≫ F.map (eqToHom h)) ≫ F.map (eqToHom h.symm) = x := by
  subst h
  simp

set_option quotPrecheck false

section Ess

open MonoidalCategory CartesianMonoidalCategory AlgDB.FunctorialSemantics

variable {PG : CatPresentationSyn.{u}} {S : Signature.{u}} (ES : Set (Equation S))
  (P : ProfPresentation PG S)

local notation "𝐐" => Quotient.functor (homRel (fullEqns ES P))

instance P4_47_full : (collageIncl ES P).Full := (collageIncl_fullyFaithful ES P).1
instance P4_47_faithful : (collageIncl ES P).Faithful := (collageIncl_fullyFaithful ES P).2

theorem P4_47_sortEq (s : P.sig.tilde.Srt) :
    (collageIncl ES P).obj ((⟨PG, P⟩ : SchemaPres S).sortObj ES s) = 𝐐.obj ⟨[s]⟩ := by
  cases s <;> rfl

local notation "prE[" hX ", " σ ", " hY "]" =>
  (collageIncl ES P).preimage (eqToHom hX ≫ (Quotient.functor (homRel (fullEqns ES P))).map σ ≫
    eqToHom (Eq.symm hY))

theorem P4_47_pr_map {X Y : Collage ES P} {Θ Θ' : Ctx P.sig.tilde}
    (hX : (collageIncl ES P).obj X = 𝐐.obj ⟨Θ⟩) (hY : (collageIncl ES P).obj Y = 𝐐.obj ⟨Θ'⟩)
    (σ : (⟨Θ⟩ : Cxt P.sig.tilde) ⟶ ⟨Θ'⟩) :
    (collageIncl ES P).map prE[hX, σ, hY] = eqToHom hX ≫ 𝐐.map σ ≫ eqToHom hY.symm :=
  (collageIncl ES P).map_preimage _

theorem P4_47_pr_comp {X Y Z : Collage ES P} {Θ Θ' Θ'' : Ctx P.sig.tilde}
    (hX : (collageIncl ES P).obj X = 𝐐.obj ⟨Θ⟩) (hY : (collageIncl ES P).obj Y = 𝐐.obj ⟨Θ'⟩)
    (hZ : (collageIncl ES P).obj Z = 𝐐.obj ⟨Θ''⟩)
    (σ : (⟨Θ⟩ : Cxt P.sig.tilde) ⟶ ⟨Θ'⟩) (τ : (⟨Θ'⟩ : Cxt P.sig.tilde) ⟶ ⟨Θ''⟩) :
    prE[hX, σ, hY] ≫ prE[hY, τ, hZ] = prE[hX, σ ≫ τ, hZ] := by
  apply (collageIncl ES P).map_injective
  have a := P4_47_pr_map ES P hX hY σ
  have b := P4_47_pr_map ES P hY hZ τ
  have c := P4_47_pr_map ES P hX hZ (σ ≫ τ)
  rw [CategoryTheory.Functor.map_comp, a, b, c, CategoryTheory.Functor.map_comp]
  simp

theorem P4_47_pr_id {X : Collage ES P} {Θ : Ctx P.sig.tilde}
    (hX : (collageIncl ES P).obj X = 𝐐.obj ⟨Θ⟩) :
    prE[hX, 𝟙 (⟨Θ⟩ : Cxt P.sig.tilde), hX] = 𝟙 X := by
  apply (collageIncl ES P).map_injective
  have a := P4_47_pr_map ES P hX hX (𝟙 (⟨Θ⟩ : Cxt P.sig.tilde))
  rw [a, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp

theorem P4_47_pr_congr {X Y : Collage ES P} {Θ Θ' : Ctx P.sig.tilde}
    (hX : (collageIncl ES P).obj X = 𝐐.obj ⟨Θ⟩) (hY : (collageIncl ES P).obj Y = 𝐐.obj ⟨Θ'⟩)
    {σ σ' : (⟨Θ⟩ : Cxt P.sig.tilde) ⟶ ⟨Θ'⟩} (h : 𝐐.map σ = 𝐐.map σ') :
    prE[hX, σ, hY] = prE[hX, σ', hY] := by rw [h]

variable {C : Type v} [Category.{w} C] [CartesianMonoidalCategory C]
  (F : Collage ES P ⥤ C)

section Basic
variable {C : Type v} [Category.{w} C] [CartesianMonoidalCategory C]

theorem P4_47_ctxObj_map {α β : Type u} (A : β → C) (g : α → β) :
    ∀ Δ : List α, ctxObj A (Δ.map g) = ctxObj (fun a => A (g a)) Δ
  | [] => rfl
  | _ :: Δ => congrArg (A (g _) ⊗ ·) (P4_47_ctxObj_map A g Δ)

theorem P4_47_ctxProj_map {α β : Type u} (A : β → C) (g : α → β) :
    ∀ {Δ : List α} {s : α} (x : Var Δ s), ctxProj A (Var.map g x) =
      eqToHom (P4_47_ctxObj_map A g Δ) ≫ ctxProj (fun a => A (g a)) x
  | _, _, .zero => by
    have : ∀ {X Y Y' : C} (h : Y = Y'), eqToHom (congrArg (X ⊗ ·) h) ≫ fst X Y' = fst X Y := by
      intro X Y Y' h; subst h; simp
    exact (this (P4_47_ctxObj_map A g _)).symm
  | _, _, .succ x => by
    have h3 : ∀ {X Y Y' : C} (h : Y = Y'), eqToHom (congrArg (X ⊗ ·) h) ≫ snd X Y' =
        snd X Y ≫ eqToHom h := by
      intro X Y Y' h; subst h; simp
    show snd _ _ ≫ ctxProj A (Var.map g x) = eqToHom (congrArg (A (g _) ⊗ ·)
      (P4_47_ctxObj_map A g _)) ≫ snd _ _ ≫ ctxProj (fun a => A (g a)) x
    rw [P4_47_ctxProj_map A g x, ← Category.assoc, ← Category.assoc, h3 (P4_47_ctxObj_map A g _), Category.assoc]

end Basic

local notation "sF" => (fun s : P.sig.tilde.Srt => F.obj ((⟨PG, P⟩ : SchemaPres S).sortObj ES s))

theorem P4_47_kl {Θ : Ctx P.sig.tilde} {X : Collage ES P}
    (hX : (collageIncl ES P).obj X = 𝐐.obj ⟨Θ⟩) (κ : F.obj X ⟶ ctxObj sF Θ)
    (hκ : ∀ ⦃s⦄ (y : Var Θ s), κ ≫ ctxProj sF y =
      F.map prE[hX, singleCxt (Term.var y), P4_47_sortEq ES P s])
    (op : ∀ f : P.sig.tilde.Sym, ctxObj sF (P.sig.tilde.dom f) ⟶ sF (P.sig.tilde.cod f))
    (hop : ∀ f, ∃ (Xf : Collage ES P)
       (hXf : (collageIncl ES P).obj Xf = 𝐐.obj ⟨P.sig.tilde.dom f⟩)
       (κf : F.obj Xf ⟶ ctxObj sF (P.sig.tilde.dom f)),
       (∀ ⦃s⦄ (y : Var (P.sig.tilde.dom f) s), κf ≫ ctxProj sF y =
          F.map prE[hXf, singleCxt (Term.var y), P4_47_sortEq ES P s]) ∧
       κf ≫ op f = F.map prE[hXf, singleCxt (Term.app f fun _ x => Term.var x),
          P4_47_sortEq ES P _])
    {s : P.sig.tilde.Srt} (t : Term P.sig.tilde Θ s) :
    κ ≫ t.interp (⟨sF, op⟩ : P.sig.tilde.Structure C) =
      F.map prE[hX, singleCxt t, P4_47_sortEq ES P s] := by
  induction t with
  | var y => exact hκ y
  | app f a ih =>
    obtain ⟨Xf, hXf, κf, hκf, hopf⟩ := hop f
    let σ : (⟨Θ⟩ : Cxt P.sig.tilde) ⟶ ⟨P.sig.tilde.dom f⟩ := a
    have h1 : κ ≫ ctxLift sF (P.sig.tilde.dom f)
        (fun _ x => (a x).interp (⟨sF, op⟩ : P.sig.tilde.Structure C)) =
        F.map prE[hX, σ, hXf] ≫ κf := by
      refine ctxObj_hom_ext _ _ _ fun s' y => ?_
      rw [comp_ctxLift, ctxLift_proj, ih y, Category.assoc, hκf y]
      refine Eq.trans ?_ (F.map_comp _ _)
      exact congrArg F.map ((P4_47_pr_congr ES P hX (P4_47_sortEq ES P _)
        (congrArg 𝐐.map (comp_singleCxt σ (Term.var y)).symm)).trans
        (P4_47_pr_comp ES P hX hXf (P4_47_sortEq ES P _) σ _).symm)
    have h2 := Term.interp_app (⟨sF, op⟩ : P.sig.tilde.Structure C) f a
    refine (congrArg (κ ≫ ·) h2).trans ?_
    show κ ≫ ctxLift sF (P.sig.tilde.dom f)
        (fun _ x => (a x).interp (⟨sF, op⟩ : P.sig.tilde.Structure C)) ≫ op f = _
    rw [← Category.assoc, h1, Category.assoc, hopf]
    refine Eq.trans (F.map_comp _ _).symm ?_
    exact congrArg F.map ((P4_47_pr_comp ES P hX hXf (P4_47_sortEq ES P _) σ _).trans (P4_47_pr_congr ES P hX (P4_47_sortEq ES P _)
      (congrArg 𝐐.map (comp_singleCxt σ (Term.app f fun _ x => Term.var x)))))

/-- link: the chart-projection on a `ty` chart is the image of the Σ-projection. -/
theorem P4_47_link (Δ : Ctx S) {s : S.Srt} (x : Var Δ s) :
    prE[(rfl : (collageIncl ES P).obj (Schema.Collage.ty (Quotient.functor (homRel ES) |>.obj ⟨Δ⟩)) =
        𝐐.obj ⟨Δ.map Sum.inr⟩),
      singleCxt (Term.var (Var.map (Sum.inr : S.Srt → P.sig.tilde.Srt) x)),
      P4_47_sortEq ES P (Sum.inr s)] =
    ((presSchema ES P).ιT).map ((Quotient.functor (homRel ES)).map
      (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s]⟩ from singleCxt (Term.var x))) := by
  apply (collageIncl ES P).map_injective
  refine (P4_47_pr_map ES P _ (P4_47_sortEq ES P (Sum.inr s)) _).trans ?_
  have : (singleCxt (Term.var (Var.map (Sum.inr : S.Srt → P.sig.tilde.Srt) x)) :
      (⟨Δ.map Sum.inr⟩ : Cxt P.sig.tilde) ⟶ ⟨[Sum.inr s]⟩) =
      CtxHom.translate (Signature.Hom.toKHom P.sig.inclSig)
        (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s]⟩ from singleCxt (Term.var x)) := by
    funext s' y
    cases y with
    | zero => rfl
    | succ y => cases y
  erw [this, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem P4_47_isIso_of_eqToHom {D : Type*} [Category D] {X Y Y' : D} (κ : X ⟶ Y) (h : Y = Y')
    (c : X ⟶ Y') (hc : κ ≫ eqToHom h = c) [IsIso c] : IsIso κ := by
  subst h
  simp only [eqToHom_refl, Category.comp_id] at hc
  subst hc
  infer_instance

theorem P4_47_ty_iso [PreservesFiniteProducts ((presSchema ES P).ιT ⋙ F)] (Δ : Ctx S) :
    IsIso (ctxLift sF (Δ.map Sum.inr) (fun s y => F.map
      prE[(rfl : (collageIncl ES P).obj (Schema.Collage.ty
          (Quotient.functor (homRel ES) |>.obj ⟨Δ⟩)) = 𝐐.obj ⟨Δ.map Sum.inr⟩),
        singleCxt (Term.var y), P4_47_sortEq ES P s])) := by
  have hiso := Restriction.isIso_ctxHom ((presSchema ES P).ιT ⋙ F) Δ
  refine @P4_47_isIso_of_eqToHom _ _ _ _ _ _ (P4_47_ctxObj_map (fun s => F.obj
    ((⟨PG, P⟩ : SchemaPres S).sortObj ES s)) Sum.inr Δ)
    (Restriction.ctxHom ((presSchema ES P).ιT ⋙ F) Δ) ?_ hiso
  refine ctxObj_hom_ext _ _ _ fun s x => ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (P4_47_ctxProj_map _ Sum.inr x).symm).trans ?_
  refine (ctxLift_proj _ _ _).trans ?_
  refine Eq.trans ?_ (Restriction.ctxHom_proj ((presSchema ES P).ιT ⋙ F) Δ x).symm
  exact congrArg F.map (P4_47_link ES P Δ x)

/-- the entity object of a vertex -/
abbrev P4_47_entObj (v : PG.V) : Collage ES P :=
  Schema.Collage.ent (⟨(Quotient.functor (homRel PG.eqns)).obj ⟨[v]⟩, v, rfl⟩ : PG.Presented)

theorem P4_47_entChart (v : PG.V) :
    (collageIncl ES P).obj (P4_47_entObj ES P v) = 𝐐.obj ⟨[Sum.inl v]⟩ := rfl

theorem P4_47_single_zero {Sg : Signature.{u}} (s : Sg.Srt) :
    (singleCxt (Term.var (Var.zero : Var [s] s)) : (⟨[s]⟩ : Cxt Sg) ⟶ ⟨[s]⟩) = 𝟙 _ := by
  funext s' y
  cases y with
  | zero => rfl
  | succ y => cases y

theorem P4_47_ent_iso (v : PG.V) :
    IsIso (ctxLift sF [Sum.inl v] (fun s y => F.map
      prE[P4_47_entChart ES P v, singleCxt (Term.var y), P4_47_sortEq ES P s])) := by
  have hp : prE[P4_47_entChart ES P v,
      singleCxt (Term.var (Var.zero : Var [(Sum.inl v : P.sig.tilde.Srt)] (Sum.inl v))),
      P4_47_sortEq ES P (Sum.inl v)] = 𝟙 _ := by
    apply (collageIncl ES P).map_injective
    refine (P4_47_pr_map ES P _ (P4_47_sortEq ES P (Sum.inl v)) _).trans ?_
    erw [P4_47_single_zero, CategoryTheory.Functor.map_id, eqToHom_refl]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans
      ((collageIncl ES P).map_id _).symm)
  have hk : ctxLift sF [Sum.inl v] (fun s y => F.map
      prE[P4_47_entChart ES P v, singleCxt (Term.var y), P4_47_sortEq ES P s]) ≫
      ctxProj sF (Var.zero : Var [(Sum.inl v : P.sig.tilde.Srt)] (Sum.inl v)) = 𝟙 _ :=
    (ctxLift_proj _ _ _).trans ((congrArg F.map hp).trans (F.map_id _))
  refine ⟨⟨ctxProj sF (Var.zero : Var [(Sum.inl v : P.sig.tilde.Srt)] (Sum.inl v)), hk, ?_⟩⟩
  refine ctxObj_hom_ext _ _ _ fun s y => ?_
  cases y with
  | zero =>
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) hk).trans ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ y => cases y

theorem P4_47_chart_ctx [PreservesFiniteProducts ((presSchema ES P).ιT ⋙ F)] (Θ : Ctx P.sig.tilde)
    (hΘ : (∃ v : PG.V, Θ = [Sum.inl v]) ∨ ∃ Δ : Ctx S, Θ = Δ.map Sum.inr) :
    ∃ (X : Collage ES P) (hX : (collageIncl ES P).obj X = 𝐐.obj ⟨Θ⟩),
      IsIso (ctxLift sF Θ (fun s y => F.map
        prE[hX, singleCxt (Term.var y), P4_47_sortEq ES P s])) := by
  rcases hΘ with ⟨v, rfl⟩ | ⟨Δ, rfl⟩
  · exact ⟨_, P4_47_entChart ES P v, P4_47_ent_iso ES P F v⟩
  · exact ⟨_, rfl, P4_47_ty_iso ES P F Δ⟩

theorem P4_47_ops [PreservesFiniteProducts ((presSchema ES P).ιT ⋙ F)] :
    ∃ op : ∀ f : P.sig.tilde.Sym, ctxObj sF (P.sig.tilde.dom f) ⟶ sF (P.sig.tilde.cod f),
    ∀ f, ∃ (Xf : Collage ES P)
       (hXf : (collageIncl ES P).obj Xf = 𝐐.obj ⟨P.sig.tilde.dom f⟩)
       (κf : F.obj Xf ⟶ ctxObj sF (P.sig.tilde.dom f)),
       (∀ ⦃s⦄ (y : Var (P.sig.tilde.dom f) s), κf ≫ ctxProj sF y =
          F.map prE[hXf, singleCxt (Term.var y), P4_47_sortEq ES P s]) ∧
       κf ≫ op f = F.map prE[hXf, singleCxt (Term.app f fun _ x => Term.var x),
          P4_47_sortEq ES P _] := by
  have hc : ∀ f : P.sig.tilde.Sym, ∃ (Xf : Collage ES P)
      (hXf : (collageIncl ES P).obj Xf = 𝐐.obj ⟨P.sig.tilde.dom f⟩),
      IsIso (ctxLift sF (P.sig.tilde.dom f) (fun s y => F.map
        prE[hXf, singleCxt (Term.var y), P4_47_sortEq ES P s])) := by
    intro f
    refine P4_47_chart_ctx ES P F _ ?_
    rcases f with ⟨a, b, e⟩ | att | g
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  choose Xf hXf hiso using hc
  refine ⟨fun f => (haveI := hiso f; inv (ctxLift sF (P.sig.tilde.dom f) (fun s y => F.map
      prE[hXf f, singleCxt (Term.var y), P4_47_sortEq ES P s]))) ≫
      F.map prE[hXf f, singleCxt (Term.app f fun _ x => Term.var x), P4_47_sortEq ES P _],
    fun f => ⟨Xf f, hXf f, _, fun s y => ctxLift_proj _ _ _, ?_⟩⟩
  haveI := hiso f
  exact IsIso.hom_inv_id_assoc _ _

theorem P4_47_model [PreservesFiniteProducts ((presSchema ES P).ιT ⋙ F)] :
    ∃ op : ∀ f : P.sig.tilde.Sym, ctxObj sF (P.sig.tilde.dom f) ⟶ sF (P.sig.tilde.cod f),
    (∀ f, ∃ (Xf : Collage ES P)
       (hXf : (collageIncl ES P).obj Xf = 𝐐.obj ⟨P.sig.tilde.dom f⟩)
       (κf : F.obj Xf ⟶ ctxObj sF (P.sig.tilde.dom f)),
       (∀ ⦃s⦄ (y : Var (P.sig.tilde.dom f) s), κf ≫ ctxProj sF y =
          F.map prE[hXf, singleCxt (Term.var y), P4_47_sortEq ES P s]) ∧
       κf ≫ op f = F.map prE[hXf, singleCxt (Term.app f fun _ x => Term.var x),
          P4_47_sortEq ES P _]) ∧
    Signature.Structure.IsModel (fullEqns ES P) (⟨sF, op⟩ : P.sig.tilde.Structure C) := by
  obtain ⟨op, hop⟩ := P4_47_ops ES P F
  refine ⟨op, hop, ?_⟩
  intro e he
  have hctx : (∃ v : PG.V, e.ctx = [Sum.inl v]) ∨ ∃ Δ : Ctx S, e.ctx = Δ.map Sum.inr := by
    rcases he with (⟨e0, h0, rfl⟩ | ⟨e0, h0, rfl⟩) | h
    · obtain ⟨v, hv⟩ := PG.unary e0 h0
      exact Or.inl ⟨v, by show e0.ctx.map _ = _; rw [hv]; rfl⟩
    · exact Or.inr ⟨e0.ctx, rfl⟩
    · obtain ⟨⟨a, ha⟩, _⟩ := P.isProf e h
      exact Or.inl ⟨a, ha⟩
  obtain ⟨X, hX, hiso⟩ := P4_47_chart_ctx ES P F e.ctx hctx
  have k1 := P4_47_kl ES P F hX _ (fun s y => ctxLift_proj _ _ _) op hop e.lhs
  have k2 := P4_47_kl ES P F hX _ (fun s y => ctxLift_proj _ _ _) op hop e.rhs
  have hq : 𝐐.map (singleCxt e.lhs) = 𝐐.map (singleCxt e.rhs) := by
    refine (Quotient.functor_map_eq_iff _ _ _).2 fun s' x => ?_
    cases x with
    | zero => exact Provable.ax e he
    | succ x => cases x
  haveI := hiso
  exact (cancel_epi _).1 (k1.trans ((congrArg F.map (P4_47_pr_congr ES P hX (P4_47_sortEq ES P e.srt) hq)).trans k2.symm))

theorem P4_47_nat_core (op : ∀ f : P.sig.tilde.Sym, ctxObj sF (P.sig.tilde.dom f) ⟶
      sF (P.sig.tilde.cod f))
    (hop : ∀ f : P.sig.tilde.Sym, ∃ (Xf : Collage ES P)
       (hXf : (collageIncl ES P).obj Xf = 𝐐.obj ⟨P.sig.tilde.dom f⟩)
       (κf : F.obj Xf ⟶ ctxObj sF (P.sig.tilde.dom f)),
       (∀ ⦃s⦄ (y : Var (P.sig.tilde.dom f) s), κf ≫ ctxProj sF y =
          F.map prE[hXf, singleCxt (Term.var y), P4_47_sortEq ES P s]) ∧
       κf ≫ op f = F.map prE[hXf, singleCxt (Term.app f fun _ x => Term.var x),
          P4_47_sortEq ES P _])
    {X Y : Collage ES P} (f : X ⟶ Y) {ΘX ΘY : Ctx P.sig.tilde}
    (hX : (collageIncl ES P).obj X = 𝐐.obj ⟨ΘX⟩) (hY : (collageIncl ES P).obj Y = 𝐐.obj ⟨ΘY⟩)
    (σ : (⟨ΘX⟩ : Cxt P.sig.tilde) ⟶ ⟨ΘY⟩)
    (hσ : 𝐐.map σ = eqToHom hX.symm ≫ (collageIncl ES P).map f ≫ eqToHom hY) :
    F.map f ≫ ctxLift sF ΘY (fun s y => F.map
        prE[hY, singleCxt (Term.var y), P4_47_sortEq ES P s]) =
      ctxLift sF ΘX (fun s y => F.map
        prE[hX, singleCxt (Term.var y), P4_47_sortEq ES P s]) ≫
      CtxHom.interp (⟨sF, op⟩ : P.sig.tilde.Structure C) σ := by
  refine ctxObj_hom_ext _ _ _ fun s y => ?_
  have hI : (collageIncl ES P).map f = eqToHom hX ≫ 𝐐.map σ ≫ eqToHom hY.symm := by
    rw [hσ]; simp
  have key : f ≫ prE[hY, singleCxt (Term.var y), P4_47_sortEq ES P s] =
      prE[hX, singleCxt ((σ y)), P4_47_sortEq ES P s] := by
    apply (collageIncl ES P).map_injective
    refine ((collageIncl ES P).map_comp _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) hI (P4_47_pr_map ES P hY (P4_47_sortEq ES P s) _)).trans ?_
    refine Eq.trans ?_ (P4_47_pr_map ES P hX (P4_47_sortEq ES P s) _).symm
    have e1 : 𝐐.map σ ≫ 𝐐.map (singleCxt (Term.var y)) = 𝐐.map (singleCxt ((σ y))) :=
      (𝐐.map_comp _ _).symm.trans (congrArg 𝐐.map (comp_singleCxt σ (Term.var y)))
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (𝐐.map σ), e1]
  have r1 : (ctxLift sF ΘX (fun s y => F.map
        prE[hX, singleCxt (Term.var y), P4_47_sortEq ES P s]) ≫
      CtxHom.interp (⟨sF, op⟩ : P.sig.tilde.Structure C) σ) ≫ ctxProj sF y =
      F.map prE[hX, singleCxt ((σ y)), P4_47_sortEq ES P s] :=
    (Category.assoc _ _ _).trans (by
      erw [CtxHom.interp_proj]
      exact P4_47_kl ES P F hX _ (fun s y => ctxLift_proj _ _ _) op hop (σ y))
  have r2 : (F.map f ≫ ctxLift sF ΘY (fun s y => F.map
        prE[hY, singleCxt (Term.var y), P4_47_sortEq ES P s])) ≫ ctxProj sF y =
      F.map (f ≫ prE[hY, singleCxt (Term.var y), P4_47_sortEq ES P s]) :=
    (Category.assoc _ _ _).trans ((congrArg (F.map f ≫ ·) (ctxLift_proj _ _ _)).trans
      (F.map_comp _ _).symm)
  exact r2.trans ((congrArg F.map key).trans r1.symm)

theorem P4_47_obj_chart [PreservesFiniteProducts ((presSchema ES P).ιT ⋙ F)] (X : Collage ES P) :
    ∃ (Θ : Ctx P.sig.tilde) (hX : (collageIncl ES P).obj X = 𝐐.obj ⟨Θ⟩),
      IsIso (ctxLift sF Θ (fun s y => F.map
        prE[hX, singleCxt (Term.var y), P4_47_sortEq ES P s])) := by
  rcases X with a | ΔQ
  · obtain ⟨⟨⟨Θ⟩⟩, v, hv⟩ := a
    change Θ = [v] at hv
    subst hv
    exact ⟨_, P4_47_entChart ES P v, P4_47_ent_iso ES P F v⟩
  · obtain ⟨⟨Δ⟩⟩ := ΔQ
    exact ⟨Δ.map Sum.inr, rfl, P4_47_ty_iso ES P F Δ⟩

end Ess

section Free

variable (C : Type v) [Category.{w} C]

/-- Finite-product-preserving functors `Cxt_Υ̃/E_Υ̃ ⥤ C`. -/
def IsFPFunctor : ObjectProperty (CxtE (fullEqns ES P) ⥤ C) :=
  fun G => PreservesFiniteProducts G

/-- Functors `P̃ ⥤ C` whose restriction to `𝒯` preserves finite products. -/
def IsTypeFP : ObjectProperty (Collage ES P ⥤ C) :=
  fun F => PreservesFiniteProducts ((presSchema ES P).ιT ⋙ F)

/-- Restriction along `collageIncl`: `G ↦ G ∘ collageIncl`. A product-preserving `G` restricts to
a functor on `P̃` whose restriction to `𝒯` preserves finite products. -/
def restrictFP : (IsFPFunctor ES P C).FullSubcategory ⥤ (IsTypeFP ES P C).FullSubcategory :=
  (IsTypeFP ES P C).lift
    ((IsFPFunctor ES P C).ι ⋙ (Functor.whiskeringLeft _ _ C).obj (collageIncl ES P))
    (fun G => by
      have : PreservesFiniteProducts G.obj := G.property
      exact comp_preservesFiniteProducts ((presSchema ES P).ιT ⋙ collageIncl ES P) G.obj)

/-- Paper l. 2413-2415 (P4.47, main claim): `Cxt_Υ̃/E_Υ̃` is the free completion of `P̃` under
finite products preserving the products of `𝒯`: for every `C` with finite products, restriction
along `P̃ ⥤ Cxt_Υ̃/E_Υ̃` is an equivalence
`FP(Cxt_Υ̃/E_Υ̃, C) ≃ {F : P̃ ⥤ C | F ∘ i_𝒯 preserves finite products}`. -/
theorem restrictFP_faithful : (restrictFP ES P C).Faithful where
  map_injective {A B} f g h := by
    let Q := (⟨PG, P⟩ : SchemaPres S)
    have key : ∀ s : P.sig.tilde.Srt,
        f.hom.app ((Quotient.functor (homRel (fullEqns ES P))).obj ⟨[s]⟩) =
          g.hom.app ((Quotient.functor (homRel (fullEqns ES P))).obj ⟨[s]⟩) := by
      intro s
      have := congrArg (fun k => k.hom.app (Q.sortObj ES s)) h
      cases s <;> exact this
    have : PreservesFiniteProducts B.obj := B.property
    have := Q_preservesFiniteProducts (fullEqns ES P)
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext Θ
    obtain ⟨⟨Γ⟩⟩ := Θ
    induction Γ with
    | nil =>
      have ht : IsTerminal ((Quotient.functor (homRel (fullEqns ES P)) ⋙ B.obj).obj
          (⟨[]⟩ : Cxt P.sig.tilde)) :=
        IsTerminal.isTerminalObj _ _ Cxt.nilIsTerminal
      exact ht.hom_ext _ _
    | cons s Γ ih =>
      refine (isLimitOfPreserves (Quotient.functor (homRel (fullEqns ES P)) ⋙ B.obj)
        (Cxt.concatIsLimit ⟨[s]⟩ ⟨Γ⟩)).hom_ext ?_
      rintro ⟨⟨⟩⟩
      · have n1 := f.hom.naturality
          ((Quotient.functor (homRel (fullEqns ES P))).map (Cxt.fst ⟨[s]⟩ ⟨Γ⟩))
        have n2 := g.hom.naturality
          ((Quotient.functor (homRel (fullEqns ES P))).map (Cxt.fst ⟨[s]⟩ ⟨Γ⟩))
        exact n1.symm.trans ((congrArg (fun k => _ ≫ k) (key s)).trans n2)
      · have n1 := f.hom.naturality
          ((Quotient.functor (homRel (fullEqns ES P))).map (Cxt.snd ⟨[s]⟩ ⟨Γ⟩))
        have n2 := g.hom.naturality
          ((Quotient.functor (homRel (fullEqns ES P))).map (Cxt.snd ⟨[s]⟩ ⟨Γ⟩))
        exact n1.symm.trans ((congrArg (fun k => _ ≫ k) ih).trans n2)

theorem restrictFP_full [HasFiniteProducts C] : (restrictFP ES P C).Full where
  map_surjective {A B} θ := by
    let Q := (⟨PG, P⟩ : SchemaPres S)
    haveI : PreservesFiniteProducts A.obj := A.property
    haveI : PreservesFiniteProducts B.obj := B.property
    haveI := Q_preservesFiniteProducts (fullEqns ES P)
    haveI := Q_preservesFiniteProducts ES
    haveI : PreservesFiniteProducts (Q.ιTy ES) :=
      CxtE.mapK_preservesFiniteProducts _ (inclSig_resp ES P)
    -- `θ` as a transformation of restrictions along the `SchemaPres` collage functor
    obtain ⟨φ, hφe, hφt⟩ : ∃ φ : Q.collageIncl ES ⋙ A.obj ⟶ Q.collageIncl ES ⋙ B.obj,
        (∀ c, φ.app (.ent c) = θ.hom.app (.ent c)) ∧
          (∀ t, φ.app (.ty t) = θ.hom.app (.ty t)) := by
      refine ⟨{ app := fun X => match X with
                  | .ent c => θ.hom.app (.ent c)
                  | .ty t => θ.hom.app (.ty t)
                naturality := ?_ }, fun _ => rfl, fun _ => rfl⟩
      rintro (c | t) (d | t') m
      · exact θ.hom.naturality m
      · exact θ.hom.naturality m
      · exact PEmpty.elim m
      · exact θ.hom.naturality m
    have hex : ∀ Θ : Ctx P.sig.tilde, ∃ a : A.obj.obj
        ((Quotient.functor (homRel (fullEqns ES P))).obj ⟨Θ⟩) ⟶
          B.obj.obj ((Quotient.functor (homRel (fullEqns ES P))).obj ⟨Θ⟩),
        ∀ (s : P.sig.tilde.Srt) (v : Var Θ s), a ≫ B.obj.map (Q.R6_7_proj ES v) =
          A.obj.map (Q.R6_7_proj ES v) ≫ φ.app (Q.sortObj ES s) := by
      intro Θ
      obtain ⟨u, hu⟩ := P4_47_ex (Quotient.functor (homRel (fullEqns ES P)) ⋙ B.obj) Θ
        (fun s v => (A.obj.map (Q.R6_7_proj ES v) ≫ φ.app (Q.sortObj ES s)) ≫
          B.obj.map (eqToHom (Q.R6_7_collageObj_sortObj ES s)))
      refine ⟨u, fun s v => ?_⟩
      have e : B.obj.map (Q.R6_7_proj ES v) =
          B.obj.map ((Quotient.functor (homRel (fullEqns ES P))).map
            (show (⟨Θ⟩ : Cxt P.sig.tilde) ⟶ ⟨[s]⟩ from CtxHom.proj v)) ≫
            B.obj.map (eqToHom (Q.R6_7_collageObj_sortObj ES s).symm) := B.obj.map_comp _ _
      refine ((congrArg (u ≫ ·) e).trans (Category.assoc _ _ _).symm).trans ?_
      refine (congrArg (· ≫ B.obj.map (eqToHom (Q.R6_7_collageObj_sortObj ES s).symm))
        (hu s v)).trans ?_
      exact P4_47_eqToHom_cancel B.obj _ _
    choose α hα using hex
    have jmB : ∀ (Θ : Ctx P.sig.tilde) {X : C}
        (u u' : X ⟶ B.obj.obj ((Quotient.functor (homRel (fullEqns ES P))).obj ⟨Θ⟩)),
        (∀ (s : P.sig.tilde.Srt) (v : Var Θ s),
          u ≫ B.obj.map (Q.R6_7_proj ES v) = u' ≫ B.obj.map (Q.R6_7_proj ES v)) → u = u' := by
      intro Θ X u u' h
      refine P4_47_jm (Quotient.functor (homRel (fullEqns ES P)) ⋙ B.obj) Θ u u' fun s v => ?_
      have h1 := h s v
      simp only [SchemaPres.R6_7_proj, Functor.map_comp, ← Category.assoc] at h1
      exact (cancel_mono _).1 h1
    have hatom : ∀ (Θ : Ctx P.sig.tilde) (s s'' : P.sig.tilde.Srt) (v : Var Θ s)
        (m : Q.sortObj ES s ⟶ Q.sortObj ES s''),
        A.obj.map (Q.R6_7_proj ES v ≫ Q.collageMap ES m) ≫ φ.app (Q.sortObj ES s'') =
          α Θ ≫ B.obj.map (Q.R6_7_proj ES v ≫ Q.collageMap ES m) := by
      intro Θ s s'' v m
      have n : A.obj.map (Q.collageMap ES m) ≫ φ.app (Q.sortObj ES s'') =
          φ.app (Q.sortObj ES s) ≫ B.obj.map (Q.collageMap ES m) := φ.naturality m
      refine ((congrArg (· ≫ φ.app (Q.sortObj ES s'')) (A.obj.map_comp _ _)).trans
        (Category.assoc _ _ _)).trans ?_
      refine (congrArg (A.obj.map (Q.R6_7_proj ES v) ≫ ·) n).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ B.obj.map (Q.collageMap ES m)) (hα Θ s v).symm).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (α Θ ≫ ·) (B.obj.map_comp _ _).symm)
    have key : ∀ (Θ : Ctx P.sig.tilde) (s : P.sig.tilde.Srt)
        (f : (Quotient.functor (homRel (fullEqns ES P))).obj ⟨Θ⟩ ⟶
          Q.collageObj ES (Q.sortObj ES s)),
        A.obj.map f ≫ φ.app (Q.sortObj ES s) = α Θ ≫ B.obj.map f := by
      intro Θ s f
      cases s with
      | inl b =>
        obtain ⟨c, v, g, rfl⟩ := Q.R6_7_term_ent ES Θ b f
        exact hatom Θ _ _ v g
      | inr τ =>
        obtain ⟨Δ, σ, lift, rfl, hy⟩ := Q.R6_7_term_ty ES Θ τ f
        have hlift : A.obj.map lift ≫
            φ.app (Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)) =
              α Θ ≫ B.obj.map lift := by
          refine P4_47_jm (Quotient.functor (homRel ES) ⋙ Q.ιTy ES ⋙ B.obj) Δ _ _
            fun s' y => ?_
          obtain ⟨s, v, m, hm⟩ := hy y
          have n : A.obj.map ((Q.ιTy ES).map ((Quotient.functor (homRel ES)).map
                (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y))) ≫
              φ.app (Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨[s']⟩)) =
              φ.app (Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)) ≫
                B.obj.map ((Q.ιTy ES).map ((Quotient.functor (homRel ES)).map
                  (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y))) :=
            φ.naturality (X := Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
              (Y := Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨[s']⟩))
              ((Quotient.functor (homRel ES)).map
                (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y))
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (A.obj.map lift ≫ ·) n.symm).trans ?_
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (· ≫ φ.app (Schema.Collage.ty
            ((Quotient.functor (homRel ES)).obj ⟨[s']⟩))) (A.obj.map_comp _ _).symm).trans ?_
          refine (congrArg (fun k => A.obj.map k ≫ φ.app (Schema.Collage.ty
            ((Quotient.functor (homRel ES)).obj ⟨[s']⟩))) hm).trans ?_
          refine (hatom Θ s (.inr s') v m).trans ?_
          refine (congrArg (fun k => α Θ ≫ B.obj.map k) hm.symm).trans ?_
          exact (congrArg (α Θ ≫ ·) (B.obj.map_comp _ _)).trans (Category.assoc _ _ _).symm
        have n2 : A.obj.map ((Q.ιTy ES).map σ) ≫
            φ.app (Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)) =
            φ.app (Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩)) ≫
              B.obj.map ((Q.ιTy ES).map σ) :=
          φ.naturality (X := Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
            (Y := Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨[τ]⟩)) σ
        refine ((congrArg (· ≫ φ.app (Q.sortObj ES (.inr τ))) (A.obj.map_comp _ _)).trans
          (Category.assoc _ _ _)).trans ?_
        refine (congrArg (A.obj.map lift ≫ ·) n2).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ B.obj.map ((Q.ιTy ES).map σ)) hlift).trans ?_
        exact (Category.assoc _ _ _).trans (congrArg (α Θ ≫ ·) (B.obj.map_comp _ _).symm)
    let η : A.obj ⟶ B.obj :=
      { app := fun X => α X.as.ctx
        naturality := by
          intro X Y g
          obtain ⟨⟨Γ⟩⟩ := X
          obtain ⟨⟨Δ⟩⟩ := Y
          obtain ⟨σ, rfl⟩ : ∃ σ : (⟨Γ⟩ : Cxt P.sig.tilde) ⟶ ⟨Δ⟩,
              (Quotient.functor (homRel (fullEqns ES P))).map σ = g :=
            ⟨Quot.out g, Quot.out_eq g⟩
          show A.obj.map _ ≫ α Δ = α Γ ≫ B.obj.map _
          refine jmB Δ _ _ fun s y => ?_
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (A.obj.map _ ≫ ·) (hα Δ s y)).trans ?_
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (· ≫ φ.app (Q.sortObj ES s)) (A.obj.map_comp _ _).symm).trans ?_
          refine (key Γ s _).trans ?_
          exact (congrArg (α Γ ≫ ·) (B.obj.map_comp _ _)).trans (Category.assoc _ _ _).symm }
    have hpz : ∀ a, Q.R6_7_proj ES (Var.zero : Var ([Sum.inl a] : Ctx P.sig.tilde) (Sum.inl a)) =
        𝟙 _ := by
      intro a
      have h1 : (show (⟨[Sum.inl a]⟩ : Cxt P.sig.tilde) ⟶ ⟨[Sum.inl a]⟩ from
          CtxHom.proj Var.zero) = 𝟙 _ := proj_zero_eq _
      exact ((congrArg (· ≫ eqToHom (Q.R6_7_collageObj_sortObj ES (.inl a)).symm)
        ((congrArg (Quotient.functor (homRel (fullEqns ES P))).map h1).trans
          ((Quotient.functor (homRel (fullEqns ES P))).map_id _))).trans
        (Category.id_comp _)).trans (eqToHom_refl _ _)
    refine ⟨ObjectProperty.homMk η, ?_⟩
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext c
    cases c with
    | ent e =>
      obtain ⟨⟨⟨Θ⟩⟩, a, ha⟩ := e
      change Θ = [a] at ha
      subst ha
      refine Eq.trans ?_ (hφe _)
      have hz := hpz a
      have h := hα [Sum.inl a] (Sum.inl a) Var.zero
      have e1 : α [Sum.inl a] ≫ B.obj.map (Q.R6_7_proj ES Var.zero) = α [Sum.inl a] := 
        (congrArg (fun k => α [Sum.inl a] ≫ B.obj.map k) hz).trans
          ((congrArg (α [Sum.inl a] ≫ ·) (B.obj.map_id _)).trans (Category.comp_id _))
      exact e1.symm.trans (h.trans ((congrArg (fun k => A.obj.map k ≫
        φ.app (Q.sortObj ES (.inl a))) hz).trans ((congrArg (· ≫ φ.app (Q.sortObj ES (.inl a)))
          (A.obj.map_id _)).trans (Category.id_comp _))))
    | ty t =>
      obtain ⟨⟨Δ⟩⟩ := t
      refine Eq.trans ?_ (hφt _)
      show α (Δ.map Sum.inr) = φ.app (Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
      refine P4_47_jm (Quotient.functor (homRel ES) ⋙ Q.ιTy ES ⋙ B.obj) Δ _ _ fun s' y => ?_
      rw [Functor.comp_map, Functor.comp_map]
      have n := φ.naturality (X := Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨Δ⟩))
        (Y := Schema.Collage.ty ((Quotient.functor (homRel ES)).obj ⟨[s']⟩))
        ((Quotient.functor (homRel ES)).map (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y))
      have k := key (Δ.map Sum.inr) (Sum.inr s') ((Q.ιTy ES).map
        ((Quotient.functor (homRel ES)).map (show (⟨Δ⟩ : Cxt S) ⟶ ⟨[s']⟩ from CtxHom.proj y)))
      exact k.symm.trans n

section EssFinal

open MonoidalCategory CartesianMonoidalCategory AlgDB.FunctorialSemantics

local notation "𝐐" => Quotient.functor (homRel (fullEqns ES P))
local notation "prE[" hX ", " σ ", " hY "]" =>
  (collageIncl ES P).preimage (eqToHom hX ≫ (Quotient.functor (homRel (fullEqns ES P))).map σ ≫
    eqToHom (Eq.symm hY))

theorem restrictFP_essSurj [HasFiniteProducts C] : (restrictFP ES P C).EssSurj := by
  letI := CartesianMonoidalCategory.ofHasFiniteProducts (C := C)
  refine ⟨fun Y => ?_⟩
  obtain ⟨F, hF⟩ := Y
  have hF' : PreservesFiniteProducts ((presSchema ES P).ιT ⋙ F) := hF
  obtain ⟨op, hop, hM⟩ := P4_47_model ES P F
  let M : Signature.Model C (fullEqns ES P) := ⟨⟨(fun s : P.sig.tilde.Srt => F.obj ((⟨PG, P⟩ : SchemaPres S).sortObj ES s)), op⟩, hM⟩
  have hG : IsFPFunctor ES P C (Signature.Model.toFunctor M) :=
    Signature.Model.preservesFiniteProducts_toFunctor M
  refine ⟨⟨Signature.Model.toFunctor M, hG⟩, ⟨?_⟩⟩
  choose Θ hX hiso using P4_47_obj_chart ES P F
  refine ObjectProperty.isoMk _ ?_
  refine NatIso.ofComponents (fun X => ?_) ?_
  · haveI := hiso X
    exact (eqToIso (congrArg (Signature.Model.toFunctor M).obj (hX X))) ≪≫
      (asIso (ctxLift (fun s : P.sig.tilde.Srt => F.obj ((⟨PG, P⟩ : SchemaPres S).sortObj ES s)) (Θ X) (fun s y => F.map
        prE[hX X, singleCxt (Term.var y), P4_47_sortEq ES P s]))).symm
  · intro X Y f
    obtain ⟨σ, hσ⟩ := (Quotient.functor (homRel (fullEqns ES P))).map_surjective
      (eqToHom (hX X).symm ≫ (collageIncl ES P).map f ≫ eqToHom (hX Y))
    have core := P4_47_nat_core ES P F op hop f (hX X) (hX Y) σ hσ
    haveI := hiso X
    haveI := hiso Y
    have hf : (collageIncl ES P).map f = eqToHom (hX X) ≫ (Quotient.functor (homRel (fullEqns ES P))).map σ ≫
        eqToHom (hX Y).symm := by rw [hσ]; simp
    change (Signature.Model.toFunctor M).map ((collageIncl ES P).map f) ≫ _ = _ ≫ F.map f
    rw [hf]
    dsimp only [Iso.trans, Iso.symm, eqToIso, asIso]
    simp only [Functor.map_comp, eqToHom_map]
    erw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc]
    erw [eqToHom_refl, Category.id_comp]
    congr 1
    refine (@IsIso.comp_inv_eq _ _ _ _ _ _ (hiso Y) _ _).2 ?_
    erw [Category.assoc, core]
    exact (@IsIso.inv_hom_id_assoc _ _ _ _ _ (hiso X) _ _).symm

end EssFinal

theorem P4_47_free [HasFiniteProducts C] : (restrictFP ES P C).IsEquivalence := by
  have := restrictFP_faithful ES P C
  have := restrictFP_full ES P C
  have := restrictFP_essSurj ES P C
  exact {}

end Free

/-- Paper l. 2415-2418 (P4.47, second claim): `(Cxt_Υ̃/E_Υ̃)-Alg` is equivalent to the
category of functors `P̃ → Set` whose restriction to `𝒯` preserves finite products. The functor
is restriction along `collageIncl` (`P4_47_alg_functor`). -/
noncomputable def P4_47_alg : Alg (CxtE (fullEqns ES P)) ≌ Instance (presSchema ES P) :=
  haveI := P4_47_free ES P (Type u)
  (restrictFP ES P (Type u)).asEquivalence

/-- The equivalence `P4_47_alg` is restriction along `P̃ ⥤ Cxt_Υ̃/E_Υ̃`. -/
theorem P4_47_alg_functor (A : Alg (CxtE (fullEqns ES P))) :
    ((P4_47_alg ES P).functor.obj A).obj = collageIncl ES P ⋙ A.obj := rfl

end ProfPresentation

end AlgDB.Syntax
