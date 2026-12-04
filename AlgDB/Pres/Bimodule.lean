import AlgDB.Pres.Instance
import AlgDB.Paper.DB_5
import AlgDB.Syntax.ConsReduct
import AlgDB.Syntax.ConsPure

/-!
# [PRES] bimodule presentations (Def 8.38)

Paper, Definition 8.38, l.5451-5482 (paraphrased; `ref/paper.txt`). A bimodule signature Ω from Ξ to Ξ' is a
pair (Ω_e, Ω_o): Ω_e is a profunctor signature from G_Ξ to G_Ξ', and Ω_o is one from G_Ξ to Σ. Ω has an associated
algebraic signature Ω̃ with the combined sorts and symbols listed in the definition. A set E_Ω of equations over Ω̃ is
a set of bimodule equations when each equation has a singleton context (x : s), with s an entity sort of Ξ and the
result sort an entity sort of Ξ' or a sort of S_Σ. The bimodule M = κ[Ω]/E_Ω takes M(r, r') to be the hom-set of the
quotient category Cxt_Ω̃/E_Ω̃ between r and r', with functorial action given by substitution.

Reading flag: `E_Ω̃` as printed omits the typeside equations `E_Σ`; they are implicit (both
schemas live over `Type = Cxt_Σ/E_Σ`, Def 5.6, and without them `M(τ, τ')` would be
`Cxt_Σ(τ, τ')` rather than `Type(τ, τ')`, so no `α_M`). Here `Etot` includes them, through each
schema's `Etot`.

The project's bimodules are the weak ones of Def B.5 (`AlgDB.Bimodule`), so the presented
bimodule carries `α_M : M ∘ i_Tᵒᵖ ≅ y ∘ i_Tᵒᵖ`, obtained from conservativity of `Ω̃` over `Σ`.
-/

universe u v

namespace AlgDB.Syntax

open CategoryTheory Limits Opposite

variable {S : Signature.{u}}

/-- A bimodule signature `Ω = (Ω_e, Ω_o)` from `Ξ` to `Ξ'` (Def 8.38). -/
structure BimodSig (P P' : SchemaPres S) where
  /-- `Ω_e` : a profunctor signature from `G_Ξ` to `G_Ξ'` -/
  Ωe : ProfSig P.V (Signature.ofQuiver P'.V)
  /-- `Ω_o` : a profunctor signature from `G_Ξ` to `Σ` -/
  Ωo : ProfSig P.V S

namespace BimodSig

variable {P P' : SchemaPres S} (Ω : BimodSig P P')

/-- The associated signature `Ω̃`: sorts `(G_Ξ)₀ ⊔ (G_Ξ')₀ ⊔ S_Σ`, symbols
`(G_Ξ)₁ ⊔ (G_Ξ')₁ ⊔ Φ_Σ ⊔ Υ_Ξ ⊔ Υ_Ξ' ⊔ Ω_e ⊔ Ω_o`. -/
def tilde : Signature.{u} where
  Srt := P.V ⊕ P'.V ⊕ S.Srt
  Sym := (Σ (a b : P.V), a ⟶ b) ⊕ (Σ (a b : P'.V), a ⟶ b) ⊕ S.Sym ⊕ P.prof.sig.Att ⊕ P'.prof.sig.Att ⊕
    Ω.Ωe.Att ⊕ Ω.Ωo.Att
  dom
    | .inl e => [.inl e.1]
    | .inr (.inl e) => [.inr (.inl e.1)]
    | .inr (.inr (.inl f)) => (S.dom f).map (fun τ => .inr (.inr τ))
    | .inr (.inr (.inr (.inl att))) => [.inl (P.prof.sig.src att)]
    | .inr (.inr (.inr (.inr (.inl att)))) => [.inr (.inl (P'.prof.sig.src att))]
    | .inr (.inr (.inr (.inr (.inr (.inl ω))))) => [.inl (Ω.Ωe.src ω)]
    | .inr (.inr (.inr (.inr (.inr (.inr ω))))) => [.inl (Ω.Ωo.src ω)]
  cod
    | .inl e => .inl e.2.1
    | .inr (.inl e) => .inr (.inl e.2.1)
    | .inr (.inr (.inl f)) => .inr (.inr (S.cod f))
    | .inr (.inr (.inr (.inl att))) => .inr (.inr (P.prof.sig.tgt att))
    | .inr (.inr (.inr (.inr (.inl att)))) => .inr (.inr (P'.prof.sig.tgt att))
    | .inr (.inr (.inr (.inr (.inr (.inl ω))))) => .inr (.inl (Ω.Ωe.tgt ω))
    | .inr (.inr (.inr (.inr (.inr (.inr ω))))) => .inr (.inr (Ω.Ωo.tgt ω))

/-- `Ξ̃ → Ω̃` on sorts. -/
def inclLSrt : P.sig.Srt → Ω.tilde.Srt
  | .inl a => .inl a
  | .inr τ => .inr (.inr τ)

/-- `Ξ̃' → Ω̃` on sorts. -/
def inclRSrt : P'.sig.Srt → Ω.tilde.Srt
  | .inl a => .inr (.inl a)
  | .inr τ => .inr (.inr τ)

/-- `Ξ̃ → Ω̃` on symbols. -/
def inclLSym : P.sig.Sym → Ω.tilde.Sym
  | .inl e => .inl e
  | .inr (.inl att) => .inr (.inr (.inr (.inl att)))
  | .inr (.inr f) => .inr (.inr (.inl f))

/-- `Ξ̃' → Ω̃` on symbols. -/
def inclRSym : P'.sig.Sym → Ω.tilde.Sym
  | .inl e => .inr (.inl e)
  | .inr (.inl att) => .inr (.inr (.inr (.inr (.inl att))))
  | .inr (.inr f) => .inr (.inr (.inl f))

theorem inclL_map_dom (f : P.sig.Sym) :
    Ω.tilde.dom (Ω.inclLSym f) = (P.sig.dom f).map Ω.inclLSrt := by
  rcases f with e | att | f
  · rfl
  · rfl
  · exact (List.map_map (g := Ω.inclLSrt) (f := Sum.inr) (l := S.dom f)).symm

theorem inclL_map_cod (f : P.sig.Sym) : Ω.tilde.cod (Ω.inclLSym f) = Ω.inclLSrt (P.sig.cod f) := by
  rcases f with e | att | f <;> rfl

theorem inclR_map_dom (f : P'.sig.Sym) :
    Ω.tilde.dom (Ω.inclRSym f) = (P'.sig.dom f).map Ω.inclRSrt := by
  rcases f with e | att | f
  · rfl
  · rfl
  · exact (List.map_map (g := Ω.inclRSrt) (f := Sum.inr) (l := S.dom f)).symm

theorem inclR_map_cod (f : P'.sig.Sym) : Ω.tilde.cod (Ω.inclRSym f) = Ω.inclRSrt (P'.sig.cod f) := by
  rcases f with e | att | f <;> rfl

/-- The inclusion `Ξ̃ → Ω̃` in `ASig`. -/
def inclL : P.sig ⟶ Ω.tilde where
  onSrt := Ω.inclLSrt
  onSym := Ω.inclLSym
  map_dom := Ω.inclL_map_dom
  map_cod := Ω.inclL_map_cod

/-- The inclusion `Ξ̃' → Ω̃` in `ASig`. -/
def inclR : P'.sig ⟶ Ω.tilde where
  onSrt := Ω.inclRSrt
  onSym := Ω.inclRSym
  map_dom := Ω.inclR_map_dom
  map_cod := Ω.inclR_map_cod

/-- `e` is a bimodule equation: context `(x : s)` with `s ∈ (G_Ξ)₀`, sort in `(G_Ξ')₀ ⊔ S_Σ`. -/
def IsBimodEquation (e : Equation Ω.tilde) : Prop :=
  (∃ a : P.V, e.ctx = [.inl a]) ∧ ∃ s' : P'.V ⊕ S.Srt, e.srt = .inr s'

end BimodSig

/-- A bimodule presentation `(Ω, E_Ω)` from `P` to `P'` (Def 8.38). -/
structure BimodPres (P P' : SchemaPres S) where
  /-- the bimodule signature -/
  sig : BimodSig P P'
  /-- the bimodule equations -/
  eqns : Set (Equation sig.tilde)
  bimod : ∀ e ∈ eqns, sig.IsBimodEquation e

namespace BimodPres

variable (ES : Set (Equation S)) {P P' : SchemaPres S} (B : BimodPres P P')

/-- `E_Ω̃ = (E_e ∪ E_Σ ∪ E_o) ∪ (E'_e ∪ E_Σ ∪ E'_o) ∪ E_Ω` (`E_Σ` made explicit, see header). -/
def Etot : Set (Equation B.sig.tilde) :=
  Equation.translateK (Signature.Hom.toKHom B.sig.inclL) '' P.Etot ES ∪
    Equation.translateK (Signature.Hom.toKHom B.sig.inclR) '' P'.Etot ES ∪ B.eqns

theorem respects_L : (Signature.Hom.toKHom B.sig.inclL).Resp (P.Etot ES) (B.Etot ES) := by
  intro e he
  exact Provable.ax (e.translateK (Signature.Hom.toKHom B.sig.inclL)) (Or.inl (Or.inl ⟨e, he, rfl⟩))

theorem respects_R : (Signature.Hom.toKHom B.sig.inclR).Resp (P'.Etot ES) (B.Etot ES) := by
  intro e he
  exact Provable.ax (e.translateK (Signature.Hom.toKHom B.sig.inclR)) (Or.inl (Or.inr ⟨e, he, rfl⟩))

/-- `Cxt_Ξ̃/Etot ⥤ Cxt_Ω̃/E_Ω̃`. -/
def ιL : CxtE (P.Etot ES) ⥤ CxtE (B.Etot ES) := CxtE.mapK _ (B.respects_L ES)

/-- `Cxt_Ξ̃'/Etot' ⥤ Cxt_Ω̃/E_Ω̃`. -/
def ιR : CxtE (P'.Etot ES) ⥤ CxtE (B.Etot ES) := CxtE.mapK _ (B.respects_R ES)

/-- `M(r, r') = (Cxt_Ω̃/E_Ω̃)(r, r')`, functorial by substitution (Def 8.38). -/
def Mfun : (P.schema ES).Collageᵒᵖ ⥤ (P'.schema ES).Collage ⥤ Type u :=
  (P.collageIncl ES ⋙ B.ιL ES).op ⋙ coyoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj (P'.collageIncl ES ⋙ B.ιR ES)

theorem Mfun_isInstance (r : (P.schema ES).Collageᵒᵖ) :
    IsInstance (P'.schema ES) ((B.Mfun ES).obj r) := by
  have h1 : PreservesFiniteProducts (P'.ιTy ES) :=
    CxtE.mapK_preservesFiniteProducts _ _
  have h2 : PreservesFiniteProducts (B.ιR ES) :=
    CxtE.mapK_preservesFiniteProducts _ _
  have h3 : PreservesFiniteProducts (coyoneda.obj (op ((B.ιL ES).obj ((P.collageIncl ES).obj r.unop)))) :=
    inferInstance
  have h4 : PreservesFiniteProducts ((P'.schema ES).ιT ⋙ P'.collageIncl ES ⋙ B.ιR ES) := by
    show PreservesFiniteProducts (P'.ιTy ES ⋙ B.ιR ES)
    infer_instance
  exact comp_preservesFiniteProducts ((P'.schema ES).ιT ⋙ P'.collageIncl ES ⋙ B.ιR ES)
    (coyoneda.obj (op ((B.ιL ES).obj ((P.collageIncl ES).obj r.unop))))

/-- The presented bimodule's underlying functor `R̃ᵒᵖ ⥤ S-Inst`. -/
def M : (P.schema ES).Collageᵒᵖ ⥤ Instance (P'.schema ES) :=
  ObjectProperty.lift _ (B.Mfun ES) (B.Mfun_isInstance ES)

/-- sort splitting of `Ω̃` along `Ξ̃' → Ω̃` -/
def spR : B.sig.tilde.Srt ≃ P'.sig.Srt ⊕ P.V where
  toFun
    | .inl a => .inr a
    | .inr (.inl b) => .inl (.inl b)
    | .inr (.inr τ) => .inl (.inr τ)
  invFun
    | .inr a => .inl a
    | .inl (.inl b) => .inr (.inl b)
    | .inl (.inr τ) => .inr (.inr τ)
  left_inv := by rintro (a | b | τ) <;> rfl
  right_inv := by rintro ((b | τ) | a) <;> rfl

theorem inclRSym_inj : Function.Injective B.sig.inclRSym := by
  rintro (e | att | f) (e' | att' | f') h <;>
    cases h <;> rfl

noncomputable def consDataR : ConsData B.sig.inclR where
  N := P.V
  sp := B.spR
  hsp := by rintro (b | τ) <;> rfl
  hsym := B.inclRSym_inj
  Z := fun _ => PEmpty
  zop := by
    rintro Q (e | e | f | att | att' | ω | ω') hf ρ
    · exact (ρ (Var.zero) : PEmpty).elim
    · exact absurd rfl (hf (.inl e))
    · exact absurd rfl (hf (.inr (.inr f)))
    · exact (ρ (Var.zero) : PEmpty).elim
    · exact absurd rfl (hf (.inr (.inl att')))
    · exact (ρ (Var.zero) : PEmpty).elim
    · exact (ρ (Var.zero) : PEmpty).elim

theorem hleftR : ∀ f : B.sig.tilde.Sym, (∀ g, B.sig.inclR.onSym g ≠ f) →
    ∃ (n : P.V) (_ : Var (B.sig.tilde.dom f) (B.spR.symm (Sum.inr n))), True := by
  rintro (e | e | f | att | att' | ω | ω') hf
  · exact ⟨e.1, Var.zero, trivial⟩
  · exact absurd rfl (hf (.inl e))
  · exact absurd rfl (hf (.inr (.inr f)))
  · exact ⟨_, Var.zero, trivial⟩
  · exact absurd rfl (hf (.inr (.inl att')))
  · exact ⟨_, Var.zero, trivial⟩
  · exact ⟨_, Var.zero, trivial⟩

theorem pureR (Γ : Ctx P'.sig) (s : P'.sig.Srt)
    (t : Term B.sig.tilde (Γ.map B.sig.inclR.onSrt) (B.sig.inclR.onSrt s)) :
    ∃ u : Term P'.sig Γ s, u.translateV (Signature.Hom.toKHom B.sig.inclR) = t :=
  (pure_general B.sig.inclR B.spR (by rintro (b | τ) <;> rfl) B.hleftR t s rfl).imp
    fun _ h => eq_of_heq h


theorem sat_empty_var (E : Set (Equation P'.sig)) (Γ : Ctx P'.sig) (q : Equation B.sig.tilde)
    (a : P.V) (x : Var q.ctx (.inl a)) (ρ : Env ((consDataR B).model E Γ).car q.ctx) :
    Term.eval ((consDataR B).model E Γ) ρ q.lhs = Term.eval ((consDataR B).model E Γ) ρ q.rhs :=
  (PEmpty.elim (ρ x : PEmpty))

theorem sat_empty_srt (E : Set (Equation P'.sig)) (Γ : Ctx P'.sig) (q : Equation B.sig.tilde)
    (a : P.V) (h : q.srt = .inl a) (ρ : Env ((consDataR B).model E Γ).car q.ctx) :
    Term.eval ((consDataR B).model E Γ) ρ q.lhs = Term.eval ((consDataR B).model E Γ) ρ q.rhs := by
  have : Subsingleton (((consDataR B).model E Γ).car q.srt) := by
    rw [h]; exact ⟨fun x _ => PEmpty.elim (x : PEmpty)⟩
  exact @Subsingleton.elim _ this _ _

theorem hER (Γ : Ctx P'.sig) : ((consDataR B).model (P'.Etot ES) Γ).Sat (B.Etot ES) := by
  intro q hq ρ
  rcases hq with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | hq
  · rcases he with (⟨e0, h0, rfl⟩ | ⟨e0, h0, rfl⟩) | ho
    · exact sat_empty_srt B _ Γ _ e0.srt rfl ρ
    · have h1 : e0.translateK (Signature.Hom.toKHom P'.prof.sig.inclSig) ∈ P'.Etot ES :=
        Or.inl (Or.inr ⟨e0, h0, rfl⟩)
      have h2 := (sat_reduct_iff B.sig.inclR ((consDataR B).model (P'.Etot ES) Γ)
        (e0.translateK (Signature.Hom.toKHom P'.prof.sig.inclSig))).1
        (fun ρ => ConsData.sat_img _ _ Γ h1 ρ)
      have h3 := (sat_reduct_iff P'.prof.sig.inclSig
        (((consDataR B).model (P'.Etot ES) Γ).reduct B.sig.inclR) e0).1 h2
      have hEq : (((consDataR B).model (P'.Etot ES) Γ).reduct B.sig.inclL).reduct
            P.prof.sig.inclSig =
          (((consDataR B).model (P'.Etot ES) Γ).reduct B.sig.inclR).reduct P'.prof.sig.inclSig := by
        rw [Interp.reduct_comp, Interp.reduct_comp]
        congr 1
      refine (sat_reduct_iff B.sig.inclL ((consDataR B).model (P'.Etot ES) Γ) _).2 ?_ ρ
      refine (sat_reduct_iff P.prof.sig.inclSig
        (((consDataR B).model (P'.Etot ES) Γ).reduct B.sig.inclL) e0).2 ?_
      rw [hEq]; exact h3
    · obtain ⟨⟨a, ha⟩, _⟩ := P.prof.isProf e ho
      have x : Var (e.ctx.map B.sig.inclLSrt) (.inl a) := by rw [ha]; exact Var.zero
      exact sat_empty_var B _ Γ _ a x ρ
  · exact ConsData.sat_img _ _ Γ he ρ
  · obtain ⟨⟨a, ha⟩, _⟩ := B.bimod q hq
    have x : Var q.ctx (.inl a) := by rw [ha]; exact Var.zero
    exact sat_empty_var B _ Γ q a x ρ

/-- (b) Conservativity: `Ω̃` adds no arrows or equations between `Ξ̃'`-contexts, so the collage
of `P'` embeds fully faithfully in `Cxt_Ω̃/E_Ω̃` (this is what makes `α_M` exist). -/
theorem ιR_fullyFaithful : Nonempty (P'.collageIncl ES ⋙ B.ιR ES).FullyFaithful := by
  obtain ⟨hfull, hfaith⟩ := conservative_core B.sig.inclR (B.respects_R ES) (consDataR B)
    (pureR B) (hER ES B)
  haveI : (B.ιR ES).Full := hfull
  haveI : (B.ιR ES).Faithful := hfaith
  obtain ⟨ff⟩ := P'.collageIncl_fullyFaithful ES
  exact ⟨ff.comp (Functor.FullyFaithful.ofFullyFaithful (B.ιR ES))⟩


def coyoWhisk {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D] (G : C ⥤ D)
    (ff : G.FullyFaithful) :
    G.op ⋙ coyoneda ⋙ (Functor.whiskeringLeft C D (Type v)).obj G ≅ coyoneda :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents
      (fun c => (ff.homEquiv (X := a.unop) (Y := c)).symm.toIso)
      (by intro c c' g; ext f; apply ff.map_injective; simp [Equiv.toIso]))
    (by intro a a' g; ext c f; apply ff.map_injective; simp [Equiv.toIso])

theorem toKHom_comp' {U V T : Signature.{u}} (F : Signature.Hom U V) (G : Signature.Hom V T) :
    (Signature.Hom.toKHom F).comp (Signature.Hom.toKHom G) =
      Signature.Hom.toKHom (F ≫ G : U ⟶ T) := by
  show KHom.mk _ _ = KHom.mk _ _
  congr 1
  funext f
  show Term.translate (Signature.Hom.toKHom G) _ (cast _ (Term.app (F.onSym f) _)) = cast _ _
  -- step A: drop the outer cast
  have hA : ∀ (b : V.Srt) (c : V.cod (F.onSym f) = b)
      (X : Term V ((U.dom f).map F.onSrt) (V.cod (F.onSym f))),
      HEq (Term.translate (Signature.Hom.toKHom G)
        (fun _ y => Term.var (Var.mapComp F.onSrt G.onSrt (U.dom f) y))
        (cast (congrArg (Term V _) c) X)) (Term.translate (Signature.Hom.toKHom G)
        (fun _ y => Term.var (Var.mapComp F.onSrt G.onSrt (U.dom f) y)) X) := by
    intro b c X; subst c; exact HEq.rfl
  refine eq_of_heq ((hA _ (F.map_cod f) _).trans ?_)
  refine HEq.trans ?_ (cast_heq _ _).symm
  show HEq (Term.subst (cast _ (Term.app (G.onSym (F.onSym f)) _)) _) _
  erw [subst_castApp (G.onSym (F.onSym f)) (G.map_dom (F.onSym f)) (G.map_cod (F.onSym f))]
  refine (cast_heq _ _).trans ?_
  refine heq_of_eq ?_
  congr 1
  funext s x
  obtain ⟨s1, y, rfl, hx⟩ := Var.map_surj G.onSrt (V.dom (F.onSym f))
    (cast (congrArg (fun l => Var l s) (G.map_dom (F.onSym f))) x)
  have hx' : Var.map G.onSrt y = cast (congrArg (fun l => Var l (G.onSrt s1)) (G.map_dom (F.onSym f))) x := hx
  have hx2 : x = cast (congrArg (fun l => Var l (G.onSrt s1)) (G.map_dom (F.onSym f)).symm) (Var.map G.onSrt y) := by
    rw [hx']
    exact (castVar_rt (G.map_dom (F.onSym f)).symm x).symm
  rw [← hx']
  erw [ofMap_map_var]
  rw [hx2]
  show Term.var (Var.mapComp F.onSrt G.onSrt (U.dom f) _) = _
  refine congrArg Term.var (eq_of_heq ?_)
  refine (Var.heq_mapComp_map F.onSrt G.onSrt (U.dom f) _).trans ?_
  refine HEq.trans ?_ ((cast_heq _ _).trans (cast_heq _ _)).symm
  exact Var.map_heq G.onSrt (F.map_dom f).symm (cast_heq _ _)


theorem theta_eq : P.ιTy ES ⋙ B.ιL ES = P'.ιTy ES ⋙ B.ιR ES := by
  let A : APr.{u} := ⟨S, ES⟩
  let X1 : APr.{u} := ⟨P.sig, P.Etot ES⟩
  let X2 : APr.{u} := ⟨P'.sig, P'.Etot ES⟩
  let C : APr.{u} := ⟨B.sig.tilde, B.Etot ES⟩
  let f1 : A ⟶ X1 := ⟨_, ProfPresentation.inclSig_resp ES P.prof⟩
  let f2 : A ⟶ X2 := ⟨_, ProfPresentation.inclSig_resp ES P'.prof⟩
  let g1 : X1 ⟶ C := ⟨_, B.respects_L ES⟩
  let g2 : X2 ⟶ C := ⟨_, B.respects_R ES⟩
  have h1 := cxtMap_comp f1 g1
  have h2 := cxtMap_comp f2 g2
  have e : f1 ≫ g1 = f2 ≫ g2 := by
    refine PresHom.ext ?_
    show (Signature.Hom.toKHom P.prof.sig.inclSig).comp (Signature.Hom.toKHom B.sig.inclL) =
      (Signature.Hom.toKHom P'.prof.sig.inclSig).comp (Signature.Hom.toKHom B.sig.inclR)
    rw [toKHom_comp', toKHom_comp']
    congr 1
  exact h1.symm.trans ((congrArg cxtMap e).trans h2)


/-- The comparison `α : M ∘ i_Tᵒᵖ ≅ y ∘ i_Tᵒᵖ` of the presented bimodule (Def 8.38, paper lines
5483-5488: `M(r, r') = (Cxt_Ω̃/E_Ω̃)(r, s)` with functorial action by substitution).
It is the canonical comparison, not an arbitrary choice: on type objects it is the preimage under
`ι` (full faithfulness of `ιT`) of the coyoneda iso obtained by whiskering `theta_eq` along `ιR`,
which is fully faithful by conservativity of `Ω̃` over `Σ` (`ιR_fullyFaithful`).
The `Classical.choice` on `ιR_fullyFaithful` is harmless: `Functor.FullyFaithful` is a
subsingleton in Mathlib (`instance : Subsingleton F.FullyFaithful`), so `α` does not depend on
the choice. -/
noncomputable def alphaCanon :
    ((P.schema ES).ιT.op ⋙ B.M ES ≅ (P'.schema ES).ιT.op ⋙ yInst (P'.schema ES)) := by
  have ff := Classical.choice (B.ιR_fullyFaithful ES)
  have key : (P.schema ES).ιT.op ⋙ B.Mfun ES ≅ (P'.schema ES).ιT.op ⋙ coyoneda := by
    have e1 : (P.schema ES).ιT.op ⋙ B.Mfun ES =
        (P.ιTy ES ⋙ B.ιL ES).op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
          (P'.collageIncl ES ⋙ B.ιR ES) := rfl
    rw [e1, theta_eq]
    exact Functor.isoWhiskerLeft (P'.schema ES).ιT.op (coyoWhisk _ ff)
  exact ((IsInstance (P'.schema ES)).fullyFaithfulι.whiskeringRight _).preimageIso key

/-- `M ∘ i_Tᵒᵖ ≅ y ∘ i_Tᵒᵖ` exists (conservativity of `Ω̃` over `Σ`). -/
theorem alpha_nonempty :
    Nonempty ((P.schema ES).ιT.op ⋙ B.M ES ≅ (P'.schema ES).ιT.op ⋙ yInst (P'.schema ES)) :=
  ⟨B.alphaCanon ES⟩



/-- The presented bimodule `κ[Ω]/E_Ω` (Def 8.38) as a weak bimodule (Def B.5), with the
canonical comparison `alphaCanon`. -/
noncomputable def bimodule : AlgDB.Bimodule (P.schema ES) (P'.schema ES) :=
  ⟨B.M ES, B.alphaCanon ES⟩

/-- (b) `M((x : A), s')` is the set of `≈_{E_Ω̃}`-classes of terms `(x : A) ⊢ t : s'`. -/
theorem M_equiv (a : P.V) (s' : P'.sig.Srt) :
    Nonempty ((((B.M ES).obj (op (P.sortObj ES (.inl a)))).obj.obj (P'.sortObj ES s')) ≃
      Quot (fun t t' : Term B.sig.tilde [.inl a] (B.sig.inclRSrt s') => Provable (B.Etot ES) t t')) := by
  rcases s' with b | τ
  · exact freeAlg_sort_equiv (B.Etot ES) [.inl a] (B.sig.inclRSrt (.inl b))
  · exact freeAlg_sort_equiv (B.Etot ES) [.inl a] (B.sig.inclRSrt (.inr τ))

end BimodPres

end AlgDB.Syntax
