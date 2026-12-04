import AlgDB.Pres.Bimodule
import AlgDB.Paper.E5_13_paper
import AlgDB.Paper.R8_15d

/-!
# Example 8.40: presentations of the companion `F̂` and conjoint `F̌` of a schema morphism

Paper, Example 8.40. Let F = (F_e, F_o) : R → S be a schema morphism. Its companion F̂ : R ⇸ S and its conjoint F̌ : S ⇸ R both have very simple presentations. The generators of F̂ are ψ_r : r → F_e(r), one for each r ∈ R_e. For each edge f : r → r' of R there is an equation x.f.ψ_r' = x.ψ_r.F_e(f), and for each attribute att : r → τ there is an equation x.att = x.ψ_r.F_o(att), both in context (x : r). The generators of F̌ are φ_r : F_e(r) → r, one for each r ∈ R_e. For each edge f there is an equation x.φ_r.f = x.F_e(f).φ_r', and for each attribute att there is an equation x.φ_r.att = x.F_o(att), both in context (x : F_e(r)).
(`ref/paper.txt`, lines 5513-5527)

Formalisation.  `F` is a presentation morphism `m : PresMor ES P Q` (the schema
morphism between the presented schemas, `m.toMapping`); `F_e` on generators is `m.KG`, `F_o` on
attributes and `F_e(f)` on edges are the terms `m.KT.onSym`, `m.KG.onSym`.
* `companionPres m : BimodPres P Q` and `conjointPres m : BimodPres Q P` : the
  presentations with the generators/equations above (Def 8.38).
* `companion_iso` / `conjoint_iso` : the presented bimodule is isomorphic, in the category
  of weak bimodules, to `m.toMapping.companion` / `.conjoint`.
* Helper lemmas `E8_40_onSrt_*`: `m.KT` agrees with `m.KG` on entity sorts and fixes
  typeside sorts (from `comm_g`, `comm_s`); they only transport sorts in the terms `F_o(att)`.
-/

universe u

namespace AlgDB.Syntax.E8_40

open CategoryTheory Opposite SchemaPres

variable {S : Signature.{u}} {ES : Set (Equation S)} {P Q : SchemaPres S} (m : PresMor ES P Q)

/-- `m.KT` agrees with `m.KG` on entity sorts (from `comm_g`). -/
theorem E8_40_onSrt_ent (a : P.V) :
    m.KT.toKHom.onSrt (.inl a) = .inl (m.KG.toKHom.onSrt a) :=
  congrArg (fun f => f.toKHom.onSrt a) m.comm_g

/-- `m.KT` fixes typeside sorts (from `comm_s`). -/
theorem E8_40_onSrt_ty (τ : S.Srt) :
    m.KT.toKHom.onSrt (.inr τ) = .inr τ :=
  congrArg (fun f => f.toKHom.onSrt τ) m.comm_s

/-- the sorts of the term `F_o(att)` : `m.KT` on the symbol `att` of `Ξ̃`. -/
theorem E8_40_obsTy (att : P.prof.sig.Att) :
    Term Q.sig ((P.sig.dom (Sum.inr (Sum.inl att))).map m.KT.toKHom.onSrt)
      (m.KT.toKHom.onSrt (P.sig.cod (Sum.inr (Sum.inl att)))) =
    Term Q.sig [.inl (m.KG.toKHom.onSrt (P.prof.sig.src att))] (.inr (P.prof.sig.tgt att)) := by
  have h1 : (P.sig.dom (Sum.inr (Sum.inl att))).map m.KT.toKHom.onSrt =
      [.inl (m.KG.toKHom.onSrt (P.prof.sig.src att))] := by
    show [m.KT.toKHom.onSrt (.inl (P.prof.sig.src att))] = _
    rw [E8_40_onSrt_ent]
  have h2 : m.KT.toKHom.onSrt (P.sig.cod (Sum.inr (Sum.inl att))) = .inr (P.prof.sig.tgt att) :=
    E8_40_onSrt_ty m (P.prof.sig.tgt att)
  exact congrArg₂ (Term Q.sig) h1 h2

/-- `F_o(att)` : the term `x : F_e(r) ⊢ F_o(att) : τ` over `Ξ̃'`, for `att : r → τ`. -/
def obsF (att : P.prof.sig.Att) :
    Term Q.sig [.inl (m.KG.toKHom.onSrt (P.prof.sig.src att))] (.inr (P.prof.sig.tgt att)) :=
  cast (E8_40_obsTy m att) (m.KT.toKHom.onSym (Sum.inr (Sum.inl att)))

/-! ### The graph translation of `Q` into a bimodule signature -/

/-- `G_Ξ' ⊂ Ξ̃' → Ω̃` for the right (target) schema of a bimodule signature. -/
noncomputable def graphR (B : BimodSig P Q) : KHom (Signature.ofQuiver Q.V) B.tilde :=
  KHom.comp (Signature.Hom.toKHom Q.prof.sig.inclGraph) (Signature.Hom.toKHom B.inclR)

/-- `Ξ̃ → Ω̃`, the right inclusion as a Kleisli morphism. -/
noncomputable def sigR (B : BimodSig P Q) : KHom Q.sig B.tilde := Signature.Hom.toKHom B.inclR

/-! ### The companion `F̂ : R ⇸ S` -/

/-- Bimodule signature of `F̂`: one generator `ψ_r : r → F_e(r)` per entity `r ∈ R_e`, no observable
generators. -/
def companionSig : BimodSig P Q where
  Ωe := { Att := P.V, src := (fun r => r), tgt := (fun r => m.KG.toKHom.onSrt r) }
  Ωo := { Att := PEmpty, src := (fun x => nomatch x), tgt := (fun x => nomatch x) }

/-- the term `x.ψ_r` in context `(x : r)`. -/
def psiTerm (r : P.V) : Term (companionSig m).tilde [.inl r] (.inr (.inl (m.KG.toKHom.onSrt r))) :=
  Term.app (S := (companionSig m).tilde) (.inr (.inr (.inr (.inr (.inr (.inl r))))))
    (Term.args1 (Term.var Var.zero))

/-- `x.f.ψ_r' = x.ψ_r.F_e(f)` in context `(x : r)`, for an edge `f : r → r'`. -/
noncomputable def companionEdgeEq (e : Σ (a b : P.V), a ⟶ b) : Equation (companionSig m).tilde where
  ctx := [.inl e.1]
  srt := .inr (.inl (m.KG.toKHom.onSrt e.2.1))
  lhs := Term.app (S := (companionSig m).tilde) (.inr (.inr (.inr (.inr (.inr (.inl e.2.1))))))
    (Term.args1 (Term.app (S := (companionSig m).tilde) (.inl e) (Term.args1 (Term.var Var.zero))))
  rhs := ((m.KG.toKHom.onSym e).translateV (graphR (companionSig m))).subst
    (Term.args1 (psiTerm m e.1))

/-- `x.att = x.ψ_r.F_o(att)` in context `(x : r)`, for an attribute `att : r → τ`. -/
noncomputable def companionObsEq (att : P.prof.sig.Att) : Equation (companionSig m).tilde where
  ctx := [.inl (P.prof.sig.src att)]
  srt := .inr (.inr (P.prof.sig.tgt att))
  lhs := Term.app (S := (companionSig m).tilde) (.inr (.inr (.inr (.inl att))))
    (Term.args1 (Term.var Var.zero))
  rhs := ((obsF m att).translateV (sigR (companionSig m))).subst
    (Term.args1 (psiTerm m (P.prof.sig.src att)))

/-- The presentation of the companion `F̂ : R ⇸ S` (Example 8.40). -/
noncomputable def companionPres : BimodPres P Q where
  sig := companionSig m
  eqns := {e | (∃ f, e = companionEdgeEq m f) ∨ ∃ att, e = companionObsEq m att}
  bimod := by
    rintro e (⟨f, rfl⟩ | ⟨att, rfl⟩)
    · exact ⟨⟨_, rfl⟩, _, rfl⟩
    · exact ⟨⟨_, rfl⟩, _, rfl⟩

/-! ### Proof of `companion_iso`

The retraction `Π : Ω̃ → Ξ̃'` (`ψ_r ↦ x`, `f ↦ F(f)` on `Ξ̃`, identity on `Ξ̃'`) respects the
equations; the presented bimodule is then compared with the companion through `Π`. -/

theorem E8_40_khom_ext {S T : Signature.{u}} (K K' : KHom S T) (h : K.onSrt = K'.onSrt)
    (h2 : ∀ f, HEq (K.onSym f) (K'.onSym f)) : K = K' := by
  cases K; cases K'
  simp only at h
  subst h
  congr
  funext f
  exact eq_of_heq (h2 f)

theorem E8_40_varMap_cast {α β : Type u} (g : α → β) {l1 l2 : List α} (e : l1 = l2) {s : α}
    (y : Var l1 s) : HEq (Var.map g (cast (congrArg (fun l => Var l s) e) y)) (Var.map g y) := by
  subst e; rfl

theorem E8_40_ofMap_varHEq {α : Type u} {T : Signature.{u}} (g : α → T.Srt) (l : List α)
    {Δ : Ctx T} (hl : l.map g = Δ) (ι : ∀ ⦃s : α⦄, Var l s → Var Δ (g s))
    (hι : ∀ ⦃s : α⦄ (x : Var l s), HEq (ι x) (Var.map g x)) {s : T.Srt} (z : Var (l.map g) s) :
    CtxHom.ofMap g l (fun _ x => Term.var (ι x)) z =
      Term.var (cast (congrArg (fun l => Var l s) hl) z) :=
  ofMap_var_eq g l ι (fun _ z => cast (congrArg (fun l => Var l _) hl) z)
    (fun _ x => eq_of_heq ((cast_heq _ _).trans (hι x).symm)) z

theorem E8_40_app_heq {T : Signature.{u}} (g : T.Sym) {Γ1 Γ2 : Ctx T} (h : Γ1 = Γ2)
    (a1 : CtxHom Γ1 (T.dom g)) (a2 : CtxHom Γ2 (T.dom g))
    (ha : ∀ ⦃s : T.Srt⦄ (x : Var (T.dom g) s), HEq (a1 x) (a2 x)) :
    HEq (Term.app g a1) (Term.app g a2) := by
  subst h
  have : a1 = a2 := by funext s x; exact eq_of_heq (ha x)
  subst this; rfl

/-- `Π` on sorts. -/
def E8_40_piSrt : (companionSig m).tilde.Srt → Q.sig.Srt
  | .inl a => .inl (m.KG.toKHom.onSrt a)
  | .inr (.inl b) => .inl b
  | .inr (.inr τ) => .inr τ

theorem E8_40_dom_sym (f : S.Sym) :
    ((companionSig m).tilde.dom (.inr (.inr (.inl f)))).map (E8_40_piSrt m) =
      Q.sig.dom (.inr (.inr f)) := by
  exact (List.map_map (l := S.dom f)
    (f := fun τ => (Sum.inr (Sum.inr τ) : (companionSig m).tilde.Srt)) (g := E8_40_piSrt m)).trans rfl

/-- `Π : Ω̃ → Ξ̃'` in `ASig*`. -/
noncomputable def E8_40_PiK : KHom (companionSig m).tilde Q.sig where
  onSrt := E8_40_piSrt m
  onSym
    | .inl e => (m.KG.toKHom.onSym e).translateV (Signature.Hom.toKHom Q.prof.sig.inclGraph)
    | .inr (.inl e) => Term.app (S := Q.sig) (.inl e) (Term.args1 (Term.var Var.zero))
    | .inr (.inr (.inl f)) => Term.app (S := Q.sig) (.inr (.inr f))
        (fun s x => Term.var (cast (congrArg (fun l => Var l s) (E8_40_dom_sym m f).symm) x))
    | .inr (.inr (.inr (.inl att))) => obsF m att
    | .inr (.inr (.inr (.inr (.inl att)))) =>
        Term.app (S := Q.sig) (.inr (.inl att)) (Term.args1 (Term.var Var.zero))
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => Term.var Var.zero
    | .inr (.inr (.inr (.inr (.inr (.inr ω))))) => nomatch ω

/-- (A) `Π ∘ ι_R = id`. -/
theorem E8_40_A : (Signature.Hom.toKHom (companionSig m).inclR).comp (E8_40_PiK m) =
    KHom.id Q.sig := by
  have hsrt : E8_40_piSrt m ∘ (companionSig m).inclRSrt = _root_.id := by
    funext s; rcases s with b | τ <;> rfl
  refine E8_40_khom_ext _ _ hsrt ?_
  · rintro (e | att | f)
    · refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1; funext s x
      cases x with
      | zero => rfl
      | succ y => cases y
    · refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1; funext s x
      cases x with
      | zero => rfl
      | succ y => cases y
    · have hl : ((companionSig m).tilde.dom ((companionSig m).inclRSym (.inr (.inr f)))).map
          (E8_40_piSrt m) = (Q.sig.dom (.inr (.inr f))).map
            (E8_40_piSrt m ∘ (companionSig m).inclRSrt) :=
        (congrArg (List.map _) ((companionSig m).inclR_map_dom _)).trans List.map_map
      refine E8_40_app_heq (T := Q.sig) (.inr (.inr f)) (congrArg (fun F => List.map F _) hsrt)
        _ _ (fun s x => ?_)
      refine (heq_of_eq (E8_40_ofMap_varHEq (E8_40_piSrt m) _ hl _ (fun _ y =>
        (Var.heq_mapComp_map _ _ _ _).trans
          (E8_40_varMap_cast _ ((companionSig m).inclR_map_dom _) y)) _)).trans ?_
      exact heq_termVar (congrArg (fun F => List.map F _) hsrt)
        (((cast_heq _ _).trans (cast_heq _ _)).trans (Var.heq_map_id _ x).symm)


theorem E8_40_castApp_translate {V W : Signature.{u}} (G : KHom V W) (g : V.Sym) {Δ : Ctx V}
    {s : V.Srt} (hd : V.dom g = Δ) (hc : V.cod g = s) {Γ : Ctx W}
    (hΓ : Γ = (V.dom g).map G.onSrt) (ρ : ∀ ⦃s' : V.Srt⦄, Var Δ s' → Term W Γ (G.onSrt s'))
    (hρ : ∀ ⦃s' : V.Srt⦄ (y : Var (V.dom g) s'),
      HEq (ρ (cast (congrArg (fun l => Var l s') hd) y))
        (Term.var (Var.map G.onSrt y) : Term W ((V.dom g).map G.onSrt) _)) :
    HEq ((cast (congrArg (Term V Δ) hc)
      (Term.app g (fun s x => Term.var (cast (congrArg (fun l => Var l s) hd) x)))).translate G ρ)
      (G.onSym g) := by
  subst hd hc hΓ
  show HEq (Term.subst (G.onSym g) _) _
  refine Term.rename_heq rfl _ ?_ _
  intro s' y
  obtain ⟨s0, x, rfl, rfl⟩ := Var.map_surj G.onSrt _ y
  rw [ofMap_map_var]
  exact hρ x

/-- `((F : ASig) ; G).onSym f ≅ G.onSym (F f)`. -/
theorem E8_40_toKHom_comp_heq {U V W : Signature.{u}} (F : Signature.Hom U V) (G : KHom V W)
    (f : U.Sym) :
    HEq (((Signature.Hom.toKHom F).comp G).onSym f) (G.onSym (F.onSym f)) := by
  have hΓ : (U.dom f).map (G.onSrt ∘ F.onSrt) = (V.dom (F.onSym f)).map G.onSrt := by
    rw [F.map_dom f, List.map_map]
  exact E8_40_castApp_translate G (F.onSym f) (F.map_dom f) (F.map_cod f) hΓ _
    (fun s' y => heq_termVar hΓ ((Var.heq_mapComp_map _ _ _ _).trans
      (E8_40_varMap_cast _ (F.map_dom f) y)))

theorem E8_40_toKHom_onSym_heq {U V : Signature.{u}} (F : Signature.Hom U V) (f : U.Sym) :
    HEq ((Signature.Hom.toKHom F).onSym f) (Term.app (F.onSym f)
      (fun s x => Term.var (cast (congrArg (fun l => Var l s) (F.map_dom f)) x))) :=
  cast_heq _ _

theorem E8_40_KG_graph (e : Σ (a b : P.V), a ⟶ b) :
    (m.KG.toKHom.onSym e).translateV (Signature.Hom.toKHom Q.prof.sig.inclGraph) =
      (m.KG.toKHom.comp (Signature.Hom.toKHom Q.prof.sig.inclGraph)).onSym e := by
  show Term.translate _ _ _ = Term.translate _ _ _
  congr 1
  funext s y
  cases y with
  | zero => rfl
  | succ y => cases y

/-- (B) `Π ∘ ι_L = F` on `Ξ̃`. -/
theorem E8_40_B : (Signature.Hom.toKHom (companionSig m).inclL).comp (E8_40_PiK m) =
    m.KT.toKHom := by
  have hsrt : E8_40_piSrt m ∘ (companionSig m).inclLSrt = m.KT.toKHom.onSrt := by
    funext s; rcases s with a | τ
    · exact (E8_40_onSrt_ent m a).symm
    · exact (E8_40_onSrt_ty m τ).symm
  refine E8_40_khom_ext _ _ hsrt ?_
  intro f
  refine (E8_40_toKHom_comp_heq _ _ f).trans ?_
  rcases f with e | att | f
  · refine (heq_of_eq (E8_40_KG_graph m e)).trans ?_
    refine (congr_arg_heq (fun F : KHom _ _ => F.onSym e)
      (congrArg PresHom.toKHom m.comm_g)).symm.trans ?_
    exact E8_40_toKHom_comp_heq P.prof.sig.inclGraph m.KT.toKHom e
  · exact cast_heq _ _
  · refine HEq.trans ?_ (E8_40_toKHom_comp_heq P.prof.sig.inclSig m.KT.toKHom f)
    refine HEq.trans ?_ (congr_arg_heq (fun F : KHom _ _ => F.onSym f)
      (congrArg PresHom.toKHom m.comm_s)).symm
    refine HEq.trans ?_ (E8_40_toKHom_onSym_heq Q.prof.sig.inclSig f).symm
    refine E8_40_app_heq (T := Q.sig) (.inr (.inr f)) ?_ _ _ (fun s x => ?_)
    · exact (E8_40_dom_sym m f).trans (Q.prof.sig.inclSig.map_dom f)
    · exact heq_termVar ((E8_40_dom_sym m f).trans (Q.prof.sig.inclSig.map_dom f))
        ((cast_heq _ _).trans (cast_heq _ _).symm)


theorem E8_40_translateV_comp_heq {S T U : Signature.{u}} (F : KHom S T) (G : KHom T U)
    {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    HEq (t.translateV (F.comp G)) ((t.translateV F).translateV G) := by
  rw [Term.translateV_comp, Term.translate_eq_subst]
  refine Term.rename_heq (List.map_map).symm _ ?_ _
  intro s' y
  obtain ⟨s0, x, rfl, hx⟩ := Var.map_surj G.onSrt (Γ.map F.onSrt) y
  rw [← hx]
  erw [ofMap_map_var]
  exact heq_termVar (List.map_map).symm
    (Var.heq_mapComp_map F.onSrt G.onSrt Γ x)

theorem E8_40_translateV_id_heq {T : Signature.{u}} {Γ : Ctx T} {s : T.Srt} (t : Term T Γ s) :
    HEq (t.translateV (KHom.id T)) t := by
  refine (heq_of_eq (KHom.translate_id_eq_subst t
    (fun _ y => Term.var (Var.map _root_.id y)))).trans ?_
  exact Term.rename_heq (List.map_id Γ) _ (fun _ y => heq_termVar (List.map_id Γ)
    (Var.heq_map_id Γ y)) t

theorem E8_40_prov_heq {S : Signature.{u}} {E : Set (Equation S)} {Δ1 Δ2 : Ctx S}
    (e : Δ1 = Δ2) {s : S.Srt} {a a' : Term S Δ1 s} {b b' : Term S Δ2 s} (ha : HEq a b)
    (ha' : HEq a' b') (h : Provable E a a') : Provable E b b' := by
  subst e
  rw [← eq_of_heq ha, ← eq_of_heq ha']; exact h

theorem E8_40_prov_of_comp {S T U : Signature.{u}} {F : KHom S T} {G : KHom T U}
    {E : Set (Equation U)} {Γ : Ctx S} {s : S.Srt} {t t' : Term S Γ s}
    (h : Provable E (t.translateV (F.comp G)) (t'.translateV (F.comp G))) :
    Provable E ((t.translateV F).translateV G) ((t'.translateV F).translateV G) :=
  E8_40_prov_heq (List.map_map).symm (E8_40_translateV_comp_heq F G t)
    (E8_40_translateV_comp_heq F G t') h

theorem E8_40_graphR_Pi :
    (graphR (companionSig m)).comp (E8_40_PiK m) =
      Signature.Hom.toKHom Q.prof.sig.inclGraph := by
  unfold graphR
  rw [KHom.assoc, E8_40_A, KHom.comp_id]

theorem E8_40_edge_heq (e : Σ (a b : P.V), a ⟶ b) :
    HEq ((companionEdgeEq m e).lhs.translateV (E8_40_PiK m))
      (m.KG.toKHom.onSym e |>.translateV (Signature.Hom.toKHom Q.prof.sig.inclGraph)) := by
  show HEq (Term.subst ((m.KG.toKHom.onSym e).translateV
    (Signature.Hom.toKHom Q.prof.sig.inclGraph)) _) _
  exact Term.rename_heq rfl _ (fun s y => by
    cases y with
    | zero => rfl
    | succ y => cases y) _

theorem E8_40_edge_heq' (e : Σ (a b : P.V), a ⟶ b) :
    HEq ((companionEdgeEq m e).rhs.translateV (E8_40_PiK m))
      (m.KG.toKHom.onSym e |>.translateV (Signature.Hom.toKHom Q.prof.sig.inclGraph)) := by
  refine (heq_of_eq (Term.translateV_subst _ _ _)).trans ?_
  refine (Term.rename_heq rfl _ (fun s y => by
    cases y with
    | zero => rfl
    | succ y => cases y) _).trans ?_
  refine (E8_40_translateV_comp_heq _ _ _).symm.trans ?_
  rw [E8_40_graphR_Pi]

theorem E8_40_obs_heq (att : P.prof.sig.Att) :
    HEq ((companionObsEq m att).lhs.translateV (E8_40_PiK m)) (obsF m att) := by
  show HEq (Term.subst (obsF m att) _) _
  exact Term.rename_heq rfl _ (fun s y => by
    cases y with
    | zero => rfl
    | succ y => cases y) _

theorem E8_40_obs_heq' (att : P.prof.sig.Att) :
    HEq ((companionObsEq m att).rhs.translateV (E8_40_PiK m)) (obsF m att) := by
  refine (heq_of_eq (Term.translateV_subst _ _ _)).trans ?_
  refine (Term.rename_heq rfl _ (fun s y => by
    cases y with
    | zero => rfl
    | succ y => cases y) _).trans ?_
  refine (E8_40_translateV_comp_heq _ _ _).symm.trans ?_
  have h : (sigR (companionSig m)).comp (E8_40_PiK m) = KHom.id Q.sig := E8_40_A m
  rw [h]
  exact E8_40_translateV_id_heq _

/-- `Π` respects the equations. -/
theorem E8_40_Pi_resp : (E8_40_PiK m).Resp ((companionPres m).Etot ES) (Q.Etot ES) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | (⟨f, rfl⟩ | ⟨att, rfl⟩))
  · refine E8_40_prov_of_comp (F := Signature.Hom.toKHom (companionSig m).inclL) ?_
    rw [E8_40_B]
    exact m.KT.resp e0 he0
  · refine E8_40_prov_of_comp (F := Signature.Hom.toKHom (companionSig m).inclR) ?_
    rw [E8_40_A]
    exact KHom.resp_id _ e0 he0
  · rw [eq_of_heq ((E8_40_edge_heq m f).trans (E8_40_edge_heq' m f).symm)]
    exact .refl _
  · rw [eq_of_heq ((E8_40_obs_heq m att).trans (E8_40_obs_heq' m att).symm)]
    exact .refl _

/-- the source presentation `(Ω̃, E_Ω̃)` of `Π`. -/
noncomputable abbrev E8_40_Bp : APr.{u} := ⟨(companionSig m).tilde, (companionPres m).Etot ES⟩

/-- `Π` in `APr`. -/
noncomputable def E8_40_piP : E8_40_Bp m ⟶ tPres ES Q := ⟨E8_40_PiK m, E8_40_Pi_resp m⟩


theorem E8_40_collage_comm :
    m.toMapping.collage ⋙ Q.collageIncl ES = P.collageIncl ES ⋙ cxtMap m.KT := by
  have hE := m.eqL
  have hM := m.eqM
  refine CategoryTheory.Functor.ext (fun X => ?_) (h_map := fun X Y f => ?_)
  · rcases X with c | t
    · exact (congrArg (fun G => G.obj c) hE).symm
    · exact (congrArg (fun G => G.obj t) hM).symm
  · rcases X with a | s <;> rcases Y with b | t
    · exact Functor.congr_hom hE.symm f
    · simp only [Functor.comp_map, Functor.comp_obj]
      show (eqToIso m.eqL).inv.app a ≫ (cxtMap m.KT).map f ≫ (eqToIso m.eqM).hom.app t = _
      erw [eqToHom_app, eqToHom_app]
      · rfl
      · exact hM
      · exact hE.symm
    · exact PEmpty.elim f
    · exact Functor.congr_hom hM.symm f

/-- `Π` on the theories: `Cxt_Ω̃/E_Ω̃ ⥤ Cxt_Ξ̃'/E'`. -/
noncomputable abbrev E8_40_Pi : CxtE ((companionPres m).Etot ES) ⥤ CxtE (Q.Etot ES) :=
  cxtMap (E8_40_piP m)

theorem E8_40_H1 : (companionPres m).ιL ES ⋙ E8_40_Pi m = cxtMap m.KT := by
  let gL : tPres ES P ⟶ E8_40_Bp m := ⟨_, (companionPres m).respects_L ES⟩
  have : (companionPres m).ιL ES = cxtMap gL := rfl
  rw [this]
  exact (cxtMap_comp gL (E8_40_piP m)).symm.trans
    (congrArg cxtMap (show gL ≫ E8_40_piP m = m.KT from PresHom.ext (E8_40_B m)))

theorem E8_40_H2 : (companionPres m).ιR ES ⋙ E8_40_Pi m = 𝟭 _ := by
  let gR : tPres ES Q ⟶ E8_40_Bp m := ⟨_, (companionPres m).respects_R ES⟩
  have : (companionPres m).ιR ES = cxtMap gR := rfl
  rw [this]
  have h : gR ≫ E8_40_piP m = 𝟙 (tPres ES Q) := PresHom.ext (E8_40_A m)
  exact (cxtMap_comp gR (E8_40_piP m)).symm.trans ((congrArg cxtMap h).trans (cxtMap_id _))

theorem E8_40_G1 : (P.collageIncl ES ⋙ (companionPres m).ιL ES) ⋙ E8_40_Pi m =
    m.toMapping.collage ⋙ Q.collageIncl ES := by
  rw [Functor.assoc, E8_40_H1, E8_40_collage_comm]
  rfl

theorem E8_40_G2 : (Q.collageIncl ES ⋙ (companionPres m).ιR ES) ⋙ E8_40_Pi m =
    Q.collageIncl ES := by
  rw [Functor.assoc, E8_40_H2, Functor.comp_id]

/-- the comparison `M(r, s) → Hom(F r, s)`, `h ↦ Π(h)`. -/
noncomputable def E8_40_tau (r : (P.schema ES).Collage) (s : (Q.schema ES).Collage)
    (h : ((companionPres m).ιL ES).obj ((P.collageIncl ES).obj r) ⟶
      ((companionPres m).ιR ES).obj ((Q.collageIncl ES).obj s)) :
    m.toMapping.collage.obj r ⟶ s :=
  (Classical.choice (Q.collageIncl_fullyFaithful ES)).preimage
    (eqToHom (Functor.congr_obj (E8_40_G1 m) r).symm ≫ (E8_40_Pi m).map h ≫
      eqToHom (Functor.congr_obj (E8_40_G2 m) s))

theorem E8_40_tau_nat_s (r : (P.schema ES).Collage) {s s' : (Q.schema ES).Collage} (g : s ⟶ s')
    (h : ((companionPres m).ιL ES).obj ((P.collageIncl ES).obj r) ⟶
      ((companionPres m).ιR ES).obj ((Q.collageIncl ES).obj s)) :
    E8_40_tau m r s' (h ≫ ((companionPres m).ιR ES).map ((Q.collageIncl ES).map g)) =
      E8_40_tau m r s h ≫ g := by
  apply (Classical.choice (Q.collageIncl_fullyFaithful ES)).map_injective
  unfold E8_40_tau
  simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
  have := Functor.congr_hom (E8_40_G2 m) g
  simp only [Functor.comp_map] at this
  rw [this]
  simp

theorem E8_40_tau_nat_r {r r' : (P.schema ES).Collage} (f : r ⟶ r') (s : (Q.schema ES).Collage)
    (h : ((companionPres m).ιL ES).obj ((P.collageIncl ES).obj r') ⟶
      ((companionPres m).ιR ES).obj ((Q.collageIncl ES).obj s)) :
    E8_40_tau m r s (((companionPres m).ιL ES).map ((P.collageIncl ES).map f) ≫ h) =
      m.toMapping.collage.map f ≫ E8_40_tau m r' s h := by
  apply (Classical.choice (Q.collageIncl_fullyFaithful ES)).map_injective
  unfold E8_40_tau
  simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
  have := Functor.congr_hom (E8_40_G1 m) f
  simp only [Functor.comp_map] at this
  rw [this]
  simp

/-! ### Normal form: every term reduces to `ψ` followed by a `Ξ̃'`-term -/

/-- `R = ι_R ∘ Π : Ω̃ → Ω̃`. -/
noncomputable abbrev E8_40_R : KHom (companionSig m).tilde (companionSig m).tilde :=
  (E8_40_PiK m).comp (sigR (companionSig m))

/-- `push`: apply `ψ` on entity sorts of `Ξ`, identity otherwise. -/
noncomputable def E8_40_push {Γ : Ctx (companionSig m).tilde} :
    {s : (companionSig m).tilde.Srt} → Term (companionSig m).tilde Γ s →
      Term (companionSig m).tilde Γ ((E8_40_R m).onSrt s)
  | .inl a, t => Term.app (S := (companionSig m).tilde)
      (.inr (.inr (.inr (.inr (.inr (.inl a)))))) (Term.args1 t)
  | .inr (.inl _), t => t
  | .inr (.inr _), t => t

theorem E8_40_push_heq {Γ : Ctx (companionSig m).tilde} {s : (companionSig m).tilde.Srt}
    (hs : ∀ a, s ≠ .inl a) (t : Term (companionSig m).tilde Γ s) :
    HEq (E8_40_push m t) t := by
  rcases s with a | b | τ
  · exact absurd rfl (hs a)
  · rfl
  · rfl

theorem E8_40_subst_heq {T : Signature.{u}} {Γ Δ1 Δ2 : Ctx T} {s1 s2 : T.Srt} (hΔ : Δ1 = Δ2)
    (hs : s1 = s2) {t1 : Term T Δ1 s1} {t2 : Term T Δ2 s2} (ht : HEq t1 t2)
    {σ1 : CtxHom Γ Δ1} {σ2 : CtxHom Γ Δ2} (hσ : HEq σ1 σ2) : HEq (t1.subst σ1) (t2.subst σ2) := by
  subst hΔ hs; cases ht; cases hσ; rfl

theorem E8_40_ctx_app_heq {T : Signature.{u}} {Γ L : Ctx T} (a : CtxHom Γ L) {s1 s2 : T.Srt}
    (h : s1 = s2) {y1 : Var L s1} {y2 : Var L s2} (hy : HEq y1 y2) : HEq (a y1) (a y2) := by
  subst h; cases hy; rfl

theorem E8_40_var_mem {α : Type u} {l : List α} {s : α} (y : Var l s) : s ∈ l := by
  induction y with
  | zero => exact List.mem_cons_self
  | succ _ ih => exact List.mem_cons_of_mem _ ih

theorem E8_40_var_map_fix {α : Type u} (g : α → α) :
    (l : List α) → (hl : ∀ x ∈ l, g x = x) → {s : α} → (y : Var l s) → HEq (Var.map g y) y
  | a :: l, hl, _, .zero => Var.heq_zero (hl a List.mem_cons_self)
      ((List.map_congr_left (g := id) (fun x hx => hl x (List.mem_cons_of_mem _ hx))).trans (List.map_id l))
  | a :: l, hl, _, .succ y => by
    show HEq (Var.succ (Var.map g y)) (Var.succ y)
    exact Var.heq_succ (hl a List.mem_cons_self) (hl _ (List.mem_cons_of_mem _ (E8_40_var_mem y)))
        ((List.map_congr_left (g := id) (fun x hx => hl x (List.mem_cons_of_mem _ hx))).trans (List.map_id l))
        (E8_40_var_map_fix g l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) y)

theorem E8_40_inclR_R :
    (Signature.Hom.toKHom (companionSig m).inclR).comp (E8_40_R m) = sigR (companionSig m) := by
  show (Signature.Hom.toKHom (companionSig m).inclR).comp ((E8_40_PiK m).comp
    (Signature.Hom.toKHom (companionSig m).inclR)) = _
  rw [← KHom.assoc, E8_40_A, KHom.id_comp]
  rfl

theorem E8_40_R_fix (s : Q.sig.Srt) :
    (E8_40_R m).onSrt ((companionSig m).inclRSrt s) = (companionSig m).inclRSrt s := by
  rcases s with b | τ <;> rfl

theorem E8_40_inclR_notL (s : Q.sig.Srt) (a : P.V) :
    (companionSig m).inclRSrt s ≠ .inl a := by
  rcases s with b | τ <;> intro h <;> cases h

/-- per-symbol normal form, symbols of `Ξ̃'`. -/
theorem E8_40_symR (g : Q.sig.Sym) {Γ : Ctx (companionSig m).tilde}
    (a : CtxHom Γ ((companionSig m).tilde.dom ((companionSig m).inclRSym g))) :
    HEq (E8_40_push m (Term.app ((companionSig m).inclRSym g) a))
      (((E8_40_R m).onSym ((companionSig m).inclRSym g)).subst
        (CtxHom.ofMap (E8_40_R m).onSrt _ (fun _ y => E8_40_push m (a y)))) := by
  have hdom := (companionSig m).inclR_map_dom g
  have hcod := (companionSig m).inclR_map_cod g
  have hmem : ∀ x ∈ (companionSig m).tilde.dom ((companionSig m).inclRSym g), ∃ x0, x = (companionSig m).inclRSrt x0 := by
    intro x hx
    rw [hdom] at hx
    obtain ⟨x0, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨x0, rfl⟩
  have hfix : ∀ x ∈ (companionSig m).tilde.dom ((companionSig m).inclRSym g), (E8_40_R m).onSrt x = x := by
    intro x hx
    obtain ⟨x0, rfl⟩ := hmem x hx
    exact E8_40_R_fix m x0
  have hΔ : ((companionSig m).tilde.dom ((companionSig m).inclRSym g)).map (E8_40_R m).onSrt =
      (Q.sig.dom g).map (companionSig m).inclRSrt := by
    rw [List.map_congr_left (g := id) hfix, List.map_id, hdom]
  have hs : (E8_40_R m).onSrt ((companionSig m).tilde.cod ((companionSig m).inclRSym g)) = (companionSig m).tilde.cod ((companionSig m).inclRSym g) := by
    rw [hcod]; exact E8_40_R_fix m _
  -- LHS
  refine (E8_40_push_heq m (fun a' => by rw [hcod]; exact E8_40_inclR_notL m _ a') _).trans ?_
  -- R.onSym ((companionSig m).inclRSym g) ≅ app ((companionSig m).inclRSym g) (var ∘ cast)
  have h1 : HEq ((E8_40_R m).onSym ((companionSig m).inclRSym g))
      (Term.app (S := (companionSig m).tilde) ((companionSig m).inclRSym g)
        (fun s x => Term.var (cast (congrArg (fun l => Var l s) hdom) x))) := by
    refine (E8_40_toKHom_comp_heq (companionSig m).inclR (E8_40_R m) g).symm.trans ?_
    refine (congr_arg_heq (fun K : KHom _ _ => K.onSym g) (E8_40_inclR_R m)).trans ?_
    exact cast_heq _ _
  let σ2 : CtxHom Γ ((Q.sig.dom g).map (companionSig m).inclRSrt) :=
    fun s z => a (cast (congrArg (fun l => Var l s) hdom).symm z)
  have h2 : (Term.app (S := (companionSig m).tilde) ((companionSig m).inclRSym g)
        (fun s x => Term.var (cast (congrArg (fun l => Var l s) hdom) x))).subst σ2 =
      Term.app ((companionSig m).inclRSym g) a := by
    show Term.app _ _ = _
    congr 1; funext s x
    show a (cast _ (cast _ x)) = a x
    rw [cast_cast]; rfl
  refine HEq.symm (HEq.trans (E8_40_subst_heq hΔ hs h1 ?_) (heq_of_eq h2))
  refine ctxHom_heq rfl hΔ (fun s y1 y2 hy => ?_)
  obtain ⟨s0, y, rfl, rfl⟩ := Var.map_surj (E8_40_R m).onSrt _ y1
  rw [ofMap_map_var]
  have hfs : (E8_40_R m).onSrt s0 = s0 := hfix s0 (E8_40_var_mem y)
  refine (E8_40_push_heq m (fun a' h => ?_) _).trans ?_
  · obtain ⟨x0, hx0⟩ := hmem s0 (E8_40_var_mem y)
    rw [hx0] at h
    exact E8_40_inclR_notL m x0 a' h
  · show HEq (a y) (a (cast _ y2))
    have hy' : HEq y (cast (congrArg (fun l => Var l _) hdom).symm y2) :=
      ((E8_40_var_map_fix _ _ hfix y).symm.trans hy).trans (cast_heq _ _).symm
    exact E8_40_ctx_app_heq a hfs.symm hy'

theorem E8_40_prov_eq {T : Signature.{u}} {E : Set (Equation T)} {Γ : Ctx T} {s : T.Srt}
    {a a' b b' : Term T Γ s} (h : Provable E a b) (ha : a = a') (hb : b = b') :
    Provable E a' b' := by
  subst ha hb; exact h

/-- per-symbol normal form, edges of `Ξ`: the companion edge equation. -/
theorem E8_40_symE (e : Σ (a b : P.V), a ⟶ b) {Γ : Ctx (companionSig m).tilde}
    (a : CtxHom Γ [.inl e.1]) :
    Provable ((companionPres m).Etot ES) (E8_40_push m (Term.app (S := (companionSig m).tilde) (.inl e) a))
      (((E8_40_R m).onSym (.inl e)).subst
        (CtxHom.ofMap (E8_40_R m).onSrt [.inl e.1] (fun _ y => E8_40_push m (a y)))) := by
  have key := Provable.subst (Provable.ax (E := (companionPres m).Etot ES) (companionEdgeEq m e)
    (Or.inr (Or.inl ⟨e, rfl⟩))) a
  refine E8_40_prov_eq key ?_ ?_
  · show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero =>
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    | succ x => cases x
  · refine (Term.subst_subst (S := (companionSig m).tilde) _ _ _).trans ?_
    unfold graphR
    erw [Term.translateV_comp]
    show Term.subst _ _ = Term.subst (Term.translate _ _ _) _
    congr 1
    · congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    · funext s y
      cases y with
      | zero =>
        show Term.app _ _ = Term.app _ _
        congr 1; funext s z
        cases z with
        | zero => rfl
        | succ z => cases z
      | succ y => cases y

/-- per-symbol normal form, attributes of `Ξ`: the companion observation equation. -/
theorem E8_40_symO (att : P.prof.sig.Att) {Γ : Ctx (companionSig m).tilde}
    (a : CtxHom Γ [.inl (P.prof.sig.src att)]) :
    Provable ((companionPres m).Etot ES)
      (E8_40_push m (Term.app (S := (companionSig m).tilde) (.inr (.inr (.inr (.inl att)))) a))
      (((E8_40_R m).onSym (.inr (.inr (.inr (.inl att))))).subst
        (CtxHom.ofMap (E8_40_R m).onSrt [.inl (P.prof.sig.src att)]
          (fun _ y => E8_40_push m (a y)))) := by
  have key := Provable.subst (Provable.ax (E := (companionPres m).Etot ES) (companionObsEq m att)
    (Or.inr (Or.inr ⟨att, rfl⟩))) a
  refine E8_40_prov_eq key ?_ ?_
  · show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero => rfl
    | succ x => cases x
  · refine (Term.subst_subst (S := (companionSig m).tilde) _ _ _).trans ?_
    show Term.subst (Term.translate _ _ _) _ = Term.subst (Term.translate _ _ _) _
    congr 1
    · congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    · funext s y
      cases y with
      | zero =>
        show Term.app _ _ = Term.app _ _
        congr 1; funext s z
        cases z with
        | zero => rfl
        | succ z => cases z
      | succ y => cases y

/-- per-symbol normal form, all symbols. -/
theorem E8_40_sym (f : (companionSig m).tilde.Sym) {Γ : Ctx (companionSig m).tilde}
    (a : CtxHom Γ ((companionSig m).tilde.dom f)) :
    Provable ((companionPres m).Etot ES) (E8_40_push m (Term.app f a))
      (((E8_40_R m).onSym f).subst
        (CtxHom.ofMap (E8_40_R m).onSrt _ (fun _ y => E8_40_push m (a y)))) := by
  rcases f with e | e | f | att | att | a' | ω
  · exact E8_40_symE m e a
  · exact E8_40_prov_eq (.refl _) rfl (eq_of_heq (E8_40_symR m (.inl e) a))
  · exact E8_40_prov_eq (.refl _) rfl (eq_of_heq (E8_40_symR m (.inr (.inr f)) a))
  · exact E8_40_symO m att a
  · exact E8_40_prov_eq (.refl _) rfl (eq_of_heq (E8_40_symR m (.inr (.inl att)) a))
  · refine E8_40_prov_eq (.refl _) rfl ?_
    show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero => rfl
    | succ x => cases x
  · exact nomatch ω

/-- **Normal form**: `push t ≈ R(t)[x ≔ push x]`. -/
theorem E8_40_NF {Γ : Ctx (companionSig m).tilde} {s : (companionSig m).tilde.Srt}
    (t : Term (companionSig m).tilde Γ s) :
    Provable ((companionPres m).Etot ES) (E8_40_push m t)
      (t.translate (E8_40_R m) (fun _ x => E8_40_push m (Term.var x))) := by
  induction t with
  | var x => exact .refl _
  | app f a ih =>
    refine .trans (E8_40_sym m f a) ?_
    show Provable _ _ (Term.subst ((E8_40_R m).onSym f)
      (CtxHom.ofMap (E8_40_R m).onSrt _ (fun _ y => Term.translate (E8_40_R m) _ (a y))))
    exact Provable.subst_right _ (fun _ z => ofMap_provable _ _ _ _ (fun _ y => ih y) z)
theorem E8_40_tau_ty (t : CxtE ES) (s : (Q.schema ES).Collage)
    (e : ((companionPres m).ιL ES).obj ((P.collageIncl ES).obj ((P.schema ES).ιT.obj t)) =
      ((companionPres m).ιR ES).obj ((Q.collageIncl ES).obj ((Q.schema ES).ιT.obj t)))
    (h : ((companionPres m).ιL ES).obj ((P.collageIncl ES).obj ((P.schema ES).ιT.obj t)) ⟶
      ((companionPres m).ιR ES).obj ((Q.collageIncl ES).obj s)) :
    E8_40_tau m _ s h =
      (Classical.choice ((companionPres m).ιR_fullyFaithful ES)).preimage (eqToHom e.symm ≫ h) := by
  set ffR := Classical.choice ((companionPres m).ιR_fullyFaithful ES)
  have hk := ffR.map_preimage (eqToHom e.symm ≫ h)
  set k := ffR.preimage (eqToHom e.symm ≫ h)
  have hh : h = eqToHom e ≫ ((companionPres m).ιR ES).map ((Q.collageIncl ES).map k) := by
    rw [← Functor.comp_map, hk]; simp
  apply (Classical.choice (Q.collageIncl_fullyFaithful ES)).map_injective
  unfold E8_40_tau
  rw [Functor.FullyFaithful.map_preimage, hh]
  have := Functor.congr_hom (E8_40_G2 m) k
  simp only [Functor.comp_map] at this
  rw [Functor.map_comp, this, eqToHom_map]
  simp
  erw [eqToHom_refl, Category.id_comp]
  rfl


/-- `x ↦ x.ψ_a`, the substitution `[x ≔ x.ψ_a] : (x : a) → (x : F a)` along `ι_R`. -/
noncomputable def E8_40_rho (a : P.V) :
    ∀ ⦃s : Q.sig.Srt⦄, Var [Sum.inl (m.KG.toKHom.onSrt a)] s →
      Term (companionSig m).tilde [Sum.inl a] ((sigR (companionSig m)).onSrt s)
  | _, .zero => psiTerm m a

theorem E8_40_key (a : P.V) {s : (companionSig m).tilde.Srt}
    (t : Term (companionSig m).tilde [Sum.inl a] s) :
    (t.translateV (E8_40_PiK m)).translate (sigR (companionSig m)) (E8_40_rho m a) =
      t.translate (E8_40_R m) (fun _ x => E8_40_push m (Term.var x)) := by
  unfold Term.translateV
  refine (KHom.translate_translate _ _ _ _ _).trans ?_
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ x => cases x

/-- `Π` is injective on `Hom((x : a), ι_R Y)`. -/
theorem E8_40_inj {a : P.V} {Y : Ctx Q.sig}
    (σ σ' : CtxHom (S := (companionSig m).tilde) [Sum.inl a] (Y.map (companionSig m).inclRSrt))
    (h : homRel (Q.Etot ES) (CtxHom.translate (E8_40_PiK m) σ)
      (CtxHom.translate (E8_40_PiK m) σ')) :
    homRel ((companionPres m).Etot ES) σ σ' := by
  intro s z
  obtain ⟨s0, z0, rfl, rfl⟩ := Var.map_surj _ Y z
  have hz := h (Var.map (E8_40_PiK m).onSrt (Var.map (companionSig m).inclRSrt z0))
  unfold CtxHom.translate at hz
  rw [ofMap_map_var, ofMap_map_var] at hz
  have hT : Provable ((companionPres m).Etot ES)
      (((σ (Var.map _ z0)).translateV (E8_40_PiK m)).translate (sigR (companionSig m)) (E8_40_rho m a))
      (((σ' (Var.map _ z0)).translateV (E8_40_PiK m)).translate (sigR (companionSig m)) (E8_40_rho m a)) :=
    Provable.translate ((companionPres m).respects_R ES) (E8_40_rho m a) hz
  rw [E8_40_key, E8_40_key] at hT
  show Provable _ (σ (Var.map _ z0)) (σ' (Var.map _ z0))
  have n1 := E8_40_NF m (σ (Var.map _ z0))
  have n2 := E8_40_NF m (σ' (Var.map _ z0))
  rcases s0 with b | τ
  · exact n1.trans (hT.trans n2.symm)
  · exact n1.trans (hT.trans n2.symm)

theorem E8_40_precomp_bij {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (fun x : Y ⟶ Z => f ≫ x) :=
  ⟨fun x y hxy => (cancel_epi f).1 hxy, fun k => ⟨inv f ≫ k, IsIso.hom_inv_id_assoc f k⟩⟩

theorem E8_40_eqToHom_sandwich {C : Type*} [Category C] {A Y B B' : C} (p : A = Y) (e1 : Y = A)
    (f : A ⟶ B) (q : B = B') (r : B' = B) :
    (eqToHom p ≫ (eqToHom e1 ≫ f) ≫ eqToHom q) ≫ eqToHom r = f := by
  subst p q; simp

theorem E8_40_tau_bij (r : (P.schema ES).Collage) (s : (Q.schema ES).Collage) :
    Function.Bijective (E8_40_tau m r s) := by
  rcases r with c | t
  · obtain ⟨⟨⟨Θ⟩⟩, a, ha⟩ := c
    change Θ = [a] at ha
    subst ha
    constructor
    · intro h h' hh
      have hh2 := congrArg (Q.collageIncl ES).map hh
      unfold E8_40_tau at hh2
      simp only [Functor.FullyFaithful.map_preimage, cancel_epi, cancel_mono] at hh2
      obtain ⟨σ, rfl⟩ : ∃ σ : CtxHom (S := (companionSig m).tilde) [Sum.inl a]
          (((Q.collageIncl ES).obj s).as.ctx.map (companionSig m).inclRSrt),
          (Quotient.functor (homRel ((companionPres m).Etot ES))).map
            (X := ⟨[Sum.inl a]⟩) (Y := ⟨_⟩) σ = h := ⟨Quot.out h, Quot.out_eq h⟩
      obtain ⟨σ', rfl⟩ : ∃ σ : CtxHom (S := (companionSig m).tilde) [Sum.inl a]
          (((Q.collageIncl ES).obj s).as.ctx.map (companionSig m).inclRSrt),
          (Quotient.functor (homRel ((companionPres m).Etot ES))).map
            (X := ⟨[Sum.inl a]⟩) (Y := ⟨_⟩) σ = h' := ⟨Quot.out h', Quot.out_eq h'⟩
      change (Quotient.functor (homRel (Q.Etot ES))).map (CtxHom.translate (E8_40_PiK m) σ) =
        (Quotient.functor (homRel (Q.Etot ES))).map (CtxHom.translate (E8_40_PiK m) σ') at hh2
      exact (Quotient.functor_map_eq_iff _ _ _).2
        (E8_40_inj m σ σ' ((Quotient.functor_map_eq_iff _ _ _).1 hh2))
    · intro k
      let u := (Quotient.functor (homRel ((companionPres m).Etot ES))).map
        (X := ⟨[Sum.inl a]⟩) (Y := ⟨[Sum.inr (Sum.inl (m.KG.toKHom.onSrt a))]⟩)
        (Term.args1 (psiTerm m a))
      have e1 := Functor.congr_obj (E8_40_G1 m) (.ent ⟨⟨⟨[a]⟩⟩, a, rfl⟩)
      refine ⟨u ≫ ((companionPres m).ιR ES).map (eqToHom e1 ≫ (Q.collageIncl ES).map k), ?_⟩
      have hu : (E8_40_Pi m).map u = 𝟙 _ := by
        have hc : (CtxHom.translate (E8_40_PiK m) (Term.args1 (psiTerm m a)) :
            CtxHom (S := Q.sig) [Sum.inl (m.KG.toKHom.onSrt a)] [Sum.inl (m.KG.toKHom.onSrt a)]) =
            𝟙 (⟨[Sum.inl (m.KG.toKHom.onSrt a)]⟩ : Cxt Q.sig) := by
          funext s y
          cases y with
          | zero => rfl
          | succ y => cases y
        exact (congrArg (Quotient.functor (homRel (Q.Etot ES))).map hc).trans
          ((Quotient.functor (homRel (Q.Etot ES))).map_id _)
      have h2 := Functor.congr_hom (E8_40_H2 m) (eqToHom e1 ≫ (Q.collageIncl ES).map k)
      simp only [Functor.comp_map, Functor.id_map] at h2
      unfold E8_40_tau
      erw [Functor.map_comp (E8_40_Pi m) u, hu, Category.id_comp, h2]
      apply (Classical.choice (Q.collageIncl_fullyFaithful ES)).map_injective
      erw [Functor.FullyFaithful.map_preimage]
      erw [Category.id_comp]
      exact E8_40_eqToHom_sandwich (C := CxtE (Q.Etot ES)) _ _ _ _ _
  · show Function.Bijective (E8_40_tau m ((P.schema ES).ιT.obj t) s)
    have e := Functor.congr_obj (BimodPres.theta_eq ES (companionPres m)) t
    have hfun := funext (E8_40_tau_ty m t s e)
    rw [hfun]
    exact (Classical.choice ((companionPres m).ιR_fullyFaithful ES)).homEquiv.symm.bijective.comp
      (E8_40_precomp_bij _)

/-- `M ≅ F̂` as `Type`-valued functors. -/
noncomputable def E8_40_isoFun :
    (companionPres m).Mfun ES ≅ m.toMapping.collage.op ⋙ coyoneda :=
  NatIso.ofComponents
    (fun r => NatIso.ofComponents
      (fun s => (Equiv.ofBijective _ (E8_40_tau_bij m r.unop s)).toIso)
      (by intro s s' g; ext h; exact E8_40_tau_nat_s m r.unop g h))
    (by intro r r' f; ext s h; exact E8_40_tau_nat_r m f.unop s h)


/-- the lift of `E8_40_isoFun` to `S-Inst`. -/
noncomputable def E8_40_isoInst :
    (companionPres m).M ES ≅ m.toMapping.collage.op ⋙ yInst (Q.schema ES) :=
  ((IsInstance (Q.schema ES)).fullyFaithfulι.whiskeringRight _).preimageIso (E8_40_isoFun m)

theorem E8_40_iso_heq {C D : Type*} [Category C] [Category D] {A A' B : C ⥤ D} (e : A = A')
    (i : A ≅ B) (j : A' ≅ B) (hij : HEq i j) : i.hom = eqToHom e ≫ j.hom := by
  subst e; cases hij; simp

theorem E8_40_E :
    (P.schema ES).ιT.op ⋙ (companionPres m).Mfun ES =
      (Q.schema ES).ιT.op ⋙ ((Q.collageIncl ES ⋙ (companionPres m).ιR ES).op ⋙ coyoneda ⋙
        (Functor.whiskeringLeft _ _ _).obj (Q.collageIncl ES ⋙ (companionPres m).ιR ES)) := by
  show (P.ιTy ES ⋙ (companionPres m).ιL ES).op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
          (Q.collageIncl ES ⋙ (companionPres m).ιR ES) = _
  rw [BimodPres.theta_eq]
  rfl

theorem E8_40_alpha_key :
    ((Functor.whiskeringRight _ _ _).obj (IsInstance (Q.schema ES)).ι).map
        ((companionPres m).alphaCanon ES).hom =
      eqToHom (E8_40_E m) ≫ (Functor.isoWhiskerLeft (Q.schema ES).ιT.op
        (BimodPres.coyoWhisk _ (Classical.choice ((companionPres m).ιR_fullyFaithful ES)))).hom := by
  unfold BimodPres.alphaCanon
  simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  apply E8_40_iso_heq
  exact cast_heq _ _

theorem E8_40_eqToHom_type {C : Type*} [Category C] {A A' Z : C} (e : A = A')
    (p : (A ⟶ Z) = (A' ⟶ Z)) (h : A ⟶ Z) :
    (eqToHom p : (A ⟶ Z) ⟶ (A' ⟶ Z)) h = eqToHom e.symm ≫ h := by
  subst e; simp

theorem E8_40_comm :
    Functor.whiskerLeft (P.schema ES).ιT.op (E8_40_isoInst m).hom ≫
      (AlgDB.SchemaMapping.companion m.toMapping).α.hom =
    ((companionPres m).bimodule ES).α.hom := by
  apply ((IsInstance (Q.schema ES)).fullyFaithfulι.whiskeringRight _).map_injective
  show _ = ((Functor.whiskeringRight _ _ _).obj (IsInstance (Q.schema ES)).ι).map
        ((companionPres m).alphaCanon ES).hom
  rw [E8_40_alpha_key]
  have hL : ((Functor.whiskeringRight _ _ _).obj (IsInstance (Q.schema ES)).ι).map
      (Functor.whiskerLeft (P.schema ES).ιT.op (E8_40_isoInst m).hom ≫
        (AlgDB.SchemaMapping.companion m.toMapping).α.hom) =
      Functor.whiskerLeft (P.schema ES).ιT.op (E8_40_isoFun m).hom := by
    ext τ s h; rfl
  rw [hL]
  ext τ s h
  simp [E8_40_isoFun, BimodPres.coyoWhisk, Equiv.toIso]
  refine (E8_40_tau_ty m τ.unop s (Functor.congr_obj (BimodPres.theta_eq ES _) τ.unop) h).trans ?_
  congr 1
  exact (E8_40_eqToHom_type (Functor.congr_obj (BimodPres.theta_eq ES _) τ.unop) _ h).symm

theorem E8_40_inv_comm {𝒯 : Type u} [SmallCategory 𝒯] {R S : AlgDB.Schema 𝒯}
    {M N : AlgDB.Bimodule R S} (f : M ⟶ N) (e : M.M ≅ N.M) (he : e.hom = f.φ) :
    Functor.whiskerLeft R.ιT.op e.inv ≫ M.α.hom = N.α.hom := by
  rw [← f.comm, ← he, ← Category.assoc, ← Functor.whiskerLeft_comp, e.inv_hom_id,
    Functor.whiskerLeft_id', Category.id_comp]

noncomputable def E8_40_compHom :
    (companionPres m).bimodule ES ⟶ AlgDB.SchemaMapping.companion m.toMapping :=
  ⟨(E8_40_isoInst m).hom, E8_40_comm m⟩

/-- **Example 8.40 (companion).** The bimodule presented by `companionPres m` is the companion
`F̂` of the schema morphism `F = m.toMapping`. -/
noncomputable def companion_iso :
    (companionPres m).bimodule ES ≅ AlgDB.SchemaMapping.companion m.toMapping where
  hom := E8_40_compHom m
  inv := ⟨(E8_40_isoInst m).inv, E8_40_inv_comm (E8_40_compHom m) (E8_40_isoInst m) rfl⟩
  hom_inv_id := AlgDB.Bimodule.hom_ext (E8_40_isoInst m).hom_inv_id
  inv_hom_id := AlgDB.Bimodule.hom_ext (E8_40_isoInst m).inv_hom_id

/-! ### The conjoint `F̌ : S ⇸ R` -/

/-- `G_Ξ ⊂ Ξ̃ → Ω̃` for the left (source) schema `Q` of a bimodule signature `Q ⇸ P`. -/
noncomputable def graphL (B : BimodSig Q P) : KHom (Signature.ofQuiver Q.V) B.tilde :=
  KHom.comp (Signature.Hom.toKHom Q.prof.sig.inclGraph) (Signature.Hom.toKHom B.inclL)

/-- `Ξ̃ → Ω̃`, the left inclusion as a Kleisli morphism. -/
noncomputable def sigL (B : BimodSig Q P) : KHom Q.sig B.tilde := Signature.Hom.toKHom B.inclL

/-- Bimodule signature of `F̌`: one generator `φ_r : F_e(r) → r` per entity `r ∈ R_e`, no
observable generators. -/
def conjointSig : BimodSig Q P where
  Ωe := { Att := P.V, src := (fun r => m.KG.toKHom.onSrt r), tgt := (fun r => r) }
  Ωo := { Att := PEmpty, src := (fun x => nomatch x), tgt := (fun x => nomatch x) }

/-- the term `x.φ_r` in context `(x : F_e(r))`. -/
def phiTerm (r : P.V) :
    Term (conjointSig m).tilde [.inl (m.KG.toKHom.onSrt r)] (.inr (.inl r)) :=
  Term.app (S := (conjointSig m).tilde) (.inr (.inr (.inr (.inr (.inr (.inl r))))))
    (Term.args1 (Term.var Var.zero))

/-- `x.φ_r.f = x.F_e(f).φ_r'` in context `(x : F_e(r))`, for an edge `f : r → r'`. -/
noncomputable def conjointEdgeEq (e : Σ (a b : P.V), a ⟶ b) : Equation (conjointSig m).tilde where
  ctx := [.inl (m.KG.toKHom.onSrt e.1)]
  srt := .inr (.inl e.2.1)
  lhs := Term.app (S := (conjointSig m).tilde) (.inr (.inl e)) (Term.args1 (phiTerm m e.1))
  rhs := Term.app (S := (conjointSig m).tilde) (.inr (.inr (.inr (.inr (.inr (.inl e.2.1))))))
    (Term.args1 ((m.KG.toKHom.onSym e).translateV (graphL (conjointSig m))))

/-- `x.φ_r.att = x.F_o(att)` in context `(x : F_e(r))`, for an attribute `att : r → τ`. -/
noncomputable def conjointObsEq (att : P.prof.sig.Att) : Equation (conjointSig m).tilde where
  ctx := [.inl (m.KG.toKHom.onSrt (P.prof.sig.src att))]
  srt := .inr (.inr (P.prof.sig.tgt att))
  lhs := Term.app (S := (conjointSig m).tilde) (.inr (.inr (.inr (.inr (.inl att)))))
    (Term.args1 (phiTerm m (P.prof.sig.src att)))
  rhs := (obsF m att).translateV (sigL (conjointSig m))

/-- The presentation of the conjoint `F̌ : S ⇸ R` (Example 8.40). -/
noncomputable def conjointPres : BimodPres Q P where
  sig := conjointSig m
  eqns := {e | (∃ f, e = conjointEdgeEq m f) ∨ ∃ att, e = conjointObsEq m att}
  bimod := by
    rintro e (⟨f, rfl⟩ | ⟨att, rfl⟩)
    · exact ⟨⟨_, rfl⟩, _, rfl⟩
    · exact ⟨⟨_, rfl⟩, _, rfl⟩

/-! ### Proof of `conjoint_iso`

The retraction `Π' : Ω̃ → Ξ̃'` (`φ_r ↦ x`, `f ↦ F(f)` on `Ξ̃`, identity on `Ξ̃'`) respects the
equations; the presented bimodule is then compared with the conjoint through `Π'`. -/

/-- `Π'` on sorts. -/
def E8_40_cpiSrt : (conjointSig m).tilde.Srt → Q.sig.Srt
  | .inl b => .inl b
  | .inr (.inl a) => .inl (m.KG.toKHom.onSrt a)
  | .inr (.inr τ) => .inr τ

theorem E8_40_cdom_sym (f : S.Sym) :
    ((conjointSig m).tilde.dom (.inr (.inr (.inl f)))).map (E8_40_cpiSrt m) =
      Q.sig.dom (.inr (.inr f)) := by
  exact (List.map_map (l := S.dom f)
    (f := fun τ => (Sum.inr (Sum.inr τ) : (conjointSig m).tilde.Srt)) (g := E8_40_cpiSrt m)).trans rfl

/-- `Π' : Ω̃ → Ξ̃'` in `ASig*`. -/
noncomputable def E8_40_cPiK : KHom (conjointSig m).tilde Q.sig where
  onSrt := E8_40_cpiSrt m
  onSym
    | .inl e => Term.app (S := Q.sig) (.inl e) (Term.args1 (Term.var Var.zero))
    | .inr (.inl e) => (m.KG.toKHom.onSym e).translateV (Signature.Hom.toKHom Q.prof.sig.inclGraph)
    | .inr (.inr (.inl f)) => Term.app (S := Q.sig) (.inr (.inr f))
        (fun s x => Term.var (cast (congrArg (fun l => Var l s) (E8_40_cdom_sym m f).symm) x))
    | .inr (.inr (.inr (.inl att))) =>
        Term.app (S := Q.sig) (.inr (.inl att)) (Term.args1 (Term.var Var.zero))
    | .inr (.inr (.inr (.inr (.inl att)))) => obsF m att
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => Term.var Var.zero
    | .inr (.inr (.inr (.inr (.inr (.inr ω))))) => nomatch ω

/-- (A') `Π' ∘ ι_L = id`. -/
theorem E8_40_cA : (Signature.Hom.toKHom (conjointSig m).inclL).comp (E8_40_cPiK m) =
    KHom.id Q.sig := by
  have hsrt : E8_40_cpiSrt m ∘ (conjointSig m).inclLSrt = _root_.id := by
    funext s; rcases s with b | τ <;> rfl
  refine E8_40_khom_ext _ _ hsrt ?_
  · rintro (e | att | f)
    · refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1; funext s x
      cases x with
      | zero => rfl
      | succ y => cases y
    · refine heq_of_eq ?_
      show Term.app _ _ = Term.app _ _
      congr 1; funext s x
      cases x with
      | zero => rfl
      | succ y => cases y
    · have hl : ((conjointSig m).tilde.dom ((conjointSig m).inclLSym (.inr (.inr f)))).map
          (E8_40_cpiSrt m) = (Q.sig.dom (.inr (.inr f))).map
            (E8_40_cpiSrt m ∘ (conjointSig m).inclLSrt) :=
        (congrArg (List.map _) ((conjointSig m).inclL_map_dom _)).trans List.map_map
      refine E8_40_app_heq (T := Q.sig) (.inr (.inr f)) (congrArg (fun F => List.map F _) hsrt)
        _ _ (fun s x => ?_)
      refine (heq_of_eq (E8_40_ofMap_varHEq (E8_40_cpiSrt m) _ hl _ (fun _ y =>
        (Var.heq_mapComp_map _ _ _ _).trans
          (E8_40_varMap_cast _ ((conjointSig m).inclL_map_dom _) y)) _)).trans ?_
      exact heq_termVar (congrArg (fun F => List.map F _) hsrt)
        (((cast_heq _ _).trans (cast_heq _ _)).trans (Var.heq_map_id _ x).symm)

/-- (B') `Π' ∘ ι_R = F` on `Ξ̃`. -/
theorem E8_40_cB : (Signature.Hom.toKHom (conjointSig m).inclR).comp (E8_40_cPiK m) =
    m.KT.toKHom := by
  have hsrt : E8_40_cpiSrt m ∘ (conjointSig m).inclRSrt = m.KT.toKHom.onSrt := by
    funext s; rcases s with a | τ
    · exact (E8_40_onSrt_ent m a).symm
    · exact (E8_40_onSrt_ty m τ).symm
  refine E8_40_khom_ext _ _ hsrt ?_
  intro f
  refine (E8_40_toKHom_comp_heq _ _ f).trans ?_
  rcases f with e | att | f
  · refine (heq_of_eq (E8_40_KG_graph m e)).trans ?_
    refine (congr_arg_heq (fun F : KHom _ _ => F.onSym e)
      (congrArg PresHom.toKHom m.comm_g)).symm.trans ?_
    exact E8_40_toKHom_comp_heq P.prof.sig.inclGraph m.KT.toKHom e
  · exact cast_heq _ _
  · refine HEq.trans ?_ (E8_40_toKHom_comp_heq P.prof.sig.inclSig m.KT.toKHom f)
    refine HEq.trans ?_ (congr_arg_heq (fun F : KHom _ _ => F.onSym f)
      (congrArg PresHom.toKHom m.comm_s)).symm
    refine HEq.trans ?_ (E8_40_toKHom_onSym_heq Q.prof.sig.inclSig f).symm
    refine E8_40_app_heq (T := Q.sig) (.inr (.inr f)) ?_ _ _ (fun s x => ?_)
    · exact (E8_40_cdom_sym m f).trans (Q.prof.sig.inclSig.map_dom f)
    · exact heq_termVar ((E8_40_cdom_sym m f).trans (Q.prof.sig.inclSig.map_dom f))
        ((cast_heq _ _).trans (cast_heq _ _).symm)

theorem E8_40_graphL_Pi :
    (graphL (conjointSig m)).comp (E8_40_cPiK m) =
      Signature.Hom.toKHom Q.prof.sig.inclGraph := by
  unfold graphL
  rw [KHom.assoc, E8_40_cA, KHom.comp_id]

theorem E8_40_cedge_heq (e : Σ (a b : P.V), a ⟶ b) :
    HEq ((conjointEdgeEq m e).lhs.translateV (E8_40_cPiK m))
      (m.KG.toKHom.onSym e |>.translateV (Signature.Hom.toKHom Q.prof.sig.inclGraph)) := by
  show HEq (Term.subst ((m.KG.toKHom.onSym e).translateV
    (Signature.Hom.toKHom Q.prof.sig.inclGraph)) _) _
  exact Term.rename_heq rfl _ (fun s y => by
    cases y with
    | zero => rfl
    | succ y => cases y) _

theorem E8_40_cedge_heq' (e : Σ (a b : P.V), a ⟶ b) :
    HEq ((conjointEdgeEq m e).rhs.translateV (E8_40_cPiK m))
      (m.KG.toKHom.onSym e |>.translateV (Signature.Hom.toKHom Q.prof.sig.inclGraph)) := by
  show HEq (((m.KG.toKHom.onSym e).translateV (graphL (conjointSig m))).translateV
    (E8_40_cPiK m)) _
  refine (E8_40_translateV_comp_heq _ _ _).symm.trans ?_
  rw [E8_40_graphL_Pi]

theorem E8_40_cobs_heq (att : P.prof.sig.Att) :
    HEq ((conjointObsEq m att).lhs.translateV (E8_40_cPiK m)) (obsF m att) := by
  show HEq (Term.subst (obsF m att) _) _
  exact Term.rename_heq rfl _ (fun s y => by
    cases y with
    | zero => rfl
    | succ y => cases y) _

theorem E8_40_cobs_heq' (att : P.prof.sig.Att) :
    HEq ((conjointObsEq m att).rhs.translateV (E8_40_cPiK m)) (obsF m att) := by
  refine (E8_40_translateV_comp_heq _ _ _).symm.trans ?_
  have h : (sigL (conjointSig m)).comp (E8_40_cPiK m) = KHom.id Q.sig := E8_40_cA m
  rw [h]
  exact E8_40_translateV_id_heq _

/-- `Π'` respects the equations. -/
theorem E8_40_cPi_resp : (E8_40_cPiK m).Resp ((conjointPres m).Etot ES) (Q.Etot ES) := by
  rintro e ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | (⟨f, rfl⟩ | ⟨att, rfl⟩))
  · refine E8_40_prov_of_comp (F := Signature.Hom.toKHom (conjointSig m).inclL) ?_
    rw [E8_40_cA]
    exact KHom.resp_id _ e0 he0
  · refine E8_40_prov_of_comp (F := Signature.Hom.toKHom (conjointSig m).inclR) ?_
    rw [E8_40_cB]
    exact m.KT.resp e0 he0
  · rw [eq_of_heq ((E8_40_cedge_heq m f).trans (E8_40_cedge_heq' m f).symm)]
    exact .refl _
  · rw [eq_of_heq ((E8_40_cobs_heq m att).trans (E8_40_cobs_heq' m att).symm)]
    exact .refl _

noncomputable abbrev E8_40_cBp : APr.{u} := ⟨(conjointSig m).tilde, (conjointPres m).Etot ES⟩

noncomputable def E8_40_cpiP : E8_40_cBp m ⟶ tPres ES Q := ⟨E8_40_cPiK m, E8_40_cPi_resp m⟩

noncomputable abbrev E8_40_cPi : CxtE ((conjointPres m).Etot ES) ⥤ CxtE (Q.Etot ES) :=
  cxtMap (E8_40_cpiP m)

theorem E8_40_cH1 : (conjointPres m).ιR ES ⋙ E8_40_cPi m = cxtMap m.KT := by
  let gR : tPres ES P ⟶ E8_40_cBp m := ⟨_, (conjointPres m).respects_R ES⟩
  have : (conjointPres m).ιR ES = cxtMap gR := rfl
  rw [this]
  exact (cxtMap_comp gR (E8_40_cpiP m)).symm.trans
    (congrArg cxtMap (show gR ≫ E8_40_cpiP m = m.KT from PresHom.ext (E8_40_cB m)))

theorem E8_40_cH2 : (conjointPres m).ιL ES ⋙ E8_40_cPi m = 𝟭 _ := by
  let gL : tPres ES Q ⟶ E8_40_cBp m := ⟨_, (conjointPres m).respects_L ES⟩
  have : (conjointPres m).ιL ES = cxtMap gL := rfl
  rw [this]
  have h : gL ≫ E8_40_cpiP m = 𝟙 (tPres ES Q) := PresHom.ext (E8_40_cA m)
  exact (cxtMap_comp gL (E8_40_cpiP m)).symm.trans ((congrArg cxtMap h).trans (cxtMap_id _))

theorem E8_40_cG1 : (P.collageIncl ES ⋙ (conjointPres m).ιR ES) ⋙ E8_40_cPi m =
    m.toMapping.collage ⋙ Q.collageIncl ES := by
  rw [Functor.assoc, E8_40_cH1, E8_40_collage_comm]
  rfl

theorem E8_40_cG2 : (Q.collageIncl ES ⋙ (conjointPres m).ιL ES) ⋙ E8_40_cPi m =
    Q.collageIncl ES := by
  rw [Functor.assoc, E8_40_cH2, Functor.comp_id]

/-- the comparison `M(s, r) → Hom(s, F r)`, `h ↦ Π'(h)`. -/
noncomputable def E8_40_ctau (s : (Q.schema ES).Collage) (r : (P.schema ES).Collage)
    (h : ((conjointPres m).ιL ES).obj ((Q.collageIncl ES).obj s) ⟶
      ((conjointPres m).ιR ES).obj ((P.collageIncl ES).obj r)) :
    s ⟶ m.toMapping.collage.obj r :=
  (Classical.choice (Q.collageIncl_fullyFaithful ES)).preimage
    (eqToHom (Functor.congr_obj (E8_40_cG2 m) s).symm ≫ (E8_40_cPi m).map h ≫
      eqToHom (Functor.congr_obj (E8_40_cG1 m) r))

theorem E8_40_ctau_nat_r (s : (Q.schema ES).Collage) {r r' : (P.schema ES).Collage} (g : r ⟶ r')
    (h : ((conjointPres m).ιL ES).obj ((Q.collageIncl ES).obj s) ⟶
      ((conjointPres m).ιR ES).obj ((P.collageIncl ES).obj r)) :
    E8_40_ctau m s r' (h ≫ ((conjointPres m).ιR ES).map ((P.collageIncl ES).map g)) =
      E8_40_ctau m s r h ≫ m.toMapping.collage.map g := by
  apply (Classical.choice (Q.collageIncl_fullyFaithful ES)).map_injective
  unfold E8_40_ctau
  simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
  have := Functor.congr_hom (E8_40_cG1 m) g
  simp only [Functor.comp_map] at this
  rw [this]
  simp

theorem E8_40_ctau_nat_s {s s' : (Q.schema ES).Collage} (f : s ⟶ s') (r : (P.schema ES).Collage)
    (h : ((conjointPres m).ιL ES).obj ((Q.collageIncl ES).obj s') ⟶
      ((conjointPres m).ιR ES).obj ((P.collageIncl ES).obj r)) :
    E8_40_ctau m s r (((conjointPres m).ιL ES).map ((Q.collageIncl ES).map f) ≫ h) =
      f ≫ E8_40_ctau m s' r h := by
  apply (Classical.choice (Q.collageIncl_fullyFaithful ES)).map_injective
  unfold E8_40_ctau
  simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
  have := Functor.congr_hom (E8_40_cG2 m) f
  simp only [Functor.comp_map] at this
  rw [this]
  simp


/-! ### Conjoint normal form: every term is `φ` applied to a `Ξ̃'`-term -/

/-- `R' = ι_L ∘ Π' : Ω̃ → Ω̃`. -/
noncomputable abbrev E8_40_cR : KHom (conjointSig m).tilde (conjointSig m).tilde :=
  (E8_40_cPiK m).comp (sigL (conjointSig m))

/-- `pull`: apply `φ` on entity sorts of `Ξ`, identity otherwise. -/
noncomputable def E8_40_pull {Γ : Ctx (conjointSig m).tilde} :
    {s : (conjointSig m).tilde.Srt} → Term (conjointSig m).tilde Γ ((E8_40_cR m).onSrt s) →
      Term (conjointSig m).tilde Γ s
  | .inl _, t => t
  | .inr (.inl a), t => Term.app (S := (conjointSig m).tilde)
      (.inr (.inr (.inr (.inr (.inr (.inl a)))))) (Term.args1 t)
  | .inr (.inr _), t => t

theorem E8_40_pull_heq {Γ : Ctx (conjointSig m).tilde} {s : (conjointSig m).tilde.Srt}
    (hs : ∀ a, s ≠ .inr (.inl a)) (t : Term (conjointSig m).tilde Γ ((E8_40_cR m).onSrt s)) :
    HEq (E8_40_pull m t) t := by
  rcases s with b | a | τ
  · rfl
  · exact absurd rfl (hs a)
  · rfl

theorem E8_40_pull_congr {Γ : Ctx (conjointSig m).tilde} {s : (conjointSig m).tilde.Srt}
    {t t' : Term (conjointSig m).tilde Γ ((E8_40_cR m).onSrt s)}
    (h : Provable ((conjointPres m).Etot ES) t t') :
    Provable ((conjointPres m).Etot ES) (E8_40_pull m t) (E8_40_pull m t') := by
  rcases s with b | a | τ
  · exact h
  · exact .congr _ (fun _ y => by
      cases y with
      | zero => exact h
      | succ y => cases y)
  · exact h

theorem E8_40_dep_app_heq {α : Type u} {L : List α} {β : α → Sort*} (b : ∀ ⦃s : α⦄, Var L s → β s)
    {s1 s2 : α} (h : s1 = s2) {y1 : Var L s1} {y2 : Var L s2} (hy : HEq y1 y2) :
    HEq (b y1) (b y2) := by
  subst h; cases hy; rfl

theorem E8_40_inclL_cR :
    (Signature.Hom.toKHom (conjointSig m).inclL).comp (E8_40_cR m) = sigL (conjointSig m) := by
  show (Signature.Hom.toKHom (conjointSig m).inclL).comp ((E8_40_cPiK m).comp
    (Signature.Hom.toKHom (conjointSig m).inclL)) = _
  rw [← KHom.assoc, E8_40_cA, KHom.id_comp]
  rfl

theorem E8_40_cR_fix (s : Q.sig.Srt) :
    (E8_40_cR m).onSrt ((conjointSig m).inclLSrt s) = (conjointSig m).inclLSrt s := by
  rcases s with b | τ <;> rfl

theorem E8_40_inclL_notA (s : Q.sig.Srt) (a : P.V) :
    (conjointSig m).inclLSrt s ≠ .inr (.inl a) := by
  rcases s with b | τ <;> intro h <;> cases h

/-- per-symbol normal form, symbols of `Ξ̃'`. -/
theorem E8_40_csymL (g : Q.sig.Sym) {Γ : Ctx (conjointSig m).tilde}
    (b : ∀ ⦃s⦄, Var ((conjointSig m).tilde.dom ((conjointSig m).inclLSym g)) s →
      Term (conjointSig m).tilde Γ ((E8_40_cR m).onSrt s)) :
    HEq (Term.app (S := (conjointSig m).tilde) ((conjointSig m).inclLSym g)
        (fun _ y => E8_40_pull m (b y)))
      (E8_40_pull m (((E8_40_cR m).onSym ((conjointSig m).inclLSym g)).subst
        (CtxHom.ofMap (E8_40_cR m).onSrt _ b))) := by
  have hdom := (conjointSig m).inclL_map_dom g
  have hcod := (conjointSig m).inclL_map_cod g
  have hmem : ∀ x ∈ (conjointSig m).tilde.dom ((conjointSig m).inclLSym g),
      ∃ x0, x = (conjointSig m).inclLSrt x0 := by
    intro x hx
    rw [hdom] at hx
    obtain ⟨x0, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨x0, rfl⟩
  have hfix : ∀ x ∈ (conjointSig m).tilde.dom ((conjointSig m).inclLSym g),
      (E8_40_cR m).onSrt x = x := by
    intro x hx
    obtain ⟨x0, rfl⟩ := hmem x hx
    exact E8_40_cR_fix m x0
  have hΔ : ((conjointSig m).tilde.dom ((conjointSig m).inclLSym g)).map (E8_40_cR m).onSrt =
      (Q.sig.dom g).map (conjointSig m).inclLSrt := by
    rw [List.map_congr_left (g := id) hfix, List.map_id, hdom]
  have hs : (E8_40_cR m).onSrt ((conjointSig m).tilde.cod ((conjointSig m).inclLSym g)) =
      (conjointSig m).tilde.cod ((conjointSig m).inclLSym g) := by
    rw [hcod]; exact E8_40_cR_fix m _
  refine HEq.trans ?_ (E8_40_pull_heq m (fun a' => by rw [hcod]; exact E8_40_inclL_notA m _ a') _).symm
  have h1 : HEq ((E8_40_cR m).onSym ((conjointSig m).inclLSym g))
      (Term.app (S := (conjointSig m).tilde) ((conjointSig m).inclLSym g)
        (fun s x => Term.var (cast (congrArg (fun l => Var l s) hdom) x))) := by
    refine (E8_40_toKHom_comp_heq (conjointSig m).inclL (E8_40_cR m) g).symm.trans ?_
    refine (congr_arg_heq (fun K : KHom _ _ => K.onSym g) (E8_40_inclL_cR m)).trans ?_
    exact cast_heq _ _
  let σ2 : CtxHom Γ ((Q.sig.dom g).map (conjointSig m).inclLSrt) :=
    fun s z => E8_40_pull m (b (cast (congrArg (fun l => Var l s) hdom).symm z))
  have h2 : (Term.app (S := (conjointSig m).tilde) ((conjointSig m).inclLSym g)
        (fun s x => Term.var (cast (congrArg (fun l => Var l s) hdom) x))).subst σ2 =
      Term.app ((conjointSig m).inclLSym g) (fun _ y => E8_40_pull m (b y)) := by
    show Term.app _ _ = _
    congr 1; funext s x
    show E8_40_pull m (b (cast _ (cast _ x))) = E8_40_pull m (b x)
    rw [cast_cast]; rfl
  refine HEq.trans (heq_of_eq h2.symm) (E8_40_subst_heq hΔ.symm hs.symm h1.symm ?_)
  refine (ctxHom_heq rfl hΔ (fun s y1 y2 hy => ?_)).symm
  obtain ⟨s0, y, rfl, rfl⟩ := Var.map_surj (E8_40_cR m).onSrt _ y1
  rw [ofMap_map_var]
  have hfs : (E8_40_cR m).onSrt s0 = s0 := hfix s0 (E8_40_var_mem y)
  have hnot : ∀ a', s0 ≠ .inr (.inl a') := fun a' h => by
    obtain ⟨x0, hx0⟩ := hmem s0 (E8_40_var_mem y)
    rw [hx0] at h
    exact E8_40_inclL_notA m x0 a' h
  show HEq (b y) (E8_40_pull m (b (cast _ y2)))
  refine HEq.trans ?_ (E8_40_pull_heq m (fun a' => by rw [hfs]; exact hnot a') _).symm
  have hy' : HEq y (cast (congrArg (fun l => Var l _) hdom).symm y2) :=
    ((E8_40_var_map_fix _ _ hfix y).symm.trans hy).trans (cast_heq _ _).symm
  exact E8_40_dep_app_heq b hfs.symm hy'

/-- per-symbol normal form, edges of `Ξ`: the conjoint edge equation. -/
theorem E8_40_csymE (e : Σ (a b : P.V), a ⟶ b) {Γ : Ctx (conjointSig m).tilde}
    (b : ∀ ⦃s⦄, Var ((conjointSig m).tilde.dom (.inr (.inl e))) s →
      Term (conjointSig m).tilde Γ ((E8_40_cR m).onSrt s)) :
    Provable ((conjointPres m).Etot ES)
      (Term.app (S := (conjointSig m).tilde) (.inr (.inl e)) (fun _ y => E8_40_pull m (b y)))
      (E8_40_pull m (((E8_40_cR m).onSym (.inr (.inl e))).subst
        (CtxHom.ofMap (E8_40_cR m).onSrt _ b))) := by
  have key := Provable.subst (Provable.ax (E := (conjointPres m).Etot ES) (conjointEdgeEq m e)
    (Or.inr (Or.inl ⟨e, rfl⟩)))
    (CtxHom.ofMap (E8_40_cR m).onSrt _ b : CtxHom Γ [.inl (m.KG.toKHom.onSrt e.1)])
  refine E8_40_prov_eq key ?_ ?_
  · show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero =>
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    | succ x => cases x
  · show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero =>
      show Term.subst _ _ = Term.subst _ _
      congr 1
      unfold graphL
      erw [Term.translateV_comp]
      show Term.translate _ _ _ = Term.translate _ _ _
      congr 1
      funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    | succ x => cases x

/-- per-symbol normal form, attributes of `Ξ`: the conjoint observation equation. -/
theorem E8_40_csymO (att : P.prof.sig.Att) {Γ : Ctx (conjointSig m).tilde}
    (b : ∀ ⦃s⦄, Var ((conjointSig m).tilde.dom (.inr (.inr (.inr (.inr (.inl att)))))) s →
      Term (conjointSig m).tilde Γ ((E8_40_cR m).onSrt s)) :
    Provable ((conjointPres m).Etot ES)
      (Term.app (S := (conjointSig m).tilde) (.inr (.inr (.inr (.inr (.inl att)))))
        (fun _ y => E8_40_pull m (b y)))
      (E8_40_pull m (((E8_40_cR m).onSym (.inr (.inr (.inr (.inr (.inl att)))))).subst
        (CtxHom.ofMap (E8_40_cR m).onSrt _ b))) := by
  have key := Provable.subst (Provable.ax (E := (conjointPres m).Etot ES) (conjointObsEq m att)
    (Or.inr (Or.inr ⟨att, rfl⟩)))
    (CtxHom.ofMap (E8_40_cR m).onSrt _ b :
      CtxHom Γ [.inl (m.KG.toKHom.onSrt (P.prof.sig.src att))])
  refine E8_40_prov_eq key ?_ ?_
  · show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero =>
      show Term.app _ _ = Term.app _ _
      congr 1; funext s y
      cases y with
      | zero => rfl
      | succ y => cases y
    | succ x => cases x
  · show Term.subst (Term.translate _ _ _) _ = Term.subst (Term.translate _ _ _) _
    congr 1
    congr 1; funext s y
    cases y with
    | zero => rfl
    | succ y => cases y

/-- per-symbol normal form, all symbols. -/
theorem E8_40_csym (f : (conjointSig m).tilde.Sym) {Γ : Ctx (conjointSig m).tilde}
    (b : ∀ ⦃s⦄, Var ((conjointSig m).tilde.dom f) s →
      Term (conjointSig m).tilde Γ ((E8_40_cR m).onSrt s)) :
    Provable ((conjointPres m).Etot ES)
      (Term.app f (fun _ y => E8_40_pull m (b y)))
      (E8_40_pull m (((E8_40_cR m).onSym f).subst (CtxHom.ofMap (E8_40_cR m).onSrt _ b))) := by
  rcases f with e | e | f | att | att | a' | ω
  · exact E8_40_prov_eq (.refl _) rfl (eq_of_heq (E8_40_csymL m (.inl e) b))
  · exact E8_40_csymE m e b
  · exact E8_40_prov_eq (.refl _) rfl (eq_of_heq (E8_40_csymL m (.inr (.inr f)) b))
  · exact E8_40_prov_eq (.refl _) rfl (eq_of_heq (E8_40_csymL m (.inr (.inl att)) b))
  · exact E8_40_csymO m att b
  · refine E8_40_prov_eq (.refl _) rfl ?_
    show Term.app _ _ = Term.app _ _
    congr 1; funext s x
    cases x with
    | zero => rfl
    | succ x => cases x
  · exact nomatch ω

/-- **Normal form**: `t ≈ pull (R'(t)[ρ])` whenever `pull ∘ ρ ≈ var`. -/
theorem E8_40_cNF {Γ : Ctx (conjointSig m).tilde}
    (ρ : ∀ ⦃s⦄, Var Γ s → Term (conjointSig m).tilde Γ ((E8_40_cR m).onSrt s))
    (hρ : ∀ ⦃s⦄ (x : Var Γ s), Provable ((conjointPres m).Etot ES) (E8_40_pull m (ρ x)) (Term.var x))
    {s : (conjointSig m).tilde.Srt} (t : Term (conjointSig m).tilde Γ s) :
    Provable ((conjointPres m).Etot ES) t (E8_40_pull m (t.translate (E8_40_cR m) ρ)) := by
  induction t with
  | var x => exact (hρ x).symm
  | app f a ih =>
    refine .trans (.congr f (fun _ y => ih y)) ?_
    exact E8_40_csym m f (fun _ y => Term.translate (E8_40_cR m) ρ (a y))

/-- `x ↦ x` along `ι_L`, in context `(x : b)`. -/
noncomputable def E8_40_crho (b : Q.V) :
    ∀ ⦃s : Q.sig.Srt⦄, Var [Sum.inl b] s →
      Term (conjointSig m).tilde [Sum.inl b] ((sigL (conjointSig m)).onSrt s)
  | _, .zero => Term.var Var.zero

noncomputable def E8_40_crho' (b : Q.V) :
    ∀ ⦃s : (conjointSig m).tilde.Srt⦄, Var [Sum.inl b] s →
      Term (conjointSig m).tilde [Sum.inl b] ((E8_40_cR m).onSrt s)
  | _, .zero => Term.var Var.zero

theorem E8_40_ckey (b : Q.V) {s : (conjointSig m).tilde.Srt}
    (t : Term (conjointSig m).tilde [Sum.inl b] s) :
    (t.translateV (E8_40_cPiK m)).translate (sigL (conjointSig m)) (E8_40_crho m b) =
      t.translate (E8_40_cR m) (E8_40_crho' m b) := by
  unfold Term.translateV
  refine (KHom.translate_translate _ _ _ _ _).trans ?_
  congr 1
  funext s x
  cases x with
  | zero => rfl
  | succ x => cases x

/-- `Π'` is injective on `Hom((x : b), ι_R Y)`. -/
theorem E8_40_cinj {b : Q.V} {Y : Ctx P.sig}
    (σ σ' : CtxHom (S := (conjointSig m).tilde) [Sum.inl b] (Y.map (conjointSig m).inclRSrt))
    (h : homRel (Q.Etot ES) (CtxHom.translate (E8_40_cPiK m) σ)
      (CtxHom.translate (E8_40_cPiK m) σ')) :
    homRel ((conjointPres m).Etot ES) σ σ' := by
  intro s z
  obtain ⟨s0, z0, rfl, rfl⟩ := Var.map_surj _ Y z
  have hz := h (Var.map (E8_40_cPiK m).onSrt (Var.map (conjointSig m).inclRSrt z0))
  unfold CtxHom.translate at hz
  rw [ofMap_map_var, ofMap_map_var] at hz
  have hT : Provable ((conjointPres m).Etot ES)
      (((σ (Var.map _ z0)).translateV (E8_40_cPiK m)).translate (sigL (conjointSig m))
        (E8_40_crho m b))
      (((σ' (Var.map _ z0)).translateV (E8_40_cPiK m)).translate (sigL (conjointSig m))
        (E8_40_crho m b)) :=
    Provable.translate ((conjointPres m).respects_L ES) (E8_40_crho m b) hz
  rw [E8_40_ckey, E8_40_ckey] at hT
  have hρ : ∀ ⦃s⦄ (x : Var [Sum.inl b] s), Provable ((conjointPres m).Etot ES)
      (E8_40_pull m (E8_40_crho' m b x)) (Term.var x) := by
    intro s x
    cases x with
    | zero => exact .refl _
    | succ x => cases x
  show Provable _ (σ (Var.map _ z0)) (σ' (Var.map _ z0))
  exact (E8_40_cNF m _ hρ _).trans ((E8_40_pull_congr m hT).trans (E8_40_cNF m _ hρ _).symm)

theorem E8_40_eqToHom_loop {C : Type*} [Category C] {A B D : C} (p : A = B) (q : B = D)
    (r : D = A) : eqToHom p ≫ (eqToHom q ≫ 𝟙 D) ≫ eqToHom r = 𝟙 A := by
  subst p q; simp

theorem E8_40_eqToHom_loop3 {C : Type*} [Category C] {A B D : C} (p : A = B) (q : B = D)
    (r : D = A) : eqToHom p ≫ eqToHom q ≫ eqToHom r = 𝟙 A := by
  subst p q; simp

theorem E8_40_cPhi (a : P.V) :
    (E8_40_cPi m).map ((Quotient.functor (homRel ((conjointPres m).Etot ES))).map
        (X := ⟨[Sum.inl (m.KG.toKHom.onSrt a)]⟩) (Y := ⟨[Sum.inr (Sum.inl a)]⟩)
        (Term.args1 (phiTerm m a))) = 𝟙 _ := by
  have hc : (CtxHom.translate (E8_40_cPiK m) (Term.args1 (phiTerm m a)) :
      CtxHom (S := Q.sig) [Sum.inl (m.KG.toKHom.onSrt a)] [Sum.inl (m.KG.toKHom.onSrt a)]) =
      𝟙 (⟨[Sum.inl (m.KG.toKHom.onSrt a)]⟩ : Cxt Q.sig) := by
    funext s y
    cases y with
    | zero => rfl
    | succ y => cases y
  exact (congrArg (Quotient.functor (homRel (Q.Etot ES))).map hc).trans
    ((Quotient.functor (homRel (Q.Etot ES))).map_id _)

theorem E8_40_ce (t : CxtE ES) :
    ((conjointPres m).ιL ES).obj ((Q.collageIncl ES).obj ((Q.schema ES).ιT.obj t)) =
      ((conjointPres m).ιR ES).obj ((P.collageIncl ES).obj ((P.schema ES).ιT.obj t)) :=
  Functor.congr_obj (BimodPres.theta_eq ES (conjointPres m)) t

theorem E8_40_ceps_ty (t : CxtE ES) :
    E8_40_ctau m ((Q.schema ES).ιT.obj t) ((P.schema ES).ιT.obj t)
      (eqToHom (E8_40_ce m t)) = 𝟙 _ := by
  apply (Classical.choice (Q.collageIncl_fullyFaithful ES)).map_injective
  unfold E8_40_ctau
  erw [Functor.FullyFaithful.map_preimage, CategoryTheory.Functor.map_id, eqToHom_map]
  exact E8_40_eqToHom_loop3 (C := CxtE (Q.Etot ES)) _ _ _

/-- the counit `ε_r : ι_L(F r) → ι_R(r)` with `Π'(ε_r) = id`. -/
theorem E8_40_ceps (r : (P.schema ES).Collage) :
    ∃ ε : ((conjointPres m).ιL ES).obj ((Q.collageIncl ES).obj (m.toMapping.collage.obj r)) ⟶
      ((conjointPres m).ιR ES).obj ((P.collageIncl ES).obj r),
      E8_40_ctau m (m.toMapping.collage.obj r) r ε = 𝟙 _ := by
  rcases r with c | t
  · obtain ⟨⟨⟨Θ⟩⟩, a, ha⟩ := c
    change Θ = [a] at ha
    subst ha
    have e1 := Functor.congr_obj (E8_40_cG1 m) (.ent ⟨⟨⟨[a]⟩⟩, a, rfl⟩)
    refine ⟨eqToHom (congrArg ((conjointPres m).ιL ES).obj e1).symm ≫
      (Quotient.functor (homRel ((conjointPres m).Etot ES))).map
        (X := ⟨[Sum.inl (m.KG.toKHom.onSrt a)]⟩) (Y := ⟨[Sum.inr (Sum.inl a)]⟩)
        (Term.args1 (phiTerm m a)), ?_⟩
    apply (Classical.choice (Q.collageIncl_fullyFaithful ES)).map_injective
    unfold E8_40_ctau
    erw [Functor.FullyFaithful.map_preimage, CategoryTheory.Functor.map_id]
    erw [Functor.map_comp (E8_40_cPi m), E8_40_cPhi, eqToHom_map]
    exact E8_40_eqToHom_loop (C := CxtE (Q.Etot ES)) _ _ _
  · exact ⟨_, E8_40_ceps_ty m t⟩

theorem E8_40_ctau_bij (s : (Q.schema ES).Collage) (r : (P.schema ES).Collage) :
    Function.Bijective (E8_40_ctau m s r) := by
  have hsurj : Function.Surjective (E8_40_ctau m s r) := by
    intro k
    obtain ⟨ε, hε⟩ := E8_40_ceps m r
    refine ⟨((conjointPres m).ιL ES).map ((Q.collageIncl ES).map k) ≫ ε, ?_⟩
    rw [E8_40_ctau_nat_s, hε, Category.comp_id]
  refine ⟨?_, hsurj⟩
  rcases s with c | t
  · obtain ⟨⟨⟨Θ⟩⟩, b, hb⟩ := c
    change Θ = [b] at hb
    subst hb
    intro h h' hh
    have hh2 := congrArg (Q.collageIncl ES).map hh
    unfold E8_40_ctau at hh2
    simp only [Functor.FullyFaithful.map_preimage, cancel_epi, cancel_mono] at hh2
    obtain ⟨σ, rfl⟩ : ∃ σ : CtxHom (S := (conjointSig m).tilde) [Sum.inl b]
        (((P.collageIncl ES).obj r).as.ctx.map (conjointSig m).inclRSrt),
        (Quotient.functor (homRel ((conjointPres m).Etot ES))).map
          (X := ⟨[Sum.inl b]⟩) (Y := ⟨_⟩) σ = h := ⟨Quot.out h, Quot.out_eq h⟩
    obtain ⟨σ', rfl⟩ : ∃ σ : CtxHom (S := (conjointSig m).tilde) [Sum.inl b]
        (((P.collageIncl ES).obj r).as.ctx.map (conjointSig m).inclRSrt),
        (Quotient.functor (homRel ((conjointPres m).Etot ES))).map
          (X := ⟨[Sum.inl b]⟩) (Y := ⟨_⟩) σ = h' := ⟨Quot.out h', Quot.out_eq h'⟩
    change (Quotient.functor (homRel (Q.Etot ES))).map (CtxHom.translate (E8_40_cPiK m) σ) =
      (Quotient.functor (homRel (Q.Etot ES))).map (CtxHom.translate (E8_40_cPiK m) σ') at hh2
    exact (Quotient.functor_map_eq_iff _ _ _).2
      (E8_40_cinj m σ σ' ((Quotient.functor_map_eq_iff _ _ _).1 hh2))
  · show Function.Injective (E8_40_ctau m ((Q.schema ES).ιT.obj t) r)
    have e := E8_40_ce m t
    set ffR := Classical.choice ((conjointPres m).ιR_fullyFaithful ES)
    have gsurj : ∀ h : ((conjointPres m).ιL ES).obj ((Q.collageIncl ES).obj ((Q.schema ES).ιT.obj t)) ⟶
        ((conjointPres m).ιR ES).obj ((P.collageIncl ES).obj r),
        ∃ k : (P.schema ES).ιT.obj t ⟶ r,
          h = eqToHom e ≫ ((conjointPres m).ιR ES).map ((P.collageIncl ES).map k) := by
      intro h
      refine ⟨ffR.preimage (eqToHom e.symm ≫ h), ?_⟩
      rw [← Functor.comp_map, ffR.map_preimage]
      simp
    have hg : ∀ k : (P.schema ES).ιT.obj t ⟶ r,
        E8_40_ctau m _ r (eqToHom e ≫ ((conjointPres m).ιR ES).map ((P.collageIncl ES).map k)) =
          m.toMapping.collage.map k := by
      intro k
      rw [E8_40_ctau_nat_r, E8_40_ceps_ty]
      erw [Category.id_comp]
    intro h h' hh
    obtain ⟨k, rfl⟩ := gsurj h
    obtain ⟨k', rfl⟩ := gsurj h'
    rw [hg, hg] at hh
    have : k = k' := by
      rcases r with c | t'
      · exact PEmpty.elim (show PEmpty from k)
      · exact hh
    rw [this]

theorem E8_40_ctau_ty (t : CxtE ES) (r : (P.schema ES).Collage)
    (h : ((conjointPres m).ιL ES).obj ((Q.collageIncl ES).obj ((Q.schema ES).ιT.obj t)) ⟶
      ((conjointPres m).ιR ES).obj ((P.collageIncl ES).obj r)) :
    E8_40_ctau m _ r h = m.toMapping.collage.map
      ((Classical.choice ((conjointPres m).ιR_fullyFaithful ES)).preimage
        (eqToHom (E8_40_ce m t).symm ≫ h)) := by
  set ffR := Classical.choice ((conjointPres m).ιR_fullyFaithful ES)
  have hh : h = eqToHom (E8_40_ce m t) ≫ ((conjointPres m).ιR ES).map ((P.collageIncl ES).map
      (ffR.preimage (eqToHom (E8_40_ce m t).symm ≫ h))) := by
    rw [← Functor.comp_map, ffR.map_preimage]
    simp
  refine (congrArg (E8_40_ctau m _ r) hh).trans ?_
  rw [E8_40_ctau_nat_r, E8_40_ceps_ty]
  erw [Category.id_comp]

/-- `M ≅ F̌` as `Type`-valued functors. -/
noncomputable def E8_40_cisoFun :
    (conjointPres m).Mfun ES ≅
      coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj m.toMapping.collage :=
  NatIso.ofComponents
    (fun s => NatIso.ofComponents
      (fun r => (Equiv.ofBijective _ (E8_40_ctau_bij m s.unop r)).toIso)
      (by intro r r' g; ext h; exact E8_40_ctau_nat_r m s.unop g h))
    (by intro s s' f; ext r h; exact E8_40_ctau_nat_s m f.unop r h)

/-- the lift of `E8_40_cisoFun` to `R-Inst`. -/
noncomputable def E8_40_cisoInst :
    (conjointPres m).M ES ≅ yInst (Q.schema ES) ⋙ delta m.toMapping :=
  ((IsInstance (P.schema ES)).fullyFaithfulι.whiskeringRight _).preimageIso (E8_40_cisoFun m)

theorem E8_40_cE :
    (Q.schema ES).ιT.op ⋙ (conjointPres m).Mfun ES =
      (P.schema ES).ιT.op ⋙ ((P.collageIncl ES ⋙ (conjointPres m).ιR ES).op ⋙ coyoneda ⋙
        (Functor.whiskeringLeft _ _ _).obj (P.collageIncl ES ⋙ (conjointPres m).ιR ES)) := by
  show (Q.ιTy ES ⋙ (conjointPres m).ιL ES).op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
          (P.collageIncl ES ⋙ (conjointPres m).ιR ES) = _
  rw [BimodPres.theta_eq]
  rfl

theorem E8_40_calpha_key :
    ((Functor.whiskeringRight _ _ _).obj (IsInstance (P.schema ES)).ι).map
        ((conjointPres m).alphaCanon ES).hom =
      eqToHom (E8_40_cE m) ≫ (Functor.isoWhiskerLeft (P.schema ES).ιT.op
        (BimodPres.coyoWhisk _ (Classical.choice ((conjointPres m).ιR_fullyFaithful ES)))).hom := by
  unfold BimodPres.alphaCanon
  simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  apply E8_40_iso_heq
  exact cast_heq _ _

theorem E8_40_ccomm :
    Functor.whiskerLeft (Q.schema ES).ιT.op (E8_40_cisoInst m).hom ≫
      (AlgDB.SchemaMapping.conjoint m.toMapping).α.hom =
    ((conjointPres m).bimodule ES).α.hom := by
  apply ((IsInstance (P.schema ES)).fullyFaithfulι.whiskeringRight _).map_injective
  show _ = ((Functor.whiskeringRight _ _ _).obj (IsInstance (P.schema ES)).ι).map
        ((conjointPres m).alphaCanon ES).hom
  rw [E8_40_calpha_key]
  ext τ x h
  rcases x with c | s
  · exact PEmpty.elim (show PEmpty from E8_40_ctau m ((Q.schema ES).ιT.obj τ.unop) (.ent c) h)
  · show E8_40_ctau m _ _ h = _
    simp [BimodPres.coyoWhisk, Equiv.toIso]
    refine (E8_40_ctau_ty m τ.unop _ h).trans ?_
    show (Classical.choice ((conjointPres m).ιR_fullyFaithful ES)).preimage _ = _
    congr 1
    exact (E8_40_eqToHom_type (E8_40_ce m τ.unop) _ h).symm

noncomputable def E8_40_ccompHom :
    (conjointPres m).bimodule ES ⟶ AlgDB.SchemaMapping.conjoint m.toMapping :=
  ⟨(E8_40_cisoInst m).hom, E8_40_ccomm m⟩

noncomputable def E8_40_conjointIso :
    (conjointPres m).bimodule ES ≅ AlgDB.SchemaMapping.conjoint m.toMapping where
  hom := E8_40_ccompHom m
  inv := ⟨(E8_40_cisoInst m).inv, E8_40_inv_comm (E8_40_ccompHom m) (E8_40_cisoInst m) rfl⟩
  hom_inv_id := AlgDB.Bimodule.hom_ext (E8_40_cisoInst m).hom_inv_id
  inv_hom_id := AlgDB.Bimodule.hom_ext (E8_40_cisoInst m).inv_hom_id

/-- **Example 8.40 (conjoint).** The bimodule presented by `conjointPres m` is the conjoint
`F̌` of the schema morphism `F = m.toMapping`. -/
noncomputable def conjoint_iso :
    (conjointPres m).bimodule ES ≅ AlgDB.SchemaMapping.conjoint m.toMapping :=
  E8_40_conjointIso m

end AlgDB.Syntax.E8_40
