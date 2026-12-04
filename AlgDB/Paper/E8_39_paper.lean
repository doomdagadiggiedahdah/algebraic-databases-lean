import AlgDB.Pres.Bimodule
import AlgDB.Paper.S8_29

/-!
# Remark 8.39: the collage of a presented bimodule

Remark 8.39. The presented bimodule M = κ[Ω]/E_Ω is easier to understand through its collage. Write Col(Ω) = (G_Col(Ω), Υ_Col(Ω)) for the schema presentation with graph nodes (G_Ξ)₀ ⊔ (G_Ξ')₀, edges (G_Ξ)₁ ⊔ (G_Ξ')₁ ⊔ Ω_e, and attributes Υ_Ξ ⊔ Υ_Ξ' ⊔ Ω_o. The algebraic signature Col(Ω)~ of Def 5.6 for this schema coincides with the signature Ω~ given above. The collage Col(M) is presented by (Col(Ω), E_e ∪ E'_e ∪ (E_Ω)_e, E_o ∪ E'_o ∪ (E_Ω)_o). The inclusions i_R and i_S of R and S into Col(M) are also inclusions on generators and equations under this presentation.
(`ref/paper.txt`, lines 5495-5512)

Formalisation.
* `ColV B`, `colCat B`, `colSig B`, `colPres B` : the schema presentation `Col(Ω)` with equations
  `E_e ∪ E'_e ∪ (E_Ω)_e`, `E_o ∪ E'_o ∪ (E_Ω)_o`. The `e`-part of `E_Ω` is taken as
  `{e₁ | σ(e₁) ∈ E_Ω}` along the graph inclusion `σ : G_Col(Ω) → Ω~` (all `e`-equations of `E_Ω`
  are of this form: `E8_39_eqns_pure`); the `o`-part is `E_Ω` restricted to sort in `S_Σ`, moved
  along the signature isomorphism `colSigIso`.
* (i) `colSigIso` : `Col(Ω)~ ≅ Ω~` in `ASig` (the identity on the nose up to reassociating sums),
  and `E8_39_theory_equiv` : the equations correspond.
* (ii) `E8_39_collage_presented` : `Col(M) ≃ Col(Ω)^` (collage categories), compatible with `ι_T`.
* (iii) `colInclL`, `colInclR` : the inclusions `Ξ~ → Col(Ω)~`, `Ξ~' → Col(Ω)~` on generators
  (agreeing with `inclL`, `inclR` of `Ω~`), respecting equations, and `E8_39_inclusions` : they induce
  `i_R`, `i_S` on the collages.
-/

universe u

namespace AlgDB.Syntax.E8_39

open CategoryTheory Opposite

variable {S : Signature.{u}} {P P' : SchemaPres S} (B : BimodPres P P')

/-! ### The graph `G_Col(Ω)` -/

/-- Nodes `(G_Ξ)₀ ⊔ (G_Ξ')₀` of `G_Col(Ω)`. -/
def ColV (_B : BimodPres P P') : Type u := P.V ⊕ P'.V

/-- Edges `(G_Ξ)₁ ⊔ (G_Ξ')₁ ⊔ Ω_e` of `G_Col(Ω)`. -/
def ColHom : ColV B → ColV B → Type u
  | .inl a, .inl b => (a ⟶ b)
  | .inr a, .inr b => (a ⟶ b)
  | .inl a, .inr b => {ω : B.sig.Ωe.Att // B.sig.Ωe.src ω = a ∧ B.sig.Ωe.tgt ω = b}
  | .inr _, .inl _ => PEmpty

instance colQuiver : Quiver.{u} (ColV B) := ⟨ColHom B⟩

/-! ### The unary signature maps `G_Ξ → G_Col(Ω)`, `G_Ξ' → G_Col(Ω)`, `G_Col(Ω) → Ω~` -/

/-- `G_Ξ → G_Col(Ω)`. -/
def graphInclL : Signature.ofQuiver P.V ⟶ Signature.ofQuiver (ColV B) where
  onSrt := .inl
  onSym e := ⟨.inl e.1, .inl e.2.1, e.2.2⟩
  map_dom _ := rfl
  map_cod _ := rfl

/-- `G_Ξ' → G_Col(Ω)`. -/
def graphInclR : Signature.ofQuiver P'.V ⟶ Signature.ofQuiver (ColV B) where
  onSrt := .inr
  onSym e := ⟨.inr e.1, .inr e.2.1, e.2.2⟩
  map_dom _ := rfl
  map_cod _ := rfl

/-- `G_Col(Ω) → Ω~` on sorts. -/
def graphToTildeSrt : ColV B → B.sig.tilde.Srt
  | .inl a => .inl a
  | .inr b => .inr (.inl b)

/-- `G_Col(Ω) → Ω~` on symbols. -/
def graphToTildeSym : (Σ (a b : ColV B), a ⟶ b) → B.sig.tilde.Sym
  | ⟨.inl a, .inl b, e⟩ => .inl ⟨a, b, e⟩
  | ⟨.inr a, .inr b, e⟩ => .inr (.inl ⟨a, b, e⟩)
  | ⟨.inl _, .inr _, ω⟩ => .inr (.inr (.inr (.inr (.inr (.inl ω.1)))))
  | ⟨.inr _, .inl _, e⟩ => PEmpty.elim e

/-- `σ : G_Col(Ω) → Ω~`, the inclusion of the graph into the signature. -/
def graphToTilde : Signature.ofQuiver (ColV B) ⟶ B.sig.tilde where
  onSrt := graphToTildeSrt B
  onSym := graphToTildeSym B
  map_dom := by
    rintro ⟨a | a, b | b, e⟩
    · rfl
    · obtain ⟨ω, h1, h2⟩ := e
      subst h1 <;> rfl
    · exact PEmpty.elim e
    · rfl
  map_cod := by
    rintro ⟨a | a, b | b, e⟩
    · rfl
    · obtain ⟨ω, h1, h2⟩ := e
      subst h2 <;> rfl
    · exact PEmpty.elim e
    · rfl

/-! ### The schema presentation `Col(Ω)` -/

/-- The attributes `Υ_Ξ ⊔ Υ_Ξ' ⊔ Ω_o` of `Col(Ω)`. -/
def colSig : ProfSig (ColV B) S where
  Att := P.prof.sig.Att ⊕ P'.prof.sig.Att ⊕ B.sig.Ωo.Att
  src
    | .inl att => .inl (P.prof.sig.src att)
    | .inr (.inl att) => .inr (P'.prof.sig.src att)
    | .inr (.inr ω) => .inl (B.sig.Ωo.src ω)
  tgt
    | .inl att => P.prof.sig.tgt att
    | .inr (.inl att) => P'.prof.sig.tgt att
    | .inr (.inr ω) => B.sig.Ωo.tgt ω

/-- Sorts of `Col(Ω)~` to sorts of `Ω~`. -/
def toSrt : (colSig B).tilde.Srt → B.sig.tilde.Srt
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr τ => .inr (.inr τ)

/-- Sorts of `Ω~` to sorts of `Col(Ω)~`. -/
def ofSrt : B.sig.tilde.Srt → (colSig B).tilde.Srt
  | .inl a => .inl (.inl a)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr τ) => .inr τ

/-- Symbols of `Col(Ω)~` to symbols of `Ω~`. -/
def toSym : (colSig B).tilde.Sym → B.sig.tilde.Sym
  | .inl e => graphToTildeSym B e
  | .inr (.inl (.inl att)) => .inr (.inr (.inr (.inl att)))
  | .inr (.inl (.inr (.inl att))) => .inr (.inr (.inr (.inr (.inl att))))
  | .inr (.inl (.inr (.inr ω))) => .inr (.inr (.inr (.inr (.inr (.inr ω)))))
  | .inr (.inr f) => .inr (.inr (.inl f))

/-- Symbols of `Ω~` to symbols of `Col(Ω)~`. -/
def ofSym : B.sig.tilde.Sym → (colSig B).tilde.Sym
  | .inl e => .inl ⟨.inl e.1, .inl e.2.1, e.2.2⟩
  | .inr (.inl e) => .inl ⟨.inr e.1, .inr e.2.1, e.2.2⟩
  | .inr (.inr (.inl f)) => .inr (.inr f)
  | .inr (.inr (.inr (.inl att))) => .inr (.inl (.inl att))
  | .inr (.inr (.inr (.inr (.inl att)))) => .inr (.inl (.inr (.inl att)))
  | .inr (.inr (.inr (.inr (.inr (.inl ω))))) => .inl ⟨.inl (B.sig.Ωe.src ω), .inr (B.sig.Ωe.tgt ω), ⟨ω, rfl, rfl⟩⟩
  | .inr (.inr (.inr (.inr (.inr (.inr ω))))) => .inr (.inl (.inr (.inr ω)))

/-- Extensionality for morphisms of `ASig`. -/
theorem E8_39_hom_ext {A C : Signature.{u}} (F G : A ⟶ C)
    (h₁ : ∀ s, F.onSrt s = G.onSrt s) (h₂ : ∀ f, F.onSym f = G.onSym f) : F = G := by
  obtain ⟨a, b, c, d⟩ := F
  obtain ⟨a', b', c', d'⟩ := G
  have e1 : a = a' := funext h₁
  have e2 : b = b' := funext h₂
  subst e1 e2
  rfl

theorem toSym_dom (f : (colSig B).tilde.Sym) :
    B.sig.tilde.dom (toSym B f) = ((colSig B).tilde.dom f).map (toSrt B) := by
  rcases f with ⟨a | a, b | b, e⟩ | (att | att | ω) | f
  · rfl
  · obtain ⟨ω, h1, h2⟩ := e
    subst h1 <;> rfl
  · exact PEmpty.elim e
  · rfl
  · rfl
  · rfl
  · rfl
  · show (S.dom f).map (fun τ => (Sum.inr (Sum.inr τ) : B.sig.tilde.Srt)) =
      ((S.dom f).map Sum.inr).map (toSrt B)
    generalize S.dom f = l
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg₂ List.cons rfl ih

theorem toSym_cod (f : (colSig B).tilde.Sym) :
    B.sig.tilde.cod (toSym B f) = toSrt B ((colSig B).tilde.cod f) := by
  rcases f with ⟨a | a, b | b, e⟩ | (att | att | ω) | f
  · rfl
  · obtain ⟨ω, h1, h2⟩ := e
    subst h2 <;> rfl
  · exact PEmpty.elim e
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem ofSym_dom (f : B.sig.tilde.Sym) :
    (colSig B).tilde.dom (ofSym B f) = (B.sig.tilde.dom f).map (ofSrt B) := by
  rcases f with e | e | f | att | att | ω | ω
  · rfl
  · rfl
  · show (S.dom f).map (fun τ => (Sum.inr τ : (colSig B).tilde.Srt)) =
      ((S.dom f).map (fun τ => (Sum.inr (Sum.inr τ) : B.sig.tilde.Srt))).map (ofSrt B)
    generalize S.dom f = l
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg₂ List.cons rfl ih
  · rfl
  · rfl
  · rfl
  · rfl

theorem ofSym_cod (f : B.sig.tilde.Sym) :
    (colSig B).tilde.cod (ofSym B f) = ofSrt B (B.sig.tilde.cod f) := by
  rcases f with e | e | f | att | att | ω | ω <;> rfl

/-- `Col(Ω)~ → Ω~` in `ASig`. -/
def colToTilde : (colSig B).tilde ⟶ B.sig.tilde where
  onSrt := toSrt B
  onSym := toSym B
  map_dom := toSym_dom B
  map_cod := toSym_cod B

/-- `Ω~ → Col(Ω)~` in `ASig`. -/
def tildeToCol : B.sig.tilde ⟶ (colSig B).tilde where
  onSrt := ofSrt B
  onSym := ofSym B
  map_dom := ofSym_dom B
  map_cod := ofSym_cod B

theorem colToTilde_tildeToCol : colToTilde B ≫ tildeToCol B = 𝟙 _ := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · rintro ((a | a) | τ) <;> rfl
  · rintro (⟨a | a, b | b, e⟩ | (att | att | ω) | f)
    · rfl
    · obtain ⟨ω, h1, h2⟩ := e
      subst h1 h2 <;> rfl
    · exact PEmpty.elim e
    all_goals rfl

theorem tildeToCol_colToTilde : tildeToCol B ≫ colToTilde B = 𝟙 _ := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · rintro (a | b | τ) <;> rfl
  · rintro (e | e | f | att | att | ω | ω) <;> rfl

/-- **(i)** The algebraic signature `Col(Ω)~` of the schema signature `Col(Ω)` (Def 5.6) is the
signature `Ω~` of Def 8.38 (an isomorphism in `ASig`, the identity up to reassociating sums). -/
def colSigIso : (colSig B).tilde ≅ B.sig.tilde where
  hom := colToTilde B
  inv := tildeToCol B
  hom_inv_id := colToTilde_tildeToCol B
  inv_hom_id := tildeToCol_colToTilde B

/-- The equations of `E_Ω` of sort in `G_Ξ'` (the `e`-part `(E_Ω)_e`, Def 8.38). -/
def EΩe : Set (Equation B.sig.tilde) :=
  {e | e ∈ B.eqns ∧ ∃ b : P'.V, e.srt = .inr (.inl b)}

/-- The equations of `E_Ω` of sort in `S_Σ` (the `o`-part `(E_Ω)_o`, Def 8.38). -/
def EΩo : Set (Equation B.sig.tilde) :=
  {e | e ∈ B.eqns ∧ ∃ τ : S.Srt, e.srt = .inr (.inr τ)}

/-- The entity equations `E_e ∪ E'_e ∪ (E_Ω)_e` of `Col(Ω)`, over the unary signature of
`G_Col(Ω)`. -/
def colCatEqns : Set (Equation (Signature.ofQuiver (ColV B))) :=
  Equation.translateK (Signature.Hom.toKHom (graphInclL B)) '' P.cat.eqns ∪
    Equation.translateK (Signature.Hom.toKHom (graphInclR B)) '' P'.cat.eqns ∪
    {e | e.translateK (Signature.Hom.toKHom (graphToTilde B)) ∈ EΩe B}

theorem colCatEqns_unary : Equation.SetIsUnary (colCatEqns B) := by
  rintro e ((⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩) | he)
  · obtain ⟨a, ha⟩ := P.cat.unary e₀ he₀
    exact ⟨.inl a, by simp [Equation.translateK, ha, Signature.Hom.toKHom, graphInclL] <;> rfl⟩
  · obtain ⟨a, ha⟩ := P'.cat.unary e₀ he₀
    exact ⟨.inr a, by simp [Equation.translateK, ha, Signature.Hom.toKHom, graphInclR] <;> rfl⟩
  · obtain ⟨a, ha⟩ := (B.bimod _ he.1).1
    have h : e.ctx.map (graphToTilde B).onSrt = [.inl a] := ha
    obtain ⟨x, hx, -⟩ := List.map_eq_singleton_iff.1 h
    exact ⟨x, hx⟩

/-- The category presentation `(G_Col(Ω), E_e ∪ E'_e ∪ (E_Ω)_e)`. -/
def colCat : CatPresentationSyn.{u} :=
  @CatPresentationSyn.mk (ColV B) (colQuiver B) (colCatEqns B) (colCatEqns_unary B)


/-- The attribute equations `E_o ∪ E'_o ∪ (E_Ω)_o` of `Col(Ω)`, over `Col(Ω)~`, transported along
the identification `Ω~ ≅ Col(Ω)~`. -/
def colProfEqns : Set (Equation (colSig B).tilde) :=
  Equation.translateK (Signature.Hom.toKHom (tildeToCol B)) ''
    (Equation.translateK (Signature.Hom.toKHom B.sig.inclL) '' P.prof.eqns ∪
      Equation.translateK (Signature.Hom.toKHom B.sig.inclR) '' P'.prof.eqns ∪ EΩo B)

theorem colProfEqns_isProf : (colSig B).IsProfEquations (colProfEqns B) := by
  rintro e ⟨e₀, ((⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩) | he₀), rfl⟩
  · obtain ⟨⟨a, ha⟩, ⟨τ, hτ⟩⟩ := P.prof.isProf e₁ he₁
    refine ⟨⟨.inl a, ?_⟩, ⟨τ, ?_⟩⟩
    · simp [Equation.translateK, ha, Signature.Hom.toKHom, tildeToCol, BimodSig.inclL,
        BimodSig.inclLSrt, ofSrt] <;> rfl
    · simp [Equation.translateK, hτ, Signature.Hom.toKHom, tildeToCol, BimodSig.inclL,
        BimodSig.inclLSrt, ofSrt] <;> rfl
  · obtain ⟨⟨a, ha⟩, ⟨τ, hτ⟩⟩ := P'.prof.isProf e₁ he₁
    refine ⟨⟨.inr a, ?_⟩, ⟨τ, ?_⟩⟩
    · simp [Equation.translateK, ha, Signature.Hom.toKHom, tildeToCol, BimodSig.inclR,
        BimodSig.inclRSrt, ofSrt] <;> rfl
    · simp [Equation.translateK, hτ, Signature.Hom.toKHom, tildeToCol, BimodSig.inclR,
        BimodSig.inclRSrt, ofSrt] <;> rfl
  · obtain ⟨hmem, τ, hτ⟩ := he₀
    obtain ⟨⟨a, ha⟩, -⟩ := B.bimod _ hmem
    refine ⟨⟨.inl a, ?_⟩, ⟨τ, ?_⟩⟩
    · simp [Equation.translateK, ha, Signature.Hom.toKHom, tildeToCol, ofSrt] <;> rfl
    · simp [Equation.translateK, hτ, Signature.Hom.toKHom, tildeToCol, ofSrt] <;> rfl

/-- The profunctor presentation `(Υ_Col(Ω), E_o ∪ E'_o ∪ (E_Ω)_o)` over `(G_Col(Ω), E_e ∪ …)`. -/
def colProf : ProfPresentation (colCat B) S :=
  ⟨colSig B, colProfEqns B, colProfEqns_isProf B⟩

/-- The schema presentation `Col(Ω)` with equations
`(E_e ∪ E'_e ∪ (E_Ω)_e, E_o ∪ E'_o ∪ (E_Ω)_o)` (Remark 8.39). -/
def colPres : SchemaPres S := ⟨colCat B, colProf B⟩

/-- The graph of `Col(Ω)` is `(G_Ξ)₀ ⊔ (G_Ξ')₀` on nodes (definitionally). -/
example : (colPres B).V = (P.V ⊕ P'.V) := rfl

/-- The algebraic signature `Col(Ω)~` of Def 5.6 for `Col(Ω)` is (the sum-reassociation of) `Ω~`:
sorts, symbols, `dom`, `cod` correspond. This is `colSigIso` read off `colPres`. -/
def colPresSigIso : (colPres B).sig ≅ B.sig.tilde := colSigIso B

/-! ### The equations -/

/-- `E_Ω = (E_Ω)_e ⊔ (E_Ω)_o` (Def 8.38). -/
theorem E8_39_eqns_partition : B.eqns = EΩe B ∪ EΩo B := by
  ext e
  constructor
  · intro he
    obtain ⟨-, s', hs'⟩ := B.bimod e he
    rcases s' with b | τ
    · exact Or.inl ⟨he, b, hs'⟩
    · exact Or.inr ⟨he, τ, hs'⟩
  · rintro (⟨he, -⟩ | ⟨he, -⟩) <;> exact he

/-- Purity (variant of `pure_general`): if every symbol outside the image of `F` has its codomain
outside the image sorts, then terms of image sort over image contexts are images of `S`-terms. -/
theorem E8_39_pure {S T : Signature.{u}} (F : Signature.Hom S T) {N : Type u}
    (sp : T.Srt ≃ S.Srt ⊕ N) (hsp : ∀ s, sp (F.onSrt s) = Sum.inl s)
    (hleft : ∀ f : T.Sym, (∀ g, F.onSym g ≠ f) → ∃ n : N, T.cod f = sp.symm (Sum.inr n))
    {Γ : Ctx S} {s' : T.Srt} (t : Term T (Γ.map F.onSrt) s') :
    ∀ (s : S.Srt) (h : s' = F.onSrt s),
      ∃ u : Term S Γ s, HEq (u.translateV (Signature.Hom.toKHom F)) t := by
  induction t with
  | var x =>
    intro s h
    subst h
    obtain ⟨s0, x0, h0, hx⟩ := Var.map_surj F.onSrt Γ x
    have h1 : s0 = s := by
      have := congrArg sp h0
      rw [hsp, hsp] at this
      exact Sum.inl.inj this
    subst h1
    have hx' : Var.map F.onSrt x0 = x := hx
    subst hx'
    exact ⟨.var x0, HEq.rfl⟩
  | app f args ih =>
    intro s h
    by_cases hf : ∃ g, F.onSym g = f
    · obtain ⟨g, rfl⟩ := hf
      have h1 : S.cod g = s := by
        rw [F.map_cod g] at h
        have := congrArg sp h
        rw [hsp, hsp] at this
        exact Sum.inl.inj this
      subst h1
      let e1 := F.map_dom g
      refine ⟨.app g (fun s0 y => (ih (s := F.onSrt s0)
        (cast (congrArg (fun l => Var l (F.onSrt s0)) e1.symm) (Var.map F.onSrt y)) s0 rfl).choose), ?_⟩
      show HEq (Term.subst (cast _ (Term.app (F.onSym g) _)) _) _
      erw [subst_castApp (F.onSym g) e1 (F.map_cod g)]
      refine (cast_heq _ _).trans (heq_of_eq ?_)
      congr 1
      funext s0 x
      obtain ⟨s1, y, rfl, hx⟩ := Var.map_surj F.onSrt (S.dom g)
        (cast (congrArg (fun l => Var l s0) e1) x)
      have hx' : Var.map F.onSrt y = cast (congrArg (fun l => Var l (F.onSrt s1)) e1) x := hx
      have hx2 : x = cast (congrArg (fun l => Var l (F.onSrt s1)) e1.symm) (Var.map F.onSrt y) := by
        rw [hx']
        exact (castVar_rt e1.symm x).symm
      rw [← hx']
      erw [ofMap_map_var]
      rw [hx2]
      exact eq_of_heq (ih (s := F.onSrt s1)
        (cast (congrArg (fun l => Var l (F.onSrt s1)) e1.symm) (Var.map F.onSrt y)) s1 rfl).choose_spec
    · exfalso
      obtain ⟨m, hm⟩ := hleft f (fun g hg => hf ⟨g, hg⟩)
      have := congrArg sp (hm.symm.trans h)
      rw [Equiv.apply_symm_apply, hsp] at this
      exact Sum.inr_ne_inl this

/-- Sort splitting of `Ω~` along `G_Col(Ω) → Ω~`: graph sorts and `S_Σ`. -/
def E8_39_spG : B.sig.tilde.Srt ≃ ColV B ⊕ S.Srt where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr τ) => .inr τ
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr b) => .inr (.inl b)
    | .inr τ => .inr (.inr τ)
  left_inv := by rintro (a | b | τ) <;> rfl
  right_inv := by rintro ((a | b) | τ) <;> rfl

theorem E8_39_hleftG : ∀ f : B.sig.tilde.Sym, (∀ g, (graphToTilde B).onSym g ≠ f) →
    ∃ n : S.Srt, B.sig.tilde.cod f = (E8_39_spG B).symm (Sum.inr n) := by
  rintro (e | e | f | att | att' | ω | ω') hf
  · exact absurd rfl (hf ⟨.inl e.1, .inl e.2.1, e.2.2⟩)
  · exact absurd rfl (hf ⟨.inr e.1, .inr e.2.1, e.2.2⟩)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact absurd rfl (hf ⟨.inl (B.sig.Ωe.src ω), .inr (B.sig.Ωe.tgt ω), ⟨ω, rfl, rfl⟩⟩)
  · exact ⟨_, rfl⟩

/-- Every equation of `(E_Ω)_e` is an equation over the graph `G_Col(Ω)` (its terms only use
edges of `G_Ξ`, `G_Ξ'` and `Ω_e`). -/
theorem E8_39_eqns_pure (e : Equation B.sig.tilde) (he : e ∈ EΩe B) :
    ∃ e₁ : Equation (Signature.ofQuiver (ColV B)),
      e₁ ∈ colCatEqns B ∧ e₁.translateK (Signature.Hom.toKHom (graphToTilde B)) = e := by
  obtain ⟨hmem, b, hs⟩ := he
  obtain ⟨⟨a, hc⟩, -⟩ := B.bimod _ hmem
  obtain ⟨c, s, l, r⟩ := e
  change c = [.inl a] at hc
  change s = .inr (.inl b) at hs
  subst hc hs
  obtain ⟨ul, hl⟩ := E8_39_pure (graphToTilde B) (E8_39_spG B) (by rintro (a | b) <;> rfl)
    (E8_39_hleftG B) (Γ := [(Sum.inl a : ColV B)]) l (Sum.inr b) rfl
  obtain ⟨ur, hr⟩ := E8_39_pure (graphToTilde B) (E8_39_spG B) (by rintro (a | b) <;> rfl)
    (E8_39_hleftG B) (Γ := [(Sum.inl a : ColV B)]) r (Sum.inr b) rfl
  have key : (Equation.mk [(Sum.inl a : ColV B)] (Sum.inr b) ul ur).translateK
      (Signature.Hom.toKHom (graphToTilde B)) = ⟨[.inl a], .inr (.inl b), l, r⟩ := by
    show Equation.mk _ _ _ _ = Equation.mk _ _ _ _
    have h1 : ul.translateV (Signature.Hom.toKHom (graphToTilde B)) = l := eq_of_heq hl
    have h2 : ur.translateV (Signature.Hom.toKHom (graphToTilde B)) = r := eq_of_heq hr
    rw [h1, h2]; rfl
  refine ⟨_, Or.inr ?_, key⟩
  rw [Set.mem_setOf_eq, key]
  exact ⟨hmem, b, rfl⟩

variable (ES : Set (Equation S))

/-! ### The inclusions on generators and equations -/

/-- `Ξ~ → Col(Ω)~`, the inclusion of the generators of `Ξ` into those of `Col(Ω)`. -/
def colInclL : P.sig ⟶ (colPres B).sig where
  onSrt
    | .inl a => .inl (.inl a)
    | .inr τ => .inr τ
  onSym
    | .inl e => .inl ⟨.inl e.1, .inl e.2.1, e.2.2⟩
    | .inr (.inl att) => .inr (.inl (.inl att))
    | .inr (.inr f) => .inr (.inr f)
  map_dom := by
    rintro (e | att | f)
    · rfl
    · rfl
    · show (S.dom f).map Sum.inr = List.map _ ((S.dom f).map Sum.inr)
      induction S.dom f with
      | nil => rfl
      | cons x l ih => exact congrArg₂ List.cons rfl ih
  map_cod := by
    rintro (e | att | f) <;> rfl

/-- `Ξ~' → Col(Ω)~`, the inclusion of the generators of `Ξ'` into those of `Col(Ω)`. -/
def colInclR : P'.sig ⟶ (colPres B).sig where
  onSrt
    | .inl a => .inl (.inr a)
    | .inr τ => .inr τ
  onSym
    | .inl e => .inl ⟨.inr e.1, .inr e.2.1, e.2.2⟩
    | .inr (.inl att) => .inr (.inl (.inr (.inl att)))
    | .inr (.inr f) => .inr (.inr f)
  map_dom := by
    rintro (e | att | f)
    · rfl
    · rfl
    · show (S.dom f).map Sum.inr = List.map _ ((S.dom f).map Sum.inr)
      induction S.dom f with
      | nil => rfl
      | cons x l ih => exact congrArg₂ List.cons rfl ih
  map_cod := by
    rintro (e | att | f) <;> rfl

/-- On generators, `Ξ~ ⊆ Col(Ω)~ ≅ Ω~` is the inclusion `Ξ~ → Ω~` of Def 8.38. -/
theorem colInclL_comp : colInclL B ≫ colToTilde B = B.sig.inclL := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · rintro (a | τ) <;> rfl
  · rintro (e | att | f) <;> rfl

/-- On generators, `Ξ~' ⊆ Col(Ω)~ ≅ Ω~` is the inclusion `Ξ~' → Ω~` of Def 8.38. -/
theorem colInclR_comp : colInclR B ≫ colToTilde B = B.sig.inclR := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · rintro (a | τ) <;> rfl
  · rintro (e | att | f) <;> rfl

theorem E8_39_translateV_comp_heq {S T U : Signature.{u}} (F : KHom S T) (G : KHom T U)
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

theorem E8_39_prov_heq {S : Signature.{u}} {E : Set (Equation S)} {Δ1 Δ2 : Ctx S} (e : Δ1 = Δ2)
    {s : S.Srt} {a a' : Term S Δ1 s} {b b' : Term S Δ2 s} (ha : HEq a b) (ha' : HEq a' b')
    (h : Provable E a a') : Provable E b b' := by
  subst e
  rw [← eq_of_heq ha, ← eq_of_heq ha']; exact h

theorem E8_39_prov_of_comp {S T U : Signature.{u}} {F : KHom S T} {G : KHom T U}
    {E : Set (Equation U)} {Γ : Ctx S} {s : S.Srt} {t t' : Term S Γ s}
    (h : Provable E (t.translateV (F.comp G)) (t'.translateV (F.comp G))) :
    Provable E ((t.translateV F).translateV G) ((t'.translateV F).translateV G) :=
  E8_39_prov_heq (List.map_map).symm (E8_39_translateV_comp_heq F G t)
    (E8_39_translateV_comp_heq F G t') h

theorem E8_39_comp_of_prov {S T U : Signature.{u}} {F : KHom S T} {G : KHom T U}
    {E : Set (Equation U)} {Γ : Ctx S} {s : S.Srt} {t t' : Term S Γ s}
    (h : Provable E ((t.translateV F).translateV G) ((t'.translateV F).translateV G)) :
    Provable E (t.translateV (F.comp G)) (t'.translateV (F.comp G)) :=
  E8_39_prov_heq (Δ1 := (Γ.map F.onSrt).map G.onSrt) (Δ2 := Γ.map (F.comp G).onSrt)
    (List.map_map (g := G.onSrt) (f := F.onSrt) (l := Γ))
    (E8_39_translateV_comp_heq F G t).symm (E8_39_translateV_comp_heq F G t').symm h

/-- Generic respect lemma for the inclusions `Ξ~ → Col(Ω)~`, `Ξ~' → Col(Ω)~`. -/
theorem E8_39_incl_resp {Q : SchemaPres S} (I : Signature.Hom Q.sig (colPres B).sig)
    (gI : Signature.ofQuiver Q.V ⟶ Signature.ofQuiver (ColV B)) (J : Signature.Hom Q.sig B.sig.tilde)
    (hg : Q.prof.sig.inclGraph ≫ I = gI ≫ (colPres B).prof.sig.inclGraph)
    (hs : Q.prof.sig.inclSig ≫ I = (colPres B).prof.sig.inclSig)
    (hgR : (Signature.Hom.toKHom gI).Resp Q.cat.eqns (colCatEqns B))
    (hJ : J ≫ tildeToCol B = I)
    (ho : ∀ e ∈ Q.prof.eqns,
      (e.translateK (Signature.Hom.toKHom J)).translateK (Signature.Hom.toKHom (tildeToCol B)) ∈
        colProfEqns B) :
    (Signature.Hom.toKHom I).Resp (Q.Etot ES) ((colPres B).Etot ES) := by
  intro e he
  rcases he with (⟨e0, h0, rfl⟩ | ⟨e0, h0, rfl⟩) | h0
  · have hr : ((Signature.Hom.toKHom Q.prof.sig.inclGraph).comp (Signature.Hom.toKHom I)).Resp
        Q.cat.eqns ((colPres B).Etot ES) := by
      have e2 : Signature.Hom.toKHom (gI ≫ (colPres B).prof.sig.inclGraph) =
          (Signature.Hom.toKHom gI).comp (Signature.Hom.toKHom (colPres B).prof.sig.inclGraph) :=
        (BimodPres.toKHom_comp' _ _).symm
      rw [BimodPres.toKHom_comp', hg, e2]
      exact KHom.Resp.comp hgR (ProfPresentation.inclGraph_resp ES (colPres B).prof)
    exact E8_39_prov_of_comp (hr e0 h0)
  · have hr : ((Signature.Hom.toKHom Q.prof.sig.inclSig).comp (Signature.Hom.toKHom I)).Resp
        ES ((colPres B).Etot ES) := by
      rw [BimodPres.toKHom_comp', hs]
      exact ProfPresentation.inclSig_resp ES (colPres B).prof
    exact E8_39_prov_of_comp (hr e0 h0)
  · have hmem : (e.translateK (Signature.Hom.toKHom J)).translateK
        (Signature.Hom.toKHom (tildeToCol B)) ∈ (colPres B).Etot ES := Or.inr (ho e h0)
    have hax := Provable.ax _ hmem
    have hK : Signature.Hom.toKHom I =
        (Signature.Hom.toKHom J).comp (Signature.Hom.toKHom (tildeToCol B)) := by
      rw [BimodPres.toKHom_comp', hJ]; rfl
    rw [hK]
    exact E8_39_comp_of_prov hax

theorem E8_39_inclL_tilde : B.sig.inclL ≫ tildeToCol B = colInclL B := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · rintro (a | τ) <;> rfl
  · rintro (e | att | f) <;> rfl

theorem E8_39_inclR_tilde : B.sig.inclR ≫ tildeToCol B = colInclR B := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · rintro (a | τ) <;> rfl
  · rintro (e | att | f) <;> rfl

/-- The inclusion of generators `Ξ~ → Col(Ω)~` respects equations: `E_e ∪ E_Σ ∪ E_o` goes into
`E_Col(Ω)`. -/
theorem colInclL_resp :
    (Signature.Hom.toKHom (colInclL B)).Resp (P.Etot ES) ((colPres B).Etot ES) := by
  refine E8_39_incl_resp B ES (colInclL B) (graphInclL B) B.sig.inclL ?_ ?_ ?_
    (E8_39_inclL_tilde B) ?_
  · refine E8_39_hom_ext _ _ ?_ ?_
    · intro s; rfl
    · intro f; rfl
  · refine E8_39_hom_ext _ _ ?_ ?_
    · intro s; rfl
    · intro f; rfl
  · intro e he
    exact Provable.ax (e.translateK (Signature.Hom.toKHom (graphInclL B)))
      (Or.inl (Or.inl ⟨e, he, rfl⟩))
  · intro e he
    exact ⟨_, Or.inl (Or.inl ⟨e, he, rfl⟩), rfl⟩

/-- The inclusion of generators `Ξ~' → Col(Ω)~` respects equations. -/
theorem colInclR_resp :
    (Signature.Hom.toKHom (colInclR B)).Resp (P'.Etot ES) ((colPres B).Etot ES) := by
  refine E8_39_incl_resp B ES (colInclR B) (graphInclR B) B.sig.inclR ?_ ?_ ?_
    (E8_39_inclR_tilde B) ?_
  · refine E8_39_hom_ext _ _ ?_ ?_
    · intro s; rfl
    · intro f; rfl
  · refine E8_39_hom_ext _ _ ?_ ?_
    · intro s; rfl
    · intro f; rfl
  · intro e he
    exact Provable.ax (e.translateK (Signature.Hom.toKHom (graphInclR B)))
      (Or.inl (Or.inr ⟨e, he, rfl⟩))
  · intro e he
    exact ⟨_, Or.inl (Or.inr ⟨e, he, rfl⟩), rfl⟩

/-! ### The equations: `Col(Ω)~ ≅ Ω~` takes equations to equations -/

theorem E8_39_graph_L : graphInclL B ≫ graphToTilde B = P.prof.sig.inclGraph ≫ B.sig.inclL := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · intro s; rfl
  · intro f; rfl

theorem E8_39_graph_R : graphInclR B ≫ graphToTilde B = P'.prof.sig.inclGraph ≫ B.sig.inclR := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · intro s; rfl
  · intro f; rfl

theorem E8_39_graph_col : (colPres B).prof.sig.inclGraph ≫ colToTilde B = graphToTilde B := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · rintro (a | b) <;> rfl
  · intro f; rfl

theorem E8_39_graph_tilde : graphToTilde B ≫ tildeToCol B = (colPres B).prof.sig.inclGraph := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · rintro (a | b) <;> rfl
  · rintro ⟨a | a, b | b, e⟩
    · rfl
    · obtain ⟨ω, h1, h2⟩ := e
      subst h1 h2; rfl
    · exact PEmpty.elim e
    · rfl

theorem E8_39_sig_L : P.prof.sig.inclSig ≫ B.sig.inclL = (colPres B).prof.sig.inclSig ≫ colToTilde B := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · intro s; rfl
  · intro f; rfl

theorem E8_39_var_map_id {α : Type u} : ∀ {l : List α} {s : α} (x : Var l s),
    HEq (Var.map _root_.id x) x := by
  intro l s x
  induction x with
  | zero =>
    rename_i s0 Γ
    have : ∀ (Γ' : List α) (h : Γ' = Γ),
        HEq (Var.zero : Var (s0 :: Γ') s0) (Var.zero : Var (s0 :: Γ) s0) := by
      intro Γ' h; subst h; rfl
    exact this _ (List.map_id Γ)
  | succ x ih =>
    rename_i s0 t Γ
    have : ∀ (Γ1 Γ2 : List α) (h : Γ1 = Γ2) (y1 : Var Γ1 s0) (y2 : Var Γ2 s0), HEq y1 y2 →
        HEq (Var.succ (t := t) y1) (Var.succ (t := t) y2) := by
      intro Γ1 Γ2 h y1 y2 hy; subst h; exact heq_of_eq (congrArg _ (eq_of_heq hy))
    exact this _ _ (List.map_id Γ) _ _ ih

theorem E8_39_toKHom_id (T : Signature.{u}) : Signature.Hom.toKHom (𝟙 T : T ⟶ T) = KHom.id T := by
  have key : ∀ (F G : KHom T T), F.onSrt = G.onSrt → (∀ f, HEq (F.onSym f) (G.onSym f)) → F = G := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
    subst h1
    exact congrArg _ (funext fun f => eq_of_heq (h2 f))
  refine key _ _ rfl ?_
  intro f
  dsimp only [Signature.Hom.toKHom, KHom.id]
  refine (cast_heq _ _).trans (heq_of_eq ?_)
  refine congrArg (Term.app f) ?_
  funext s x
  exact congrArg Term.var (eq_of_heq ((cast_heq _ _).trans (E8_39_var_map_id x).symm))

/-- `G_Col(Ω) → Ω~` respects equations: `E_e ∪ E'_e ∪ (E_Ω)_e` goes into `E_Ω~`. -/
theorem E8_39_graphToTilde_resp :
    (Signature.Hom.toKHom (graphToTilde B)).Resp (colCatEqns B) (B.Etot ES) := by
  intro e0 h0
  rcases h0 with (⟨e1, h1, rfl⟩ | ⟨e1, h1, rfl⟩) | h2
  · have hr : ((Signature.Hom.toKHom (graphInclL B)).comp
        (Signature.Hom.toKHom (graphToTilde B))).Resp P.cat.eqns (B.Etot ES) := by
      have e2 : Signature.Hom.toKHom (P.prof.sig.inclGraph ≫ B.sig.inclL) =
          (Signature.Hom.toKHom P.prof.sig.inclGraph).comp (Signature.Hom.toKHom B.sig.inclL) :=
        (BimodPres.toKHom_comp' _ _).symm
      rw [BimodPres.toKHom_comp', E8_39_graph_L, e2]
      exact KHom.Resp.comp (ProfPresentation.inclGraph_resp ES P.prof) (B.respects_L ES)
    exact E8_39_prov_of_comp (hr e1 h1)
  · have hr : ((Signature.Hom.toKHom (graphInclR B)).comp
        (Signature.Hom.toKHom (graphToTilde B))).Resp P'.cat.eqns (B.Etot ES) := by
      have e2 : Signature.Hom.toKHom (P'.prof.sig.inclGraph ≫ B.sig.inclR) =
          (Signature.Hom.toKHom P'.prof.sig.inclGraph).comp (Signature.Hom.toKHom B.sig.inclR) :=
        (BimodPres.toKHom_comp' _ _).symm
      rw [BimodPres.toKHom_comp', E8_39_graph_R, e2]
      exact KHom.Resp.comp (ProfPresentation.inclGraph_resp ES P'.prof) (B.respects_R ES)
    exact E8_39_prov_of_comp (hr e1 h1)
  · exact Provable.ax (e0.translateK (Signature.Hom.toKHom (graphToTilde B))) (Or.inr h2.1)

/-- **(i), equations.** The identification `Col(Ω)~ ≅ Ω~` takes the equations
`(E_e ∪ E'_e ∪ (E_Ω)_e) ∪ E_Σ ∪ (E_o ∪ E'_o ∪ (E_Ω)_o)` of `Col(Ω)` to the equations `E_Ω~`
of Def 8.38, and conversely. -/
theorem E8_39_theory_equiv :
    (Signature.Hom.toKHom (colToTilde B)).Resp ((colPres B).Etot ES) (B.Etot ES) ∧
      (Signature.Hom.toKHom (tildeToCol B)).Resp (B.Etot ES) ((colPres B).Etot ES) := by
  constructor
  · intro e he
    rcases he with (⟨e0, h0, rfl⟩ | ⟨e0, h0, rfl⟩) | ho
    · have hr : ((Signature.Hom.toKHom (colPres B).prof.sig.inclGraph).comp
          (Signature.Hom.toKHom (colToTilde B))).Resp (colCatEqns B) (B.Etot ES) := by
        have e2 : (Signature.Hom.toKHom (colPres B).prof.sig.inclGraph).comp
            (Signature.Hom.toKHom (colToTilde B)) =
            Signature.Hom.toKHom ((colPres B).prof.sig.inclGraph ≫ colToTilde B) :=
          BimodPres.toKHom_comp' _ _
        rw [e2, E8_39_graph_col]
        exact E8_39_graphToTilde_resp B ES
      exact E8_39_prov_of_comp (hr e0 h0)
    · have hr : ((Signature.Hom.toKHom (colPres B).prof.sig.inclSig).comp
          (Signature.Hom.toKHom (colToTilde B))).Resp ES (B.Etot ES) := by
        have e2 : Signature.Hom.toKHom (P.prof.sig.inclSig ≫ B.sig.inclL) =
            (Signature.Hom.toKHom P.prof.sig.inclSig).comp (Signature.Hom.toKHom B.sig.inclL) :=
          (BimodPres.toKHom_comp' _ _).symm
        have e3 : (Signature.Hom.toKHom (colPres B).prof.sig.inclSig).comp
            (Signature.Hom.toKHom (colToTilde B)) =
            Signature.Hom.toKHom ((colPres B).prof.sig.inclSig ≫ colToTilde B) :=
          BimodPres.toKHom_comp' _ _
        rw [e3, ← E8_39_sig_L, e2]
        exact KHom.Resp.comp (ProfPresentation.inclSig_resp ES P.prof) (B.respects_L ES)
      exact E8_39_prov_of_comp (hr e0 h0)
    · obtain ⟨e0, h0, rfl⟩ := (ho : _ ∈ colProfEqns B)
      have h0' : e0 ∈ B.Etot ES := by
        rcases h0 with (⟨e1, h1, rfl⟩ | ⟨e1, h1, rfl⟩) | h2
        · exact Or.inl (Or.inl ⟨e1, Or.inr h1, rfl⟩)
        · exact Or.inl (Or.inr ⟨e1, Or.inr h1, rfl⟩)
        · exact Or.inr h2.1
      have hid : ((Signature.Hom.toKHom (tildeToCol B)).comp
          (Signature.Hom.toKHom (colToTilde B))).Resp (B.Etot ES) (B.Etot ES) := by
        rw [BimodPres.toKHom_comp', tildeToCol_colToTilde, E8_39_toKHom_id]
        exact KHom.resp_id _
      exact E8_39_prov_of_comp (hid e0 h0')
  · intro e he
    rcases he with (⟨e1, h1, rfl⟩ | ⟨e1, h1, rfl⟩) | h2
    · have hr : ((Signature.Hom.toKHom B.sig.inclL).comp
          (Signature.Hom.toKHom (tildeToCol B))).Resp (P.Etot ES) ((colPres B).Etot ES) := by
        rw [BimodPres.toKHom_comp', E8_39_inclL_tilde]
        exact colInclL_resp B ES
      exact E8_39_prov_of_comp (hr e1 h1)
    · have hr : ((Signature.Hom.toKHom B.sig.inclR).comp
          (Signature.Hom.toKHom (tildeToCol B))).Resp (P'.Etot ES) ((colPres B).Etot ES) := by
        rw [BimodPres.toKHom_comp', E8_39_inclR_tilde]
        exact colInclR_resp B ES
      exact E8_39_prov_of_comp (hr e1 h1)
    · have hp : e ∈ EΩe B ∪ EΩo B := by rw [← E8_39_eqns_partition]; exact h2
      rcases hp with hEe | hEo
      · obtain ⟨e₁, h₁, rfl⟩ := E8_39_eqns_pure B e hEe
        have hr : ((Signature.Hom.toKHom (graphToTilde B)).comp
            (Signature.Hom.toKHom (tildeToCol B))).Resp (colCatEqns B) ((colPres B).Etot ES) := by
          rw [BimodPres.toKHom_comp', E8_39_graph_tilde]
          exact ProfPresentation.inclGraph_resp ES (colPres B).prof
        exact E8_39_prov_of_comp (hr e₁ h₁)
      · have hmem : e.translateK (Signature.Hom.toKHom (tildeToCol B)) ∈ (colPres B).Etot ES :=
          Or.inr ⟨e, Or.inr hEo, rfl⟩
        exact Provable.ax (e.translateK (Signature.Hom.toKHom (tildeToCol B))) hmem

/-- `Cxt_Ξ~/E_Ξ~ ⥤ Cxt_Col(Ω)~/E_Col(Ω)~`. -/
def colιL : CxtE (P.Etot ES) ⥤ CxtE ((colPres B).Etot ES) := CxtE.mapK _ (colInclL_resp B ES)

/-- `Cxt_Ξ~'/E_Ξ~' ⥤ Cxt_Col(Ω)~/E_Col(Ω)~`. -/
def colιR : CxtE (P'.Etot ES) ⥤ CxtE ((colPres B).Etot ES) := CxtE.mapK _ (colInclR_resp B ES)

/-! ### Part A: ambient category and generic lifting -/

/-- `Cxt_{Col(Ω)~} ⥤ Cxt_{Ω~}` induced by `Col(Ω)~ ≅ Ω~`. -/
def E8_39_T : CxtE ((colPres B).Etot ES) ⥤ CxtE (B.Etot ES) :=
  CxtE.mapK _ (E8_39_theory_equiv B ES).1

/-- inverse of `E8_39_T`. -/
def E8_39_T' : CxtE (B.Etot ES) ⥤ CxtE ((colPres B).Etot ES) :=
  CxtE.mapK _ (E8_39_theory_equiv B ES).2

theorem E8_39_T_T' : E8_39_T B ES ⋙ E8_39_T' B ES = 𝟭 _ := by
  let A : APr.{u} := ⟨(colPres B).sig, (colPres B).Etot ES⟩
  let C : APr.{u} := ⟨B.sig.tilde, B.Etot ES⟩
  let f : A ⟶ C := ⟨_, (E8_39_theory_equiv B ES).1⟩
  let g : C ⟶ A := ⟨_, (E8_39_theory_equiv B ES).2⟩
  have hfg : f ≫ g = 𝟙 A := PresHom.ext (by
    show (Signature.Hom.toKHom (colToTilde B)).comp (Signature.Hom.toKHom (tildeToCol B)) =
      KHom.id _
    rw [BimodPres.toKHom_comp', colToTilde_tildeToCol, E8_39_toKHom_id])
  have h := cxtMap_comp f g
  rw [hfg, cxtMap_id] at h
  exact h.symm

theorem E8_39_T'_T : E8_39_T' B ES ⋙ E8_39_T B ES = 𝟭 _ := by
  let A : APr.{u} := ⟨(colPres B).sig, (colPres B).Etot ES⟩
  let C : APr.{u} := ⟨B.sig.tilde, B.Etot ES⟩
  let f : A ⟶ C := ⟨_, (E8_39_theory_equiv B ES).1⟩
  let g : C ⟶ A := ⟨_, (E8_39_theory_equiv B ES).2⟩
  have hgf : g ≫ f = 𝟙 C := PresHom.ext (by
    show (Signature.Hom.toKHom (tildeToCol B)).comp (Signature.Hom.toKHom (colToTilde B)) =
      KHom.id _
    rw [BimodPres.toKHom_comp', tildeToCol_colToTilde, E8_39_toKHom_id])
  have h := cxtMap_comp g f
  rw [hgf, cxtMap_id] at h
  exact h.symm

/-- `E8_39_T` is an equivalence. -/
def E8_39_Tequiv : CxtE ((colPres B).Etot ES) ≌ CxtE (B.Etot ES) where
  functor := E8_39_T B ES
  inverse := E8_39_T' B ES
  unitIso := eqToIso (E8_39_T_T' B ES).symm
  counitIso := eqToIso (E8_39_T'_T B ES)
  functor_unitIso_comp X := by
    simp [eqToHom_map]

theorem E8_39_T_fullyFaithful : Nonempty (E8_39_T B ES).FullyFaithful :=
  ⟨(E8_39_Tequiv B ES).fullyFaithfulFunctor⟩

/-- Lifting a functor through a fully faithful one along essential image. -/
theorem E8_39_lift {C D E : Type*} [Category C] [Category D] [Category E] (F : C ⥤ D)
    (ff : F.FullyFaithful) (H : E ⥤ D) (h : ∀ x, F.essImage (H.obj x)) :
    ∃ L : E ⥤ C, Nonempty (L ⋙ F ≅ H) := by
  choose w hw using fun x => h x
  let hw' : ∀ x, F.obj (w x) ≅ H.obj x := fun x => Classical.choice (hw x)
  refine ⟨{ obj := w
            map := fun {x y} f => ff.preimage ((hw' x).hom ≫ H.map f ≫ (hw' y).inv)
            map_id := ?_
            map_comp := ?_ }, ⟨NatIso.ofComponents hw' ?_⟩⟩
  · intro x; apply ff.map_injective; simp
  · intro x y z f g; apply ff.map_injective; simp
  · intro x y f; simp

/-! ### Part B: conservativity of the graph of `P` in `Ω~` -/

theorem E8_39_translateK_comp {S T U : Signature.{u}} (F : KHom S T) (G : KHom T U)
    (e : Equation S) : (e.translateK F).translateK G = e.translateK (F.comp G) := by
  obtain ⟨c, s, l, r⟩ := e
  have key : ∀ {Δ1 Δ2 : Ctx U} (h : Δ1 = Δ2) {s : U.Srt} {a b : Term U Δ1 s}
      {a' b' : Term U Δ2 s}, HEq a a' → HEq b b' → Equation.mk Δ1 s a b = Equation.mk Δ2 s a' b' := by
    intro Δ1 Δ2 h s a b a' b' ha hb
    subst h
    rw [eq_of_heq ha, eq_of_heq hb]
  exact key (List.map_map) (E8_39_translateV_comp_heq F G l).symm
    (E8_39_translateV_comp_heq F G r).symm

/-- The sort splitting of `Ω~` along `G_Ξ → Ω~`. -/
def E8_39_spL : B.sig.tilde.Srt ≃ P.V ⊕ (P'.V ⊕ S.Srt) := Equiv.refl _

/-- `G_Ξ → Ξ~ → Ω~`. -/
def E8_39_FL : Signature.Hom (Signature.ofQuiver P.V) B.sig.tilde :=
  P.prof.sig.inclGraph ≫ B.sig.inclL

theorem E8_39_FL_resp :
    (Signature.Hom.toKHom (E8_39_FL B)).Resp P.cat.eqns (B.Etot ES) := by
  have h := KHom.Resp.comp (ProfPresentation.inclGraph_resp ES P.prof) (B.respects_L ES)
  rw [BimodPres.toKHom_comp'] at h
  exact h

theorem E8_39_hleftL : ∀ f : B.sig.tilde.Sym, (∀ g, (E8_39_FL B).onSym g ≠ f) →
    ∃ n : P'.V ⊕ S.Srt, B.sig.tilde.cod f = (E8_39_spL B).symm (Sum.inr n) := by
  rintro (e | e | f | att | att' | ω | ω') hf
  · exact absurd rfl (hf ⟨e.1, e.2.1, e.2.2⟩)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem E8_39_FL_inj : Function.Injective (E8_39_FL B).onSym := by
  rintro ⟨a, b, e⟩ ⟨a', b', e'⟩ h
  cases h
  rfl

noncomputable def E8_39_consL : ConsData (E8_39_FL B) where
  N := P'.V ⊕ S.Srt
  sp := E8_39_spL B
  hsp := fun _ => rfl
  hsym := E8_39_FL_inj B
  Z := fun _ => PUnit
  zop := by
    rintro Q (e | e | f | att | att' | ω | ω') hf ρ
    · exact absurd rfl (hf ⟨e.1, e.2.1, e.2.2⟩)
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PUnit.unit

theorem E8_39_pureL (Γ : Ctx (Signature.ofQuiver P.V)) (s : P.V)
    (t : Term B.sig.tilde (Γ.map (E8_39_FL B).onSrt) ((E8_39_FL B).onSrt s)) :
    ∃ u : Term (Signature.ofQuiver P.V) Γ s,
      u.translateV (Signature.Hom.toKHom (E8_39_FL B)) = t :=
  (E8_39_pure (E8_39_FL B) (E8_39_spL B) (fun _ => rfl) (E8_39_hleftL B) t s rfl).imp
    fun _ h => eq_of_heq h

theorem E8_39_goodL : (E8_39_consL B).Good P.cat.eqns (B.Etot ES) := by
  intro q hq
  rcases hq with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | hq
  · rcases he with (⟨e0, h0, rfl⟩ | ⟨e0, h0, rfl⟩) | ho
    · right; right
      refine ⟨e0, h0, ?_⟩
      rw [E8_39_translateK_comp]
      congr 1
      rw [BimodPres.toKHom_comp']
      rfl
    · left
      exact ⟨.inr e0.srt, rfl, inferInstanceAs (Subsingleton PUnit)⟩
    · obtain ⟨_, τ, hτ⟩ := P.prof.isProf e ho
      left
      refine ⟨.inr τ, ?_, inferInstanceAs (Subsingleton PUnit)⟩
      show E8_39_spL B (B.sig.inclLSrt e.srt) = _
      rw [hτ]; rfl
  · left
    have : ∀ s : P'.sig.Srt, ∃ n : P'.V ⊕ S.Srt, E8_39_spL B (B.sig.inclRSrt s) = Sum.inr n := by
      rintro (b | τ)
      · exact ⟨.inl b, rfl⟩
      · exact ⟨.inr τ, rfl⟩
    obtain ⟨n, hn⟩ := this e.srt
    exact ⟨n, hn, inferInstanceAs (Subsingleton PUnit)⟩
  · obtain ⟨_, s', hs⟩ := B.bimod q hq
    left
    refine ⟨s', ?_, inferInstanceAs (Subsingleton PUnit)⟩
    show E8_39_spL B q.srt = _
    rw [hs]; rfl

theorem E8_39_consL_ff :
    (CxtE.mapK (Signature.Hom.toKHom (E8_39_FL B)) (E8_39_FL_resp B ES)).Full ∧
      (CxtE.mapK (Signature.Hom.toKHom (E8_39_FL B)) (E8_39_FL_resp B ES)).Faithful :=
  conservative_core (E8_39_FL B) (E8_39_FL_resp B ES) (E8_39_consL B) (E8_39_pureL B)
    (fun Γ => ConsData.sat (E8_39_consL B) P.cat.eqns (B.Etot ES) (E8_39_goodL B ES) Γ)

/-! ### Part C: the embedding of `Col(M)` into the theory -/

open AlgDB.Bimodule in
/-- Objects of the embedding `Col(M)^ → Cxt_Ω~/E_Ω~`. -/
def E8_39_FYobj : (colSchema (B.bimodule ES)).Collage → CxtE (B.Etot ES)
  | .ent (.inl r) => (B.ιL ES).obj ((P.collageIncl ES).obj (.ent r))
  | .ent (.inr s) => (B.ιR ES).obj ((P'.collageIncl ES).obj (.ent s))
  | .ty t => (B.ιR ES).obj ((P'.collageIncl ES).obj (.ty t))

open AlgDB.Bimodule in
/-- Morphisms of the embedding `Col(M)^ → Cxt_Ω~/E_Ω~`. -/
def E8_39_FYmap : {X Y : (colSchema (B.bimodule ES)).Collage} → (X ⟶ Y) →
    (E8_39_FYobj B ES X ⟶ E8_39_FYobj B ES Y)
  | .ent (.inl r), .ent (.inl r'), f =>
      (B.ιL ES).map ((P.collageIncl ES).map (X := .ent r) (Y := .ent r') f)
  | .ent (.inl r), .ent (.inr s), x => (x : (B.ιL ES).obj ((P.collageIncl ES).obj (.ent r)) ⟶
      (B.ιR ES).obj ((P'.collageIncl ES).obj (.ent s)))
  | .ent (.inr s), .ent (.inr s'), f =>
      (B.ιR ES).map ((P'.collageIncl ES).map (X := .ent s) (Y := .ent s') f)
  | .ent (.inl r), .ty t, x => (x : (B.ιL ES).obj ((P.collageIncl ES).obj (.ent r)) ⟶
      (B.ιR ES).obj ((P'.collageIncl ES).obj (.ty t)))
  | .ent (.inr s), .ty t, o =>
      (B.ιR ES).map ((P'.collageIncl ES).map (X := .ent s) (Y := .ty t) o)
  | .ty s, .ty t, g =>
      (B.ιR ES).map ((P'.collageIncl ES).map (X := .ty s) (Y := .ty t) g)
  | .ent (.inr _), .ent (.inl _), f => PEmpty.elim f
  | .ty _, .ent _, f => PEmpty.elim f

open AlgDB.Bimodule in
/-- The embedding `Col(M)^ → Cxt_Ω~/E_Ω~`. -/
noncomputable def E8_39_FY : (colSchema (B.bimodule ES)).Collage ⥤ CxtE (B.Etot ES) where
  obj := E8_39_FYobj B ES
  map := E8_39_FYmap B ES
  map_id := by
    rintro (⟨r | s⟩ | t)
    · show (B.ιL ES).map ((P.collageIncl ES).map (𝟙 (Schema.Collage.ent r))) = _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
    · show (B.ιR ES).map ((P'.collageIncl ES).map (𝟙 (Schema.Collage.ent s))) = _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
    · show (B.ιR ES).map ((P'.collageIncl ES).map (𝟙 (Schema.Collage.ty t))) = _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
  map_comp := by
    rintro (⟨r | s⟩ | t) (⟨r' | s'⟩ | t') (⟨r'' | s''⟩ | t'') f g <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    all_goals first | rfl | skip
    case ent.inl.ent.inl.ent.inl =>
      exact (congrArg (B.ιL ES).map ((P.collageIncl ES).map_comp (X := .ent r) (Y := .ent r')
        (Z := .ent r'') f g)).trans ((B.ιL ES).map_comp _ _)
    case ent.inr.ent.inr.ent.inr =>
      exact (congrArg (B.ιR ES).map ((P'.collageIncl ES).map_comp (X := .ent s) (Y := .ent s')
        (Z := .ent s'') f g)).trans ((B.ιR ES).map_comp _ _)
    case ent.inr.ent.inr.ty =>
      exact (congrArg (B.ιR ES).map ((P'.collageIncl ES).map_comp (X := .ent s) (Y := .ent s')
        (Z := .ty t'') f g)).trans ((B.ιR ES).map_comp _ _)
    case ent.inr.ty.ty =>
      exact (congrArg (B.ιR ES).map ((P'.collageIncl ES).map_comp (X := .ent s) (Y := .ty t')
        (Z := .ty t'') f g)).trans ((B.ιR ES).map_comp _ _)
    case ty.ty.ty =>
      exact (congrArg (B.ιR ES).map ((P'.collageIncl ES).map_comp (X := .ty t) (Y := .ty t')
        (Z := .ty t'') f g)).trans ((B.ιR ES).map_comp _ _)

/-! ### Part D: full faithfulness of the embedding -/

theorem E8_39_empty_RL (X : CxtE (P'.Etot ES)) (r : P.Ent) :
    IsEmpty ((B.ιR ES).obj X ⟶ (B.ιL ES).obj ((P.entIncl ES).obj r)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨⟨⟨Γ⟩⟩, a, h⟩ := r
  have h' : Γ = [a] := h
  subst h'
  obtain ⟨σ, rfl⟩ : ∃ σ, (Quotient.functor (homRel (B.Etot ES))).map σ = f :=
    ⟨Quot.out f, Quot.out_eq f⟩
  exact noLeft B.sig.inclR B.spR (by rintro (b | τ) <;> rfl) B.hleftR
    (Γ := X.as.ctx) (σ (Var.zero : Var [B.sig.inclLSrt (.inl a)] (B.sig.inclLSrt (.inl a)))) a rfl

/-- Restricting a fully faithful composite along a fully faithful first factor. -/
theorem E8_39_bij_restrict {C D E : Type*} [Category C] [Category D] [Category E]
    (G : C ⥤ D) (hG : G.FullyFaithful) (K : D ⥤ E) (hF : (G ⋙ K).Full) (hFa : (G ⋙ K).Faithful)
    (c c' : C) : Function.Bijective (K.map : (G.obj c ⟶ G.obj c') → _) := by
  constructor
  · intro u v h
    obtain ⟨u0, rfl⟩ := hG.map_surjective u
    obtain ⟨v0, rfl⟩ := hG.map_surjective v
    have : (G ⋙ K).map u0 = (G ⋙ K).map v0 := h
    rw [hFa.map_injective this]
  · intro w
    obtain ⟨w0, hw0⟩ := hF.map_surjective (X := c) (Y := c') w
    exact ⟨G.map w0, hw0⟩

theorem E8_39_graph_comp :
    P.prof.graphIncl ES ⋙ B.ιL ES =
      CxtE.mapK (Signature.Hom.toKHom (E8_39_FL B)) (E8_39_FL_resp B ES) := by
  let A : APr.{u} := ⟨Signature.ofQuiver P.V, P.cat.eqns⟩
  let X1 : APr.{u} := ⟨P.sig, P.Etot ES⟩
  let C : APr.{u} := ⟨B.sig.tilde, B.Etot ES⟩
  let f : A ⟶ X1 := ⟨_, ProfPresentation.inclGraph_resp ES P.prof⟩
  let g : X1 ⟶ C := ⟨_, B.respects_L ES⟩
  have hfg : f ≫ g = (⟨_, E8_39_FL_resp B ES⟩ : A ⟶ C) := PresHom.ext (by
    show (Signature.Hom.toKHom P.prof.sig.inclGraph).comp (Signature.Hom.toKHom B.sig.inclL) =
      Signature.Hom.toKHom (E8_39_FL B)
    rw [BimodPres.toKHom_comp']; rfl)
  exact (cxtMap_comp f g).symm.trans (congrArg cxtMap hfg)

theorem E8_39_ent_L_bij (r r' : P.Ent) :
    Function.Bijective (fun f : r ⟶ r' =>
      (B.ιL ES).map ((P.collageIncl ES).map (X := .ent r) (Y := .ent r') f)) := by
  obtain ⟨hGf, hGF⟩ := P.prof.collage_full_paper ES |>.1
  have hG : (P.entIncl ES).FullyFaithful := by
    haveI : (P.entIncl ES).Full := hGf
    haveI : (P.entIncl ES).Faithful := hGF
    exact Functor.FullyFaithful.ofFullyFaithful _
  obtain ⟨hf, hF⟩ := E8_39_consL_ff B ES
  have hE : P.entIncl ES ⋙ B.ιL ES =
      ObjectProperty.ι _ ⋙ CxtE.mapK (Signature.Hom.toKHom (E8_39_FL B)) (E8_39_FL_resp B ES) := by
    show (ObjectProperty.ι _ ⋙ P.prof.graphIncl ES) ⋙ B.ιL ES = _
    rw [Functor.assoc, E8_39_graph_comp]
  haveI := hf
  haveI := hF
  have hf' : (P.entIncl ES ⋙ B.ιL ES).Full := by rw [hE]; infer_instance
  have hF' : (P.entIncl ES ⋙ B.ιL ES).Faithful := by rw [hE]; infer_instance
  have h1 := E8_39_bij_restrict _ hG (B.ιL ES) hf' hF' r r'
  have h2 : Function.Bijective (fun f : r ⟶ r' => (P.entIncl ES).map f) :=
    ⟨fun _ _ h => hG.map_injective h, fun y => ⟨hG.preimage y, hG.map_preimage y⟩⟩
  have h3 : Function.Bijective (fun f : r ⟶ r' => (B.ιL ES).map ((P.entIncl ES).map f)) :=
    h1.comp h2
  exact h3

open AlgDB.Bimodule in
theorem E8_39_FY_bij (X Y : (colSchema (B.bimodule ES)).Collage) :
    Function.Bijective (fun f : X ⟶ Y => (E8_39_FY B ES).map f) := by
  have ff2 := Classical.choice (B.ιR_fullyFaithful ES)
  rcases X with (⟨r | s⟩ | t) <;> rcases Y with (⟨r' | s'⟩ | t')
  · exact E8_39_ent_L_bij B ES r r'
  · exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · exact ⟨fun f => PEmpty.elim f, fun y =>
      ((E8_39_empty_RL B ES ((P'.collageIncl ES).obj (.ent s)) r').false y).elim⟩
  · exact ff2.map_bijective (.ent s) (.ent s')
  · exact ff2.map_bijective (.ent s) (.ty t')
  · exact ⟨fun f => PEmpty.elim f, fun y =>
      ((E8_39_empty_RL B ES ((P'.collageIncl ES).obj (.ty t)) r').false y).elim⟩
  · refine ⟨fun f => PEmpty.elim f, fun y => ?_⟩
    obtain ⟨g, -⟩ := (ff2.map_bijective (.ty t) (.ent s')).2 y
    exact PEmpty.elim (g : PEmpty)
  · exact ff2.map_bijective (.ty t) (.ty t')

open AlgDB.Bimodule in
/-- `E8_39_FY` is fully faithful. -/
noncomputable def E8_39_FY_ff : (E8_39_FY B ES).FullyFaithful where
  preimage {X Y} f := ((E8_39_FY_bij B ES X Y).2 f).choose
  map_preimage {X Y} f := ((E8_39_FY_bij B ES X Y).2 f).choose_spec
  preimage_map {X Y} f := (E8_39_FY_bij B ES X Y).1 ((E8_39_FY_bij B ES X Y).2 _).choose_spec

/-! ### Part E: assembly -/

theorem E8_39_resp_comp {S1 T1 U1 : Signature.{u}} {E1 : Set (Equation S1)}
    {E2 : Set (Equation T1)} {E3 : Set (Equation U1)} (F : S1 ⟶ T1) (G : T1 ⟶ U1)
    (h1 : (Signature.Hom.toKHom F).Resp E1 E2) (h2 : (Signature.Hom.toKHom G).Resp E2 E3) :
    (Signature.Hom.toKHom (F ≫ G : S1 ⟶ U1)).Resp E1 E3 := by
  rw [← BimodPres.toKHom_comp']; exact h1.comp h2

theorem E8_39_mapK_comp {S1 T1 U1 : Signature.{u}} {E1 : Set (Equation S1)}
    {E2 : Set (Equation T1)} {E3 : Set (Equation U1)} (F : S1 ⟶ T1) (G : T1 ⟶ U1)
    (h1 : (Signature.Hom.toKHom F).Resp E1 E2) (h2 : (Signature.Hom.toKHom G).Resp E2 E3)
    :
    CxtE.mapK _ h1 ⋙ CxtE.mapK _ h2 = CxtE.mapK _ (E8_39_resp_comp F G h1 h2) := by
  let A : APr.{u} := ⟨S1, E1⟩
  let C : APr.{u} := ⟨T1, E2⟩
  let D : APr.{u} := ⟨U1, E3⟩
  let f : A ⟶ C := ⟨_, h1⟩
  let g : C ⟶ D := ⟨_, h2⟩
  have hc : f ≫ g = (⟨_, E8_39_resp_comp F G h1 h2⟩ : A ⟶ D) := PresHom.ext (by
    show (Signature.Hom.toKHom F).comp (Signature.Hom.toKHom G) = _
    rw [BimodPres.toKHom_comp'])
  have h := cxtMap_comp f g
  rw [hc] at h
  exact h.symm

theorem E8_39_mapK_congr {S1 T1 : Signature.{u}} {E1 : Set (Equation S1)}
    {E2 : Set (Equation T1)} {F F' : S1 ⟶ T1} (h : F = F')
    (h1 : (Signature.Hom.toKHom F).Resp E1 E2) (h1' : (Signature.Hom.toKHom F').Resp E1 E2) :
    CxtE.mapK _ h1 = CxtE.mapK _ h1' := by
  subst h; rfl

theorem E8_39_sig_R : P'.prof.sig.inclSig ≫ B.sig.inclR = (colPres B).prof.sig.inclSig ≫ colToTilde B := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · intro s; rfl
  · intro f; rfl

theorem E8_39_sig_LR : P.prof.sig.inclSig ≫ B.sig.inclL = P'.prof.sig.inclSig ≫ B.sig.inclR :=
  (E8_39_sig_L B).trans (E8_39_sig_R B).symm

theorem E8_39_sig_L' : P.prof.sig.inclSig ≫ colInclL B = (colPres B).prof.sig.inclSig := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · intro s; rfl
  · intro f; rfl

theorem E8_39_sig_R' : P'.prof.sig.inclSig ≫ colInclR B = (colPres B).prof.sig.inclSig := by
  refine E8_39_hom_ext _ _ ?_ ?_
  · intro s; rfl
  · intro f; rfl

/-- `colιL ⋙ T = ιL`. -/
theorem E8_39_Q1 : colιL B ES ⋙ E8_39_T B ES = B.ιL ES :=
  (E8_39_mapK_comp (colInclL B) (colToTilde B) _ _).trans
    (E8_39_mapK_congr (colInclL_comp B) _ _)

theorem E8_39_Q2 : colιR B ES ⋙ E8_39_T B ES = B.ιR ES :=
  (E8_39_mapK_comp (colInclR B) (colToTilde B) _ _).trans
    (E8_39_mapK_congr (colInclR_comp B) _ _)

theorem E8_39_Q4L : P.ιTy ES ⋙ colιL B ES = (colPres B).ιTy ES :=
  (E8_39_mapK_comp P.prof.sig.inclSig (colInclL B) _ _).trans
    (E8_39_mapK_congr (E8_39_sig_L' B) _ _)

theorem E8_39_Q4R : P'.ιTy ES ⋙ colιR B ES = (colPres B).ιTy ES :=
  (E8_39_mapK_comp P'.prof.sig.inclSig (colInclR B) _ _).trans
    (E8_39_mapK_congr (E8_39_sig_R' B) _ _)

/-- `Col.ιTy ⋙ T = Ξ'.ιTy ⋙ ιR`. -/
theorem E8_39_Q3 : (colPres B).ιTy ES ⋙ E8_39_T B ES = P'.ιTy ES ⋙ B.ιR ES :=
  (E8_39_mapK_comp (colPres B).prof.sig.inclSig (colToTilde B) _ _).trans
    ((E8_39_mapK_congr (E8_39_sig_R B).symm _ _).trans
    (E8_39_mapK_comp P'.prof.sig.inclSig B.sig.inclR _ _).symm)

/-- The embedding of `Col(Ω)^` into `Cxt_Ω~/E_Ω~`. -/
def E8_39_FXT : ((colPres B).schema ES).Collage ⥤ CxtE (B.Etot ES) :=
  (colPres B).collageIncl ES ⋙ E8_39_T B ES

theorem E8_39_FXT_ff : Nonempty (E8_39_FXT B ES).FullyFaithful := by
  obtain ⟨a⟩ := SchemaPres.collageIncl_fullyFaithful ES (colPres B)
  obtain ⟨b⟩ := E8_39_T_fullyFaithful B ES
  exact ⟨a.comp b⟩

theorem E8_39_ent_cases {Q : SchemaPres S} (c : Q.Ent) : ∃ a, c = Q.entObj a := by
  obtain ⟨⟨⟨Γ⟩⟩, a, h⟩ := c
  have h' : Γ = [a] := h
  subst h'
  exact ⟨a, rfl⟩

theorem E8_39_iso_of_whisker {C D E : Type*} [Category C] [Category D] [Category E]
    (F : D ⥤ E) (ff : F.FullyFaithful) (G1 G2 : C ⥤ D) (h : Nonempty (G1 ⋙ F ≅ G2 ⋙ F)) :
    Nonempty (G1 ≅ G2) :=
  ⟨(ff.whiskeringRight C).preimageIso h.some⟩

open AlgDB.Bimodule in
theorem E8_39_ess : ∀ x : ((colPres B).schema ES).Collage,
    (E8_39_FY B ES).essImage ((E8_39_FXT B ES).obj x) := by
  rintro (c | t)
  · obtain ⟨a, rfl⟩ := E8_39_ent_cases c
    rcases a with a | a
    · exact ⟨.ent (.inl (P.entObj a)), ⟨Iso.refl _⟩⟩
    · exact ⟨.ent (.inr (P'.entObj a)), ⟨Iso.refl _⟩⟩
  · exact ⟨.ty t, ⟨eqToIso (Functor.congr_obj (E8_39_Q3 B ES) t).symm⟩⟩

open AlgDB.Bimodule in
theorem E8_39_ess' : ∀ y : (colSchema (B.bimodule ES)).Collage,
    ∃ x : ((colPres B).schema ES).Collage, Nonempty ((E8_39_FXT B ES).obj x ≅ (E8_39_FY B ES).obj y) := by
  rintro ((r | s) | t)
  · obtain ⟨a, rfl⟩ := E8_39_ent_cases r
    exact ⟨.ent ((colPres B).entObj (.inl a)), ⟨Iso.refl _⟩⟩
  · obtain ⟨a, rfl⟩ := E8_39_ent_cases s
    exact ⟨.ent ((colPres B).entObj (.inr a)), ⟨Iso.refl _⟩⟩
  · exact ⟨.ty t, ⟨eqToIso (Functor.congr_obj (E8_39_Q3 B ES) t)⟩⟩

theorem E8_39_essL : ∀ x : (P.schema ES).Collage,
    ((colPres B).collageIncl ES).essImage ((P.collageIncl ES ⋙ colιL B ES).obj x) := by
  rintro (c | t)
  · obtain ⟨a, rfl⟩ := E8_39_ent_cases c
    exact ⟨.ent ((colPres B).entObj (.inl a)), ⟨Iso.refl _⟩⟩
  · exact ⟨.ty t, ⟨eqToIso (Functor.congr_obj (E8_39_Q4L B ES) t).symm⟩⟩

theorem E8_39_essR : ∀ x : (P'.schema ES).Collage,
    ((colPres B).collageIncl ES).essImage ((P'.collageIncl ES ⋙ colιR B ES).obj x) := by
  rintro (c | t)
  · obtain ⟨a, rfl⟩ := E8_39_ent_cases c
    exact ⟨.ent ((colPres B).entObj (.inr a)), ⟨Iso.refl _⟩⟩
  · exact ⟨.ty t, ⟨eqToIso (Functor.congr_obj (E8_39_Q4R B ES) t).symm⟩⟩
theorem E8_39_mpr_iso_hom_app_elt {C D E : Type*} [Category C] [Category D] [Category E]
    (F F' : C ⥤ D) (G : E ⥤ D) (h : F = F') (W : Cᵒᵖ ⥤ (E ⥤ Type _))
    (ee : (fun a : C ⥤ D => a.op ⋙ coyoneda ⋙ (Functor.whiskeringLeft E D (Type _)).obj G) F' ≅ W)
    (t : C) (X : E) (z : F.obj t ⟶ G.obj X) :
    ((Eq.mpr (congrArg (fun a : C ⥤ D => (fun a : C ⥤ D => a.op ⋙ coyoneda ⋙
        (Functor.whiskeringLeft E D (Type _)).obj G) a ≅ W) h) ee).hom.app (op t)).app X z =
      (ee.hom.app (op t)).app X (eqToHom (Functor.congr_obj h t).symm ≫ z) := by
  subst h; simp

theorem E8_39_pre_app {𝒯 : Type u} [SmallCategory 𝒯] {T : Schema 𝒯} {J : Type*} [Category J]
    (X Y : J ⥤ Instance T)
    (k : ((Functor.whiskeringRight J _ _).obj (IsInstance T).ι).obj X ≅
      ((Functor.whiskeringRight J _ _).obj (IsInstance T).ι).obj Y) (t : J) (Z : T.Collage)
    (z : (X.obj t).obj.obj Z) :
    (((((IsInstance T).fullyFaithfulι.whiskeringRight J).preimageIso k).hom.app t).hom.app Z) z =
      (k.hom.app t).app Z z := by
  have h2 := NatTrans.congr_app
    (((IsInstance T).fullyFaithfulι.whiskeringRight J).map_preimage k.hom) t
  exact congr_fun (congr_arg (fun n => n.app Z) h2) z

theorem E8_39_alpha_hom_z1 (t : CxtE ES) :
    ((B.alphaCanon ES).hom.app (op t)).hom.app (Schema.Collage.ty t)
      (eqToHom (Functor.congr_obj (B.theta_eq ES) t)) = 𝟙 _ := by
  unfold BimodPres.alphaCanon
  dsimp only
  refine (E8_39_pre_app _ _ _ _ _ _).trans ?_
  refine (E8_39_mpr_iso_hom_app_elt _ _ _ (B.theta_eq ES) _ _ t _ _).trans ?_
  erw [eqToHom_trans, eqToHom_refl]
  exact Functor.FullyFaithful.preimage_id _

theorem E8_39_alpha_inv_z1 (t : CxtE ES) :
    ((B.alphaCanon ES).inv.app (op t)).hom.app (Schema.Collage.ty t) (𝟙 _) =
      eqToHom (Functor.congr_obj (B.theta_eq ES) t) := by
  have h := E8_39_alpha_hom_z1 B ES t
  have hh := congr_arg (fun m => m.hom) (Iso.hom_inv_id_app (B.alphaCanon ES) (op t))
  have e := congr_fun (congr_arg (fun n => n.app (Schema.Collage.ty t)) hh)
    (eqToHom (Functor.congr_obj (B.theta_eq ES) t))
  refine Eq.trans (congr_arg _ h.symm) ?_
  exact e

open AlgDB.Bimodule in
theorem E8_39_MrElt (r : P.Ent) (t : CxtE ES) (o : ((P.schema ES).O.obj (op r)).obj t) :
    MrElt (B.bimodule ES) r t o =
      (B.ιL ES).map ((P.collageIncl ES).map (X := .ent r) (Y := .ty t) o) ≫
        eqToHom (Functor.congr_obj (B.theta_eq ES) t) := by
  unfold MrElt
  simp only [BimTriple.ofBimodule]
  show _ = _
  refine (congr_arg _ (E8_39_alpha_inv_z1 B ES t)).trans ?_
  rfl
open AlgDB.Bimodule in
/-- `ιL ∘ P̂ ≅ i_R^ ⋙ FY`. -/
noncomputable def E8_39_Phi : P.collageIncl ES ⋙ B.ιL ES ≅
    (iR (B.bimodule ES)).collage ⋙ E8_39_FY B ES :=
  NatIso.ofComponents
    (fun (x : (P.schema ES).Collage) => match x with
      | .ent r => Iso.refl _
      | .ty t => eqToIso (Functor.congr_obj (B.theta_eq ES) t))
    (by
      rintro (r | s) (r' | s') f
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · show (B.ιL ES).map ((P.collageIncl ES).map f) ≫ eqToHom (Functor.congr_obj (B.theta_eq ES) s') =
          𝟙 _ ≫ (E8_39_FY B ES).map ((iR (B.bimodule ES)).collage.map f)
        rw [Category.id_comp]
        exact (E8_39_MrElt B ES r s' f).symm
      · exact PEmpty.elim f
      · have := (eqToHom (B.theta_eq ES) : (P.ιTy ES ⋙ B.ιL ES) ⟶ _).naturality f
        simp only [eqToHom_app] at this
        exact this)

open AlgDB.Bimodule in
/-- `ιR ∘ P̂' ≅ i_S^ ⋙ FY`. -/
noncomputable def E8_39_Phi' : P'.collageIncl ES ⋙ B.ιR ES ≅
    (iS (B.bimodule ES)).collage ⋙ E8_39_FY B ES :=
  NatIso.ofComponents (fun (x : (P'.schema ES).Collage) => match x with
      | .ent _ => Iso.refl _
      | .ty _ => Iso.refl _)
    (by
      rintro (r | s) (r' | s') f
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact PEmpty.elim f
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)
open AlgDB.Bimodule in
theorem E8_39_Q3' : ((colPres B).schema ES).ιT ⋙ E8_39_FXT B ES =
    (colSchema (B.bimodule ES)).ιT ⋙ E8_39_FY B ES := E8_39_Q3 B ES

open AlgDB.Bimodule in
theorem E8_39_collage_presented' :
    ∃ (e : ((colPres B).schema ES).Collage ≌ (colSchema (B.bimodule ES)).Collage)
      (GL : (P.schema ES).Collage ⥤ ((colPres B).schema ES).Collage)
      (GR : (P'.schema ES).Collage ⥤ ((colPres B).schema ES).Collage),
      Nonempty (((colPres B).schema ES).ιT ⋙ e.functor ≅ (colSchema (B.bimodule ES)).ιT) ∧
      Nonempty (GL ⋙ (colPres B).collageIncl ES ≅ P.collageIncl ES ⋙ colιL B ES) ∧
      Nonempty (GR ⋙ (colPres B).collageIncl ES ≅ P'.collageIncl ES ⋙ colιR B ES) ∧
      Nonempty (GL ⋙ e.functor ≅ (iR (B.bimodule ES)).collage) ∧
      Nonempty (GR ⋙ e.functor ≅ (iS (B.bimodule ES)).collage) := by
  have ffY : (E8_39_FY B ES).FullyFaithful := E8_39_FY_ff B ES
  obtain ⟨ffX⟩ := E8_39_FXT_ff B ES
  obtain ⟨ffXi⟩ := SchemaPres.collageIncl_fullyFaithful ES (colPres B)
  obtain ⟨L, ⟨lam⟩⟩ := E8_39_lift (E8_39_FY B ES) ffY (E8_39_FXT B ES) (E8_39_ess B ES)
  have ffL : L.FullyFaithful := by
    have := ffY.faithful
    exact Functor.FullyFaithful.ofCompFaithful (G := E8_39_FY B ES) (ffX.ofIso lam.symm)
  have : L.Full := ffL.full
  have : L.Faithful := ffL.faithful
  have : L.EssSurj := ⟨fun y => by
    obtain ⟨x, ⟨i⟩⟩ := E8_39_ess' B ES y
    exact ⟨x, ⟨ffY.preimageIso (lam.app x ≪≫ i)⟩⟩⟩
  have : L.IsEquivalence := {}
  obtain ⟨GL, ⟨gl⟩⟩ := E8_39_lift _ ffXi (P.collageIncl ES ⋙ colιL B ES) (E8_39_essL B ES)
  obtain ⟨GR, ⟨gr⟩⟩ := E8_39_lift _ ffXi (P'.collageIncl ES ⋙ colιR B ES) (E8_39_essR B ES)
  refine ⟨L.asEquivalence, GL, GR, ?_, ⟨gl⟩, ⟨gr⟩, ?_, ?_⟩
  · exact E8_39_iso_of_whisker (E8_39_FY B ES) ffY _ _
      ⟨(Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ lam ≪≫
        eqToIso (E8_39_Q3' B ES)⟩
  · exact E8_39_iso_of_whisker (E8_39_FY B ES) ffY _ _
      ⟨(Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ lam ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight gl (E8_39_T B ES) ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso (E8_39_Q1 B ES)) ≪≫
        E8_39_Phi B ES⟩
  · exact E8_39_iso_of_whisker (E8_39_FY B ES) ffY _ _
      ⟨(Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ lam ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight gr (E8_39_T B ES) ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso (E8_39_Q2 B ES)) ≪≫
        E8_39_Phi' B ES⟩

open AlgDB.Bimodule in
/-- **(ii) and (iii).** The collage `Col(M)` of the presented bimodule `M = κ[Ω]/E_Ω` is presented
by `Col(Ω)`: there is an equivalence `Col(Ω)^ ≃ Col(M)^` of collage categories, over the type side
`Cxt_Σ/E_Σ`, and the inclusions `i_R`, `i_S` into `Col(M)` correspond to the inclusions of
generators and equations `Ξ → Col(Ω)`, `Ξ' → Col(Ω)` (`GL`, `GR` are those inclusions on collages:
they commute with `Ŝ → Cxt_Ξ~/E` through `colιL`, `colιR`). -/
theorem E8_39_collage_presented :
    ∃ (e : ((colPres B).schema ES).Collage ≌ (colSchema (B.bimodule ES)).Collage)
      (GL : (P.schema ES).Collage ⥤ ((colPres B).schema ES).Collage)
      (GR : (P'.schema ES).Collage ⥤ ((colPres B).schema ES).Collage),
      Nonempty (((colPres B).schema ES).ιT ⋙ e.functor ≅ (colSchema (B.bimodule ES)).ιT) ∧
      Nonempty (GL ⋙ (colPres B).collageIncl ES ≅ P.collageIncl ES ⋙ colιL B ES) ∧
      Nonempty (GR ⋙ (colPres B).collageIncl ES ≅ P'.collageIncl ES ⋙ colιR B ES) ∧
      Nonempty (GL ⋙ e.functor ≅ (iR (B.bimodule ES)).collage) ∧
      Nonempty (GR ⋙ e.functor ≅ (iS (B.bimodule ES)).collage) := by
  exact E8_39_collage_presented' B ES

end AlgDB.Syntax.E8_39
