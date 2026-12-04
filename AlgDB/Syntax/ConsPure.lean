import AlgDB.Syntax.Conservative

/-!
# Purity for conservativity (helper for `Conservative.lean`)

If every symbol of `T` outside the image of `F` has a variable of an outside sort in its domain,
then terms of image sort over image contexts are images of `S`-terms.
-/

universe u

namespace AlgDB.Syntax

open CategoryTheory

theorem subst_castApp {T : Signature.{u}} {L Δ : Ctx T} {X : T.Srt} (f' : T.Sym)
    (e1 : T.dom f' = L) (e2 : T.cod f' = X) (σ : CtxHom Δ L) :
    (cast (congrArg (Term T L) e2)
        (Term.app f' (fun s x => Term.var (cast (congrArg (fun l => Var l s) e1) x)))).subst σ =
      cast (congrArg (Term T Δ) e2)
        (Term.app f' (fun s x => σ (cast (congrArg (fun l => Var l s) e1) x))) := by
  subst e1 e2
  rfl

theorem noLeft {S T : Signature.{u}} (F : Signature.Hom S T) {N : Type u} (sp : T.Srt ≃ S.Srt ⊕ N)
    (hsp : ∀ s, sp (F.onSrt s) = Sum.inl s)
    (hleft : ∀ f : T.Sym, (∀ g, F.onSym g ≠ f) → ∃ (n : N) (_ : Var (T.dom f) (sp.symm (Sum.inr n))), True)
    {Γ : Ctx S} {s' : T.Srt} (t : Term T (Γ.map F.onSrt) s') :
    ∀ n : N, s' ≠ sp.symm (Sum.inr n) := by
  induction t with
  | var x =>
    intro n h
    obtain ⟨s0, _, rfl, _⟩ := Var.map_surj F.onSrt Γ x
    have := congrArg sp h
    rw [hsp, Equiv.apply_symm_apply] at this
    exact Sum.inl_ne_inr this
  | app f args ih =>
    intro n h
    by_cases hf : ∃ g, F.onSym g = f
    · obtain ⟨g, rfl⟩ := hf
      rw [F.map_cod g] at h
      have := congrArg sp h
      rw [hsp, Equiv.apply_symm_apply] at this
      exact Sum.inl_ne_inr this
    · obtain ⟨m, x, -⟩ := hleft f (fun g hg => hf ⟨g, hg⟩)
      exact ih x m rfl

theorem pure_general {S T : Signature.{u}} (F : Signature.Hom S T) {N : Type u}
    (sp : T.Srt ≃ S.Srt ⊕ N) (hsp : ∀ s, sp (F.onSrt s) = Sum.inl s)
    (hleft : ∀ f : T.Sym, (∀ g, F.onSym g ≠ f) → ∃ (n : N) (_ : Var (T.dom f) (sp.symm (Sum.inr n))), True)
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
      obtain ⟨m, x, -⟩ := hleft f (fun g hg => hf ⟨g, hg⟩)
      exact noLeft F sp hsp hleft (args x) m rfl

end AlgDB.Syntax
