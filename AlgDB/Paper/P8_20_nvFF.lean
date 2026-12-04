import AlgDB.Paper.P8_20_nvFun

/-!
# P8.20, step 2: `nvFun` is fully faithful (sub-lemmas)
-/

universe u

namespace AlgDB

open CategoryTheory Limits Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace P8_20

variable (R S : Schema 𝒯)

variable {R S} in
/-- `comm` of a `NerveTriple` map out of `nvFun`, evaluated at `x` and `o`. -/
theorem nvFun_comm_pt {F G : R.Eᵒᵖ ⥤ Instance S} (ψ : (nvFun R S).obj F ⟶ (nvFun R S).obj G)
    (r : R.Eᵒᵖ) (a : S.E) (t : 𝒯) (o : (S.O.obj (op a)).obj t)
    (x : (F.obj r).obj.obj (Schema.Collage.ent a)) :
    (ψ.θt.app r).hom.app t ((F.obj r).obj.map (S.attr o) x) =
      (G.obj r).obj.map (S.attr o) ((ψ.θe.app r).app a x) := by
  have h1 := congrArg (fun k : F ⋙ restrictE S ⟶ (G ⋙ restrictAlg S) ⋙ nerveAlg S.OAlg =>
    (show S.OAlg.obj (op a) ⟶ (restrictAlg S).obj (G.obj r) from (k.app r).app a x).hom.app t o)
    ψ.comm
  exact h1

/-- **Sub-lemma P8_20_nvFF.faithful (easy).** A transformation `F ⟶ G` of
`R_eᵒᵖ ⥤ S-Inst` is determined by its entity and type parts (case split on collage objects,
as in `instance_equiv_triple`, S6.19a). -/
theorem nvFun_faithful : (nvFun R S).Faithful :=
  ⟨fun {F G} θ₁ θ₂ h => by
    apply NatTrans.ext
    funext r
    apply (IsInstance S).ι.map_injective
    ext (a | s) x
    · have := congrArg (fun k : (nvFun R S).obj F ⟶ (nvFun R S).obj G => (k.θe.app r).app a) h
      exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x
    · have := congrArg (fun k : (nvFun R S).obj F ⟶ (nvFun R S).obj G => (k.θt.app r).hom.app s) h
      exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x⟩

/-- **Sub-lemma P8_20_nvFF.full (medium).** Given `(θ_e, θ_t)` with `comm`, assemble
`θ : F ⟶ G` componentwise (`ObjectProperty.homMk`, case split on collage objects as in the
`Full` proof of S6.19a); naturality on attribute arrows is `comm` evaluated at `x` and `o`. -/
theorem nvFun_full : (nvFun R S).Full :=
  ⟨fun {F G} ψ => ⟨
    { app := fun r => ObjectProperty.homMk
        { app := fun
            | .ent c => (ψ.θe.app r).app c
            | .ty t => (ψ.θt.app r).hom.app t
          naturality := by
            rintro (a | s) (b | t) g
            · exact (ψ.θe.app r).naturality g
            · ext x; exact nvFun_comm_pt ψ r a t g x
            · exact PEmpty.elim g
            · exact (ψ.θt.app r).hom.naturality g }
      naturality := fun r r' g => by
        apply (IsInstance S).ι.map_injective
        ext (a | s) x
        · have := congrArg (fun k => k.app a) (ψ.θe.naturality g)
          exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x
        · have := congrArg (fun k => k.hom.app s) (ψ.θt.naturality g)
          exact DFunLike.congr_fun (congrArg ConcreteCategory.hom this) x },
    NerveTriple.Hom.ext (NatTrans.ext (funext fun r => NatTrans.ext (funext fun c => rfl)))
      (NatTrans.ext (funext fun r =>
        ObjectProperty.hom_ext _ (NatTrans.ext (funext fun t => rfl))))⟩⟩

end P8_20

end AlgDB
