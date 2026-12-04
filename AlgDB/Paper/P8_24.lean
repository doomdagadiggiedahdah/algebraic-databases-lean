import AlgDB.Paper.LB_6
import AlgDB.Paper.E6_10b

/-!
# Proposition 8.24: strict bimodules as `(M_o, M_r)` (P8.24)

`ref/paper.txt` lines 4984-5030:

Proposition 8.24. A bimodule `M : R ⇸ S` is equivalent to a functor `M_o : R_eᵒᵖ → S-Inst` together with a natural transformation `M_r : R_o ⇒ Δ_!^S ∘ M_o` (with values in Type-Alg), where `Δ_!^S : S-Inst → Type-Alg` is the underlying Type-algebra functor (Example 7.2).

Formalised for the paper's strict bimodules (Def 8.3, `Bimodule.IsStrict`, with `α` the identity
along the equality), as a full subcategory of the weak bimodules. `Δ_!^S` is `restrictAlg S`.
`R_o : R_eᵒᵖ ⥤ (𝒯 ⥤ Type)` is `R.O`. FAITHFUL FORM: an equivalence of categories compatible with
`M_o = M ∘ i_eᵒᵖ`.
-/

universe u

namespace AlgDB

open CategoryTheory Opposite

variable {𝒯 : Type u} [SmallCategory 𝒯]

/-- The functor `Δ_!^S` viewed into presheaves: `S-Inst ⥤ Alg ⥤ (𝒯 ⥤ Type)`. -/
def deltaBangPsh (S : Schema 𝒯) : Instance S ⥤ (𝒯 ⥤ Type u) :=
  restrictAlg S ⋙ (IsAlg 𝒯).ι

/-- The pair `(M_o, M_r)` of Proposition 8.24, with `M_r : R_o ⇒ Δ_!^S ∘ M_o`. -/
structure StrictPair (R S : Schema 𝒯) where
  Mo : R.Eᵒᵖ ⥤ Instance S
  Mr : R.O ⟶ Mo ⋙ deltaBangPsh S

namespace StrictPair

variable {R S : Schema 𝒯}

/-- A morphism of pairs: `φ_o : M_o ⇒ N_o` compatible with `M_r`. -/
@[ext]
structure Hom (X Y : StrictPair R S) where
  φo : X.Mo ⟶ Y.Mo
  comm : X.Mr ≫ Functor.whiskerRight φo (deltaBangPsh S) = Y.Mr

instance : Category (StrictPair R S) where
  Hom := Hom
  id X := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.φo ≫ g.φo, by
    rw [Functor.whiskerRight_comp, ← Category.assoc, f.comm, g.comm]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The `M_o` component. -/
def projMo : StrictPair R S ⥤ (R.Eᵒᵖ ⥤ Instance S) where
  obj X := X.Mo
  map f := f.φo

end StrictPair

section proof

variable {R S : Schema 𝒯}

/-- Yoneda for `S-Inst`: `S-Inst(y(i_T t), J) ≃ J(i_T t)`. -/
def yHom (J : Instance S) (t : 𝒯) :
    ((yInst S).obj (op (S.ιT.obj t)) ⟶ J) ≃ J.obj.obj (S.ιT.obj t) :=
  ((IsInstance S).fullyFaithfulι.homEquiv).trans coyonedaEquiv

theorem yHom_pre (J : Instance S) {t t' : 𝒯} (g : t ⟶ t')
    (f : (yInst S).obj (op (S.ιT.obj t)) ⟶ J) :
    yHom J t' ((yInst S).map (S.ιT.map g).op ≫ f) = J.obj.map (S.ιT.map g) (yHom J t f) := by
  change (((yInst S).map (S.ιT.map g).op ≫ f).hom.app (S.ιT.obj t')) (𝟙 _) =
    J.obj.map (S.ιT.map g) (f.hom.app (S.ιT.obj t) (𝟙 (S.ιT.obj t)))
  refine Eq.trans ?_ (NatTrans.naturality_apply f.hom (S.ιT.map g) (𝟙 (S.ιT.obj t)))
  change f.hom.app _ (S.ιT.map g ≫ 𝟙 _) = f.hom.app _ (𝟙 _ ≫ S.ιT.map g)
  rw [Category.comp_id, Category.id_comp]

theorem yHom_post {J K : Instance S} (t : 𝒯) (f : (yInst S).obj (op (S.ιT.obj t)) ⟶ J) (φ : J ⟶ K) :
    yHom K t (f ≫ φ) = φ.hom.app _ (yHom J t f) := rfl

theorem ofB_faithful : (BimTriple.ofBimodule (R := R) (S := S)).Faithful :=
  ⟨fun {M N} f g h => by
    apply Bimodule.hom_ext
    refine NatTrans.ext (funext fun X => ?_)
    obtain ⟨x⟩ := X
    cases x with
    | ent e => exact congrArg (fun k => k.φo.app (op e)) h
    | ty t => exact congrArg (fun k => k.φt.app (op t)) h⟩
theorem ofB_full : (BimTriple.ofBimodule (R := R) (S := S)).Full :=
  ⟨fun {M N} ψ => by
    let φ : M.M ⟶ N.M :=
      { app := fun X => match X with
          | ⟨.ent e⟩ => ψ.φo.app (op e)
          | ⟨.ty t⟩ => ψ.φt.app (op t)
        naturality := by
          rintro ⟨X⟩ ⟨Y⟩ f
          cases X with
          | ent a =>
            cases Y with
            | ent b => exact ψ.φo.naturality (f.unop : Schema.Collage.ent b ⟶ _).op
            | ty t => exact PEmpty.elim (show PEmpty from f.unop)
          | ty t =>
            cases Y with
            | ent b => exact ψ.commr b t (f.unop : Schema.Collage.ent b ⟶ _)
            | ty t' => exact ψ.φt.naturality (f.unop : Schema.Collage.ty t' ⟶ _).op }
    refine ⟨⟨φ, ?_⟩, ?_⟩
    · have h : M.α.inv ≫ ψ.φt = N.α.inv := ψ.commα
      have h2 := (Iso.inv_comp_eq M.α).1 h
      show ψ.φt ≫ N.α.hom = M.α.hom
      rw [h2]
      exact (Category.assoc M.α.hom N.α.inv N.α.hom).trans
        ((congrArg (M.α.hom ≫ ·) N.α.inv_hom_id).trans (Category.comp_id _))
    · exact BimTriple.Hom.ext rfl rfl⟩

/-- The strict triple of a pair. -/
def tripleOfPair (P : StrictPair R S) : BimTriple R S where
  Mo := P.Mo
  Mt := S.ιT.op ⋙ yInst S
  α := Iso.refl _
  Mr := fun e t o => (yHom (P.Mo.obj (op e)) t).symm ((P.Mr.app (op e)).app t o)
  hE := fun {e e'} f t o => by
    apply (yHom (P.Mo.obj (op e)) t).injective
    erw [Equiv.apply_symm_apply]
    refine Eq.trans ?_ (yHom_post t _ (P.Mo.map f.op)).symm
    erw [Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (P.Mr.naturality f.op) t) o
  hT := fun e {t t'} g o => by
    apply (yHom (P.Mo.obj (op e)) t').injective
    erw [Equiv.apply_symm_apply]
    refine Eq.trans ?_ (yHom_pre _ g _).symm
    erw [Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom ((P.Mr.app (op e)).naturality g) o

/-- The pair `(M_o, M_r)` of a triple: `M_r` transported along `α` and Yoneda. -/
def pairOfTriple : BimTriple R S ⥤ StrictPair R S where
  obj X :=
    { Mo := X.Mo
      Mr :=
        { app := fun e =>
            { app := fun t => TypeCat.ofHom fun o =>
                yHom (X.Mo.obj e) t (X.α.hom.app (op t) ≫ X.Mr e.unop t o)
              naturality := fun t t' g => by
                ext o
                change yHom (X.Mo.obj e) t' (X.α.hom.app (op t') ≫ X.Mr e.unop t' _) =
                  (X.Mo.obj e).obj.map (S.ιT.map g)
                    (yHom (X.Mo.obj e) t (X.α.hom.app (op t) ≫ X.Mr e.unop t o))
                rw [← yHom_pre]
                erw [X.hT e.unop g o]
                rw [← Category.assoc, ← Category.assoc]
                congr 2
                exact (X.α.hom.naturality g.op).symm }
          naturality := fun e e' f => by
            ext t o
            change yHom (X.Mo.obj e') t (X.α.hom.app (op t) ≫ X.Mr e'.unop t _) =
              (X.Mo.map f).hom.app (S.ιT.obj t)
                (yHom (X.Mo.obj e) t (X.α.hom.app (op t) ≫ X.Mr e.unop t o))
            rw [← yHom_post]
            erw [X.hE f.unop t o]
            rw [Category.assoc]
            rfl } }
  map {X Y} φ :=
    { φo := φ.φo
      comm := by
        ext e t o
        change (φ.φo.app e).hom.app (S.ιT.obj t)
            (yHom (X.Mo.obj e) t (X.α.hom.app (op t) ≫ X.Mr e.unop t o)) =
          yHom (Y.Mo.obj e) t (Y.α.hom.app (op t) ≫ Y.Mr e.unop t o)
        rw [← yHom_post, Category.assoc, φ.commr e.unop t o, ← Category.assoc]
        have hα := congrArg (fun k => k.app (op t)) φ.commα
        simp only [NatTrans.comp_app] at hα
        rw [hα] }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (pairOfTriple (R := R) (S := S)).Faithful :=
  ⟨fun {X Y} f g h => by
    have h1 : f.φo = g.φo := congrArg StrictPair.Hom.φo h
    refine BimTriple.Hom.ext h1 ?_
    have a := f.commα
    have b := g.commα
    have ef : f.φt = X.α.inv ≫ Y.α.hom := by rw [← a]; simp
    have eg : g.φt = X.α.inv ≫ Y.α.hom := by rw [← b]; simp
    rw [ef, eg]⟩

instance : (pairOfTriple (R := R) (S := S)).Full :=
  ⟨fun {X Y} ψ => by
    refine ⟨⟨ψ.φo, X.α.inv ≫ Y.α.hom, by simp, fun e t o => ?_⟩, ?_⟩
    · have h0 := NatTrans.congr_app (NatTrans.congr_app ψ.comm (op e)) t
      have h1 := ConcreteCategory.congr_hom h0 o
      have h1' : yHom (Y.Mo.obj (op e)) t
          ((X.α.hom.app (op t) ≫ X.Mr e t o) ≫ ψ.φo.app (op e)) =
          yHom (Y.Mo.obj (op e)) t (Y.α.hom.app (op t) ≫ Y.Mr e t o) :=
        (yHom_post t (X.α.hom.app (op t) ≫ X.Mr e t o) (ψ.φo.app (op e))).trans h1
      have h2 := (yHom (Y.Mo.obj (op e)) t).injective h1'
      have h2' : X.α.hom.app (op t) ≫ (X.Mr e t o ≫ ψ.φo.app (op e)) =
          Y.α.hom.app (op t) ≫ Y.Mr e t o := (Category.assoc _ _ _).symm.trans h2
      have h3 : X.Mr e t o ≫ ψ.φo.app (op e) =
          X.α.inv.app (op t) ≫ Y.α.hom.app (op t) ≫ Y.Mr e t o := by
        rw [← h2']
        erw [← Category.assoc, ← NatTrans.comp_app, Iso.inv_hom_id]
        exact (Category.id_comp _).symm
      erw [NatTrans.comp_app, Category.assoc]
      exact h3
    · exact StrictPair.Hom.ext rfl⟩

end proof

/-- **Proposition 8.24.** Strict bimodules `R ⇸ S` are equivalent to pairs `(M_o, M_r)`,
compatibly with `M_o = M ∘ i_eᵒᵖ`. -/
theorem strictBimodule_equiv_pair (R S : Schema 𝒯) :
    ∃ e : (ObjectProperty.FullSubcategory (fun M : Bimodule R S => M.IsStrict)) ≌ StrictPair R S,
      Nonempty (e.functor ⋙ StrictPair.projMo ≅
        ObjectProperty.ι _ ⋙ Bimodule.forget R S ⋙
          (Functor.whiskeringLeft _ _ _).obj R.ιE.op) := by
  haveI := ofB_faithful (R := R) (S := S)
  haveI := ofB_full (R := R) (S := S)
  let G : (ObjectProperty.FullSubcategory (fun M : Bimodule R S => M.IsStrict)) ⥤
      StrictPair R S := ObjectProperty.ι _ ⋙ BimTriple.ofBimodule ⋙ pairOfTriple
  haveI : G.Faithful := inferInstance
  haveI : G.Full := inferInstance
  haveI : G.EssSurj := ⟨fun P => by
    let X := tripleOfPair P
    have hs : (BimTriple.toBimodule X).IsStrict := ⟨rfl, rfl⟩
    refine ⟨⟨BimTriple.toBimodule X, hs⟩, ⟨
      { hom := ⟨𝟙 _, ?_⟩
        inv := ⟨𝟙 _, ?_⟩
        hom_inv_id := StrictPair.Hom.ext (Category.id_comp _)
        inv_hom_id := StrictPair.Hom.ext (Category.id_comp _) }⟩⟩
    · ext e t o
      first
        | exact ((yHom (P.Mo.obj e) t).apply_symm_apply _).symm
        | exact (yHom (P.Mo.obj e) t).apply_symm_apply _
    · ext e t o
      first
        | exact ((yHom (P.Mo.obj e) t).apply_symm_apply _).symm
        | exact (yHom (P.Mo.obj e) t).apply_symm_apply _⟩
  haveI : G.IsEquivalence := ⟨‹_›, ‹_›, ‹_›⟩
  exact ⟨G.asEquivalence, ⟨Iso.refl _⟩⟩

end AlgDB
