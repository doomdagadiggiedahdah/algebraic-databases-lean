import AlgDB.Paper.D3_1s
import AlgDB.Syntax.Signature

/-!
# E4.5: the underlying signature `Σ_𝒯` and the functor `U : ATh → ASig`

Paper `ref/paper.txt` line 1938 (Example 4.5), summary: a theory 𝒯 has an underlying signature
Σ_𝒯 with the same base sorts, whose symbols `f : (s₁, …, sₙ) → s′` are the morphisms
`f ∈ 𝒯(s₁ × ⋯ × sₙ, s′)`; this is functorial, giving `U : ATh → ASig`.

Formalisation: in a strict theory (D3.1s) `s₁ × ⋯ × sₙ` is the list `[s₁, …, sₙ]`, so a symbol is
a triple `⟨l, s, g : l ⟶ [s]⟩`. A morphism `F` of `ATh` preserves products only up to iso, so
`U F` sends `g` to `F g` conjugated by the canonical iso `F(l) ≅ l.map F_S` built from
`prodComparisonIso`/`preservesTerminalIso`. The functor laws are the content of the item.
-/

universe u

namespace AlgDB

open CategoryTheory MonoidalCategory Limits CartesianMonoidalCategory Syntax

namespace ATheory

/-- The underlying signature `Σ_𝒯` (paper Example 4.5). -/
def underlyingSig (𝒯 : ATheory.{u}) : Signature.{u} where
  Srt := 𝒯.Srt
  Sym := Σ (l : List 𝒯.Srt) (s : 𝒯.Srt), (l ⟶ [s])
  dom f := f.1
  cod f := f.2.1

variable {𝒯 𝒯' : ATheory.{u}}

/-- The action of a theory morphism on base sorts. -/
noncomputable def Hom.onSrt (f : ATheory.Hom 𝒯 𝒯') (s : 𝒯.Srt) : 𝒯'.Srt :=
  Classical.choose (f.base s)

theorem Hom.obj_singleton (f : ATheory.Hom 𝒯 𝒯') (s : 𝒯.Srt) :
    f.F.obj [s] = [f.onSrt s] :=
  Classical.choose_spec (f.base s)

/-- The canonical iso `F(s₁ ⋯ sₙ) ≅ (F s₁ ⋯ F sₙ)`. -/
noncomputable def Hom.objIso (f : ATheory.Hom 𝒯 𝒯') :
    ∀ l : List 𝒯.Srt, f.F.obj l ≅ l.map f.onSrt
  | [] =>
    have := f.preserves
    eqToIso (congrArg f.F.obj 𝒯.unit_eq.symm) ≪≫ preservesTerminalIso f.F ≪≫
      eqToIso 𝒯'.unit_eq
  | s :: l =>
    have := f.preserves
    eqToIso (congrArg f.F.obj (𝒯.tensor_eq [s] l).symm) ≪≫ prodComparisonIso f.F [s] l ≪≫
      tensorIso (eqToIso (f.obj_singleton s)) (f.objIso l) ≪≫
      eqToIso (𝒯'.tensor_eq [f.onSrt s] (l.map f.onSrt))


theorem Hom.onSrt_id (𝒯 : ATheory.{u}) (s : 𝒯.Srt) : Hom.onSrt (𝟙 𝒯) s = s := by
  have h := Hom.obj_singleton (𝟙 𝒯) s
  change [s] = _ at h
  simpa using h.symm

theorem Hom.onSrt_comp {𝒯 𝒯' 𝒯'' : ATheory.{u}} (f : 𝒯 ⟶ 𝒯') (g : 𝒯' ⟶ 𝒯'') (s : 𝒯.Srt) :
    Hom.onSrt (f ≫ g) s = Hom.onSrt g (Hom.onSrt f s) := by
  have h := Hom.obj_singleton (f ≫ g) s
  change g.F.obj (f.F.obj [s]) = _ at h
  rw [Hom.obj_singleton, Hom.obj_singleton] at h
  simpa using h.symm

theorem nil_ext {X : List 𝒯.Srt} (a b : X ⟶ ([] : List 𝒯.Srt)) : a = b := by
  have h : ∀ c : X ⟶ ([] : List 𝒯.Srt),
      c = (c ≫ eqToHom 𝒯.unit_eq.symm) ≫ eqToHom 𝒯.unit_eq := by intro c; simp
  rw [h a, h b, toUnit_unique (a ≫ _) (b ≫ _)]

theorem cons_ext {X : List 𝒯.Srt} {s : 𝒯.Srt} {l : List 𝒯.Srt} (a b : X ⟶ s :: l)
    (h1 : a ≫ eqToHom (𝒯.tensor_eq [s] l).symm ≫ fst _ _ =
      b ≫ eqToHom (𝒯.tensor_eq [s] l).symm ≫ fst _ _)
    (h2 : a ≫ eqToHom (𝒯.tensor_eq [s] l).symm ≫ snd _ _ =
      b ≫ eqToHom (𝒯.tensor_eq [s] l).symm ≫ snd _ _) : a = b := by
  have h : ∀ c : X ⟶ s :: l,
      c = (c ≫ eqToHom (𝒯.tensor_eq [s] l).symm) ≫ eqToHom (𝒯.tensor_eq [s] l) := by
    intro c; simp
  rw [h a, h b]
  congr 1
  exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h1) (by simpa using h2)

theorem eq_comp_eqToHom_iff' {X Y Z : List 𝒯.Srt} (a : X ⟶ Z) (b : X ⟶ Y) (p : Y = Z) :
    a = b ≫ eqToHom p ↔ a ≫ eqToHom p.symm = b := by
  subst p; simp

theorem eqToHom_fst {x x' : 𝒯.Srt} {L L' : List 𝒯.Srt} (hx : x = x') (hL : L = L')
    (h : [x] ⊗ L = [x'] ⊗ L') :
    eqToHom h ≫ fst [x'] L' = fst [x] L ≫ eqToHom (congrArg (fun y => [y]) hx) := by
  subst hx; subst hL; simp

theorem eqToHom_fst' {X : List 𝒯.Srt} {x x' : 𝒯.Srt} {L L' : List 𝒯.Srt} (hX : X = [x] ⊗ L)
    (hx : x = x') (hL : L = L') (h : X = [x'] ⊗ L') :
    eqToHom h ≫ fst [x'] L' = eqToHom hX ≫ fst [x] L ≫ eqToHom (congrArg (fun y => [y]) hx) := by
  subst hX; subst hx; subst hL; simp

theorem eqToHom_snd' {X : List 𝒯.Srt} {x x' : 𝒯.Srt} {L L' : List 𝒯.Srt} (hX : X = [x] ⊗ L)
    (hx : x = x') (hL : L = L') (h : X = [x'] ⊗ L') :
    eqToHom h ≫ snd [x'] L' = eqToHom hX ≫ snd [x] L ≫ eqToHom hL := by
  subst hX; subst hx; subst hL; simp

theorem eqToHom_snd {x x' : 𝒯.Srt} {L L' : List 𝒯.Srt} (hx : x = x') (hL : L = L')
    (h : [x] ⊗ L = [x'] ⊗ L') :
    eqToHom h ≫ snd [x'] L' = snd [x] L ≫ eqToHom hL := by
  subst hx; subst hL; simp

theorem Hom.objIso_comp {𝒯 𝒯' 𝒯'' : ATheory.{u}} (f : 𝒯 ⟶ 𝒯') (g : 𝒯' ⟶ 𝒯'') :
    ∀ l : List 𝒯.Srt, (Hom.objIso (f ≫ g) l).hom =
      g.F.map (Hom.objIso f l).hom ≫ (Hom.objIso g (l.map (Hom.onSrt f))).hom ≫
        eqToHom (by simp [List.map_map, Function.comp_def, Hom.onSrt_comp])
  | [] => nil_ext _ _
  | s :: l => by
    have ih := Hom.objIso_comp f g l
    have hfst : ∀ {A A' B B' : List 𝒯'.Srt} (a : A ⟶ A') (b : B ⟶ B') {Z} (k : g.F.obj A' ⟶ Z),
        g.F.map (a ⊗ₘ b) ≫ g.F.map (fst A' B') ≫ k = g.F.map (fst A B) ≫ g.F.map a ≫ k := by
      intros; rw [← Functor.map_comp_assoc, tensorHom_fst, Functor.map_comp_assoc]
    have hsnd : ∀ {A A' B B' : List 𝒯'.Srt} (a : A ⟶ A') (b : B ⟶ B') {Z} (k : g.F.obj B' ⟶ Z),
        g.F.map (a ⊗ₘ b) ≫ g.F.map (snd A' B') ≫ k = g.F.map (snd A B) ≫ g.F.map b ≫ k := by
      intros; rw [← Functor.map_comp_assoc, tensorHom_snd, Functor.map_comp_assoc]
    have hpf : ∀ {Z} (k : g.F.obj (f.F.obj [s]) ⟶ Z), g.F.map (CartesianMonoidalCategory.prodComparison f.F [s] l) ≫
        g.F.map (fst _ _) ≫ k = g.F.map (f.F.map (fst [s] l)) ≫ k := by
      intros; rw [← Functor.map_comp_assoc, CartesianMonoidalCategory.prodComparison_fst]
    have hps : ∀ {Z} (k : g.F.obj (f.F.obj l) ⟶ Z), g.F.map (CartesianMonoidalCategory.prodComparison f.F [s] l) ≫
        g.F.map (snd _ _) ≫ k = g.F.map (f.F.map (snd [s] l)) ≫ k := by
      intros; rw [← Functor.map_comp_assoc, CartesianMonoidalCategory.prodComparison_snd]
    rw [← Category.assoc, eq_comp_eqToHom_iff']
    rw [show Hom.objIso g ((s :: l).map (Hom.onSrt f)) =
      Hom.objIso g (Hom.onSrt f s :: l.map (Hom.onSrt f)) from rfl]
    apply cons_ext
    · simp only [Hom.objIso, Iso.trans_hom, eqToIso.hom, tensorIso_hom, prodComparisonIso_hom,
        Category.assoc, List.map_cons, Functor.map_comp, eqToHom_map, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.prodComparison_fst_assoc,
        hfst, hpf, eqToHom_map]
      rw [eqToHom_fst (Hom.onSrt_comp f g s) (by simp [List.map_map, Function.comp_def, Hom.onSrt_comp]),
        CartesianMonoidalCategory.tensorHom_fst_assoc, CartesianMonoidalCategory.prodComparison_fst_assoc]
      simp only [eqToHom_trans, eqToHom_trans_assoc]
      rfl
    · simp only [Hom.objIso, Iso.trans_hom, eqToIso.hom, tensorIso_hom, prodComparisonIso_hom,
        Category.assoc, List.map_cons, Functor.map_comp, eqToHom_map, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.prodComparison_snd_assoc,
        hsnd, hps]
      rw [eqToHom_snd (Hom.onSrt_comp f g s) (by simp [List.map_map, Function.comp_def, Hom.onSrt_comp]),
        CartesianMonoidalCategory.tensorHom_snd_assoc, CartesianMonoidalCategory.prodComparison_snd_assoc, ih]
      simp only [eqToHom_trans, eqToHom_trans_assoc, Category.assoc, eqToHom_refl, Category.comp_id]
      rfl

theorem Hom.objIso_id (𝒯 : ATheory.{u}) : ∀ l : List 𝒯.Srt,
    (Hom.objIso (𝟙 𝒯) l).hom = eqToHom (by
      rw [show Hom.onSrt (𝟙 𝒯) = id from funext (Hom.onSrt_id 𝒯), List.map_id]; rfl)
  | [] => nil_ext _ _
  | s :: l => by
    have ih := Hom.objIso_id 𝒯 l
    apply cons_ext
    · simp only [Hom.objIso, Iso.trans_hom, eqToIso.hom, tensorIso_hom, prodComparisonIso_hom,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp,
        tensorHom_fst_assoc, CartesianMonoidalCategory.prodComparison_fst_assoc]
      rw [CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.prodComparison_fst_assoc,
        eqToHom_fst' (x := s) (L := l) (𝒯.tensor_eq [s] l).symm (Hom.onSrt_id 𝒯 s).symm
        (by rw [show Hom.onSrt (𝟙 𝒯) = id from funext (Hom.onSrt_id 𝒯), List.map_id])]
      rfl
    · simp only [Hom.objIso, Iso.trans_hom, eqToIso.hom, tensorIso_hom, prodComparisonIso_hom,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp,
        tensorHom_snd_assoc, CartesianMonoidalCategory.prodComparison_snd_assoc, ih]
      rw [CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.prodComparison_snd_assoc,
        eqToHom_snd' (x := s) (L := l) (𝒯.tensor_eq [s] l).symm (Hom.onSrt_id 𝒯 s).symm
        (by rw [show Hom.onSrt (𝟙 𝒯) = id from funext (Hom.onSrt_id 𝒯), List.map_id])]
      rfl

/-- `U F : Σ_𝒯 → Σ_𝒯'`. -/
noncomputable def mapSig (f : ATheory.Hom 𝒯 𝒯') : underlyingSig 𝒯 ⟶ underlyingSig 𝒯' where
  onSrt := f.onSrt
  onSym g := ⟨g.1.map f.onSrt, f.onSrt g.2.1,
    (f.objIso g.1).inv ≫ f.F.map g.2.2 ≫ eqToHom (f.obj_singleton g.2.1)⟩
  map_dom _ := rfl
  map_cod _ := rfl

theorem sigHom_ext {S T : Signature.{u}} (F G : S ⟶ T) (h1 : F.onSrt = G.onSrt)
    (h2 : F.onSym = G.onSym) : F = G := by
  cases F; cases G; cases h1; cases h2; rfl

theorem sym_ext {l1 l2 : List 𝒯.Srt} {s1 s2 : 𝒯.Srt} (a : l1 ⟶ [s1]) (b : l2 ⟶ [s2])
    (h1 : l1 = l2) (h2 : s1 = s2)
    (h : a ≫ eqToHom (congrArg (fun y => [y]) h2) = eqToHom h1 ≫ b) :
    (⟨l1, s1, a⟩ : (underlyingSig 𝒯).Sym) = ⟨l2, s2, b⟩ := by
  subst h1; subst h2; simp at h; subst h; rfl

theorem Hom.objIso_id_inv (𝒯 : ATheory.{u}) (l : List 𝒯.Srt) :
    (Hom.objIso (𝟙 𝒯) l).inv = eqToHom (by
      rw [show Hom.onSrt (𝟙 𝒯) = id from funext (Hom.onSrt_id 𝒯), List.map_id]; rfl) :=
  Iso.inv_ext (by rw [Hom.objIso_id]; simp)

theorem Hom.objIso_comp_inv {𝒯 𝒯' 𝒯'' : ATheory.{u}} (f : 𝒯 ⟶ 𝒯') (g : 𝒯' ⟶ 𝒯'')
    (l : List 𝒯.Srt) : (Hom.objIso (f ≫ g) l).inv =
      eqToHom (by simp [List.map_map, Function.comp_def, Hom.onSrt_comp]) ≫
        (Hom.objIso g (l.map (Hom.onSrt f))).inv ≫ g.F.map (Hom.objIso f l).inv :=
  Iso.inv_ext (by
    rw [Hom.objIso_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp, Iso.hom_inv_id]; exact g.F.map_id _)

/-- **E4.5 (identity law).** -/
theorem mapSig_id (𝒯 : ATheory.{u}) : mapSig (𝟙 𝒯) = 𝟙 (underlyingSig 𝒯) := by
  apply sigHom_ext
  · funext s; exact Hom.onSrt_id 𝒯 s
  · funext ⟨l, s, a⟩
    apply sym_ext _ _ (by
      rw [show Hom.onSrt (𝟙 𝒯) = id from funext (Hom.onSrt_id 𝒯), List.map_id])
      (Hom.onSrt_id 𝒯 s)
    rw [Hom.objIso_id_inv]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl

/-- **E4.5 (composition law).** -/
theorem mapSig_comp {𝒯 𝒯' 𝒯'' : ATheory.{u}} (f : 𝒯 ⟶ 𝒯') (g : 𝒯' ⟶ 𝒯'') :
    mapSig (f ≫ g) = mapSig f ≫ mapSig g := by
  apply sigHom_ext
  · funext s; exact Hom.onSrt_comp f g s
  · funext ⟨l, s, a⟩
    apply sym_ext _ _ (by simp [mapSig, List.map_map, Function.comp_def, Hom.onSrt_comp])
      (Hom.onSrt_comp f g s)
    rw [Hom.objIso_comp_inv]
    dsimp only [mapSig]
    simp only [Category.assoc, Functor.map_comp, eqToHom_map, eqToHom_trans]
    erw [eqToHom_trans]
    rfl

/-- **E4.5.** The underlying-signature functor `U : ATh → ASig`. -/
noncomputable def U : ATheory.{u} ⥤ Signature.{u} where
  obj := underlyingSig
  map := mapSig
  map_id := mapSig_id
  map_comp := mapSig_comp

end ATheory

end AlgDB
