import AlgDB.Double.Prof
import AlgDB.Double.Companions

/-!
# Example 2.12, R6 siblings: companions, conjoints and biclosedness of the profunctor equipment
-/

universe u

namespace AlgDB.Double.ProfDouble

open CategoryTheory Bicategory Opposite AlgDB.Paper AlgDB.Double

section R6

open CategoryTheory Bicategory PseudoDoubleCat

/-- The identity cell on a restriction is cartesian (as in `E2_12_isEquipment`). -/
theorem E2_12_cart {A B C D : Cat.{u, u}} (f : A ⟶ C) (g : B ⟶ D) (N : Prof.{u} C D) :
    IsCartesian (V := Cat.{u, u}) (H := ProfH.{u})
      (𝟙 ((restrictFun f g).obj N) : PCell f g ((restrictFun f g).obj N) N) := by
  intro A' B' f' g' K φ
  have key : ∀ ψ : PCell f' g' K ((restrictFun f g).obj N),
      pvcomp ψ (𝟙 ((restrictFun f g).obj N) : PCell f g ((restrictFun f g).obj N) N) = ψ := by
    intro ψ; simp [pvcomp]; exact Category.comp_id ψ
  exact ⟨φ, key φ, fun ψ hψ => (key ψ).symm.trans hψ⟩

/-- **R6(a), paper l.680-691**: the companion of `F` in ℙrof is `repFrom F = 𝒟(F, –)`. -/
theorem E2_12_companion {A B : Cat.{u, u}} (f : A ⟶ B) :
    ∃ c : Companion (V := Cat.{u, u}) (H := ProfH.{u}) f, c.hat = repFrom f.toFunctor := by
  have hp : IsCartesian (V := Cat.{u, u}) (H := ProfH.{u})
      (𝟙 ((restrictFun f (𝟙 B)).obj (homProf B)) : PCell f (𝟙 B) _ (homProf B)) :=
    E2_12_cart f (𝟙 B) (homProf B)
  obtain ⟨p₂, hp₂, _⟩ := hp (𝟙 A) f (𝟙 (ob A))
    (reframe (Category.id_comp f).symm (Category.comp_id f).symm (hU f))
  exact ⟨⟨_, _, p₂, hp₂, companion_horiz_of_cartesian hp hp₂⟩, rfl⟩

/-- **R6(a), paper l.680-691**: the conjoint of `F` in ℙrof is `repTo F = 𝒟(–, F)`. -/
theorem E2_12_conjoint {A B : Cat.{u, u}} (f : A ⟶ B) :
    ∃ c : Conjoint (V := Cat.{u, u}) (H := ProfH.{u}) f, c.check = repTo f.toFunctor := by
  have hp : IsCartesian (V := Cat.{u, u}) (H := ProfH.{u})
      (𝟙 ((restrictFun (𝟙 B) f).obj (homProf B)) : PCell (𝟙 B) f _ (homProf B)) :=
    E2_12_cart (𝟙 B) f (homProf B)
  obtain ⟨q₁, hq₁, _⟩ := hp f (𝟙 A) (𝟙 (ob A))
    (reframe (Category.comp_id f).symm (Category.id_comp f).symm (hU f))
  exact ⟨⟨_, q₁, _, hq₁, conjoint_horiz_of_cartesian hp hq₁⟩, rfl⟩

/-! ### Biclosedness: right adjoints to `M ⊙ –` and `– ⊙ M` -/

section Biclosed

variable {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]

/-- The right adjoint of `M ⊙ –` on objects: `(M ▷ P)(b, c) = ∫_a Set(M(a, b), P(a, c))`. -/
def E2_12_Rl (M : Prof.{u} A B) (P : Prof.{u} A C) : Prof.{u} B C :=
  M.flip.op ⋙ (P.flip ⋙ yoneda).flip

/-- The element of `E2_12_Rl M P` at `(b, c)` determined by `φ` and `n ∈ N(b, c)`. -/
def E2_12_elL (M : Prof.{u} A B) (N : Prof.{u} B C) (P : Prof.{u} A C)
    (φ : tensor M N ⟶ P) (b : B) (c : C) (n : (N.obj (op b)).obj c) :
    M.flip.obj b ⟶ P.flip.obj c where
  app a := ↾(fun m => (φ.app a).app c (tmk M N a.unop c b m n))
  naturality := by
    intro a a' f
    ext m
    have h1 := tmk_mapL M N f.unop c b m n
    have h2 := ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t c) (φ.naturality f))
      (tmk M N a.unop c b m n)
    simp only [types_comp_apply, NatTrans.comp_app] at h2 ⊢
    show (φ.app a').app c (tmk M N a'.unop c b ((M.map f).app b m) n) =
      (P.map f).app c ((φ.app a).app c (tmk M N a.unop c b m n))
    exact (congrArg (fun x => (φ.app a').app c x) h1.symm).trans h2


def E2_12_toL (M : Prof.{u} A B) (N : Prof.{u} B C) (P : Prof.{u} A C)
    (φ : tensor M N ⟶ P) : N ⟶ E2_12_Rl M P where
  app b :=
    { app := fun c => ↾(fun n => E2_12_elL M N P φ b.unop c n)
      naturality := by
        intro c c' k
        ext n
        apply NatTrans.ext
        funext a
        ext m
        have h1 := tmk_mapR M N a.unop k b.unop m n
        have h2 := ConcreteCategory.congr_hom (φ.app a |>.naturality k) (tmk M N a.unop c b.unop m n)
        simp only [types_comp_apply] at h2
        show (φ.app a).app c' (tmk M N a.unop c' b.unop m ((N.obj b).map k n)) =
          (P.obj a).map k ((φ.app a).app c (tmk M N a.unop c b.unop m n))
        exact (congrArg (fun x => (φ.app a).app c' x) h1.symm).trans h2 }
  naturality := by
    intro b b' g
    ext c n
    apply NatTrans.ext
    funext a
    ext m
    show (φ.app a).app c (tmk M N a.unop c b'.unop m ((N.map g).app c n)) =
      (φ.app a).app c (tmk M N a.unop c b.unop ((M.obj a).map g.unop m) n)
    exact congrArg (fun x => (φ.app a).app c x) (tmk_dinat M N a.unop c g.unop m n).symm


def E2_12_fromL (M : Prof.{u} A B) (N : Prof.{u} B C) (P : Prof.{u} A C)
    (ψ : N ⟶ E2_12_Rl M P) : tensor M N ⟶ P :=
  tdesc (fun a c b m n => ((ψ.app (op b)).app c n).app (op a) m)
    (by
      intro c e d d' g m n
      have h := ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t e) (ψ.naturality g.op)) n
      have h' := congrArg (fun η => η.app (op c) m) h
      exact h'.symm)
    (by
      intro c c' f e d m n
      have h := ((ψ.app (op d)).app e n).naturality f.op
      have h' := ConcreteCategory.congr_hom h m
      exact h')
    (by
      intro c e e' k d m n
      have h := ConcreteCategory.congr_hom ((ψ.app (op d)).naturality k) n
      have h' := congrArg (fun η => η.app (op c) m) h
      exact h')


def E2_12_equivL (M : Prof.{u} A B) (N : Prof.{u} B C) (P : Prof.{u} A C) :
    (tensor M N ⟶ P) ≃ (N ⟶ E2_12_Rl M P) where
  toFun := E2_12_toL M N P
  invFun := E2_12_fromL M N P
  left_inv φ := by
    apply tensor_hom_ext
    intro c e d m n
    exact tdesc_tmk (P := P) _ _ _ _ c e d m n
  right_inv ψ := by
    ext b c n
    apply NatTrans.ext
    funext a
    ext m
    rfl


theorem E2_12_toL_wl (M : Prof.{u} A B) {N' N : Prof.{u} B C} (P : Prof.{u} A C) (f : N' ⟶ N)
    (g : tensor M N ⟶ P) : E2_12_toL M N' P (wl M f ≫ g) = f ≫ E2_12_toL M N P g := by
  ext b c n
  apply NatTrans.ext
  funext a
  ext m
  exact congrArg (fun x => (g.app a).app c x) (wl_tmk M f a.unop c b.unop m n)


/-! #### The right-hand version: `– ⊙ M` -/

/-- The right adjoint of `– ⊙ M` on objects: `(P ◁ M)(a, b) = ∫_c Set(M(b, c), P(a, c))`. -/
def E2_12_Rr (M : Prof.{u} B C) (P : Prof.{u} A C) : Prof.{u} A B :=
  P ⋙ yoneda ⋙ (Functor.whiskeringLeft B (C ⥤ Type u)ᵒᵖ (Type u)).obj M.rightOp

def E2_12_elR (N : Prof.{u} A B) (M : Prof.{u} B C) (P : Prof.{u} A C)
    (φ : tensor N M ⟶ P) (a : A) (b : B) (n : (N.obj (op a)).obj b) :
    M.obj (op b) ⟶ P.obj (op a) where
  app c := ↾(fun m => (φ.app (op a)).app c (tmk N M a c b n m))
  naturality := by
    intro c c' k
    ext m
    have h1 := tmk_mapR N M a k b n m
    have h2 := ConcreteCategory.congr_hom ((φ.app (op a)).naturality k) (tmk N M a c b n m)
    simp only [types_comp_apply] at h2
    show (φ.app (op a)).app c' (tmk N M a c' b n ((M.obj (op b)).map k m)) =
      (P.obj (op a)).map k ((φ.app (op a)).app c (tmk N M a c b n m))
    exact (congrArg (fun x => (φ.app (op a)).app c' x) h1.symm).trans h2

def E2_12_toR (N : Prof.{u} A B) (M : Prof.{u} B C) (P : Prof.{u} A C)
    (φ : tensor N M ⟶ P) : N ⟶ E2_12_Rr M P where
  app a :=
    { app := fun b => ↾(fun n => E2_12_elR N M P φ a.unop b n)
      naturality := by
        intro b b' g
        ext n
        apply NatTrans.ext
        funext c
        ext m
        have h1 := tmk_dinat N M a.unop c g n m
        show (φ.app a).app c (tmk N M a.unop c b' ((N.obj a).map g n) m) =
          (φ.app a).app c (tmk N M a.unop c b n ((M.map g.op).app c m))
        exact congrArg (fun x => (φ.app a).app c x) h1 }
  naturality := by
    intro a a' f
    ext b n
    apply NatTrans.ext
    funext c
    ext m
    have h1 := tmk_mapL N M f.unop c b n m
    have h2 := ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t c) (φ.naturality f))
      (tmk N M a.unop c b n m)
    simp only [types_comp_apply, NatTrans.comp_app] at h2
    show (φ.app a').app c (tmk N M a'.unop c b ((N.map f).app b n) m) =
      (P.map f).app c ((φ.app a).app c (tmk N M a.unop c b n m))
    exact (congrArg (fun x => (φ.app a').app c x) h1.symm).trans h2


def E2_12_fromR (N : Prof.{u} A B) (M : Prof.{u} B C) (P : Prof.{u} A C)
    (ψ : N ⟶ E2_12_Rr M P) : tensor N M ⟶ P :=
  tdesc (fun a c b n m => ((ψ.app (op a)).app b n).app c m)
    (by
      intro c e d d' g n m
      have h := ConcreteCategory.congr_hom ((ψ.app (op c)).naturality g) n
      have h' := congrArg (fun η => η.app e m) h
      exact h')
    (by
      intro c c' f e d n m
      have h := ConcreteCategory.congr_hom
        (congrArg (fun t => NatTrans.app t d) (ψ.naturality f.op)) n
      have h' := congrArg (fun η => η.app e m) h
      exact h')
    (by
      intro c e e' k d n m
      exact ConcreteCategory.congr_hom (((ψ.app (op c)).app d n).naturality k) m)

def E2_12_equivR (N : Prof.{u} A B) (M : Prof.{u} B C) (P : Prof.{u} A C) :
    (tensor N M ⟶ P) ≃ (N ⟶ E2_12_Rr M P) where
  toFun := E2_12_toR N M P
  invFun := E2_12_fromR N M P
  left_inv φ := by
    apply tensor_hom_ext
    intro c e d m n
    exact tdesc_tmk (P := P) _ _ _ _ c e d m n
  right_inv ψ := by
    apply NatTrans.ext
    funext a
    apply NatTrans.ext
    funext b
    ext n
    apply NatTrans.ext
    funext c
    ext m
    rfl

theorem E2_12_toR_wr {N' N : Prof.{u} A B} (M : Prof.{u} B C) (P : Prof.{u} A C) (f : N' ⟶ N)
    (g : tensor N M ⟶ P) : E2_12_toR N' M P (wr f M ≫ g) = f ≫ E2_12_toR N M P g := by
  apply NatTrans.ext
  funext a
  apply NatTrans.ext
  funext b
  ext n
  apply NatTrans.ext
  funext c
  ext m
  exact congrArg (fun x => (g.app a).app c x) (wr_tmk f M a.unop c b n m)

end Biclosed

/-- **R6(b), paper l.655-675**: biclosedness of the horizontal bicategory, left: for every
profunctor `M : A ⇸ B` the functor `M ⊙ – : (B ⇸ C) ⥤ (A ⇸ C)` has a right adjoint
(Kan lift along `M`, the paper's `M ▷ –`). -/
theorem E2_12_biclosed_left (A B C : ProfH.{u}) (M : A ⟶ B) :
    ∃ R : (A ⟶ C) ⥤ (B ⟶ C), Nonempty (Bicategory.precomp C M ⊣ R) := by
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivRight (F := Bicategory.precomp C M)
    (G_obj := fun P : A ⟶ C => (E2_12_Rl M P : B ⟶ C)) (fun N P => E2_12_equivL M N P) ?_⟩⟩
  intro N' N P f g
  exact E2_12_toL_wl M P f g

/-- **R6(b), paper l.655-675**: biclosedness, right: for every `M : B ⇸ C` the functor
`– ⊙ M : (A ⇸ B) ⥤ (A ⇸ C)` has a right adjoint (Kan extension along `M`). -/
theorem E2_12_biclosed_right (A B C : ProfH.{u}) (M : B ⟶ C) :
    ∃ R : (A ⟶ C) ⥤ (A ⟶ B), Nonempty (Bicategory.postcomp A M ⊣ R) := by
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivRight (F := Bicategory.postcomp A M)
    (G_obj := fun P : A ⟶ C => (E2_12_Rr M P : A ⟶ B)) (fun N P => E2_12_equivR N M P) ?_⟩⟩
  intro N' N P f g
  exact E2_12_toR_wr M P f g

end R6

end AlgDB.Double.ProfDouble
