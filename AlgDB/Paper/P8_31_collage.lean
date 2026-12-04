import AlgDB.Paper.P8_22
import AlgDB.Paper.S8_29

universe u

namespace AlgDB

open CategoryTheory Opposite Bimodule

namespace HData

variable {𝒯 : Type u} [SmallCategory 𝒯] {R S : Schema 𝒯} {M : Bimodule R S} {X : Schema 𝒯}
  {F : SchemaMapping R X} {G : SchemaMapping S X}

/-- The entity arrow of a 2-cell into the unit. -/
noncomputable def cellArrow (φ : DataCell F G M (𝟙 (of X))) (r : R.E) (s : S.E)
    (x : ((Mee M).obj (op r)).obj s) : F.E.obj r ⟶ G.E.obj s :=
  ((thetaE φ).app (op r)).app s x

/-- The type arrow of a 2-cell into the unit. -/
noncomputable def cellObs (φ : DataCell F G M (𝟙 (of X))) (r : R.E) (t : 𝒯)
    (y : ((Met M).obj (op r)).obj t) : (X.O.obj (op (F.E.obj r))).obj t :=
  ((thetaT φ).app (op r)).app t y

variable (φ : DataCell F G M (𝟙 (of X)))

theorem cellArrow_comp_left (r r' : R.E) (s : S.E) (f : r ⟶ r') (x : ((Mee M).obj (op r')).obj s) :
    cellArrow φ r s (((Mee M).map f.op).app s x) = F.E.map f ≫ cellArrow φ r' s x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((thetaE φ).naturality f.op) s) x

theorem cellArrow_comp_right (r : R.E) (s s' : S.E) (g : s ⟶ s') (x : ((Mee M).obj (op r)).obj s) :
    cellArrow φ r s' (((Mee M).obj (op r)).map g x) = cellArrow φ r s x ≫ G.E.map g :=
  (NatTrans.naturality_apply ((thetaE φ).app (op r)) g x).trans rfl

/-- The entity functor of `φbar`. -/
noncomputable def barE : MCol M ⥤ X.E where
  obj
    | .inl r => F.E.obj r
    | .inr s => G.E.obj s
  map {A B} f := match A, B, f with
    | .inl _, .inl _, f => F.E.map f
    | .inr _, .inr _, f => G.E.map f
    | .inl r, .inr s, x => cellArrow φ r s x
    | .inr _, .inl _, f => PEmpty.elim f
  map_id := by
    rintro (a | s)
    · exact F.E.map_id a
    · exact G.E.map_id s
  map_comp := by
    rintro (a | s) (b | t) (c | u) f g <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    · exact F.E.map_comp f g
    · exact cellArrow_comp_left φ a b u f g
    · exact cellArrow_comp_right φ a t u g f
    · exact G.E.map_comp f g


/-- The observation component at `inl r`. -/
noncomputable def barOl (r : R.E) : (Met M).obj (op r) ⟶ X.O.obj (op (F.E.obj r)) :=
  (thetaT φ).app (op r)

/-- Equation (45a) in its natural-transformation form. -/
theorem barO_cross (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s) :
    MoNat M r s x ≫ barOl φ r = G.O.app (op s) ≫ X.O.map (cellArrow φ r s x).op := by
  ext t o
  exact cell_45a φ r s t x o

/-- The observable cell of `φbar`. -/
noncomputable def barO : (colSchema M).O ⟶ (barE φ).op ⋙ X.O where
  app
    | op (.inl r) => barOl φ r
    | op (.inr s) => G.O.app (op s)
  naturality := by
    rintro ⟨A⟩ ⟨B⟩ f
    obtain ⟨f, rfl⟩ : ∃ f' : B ⟶ A, f = f'.op := ⟨f.unop, rfl⟩
    rcases A with a | s <;> rcases B with b | t <;> try exact PEmpty.elim f
    · exact (thetaT φ).naturality f.op
    · exact barO_cross φ b s f
    · exact G.O.naturality f.op


theorem Mr_unit (a : X.E) (t : 𝒯) (o : (X.O.obj (op a)).obj t) :
    ((Mr (unit X)).app (op a)).app t o = o := by
  change ((unit X).M.map (X.attr o).op).hom.app (Schema.Collage.ty t)
    ((aInv (unit X) t).hom.app (Schema.Collage.ty t) (𝟙 (Schema.Collage.ty t))) = o
  change ((X.O.obj (op a)).map (𝟙 t)) o = o
  simp


theorem Mr_bar (r : R.E) (t : 𝒯) (o : (R.O.obj (op r)).obj t) :
    ((thetaT φ).app (op r)).app t (((Mr M).app (op r)).app t o) = (F.O.app (op r)).app t o :=
  (cell_45b φ r t o).trans (Mr_unit _ t _)

/-- The schema mapping `φbar : Col(M) → X`. -/
noncomputable def bar : SchemaMapping (colSchema M) X := ⟨barE φ, barO φ⟩

theorem SchemaMapping_eq_of {A B : Schema 𝒯} (P Q : SchemaMapping A B) (hE : P.E = Q.E)
    (hO : HEq P.O Q.O) : P = Q := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  cases hE
  cases hO
  rfl

theorem bar_iR : (iR M).comp (bar φ) = F := by
  refine SchemaMapping_eq_of _ _ rfl (heq_of_eq ?_)
  ext r t o
  exact Mr_bar φ r.unop t o

theorem bar_iS : (iS M).comp (bar φ) = G := by
  refine SchemaMapping_eq_of _ _ rfl (heq_of_eq ?_)
  rfl


theorem eq_eqToHom_of_heq {C : Type*} [Category C] {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : HEq f f') : f' = eqToHom ha.symm ≫ f ≫ eqToHom hb := by
  subst ha hb
  simpa using (eq_of_heq h).symm

theorem O_of_eq {A B : Schema 𝒯} {P Q : SchemaMapping A B} (h : P = Q) : HEq P.O Q.O := by
  subst h
  rfl

theorem bar_unique (ψ : SchemaMapping (colSchema M) X)
    (h1 : (iR M).comp ψ = F) (h2 : (iS M).comp ψ = G)
    (h3 : ∀ (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s),
        HEq (((thetaE φ).app (op r)).app s x)
          (ψ.E.map (X := MCol.inl r) (Y := MCol.inr s) x))
    (h4 : ∀ (r : R.E) (t : 𝒯) (y : ((Met M).obj (op r)).obj t),
        HEq (((thetaT φ).app (op r)).app t y)
          ((ψ.O.app (op (MCol.inl r))).app t y)) : ψ = bar φ := by
  have hE : ψ.E = barE φ := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro A
      rcases A with r | s
      · exact Functor.congr_obj (congrArg SchemaMapping.E h1) r
      · exact Functor.congr_obj (congrArg SchemaMapping.E h2) s
    · intro A B f
      rcases A with a | s <;> rcases B with b | t
      · exact Functor.congr_hom (congrArg SchemaMapping.E h1) f
      · exact eq_eqToHom_of_heq (Functor.congr_obj (congrArg SchemaMapping.E h1) a).symm
          (Functor.congr_obj (congrArg SchemaMapping.E h2) t).symm (h3 a t f)
      · exact PEmpty.elim f
      · exact Functor.congr_hom (congrArg SchemaMapping.E h2) f
  obtain ⟨ψE, ψO⟩ := ψ
  change ψE = barE φ at hE
  subst hE
  refine SchemaMapping_eq_of _ _ rfl (heq_of_eq ?_)
  have h2' : ((iS M).comp (⟨barE φ, ψO⟩ : SchemaMapping (colSchema M) X)).O =
      (G.O : S.O ⟶ (iSE M ⋙ barE φ).op ⋙ X.O) := eq_of_heq (O_of_eq h2)
  refine NatTrans.ext (funext fun A => ?_)
  obtain ⟨A⟩ := A
  rcases A with r | s
  · ext t y
    exact (eq_of_heq (h4 r t y)).symm
  · exact NatTrans.congr_app h2' (op s)


theorem P8_31_collage_core :
    ∃! φbar : SchemaMapping (colSchema M) X,
      (iR M).comp φbar = F ∧ (iS M).comp φbar = G ∧
      (∀ (r : R.E) (s : S.E) (x : ((Mee M).obj (op r)).obj s),
        HEq (((thetaE φ).app (op r)).app s x)
          (φbar.E.map (X := MCol.inl r) (Y := MCol.inr s) x)) ∧
      (∀ (r : R.E) (t : 𝒯) (y : ((Met M).obj (op r)).obj t),
        HEq (((thetaT φ).app (op r)).app t y)
          ((φbar.O.app (op (MCol.inl r))).app t y)) :=
  ⟨bar φ, ⟨bar_iR φ, bar_iS φ, fun _ _ _ => HEq.rfl, fun _ _ _ => HEq.rfl⟩,
    fun ψ h => bar_unique φ ψ h.1 h.2.1 h.2.2.1 h.2.2.2⟩

end HData
end AlgDB
