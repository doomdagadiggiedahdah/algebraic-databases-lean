import AlgDB.Paper.R5_3b

/-!
# R5.3b (paper-faithful additions): the two pullbacks of S̃ → 2

Paper `ref/paper.txt` line 2477 (Remark 5.3): the map S̃ → 2 of (13) has two pullbacks, named the
entity side and the type side of the collage
(`S_e → S̃ ← Type` are the pullbacks of `S̃ → 2` along `0, 1 : 1 → 2`).
The locked file shows `ιE`, `ιT` land over 0 and 1 and are fully faithful, but not that they ARE the
pullbacks. Here: the universal property of the strict pullback, in `Cat`.
-/

universe u

namespace AlgDB

open CategoryTheory

variable {𝒯 : Type u} [SmallCategory 𝒯]

namespace Schema

variable (S : Schema 𝒯)

/-- Entity part of an object of the collage lying over 0. -/
def entOf : (Y : S.Collage) → S.collageToTwo.obj Y = 0 → S.E
  | .ent c, _ => c
  | .ty _, h => absurd h (fun h' => absurd (show (1 : Fin 2) = 0 from h') (by decide))

theorem entOf_spec : ∀ (Y : S.Collage) (h : S.collageToTwo.obj Y = 0), Y = .ent (S.entOf Y h)
  | .ent _, _ => rfl
  | .ty _, h => absurd h (fun h' => absurd (show (1 : Fin 2) = 0 from h') (by decide))

/-- Type part of an object of the collage lying over 1. -/
def tyOf : (Y : S.Collage) → S.collageToTwo.obj Y = 1 → 𝒯
  | .ty t, _ => t
  | .ent _, h => absurd h (fun h' => absurd (show (0 : Fin 2) = 1 from h') (by decide))

theorem tyOf_spec : ∀ (Y : S.Collage) (h : S.collageToTwo.obj Y = 1), Y = .ty (S.tyOf Y h)
  | .ty _, _ => rfl
  | .ent _, h => absurd h (fun h' => absurd (show (0 : Fin 2) = 1 from h') (by decide))


/-- Transport of a collage hom between objects equal to `ent`s. -/
def toEnt {Y Y' : S.Collage} {a b : S.E} (hY : Y = .ent a) (hY' : Y' = .ent b)
    (f : Y ⟶ Y') : a ⟶ b := by
  subst hY hY'; exact f

theorem toEnt_id {Y : S.Collage} {a : S.E} (hY : Y = .ent a) :
    S.toEnt hY hY (𝟙 Y) = 𝟙 a := by
  subst hY; rfl

theorem toEnt_comp {Y Y' Y'' : S.Collage} {a b c : S.E} (hY : Y = .ent a)
    (hY' : Y' = .ent b) (hY'' : Y'' = .ent c) (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    S.toEnt hY hY'' (f ≫ g) = S.toEnt hY hY' f ≫ S.toEnt hY' hY'' g := by
  subst hY hY' hY''; rfl

theorem map_toEnt {Y Y' : S.Collage} {a b : S.E} (hY : Y = .ent a) (hY' : Y' = .ent b)
    (f : Y ⟶ Y') : S.ιE.map (S.toEnt hY hY' f) = eqToHom hY.symm ≫ f ≫ eqToHom hY' := by
  subst hY hY'; simp; rfl

theorem ιE_map_injective_paper {A B : S.E} (f g : A ⟶ B) (h : S.ιE.map f = S.ιE.map g) : f = g := h

theorem ιE_ext (X : Type u) [SmallCategory X] (G₁ G₂ : X ⥤ S.E)
    (h : G₁ ⋙ S.ιE = G₂ ⋙ S.ιE) : G₁ = G₂ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
  · have := Functor.congr_obj h x
    exact Collage.ent.inj this
  · apply S.ιE_map_injective_paper
    have := Functor.congr_hom h f
    simpa [eqToHom_map] using this

/-- Pullback property over `0`. -/
theorem ιE_pullback_paper (X : Type u) [SmallCategory X] (F : X ⥤ S.Collage)
    (h : F ⋙ S.collageToTwo = (Functor.const X).obj 0) :
    ∃! G : X ⥤ S.E, G ⋙ S.ιE = F := by
  have hobj : ∀ x, S.collageToTwo.obj (F.obj x) = 0 := fun x => Functor.congr_obj h x
  let G : X ⥤ S.E :=
    { obj := fun x => S.entOf (F.obj x) (hobj x)
      map := fun {x y} f => S.toEnt (S.entOf_spec _ (hobj x)) (S.entOf_spec _ (hobj y)) (F.map f)
      map_id := fun x => by rw [F.map_id, S.toEnt_id]
      map_comp := fun f g => by rw [F.map_comp, S.toEnt_comp _ (S.entOf_spec _ (hobj _))] }
  have hG : G ⋙ S.ιE = F := by
    refine CategoryTheory.Functor.ext (fun x => (S.entOf_spec _ (hobj x)).symm) (fun x y f => ?_)
    show S.ιE.map (S.toEnt (S.entOf_spec _ (hobj x)) (S.entOf_spec _ (hobj y)) (F.map f)) = _
    rw [S.map_toEnt]; simp; rfl
  exact ⟨G, hG, fun G' hG' => S.ιE_ext X G' G (hG'.trans hG.symm)⟩

/-- Transport of a collage hom between objects equal to `ty`s. -/
def toTy {Y Y' : S.Collage} {a b : 𝒯} (hY : Y = .ty a) (hY' : Y' = .ty b)
    (f : Y ⟶ Y') : a ⟶ b := by
  subst hY hY'; exact f

theorem toTy_id {Y : S.Collage} {a : 𝒯} (hY : Y = .ty a) :
    S.toTy hY hY (𝟙 Y) = 𝟙 a := by
  subst hY; rfl

theorem toTy_comp {Y Y' Y'' : S.Collage} {a b c : 𝒯} (hY : Y = .ty a)
    (hY' : Y' = .ty b) (hY'' : Y'' = .ty c) (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    S.toTy hY hY'' (f ≫ g) = S.toTy hY hY' f ≫ S.toTy hY' hY'' g := by
  subst hY hY' hY''; rfl

theorem map_toTy {Y Y' : S.Collage} {a b : 𝒯} (hY : Y = .ty a) (hY' : Y' = .ty b)
    (f : Y ⟶ Y') : S.ιT.map (S.toTy hY hY' f) = eqToHom hY.symm ≫ f ≫ eqToHom hY' := by
  subst hY hY'; simp; rfl

theorem ιT_map_injective {A B : 𝒯} (f g : A ⟶ B) (h : S.ιT.map f = S.ιT.map g) : f = g := h

theorem ιT_ext (X : Type u) [SmallCategory X] (G₁ G₂ : X ⥤ 𝒯)
    (h : G₁ ⋙ S.ιT = G₂ ⋙ S.ιT) : G₁ = G₂ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
  · have := Functor.congr_obj h x
    exact Collage.ty.inj this
  · apply S.ιT_map_injective
    have := Functor.congr_hom h f
    simpa [eqToHom_map] using this

/-- Pullback property over `1`. -/
theorem ιT_pullback_paper (X : Type u) [SmallCategory X] (F : X ⥤ S.Collage)
    (h : F ⋙ S.collageToTwo = (Functor.const X).obj 1) :
    ∃! G : X ⥤ 𝒯, G ⋙ S.ιT = F := by
  have hobj : ∀ x, S.collageToTwo.obj (F.obj x) = 1 := fun x => Functor.congr_obj h x
  let G : X ⥤ 𝒯 :=
    { obj := fun x => S.tyOf (F.obj x) (hobj x)
      map := fun {x y} f => S.toTy (S.tyOf_spec _ (hobj x)) (S.tyOf_spec _ (hobj y)) (F.map f)
      map_id := fun x => by rw [F.map_id, S.toTy_id]
      map_comp := fun f g => by rw [F.map_comp, S.toTy_comp _ (S.tyOf_spec _ (hobj _))] }
  have hG : G ⋙ S.ιT = F := by
    refine CategoryTheory.Functor.ext (fun x => (S.tyOf_spec _ (hobj x)).symm) (fun x y f => ?_)
    show S.ιT.map (S.toTy (S.tyOf_spec _ (hobj x)) (S.tyOf_spec _ (hobj y)) (F.map f)) = _
    rw [S.map_toTy]; simp; rfl
  exact ⟨G, hG, fun G' hG' => S.ιT_ext X G' G (hG'.trans hG.symm)⟩

end Schema

end AlgDB
