import AlgDB.Paper.D8_9_paper

/-!
# Paper 8.9, strictness: `CosliceObj`/`SliceObj` are strict bicategories

The paper's coslice and slice 2-categories are strict. `D8_9_paper` encodes the 1-cells with iso
data (ruling R2); here we show that, with this encoding, identity and composition of 1-cells are
nevertheless strictly unital and associative (on the nose as `CosliceHom`/`SliceHom` structures,
the functor parts being strict in `Cat` and the iso parts agreeing componentwise), so the
`Bicategory` instances are `Bicategory.Strict`.
-/

universe v u

namespace AlgDB

open CategoryTheory Bicategory

variable {𝒜 : Type u} [Category.{v} 𝒜]

namespace CosliceHom

variable {𝒞 𝒟 : Type u} [Category.{v} 𝒞] [Category.{v} 𝒟] {F : 𝒜 ⥤ 𝒞} {G : 𝒜 ⥤ 𝒟}

/-- Extensionality for 1-cells of the coslice: equal functors and componentwise matching isos. -/
theorem ext_cell {f g : CosliceHom F G} (hH : f.H = g.H)
    (hi : ∀ a, f.iso.hom.app a = eqToHom (by rw [hH]) ≫ g.iso.hom.app a) : f = g := by
  obtain ⟨H, i⟩ := f
  obtain ⟨H', i'⟩ := g
  simp only at hH
  subst hH
  have : i = i' := Iso.ext (NatTrans.ext (funext fun a => by simpa using hi a))
  rw [this]

theorem eqToHom_τ {X Y : CosliceHom F G} (h : X = Y) :
    (eqToHom h).τ = eqToHom (congrArg CosliceHom.H h) := by
  subst h; rfl

end CosliceHom

namespace SliceHom

variable {𝒞 𝒟 : Type u} [Category.{v} 𝒞] [Category.{v} 𝒟] {P : 𝒞 ⥤ 𝒜} {Q : 𝒟 ⥤ 𝒜}

/-- Extensionality for 1-cells of the slice. -/
theorem ext_cell {f g : SliceHom P Q} (hH : f.H = g.H)
    (hi : ∀ a, f.iso.hom.app a = eqToHom (by rw [hH]) ≫ g.iso.hom.app a) : f = g := by
  obtain ⟨H, i⟩ := f
  obtain ⟨H', i'⟩ := g
  simp only at hH
  subst hH
  have : i = i' := Iso.ext (NatTrans.ext (funext fun a => by simpa using hi a))
  rw [this]

theorem eqToHom_τ {X Y : SliceHom P Q} (h : X = Y) :
    (eqToHom h).τ = eqToHom (congrArg SliceHom.H h) := by
  subst h; rfl

end SliceHom

instance CosliceObj.strict : Bicategory.Strict (CosliceObj.{v, u} 𝒜) where
  id_comp f := CosliceHom.ext_cell rfl (fun a => by
    show (CosliceHom.compCell (CosliceHom.idCell _) f).iso.hom.app a = _
    simp [CosliceHom.compCell, CosliceHom.idCell] <;> exact (Category.id_comp _).symm)
  comp_id f := CosliceHom.ext_cell rfl (fun a => by
    show (CosliceHom.compCell f (CosliceHom.idCell _)).iso.hom.app a = _
    simp [CosliceHom.compCell, CosliceHom.idCell] <;> exact (Category.id_comp _).symm)
  assoc f g h := CosliceHom.ext_cell rfl (fun a => by
    show (CosliceHom.compCell (CosliceHom.compCell f g) h).iso.hom.app a = _ ≫ (CosliceHom.compCell f (CosliceHom.compCell g h)).iso.hom.app a
    simp [CosliceHom.compCell] <;> exact (Category.id_comp _).symm)
  leftUnitor_eqToIso f := Iso.ext (CosliceHom.hom_ext (by
    rw [eqToIso.hom, CosliceHom.eqToHom_τ]; rfl))
  rightUnitor_eqToIso f := Iso.ext (CosliceHom.hom_ext (by
    rw [eqToIso.hom, CosliceHom.eqToHom_τ]; rfl))
  associator_eqToIso f g h := Iso.ext (CosliceHom.hom_ext (by
    rw [eqToIso.hom, CosliceHom.eqToHom_τ]; rfl))

instance SliceObj.strict : Bicategory.Strict (SliceObj.{v, u} 𝒜) where
  id_comp f := SliceHom.ext_cell rfl (fun a => by
    show (SliceHom.compCell (SliceHom.idCell _) f).iso.hom.app a = _
    simp [SliceHom.compCell, SliceHom.idCell] <;> exact (Category.id_comp _).symm)
  comp_id f := SliceHom.ext_cell rfl (fun a => by
    show (SliceHom.compCell f (SliceHom.idCell _)).iso.hom.app a = _
    simp [SliceHom.compCell, SliceHom.idCell] <;> exact (Category.id_comp _).symm)
  assoc f g h := SliceHom.ext_cell rfl (fun a => by
    show (SliceHom.compCell (SliceHom.compCell f g) h).iso.hom.app a = _ ≫ (SliceHom.compCell f (SliceHom.compCell g h)).iso.hom.app a
    simp [SliceHom.compCell] <;> exact (Category.id_comp _).symm)
  leftUnitor_eqToIso f := Iso.ext (SliceHom.hom_ext (by
    rw [eqToIso.hom, SliceHom.eqToHom_τ]; rfl))
  rightUnitor_eqToIso f := Iso.ext (SliceHom.hom_ext (by
    rw [eqToIso.hom, SliceHom.eqToHom_τ]; rfl))
  associator_eqToIso f g h := Iso.ext (SliceHom.hom_ext (by
    rw [eqToIso.hom, SliceHom.eqToHom_τ]; rfl))

end AlgDB
