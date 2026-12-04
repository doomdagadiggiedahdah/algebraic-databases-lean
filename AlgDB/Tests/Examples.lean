import AlgDB.Statements
import AlgDB.Tests.NonTrivial
import AlgDB.Tests.ExamplesAux

/-!
# Examples 7.8 (`Π_G J`) and 7.10 (`Δ_F Π_G J`) as checkable facts

Schemas (over the semantic typeside `Ty`, see `Typeside.lean`/`Presented.lean`):
* `T` (Example 5.13): `S` plus an entity `QR`, foreign keys `f : QR → Emp`, `g : QR → Dept`, and
  equations `q.f.sal ≤ q.g.sec.sal = ⊤`, `q.f.wrk.name = Admin`. `G : S → T` is the inclusion.
* `R` (Example 5.14): one entity `A`, attributes `diff : Int`, `emp_last, dept_name : Str`, no
  equations. `F : R → T` maps `A` to `QR`, and the attributes to paths in `T`: `diff` to
  `g.sec.sal − f.sal`, `emp_last` to `f.last`, `dept_name` to `g.name`.

Expected tables (paper; `oracle/paper-tables/ex7_8_PiG_J.json`, `ex7_10_DeltaF_PiG_J.json`):
`Π_G J (QR) = {(e2,d1), (e6,d1), (e6,d2)}`, and `Δ_F Π_G J (A)` has rows
`(Noether, HR, 100)`, `(Euclid, HR, 150)`, `(Euclid, Admin, 0)`.
Rows are read through the counit `ε : Δ_G Π_G J → J` (the paper's "Π_G(J)(Emp) = J(Emp)"),
so the facts do not depend on which right adjoint `Pi` picks.
-/

namespace AlgDB.Tests.Ex

open CategoryTheory Limits Opposite

/-- Foreign keys of `QR`. -/
inductive QGen | f | g

/-- Targets of the foreign keys of `QR`. -/
def qgen : QGen → SOb | .f => .emp | .g => .dept

/-- Entity category of `T`. -/
abbrev TOb := Ext SOb QGen qgen

/-- `S_e ⊆ T_e`. -/
abbrev inclT : SOb ⥤ TOb := Ext.incl

/-- The paths `q.f`, `q.g`, `sec`, `wrk` in `T_e`. -/
def pf : (Ext.new : TOb) ⟶ .old .emp := Ext.fk QGen.f
@[inherit_doc pf] def pg : (Ext.new : TOb) ⟶ .old .dept := Ext.fk QGen.g
@[inherit_doc pf] def psec : (Ext.old .dept : TOb) ⟶ .old .emp := inclT.map SHom.sec
@[inherit_doc pf] def pwrk : (Ext.old .emp : TOb) ⟶ .old .dept := inclT.map SHom.wrk

/-- Attributes of `T` (`QR` has none of its own). -/
def TAtt : TOb → Type | .old d => SAtt d | .new => PEmpty

/-- The attribute part of Example 5.13. -/
def T : Pres TOb where
  Att := TAtt
  srt {c} a := match c, a with | .old _, a => S.srt a | .new, a => a.elim
  Q
    | .old d, w => S.Q d (fun d' p a => w (.old d') p a)
    | .new, w =>
      @LE.le ℤ _ (w (.old .emp) pf SAtt.sal) (w (.old .emp) (pg ≫ psec) SAtt.sal) ∧
      @Eq String (w (.old .dept) (pf ≫ pwrk) SAtt.name) "Admin"

/-- **Example 5.13**: the inclusion `G : S → T`. -/
def G : SchemaMapping S.schema T.schema :=
  S.map T inclT
    { app := fun _ => TypeCat.ofHom fun w => ⟨fun d p a => w.1 (.old d) p a, fun d p => w.2 (.old d) p⟩ }

/-- Attributes of `R`. -/
inductive RAtt | diff | empLast | deptName

/-- The attribute part of Example 5.14 (`R_e = {A}`, no equations). -/
def R : Pres (Discrete PUnit) where
  Att _ := RAtt
  srt | .diff => .int | .empLast => .str | .deptName => .str
  Q _ _ := True

/-- **Example 5.14**: `F : R → T`. -/
def F : SchemaMapping R.schema T.schema :=
  R.map T ((Functor.const _).obj .new)
    { app := fun _ => TypeCat.ofHom fun w => ⟨fun _ _ a => match a with
        | .diff => @HSub.hSub ℤ ℤ ℤ _ (w.1 (.old .emp) (pg ≫ psec) SAtt.sal)
            (w.1 (.old .emp) pf SAtt.sal)
        | .empLast => (w.1 (.old .emp) pf SAtt.last : String)
        | .deptName => (w.1 (.old .dept) pg SAtt.name : String),
      fun _ _ => trivial⟩ }

/-- `K := Π_G J` (Example 7.8). -/
noncomputable def K : Instance T.schema := (Pi G).obj J

/-- The counit `Δ_G Π_G J → J`. -/
noncomputable def ε : (delta G).obj K ⟶ J := (adjPi G).counit.app J

/-- A row of `K(QR)`, read as `(f, g) ∈ J(Emp) × J(Dept)` (0-based: `eᵢ ↦ i-1`, `dᵢ ↦ i-1`). -/
noncomputable def qrRow (r : K.obj.obj (.ent .new)) : Fin 7 × Fin 3 :=
  (ε.hom.app (.ent .emp) (K.obj.map (T.schema.ιE.map pf) r),
   ε.hom.app (.ent .dept) (K.obj.map (T.schema.ιE.map pg) r))


/-! ### Proof helpers (`p-examples`) -/

/-- The map `ρ_c : V_T(old c) → V_S(c)` underlying `G`. -/
def ρG (c : SOb) : T.V.obj (.old c) → S.V.obj c :=
  fun w => ⟨fun d p a => w.1 (.old d) p a, fun d p => w.2 (.old d) p⟩

/-- Its inverse (no path leaves an old entity towards `QR`). -/
def ρGinv (c : SOb) : S.V.obj c → T.V.obj (.old c) := fun w =>
  ⟨fun d p a => match d, p, a with
      | .old _, p, a => w.1 _ p a
      | .new, p, _ => PEmpty.elim p,
   fun d p => match d, p with
      | .old d', p => w.2 d' p
      | .new, p => PEmpty.elim p⟩

theorem ρGinv_ρG (c : SOb) (w : T.V.obj (.old c)) : ρGinv c (ρG c w) = w := by
  apply Subtype.ext
  funext d p a
  cases d with
  | old d' => rfl
  | new => exact PEmpty.elim p

/-- Preimage of `G̃` on morphisms. -/
def GpreO (a : SOb) (t : Ty) (o : T.V.obj (.old a) ⟶ ι.obj t) : S.V.obj a ⟶ ι.obj t :=
  TypeCat.ofHom (ρGinv a) ≫ o

/-- Preimage of `G̃` on morphisms. -/
def Gpre : {X Y : S.schema.Collage} → (G.collage.obj X ⟶ G.collage.obj Y) → (X ⟶ Y)
  | .ent _, .ent _, f => f
  | .ent a, .ty t, o => GpreO a t o
  | .ty _, .ty _, f => f
  | .ty _, .ent _, f => PEmpty.elim f

/-- `G̃` is fully faithful. -/
def hG : G.collage.FullyFaithful where
  preimage := Gpre
  map_preimage := by
    rintro (a | s) (b | t) f
    · rfl
    · change TypeCat.ofHom (ρG a) ≫ (TypeCat.ofHom (ρGinv a) ≫
        (f : T.V.obj (.old a) ⟶ ι.obj t)) = f
      ext w
      exact congrArg (fun x => (@id (T.V.obj (.old a) ⟶ ι.obj t) f) x) (ρGinv_ρG a w)
    · exact PEmpty.elim f
    · rfl
  preimage_map := by
    rintro (a | s) (b | t) f
    · rfl
    · change TypeCat.ofHom (ρGinv a) ≫ (TypeCat.ofHom (ρG a) ≫
        (f : S.V.obj a ⟶ ι.obj t)) = f
      ext w
      rfl
    · exact PEmpty.elim f
    · rfl

/-- `Δ_G (yI QR)`: rows of `K(QR)` are transforms `HQ ⟶ J`. -/
abbrev HQ : Instance S.schema := (delta G).obj (T.schema.yI (.ent .new))

theorem natA (α : HQ ⟶ J) {X Y : S.schema.Collage} (m : X ⟶ Y) (q : HQ.obj.obj X) :
    α.hom.app Y (HQ.obj.map m q) = J.obj.map m (α.hom.app X q) :=
  NatTrans.naturality_apply α.hom m q

/-- A value of `J`'s type algebra, as a function of the null. -/
def jfun {t : Code} (v : J.obj.obj (.ty t)) : Null → t.denote := fun ξ => (@id (Null ⟶ ι.obj t) v) ξ

theorem jfun_inj {t : Code} {v v' : J.obj.obj (.ty t)} (h : jfun v = jfun v') : v = v' := by
  have : (@id (Null ⟶ ι.obj t) v) = (@id (Null ⟶ ι.obj t) v') := by
    ext ξ; exact congrFun h ξ
  exact this

/-- The type part of a transform `α : HQ ⟶ J`. -/
def αT (α : HQ ⟶ J) (t : Code) (o : T.V.obj .new → t.denote) : Null → t.denote :=
  jfun (α.hom.app (.ty t) (TypeCat.ofHom o))

theorem αT_nat (α : HQ ⟶ J) (t t' : Code) (g : t.denote → t'.denote)
    (o : T.V.obj .new → t.denote) : αT α t' (g ∘ o) = g ∘ αT α t o := by
  funext ξ
  exact congrFun (congrArg jfun (natA α (X := .ty t) (Y := .ty t') (tyHom g) (TypeCat.ofHom o))) ξ

theorem αT_const (α : HQ ⟶ J) (t : Code) (v : t.denote) (ξ : Null) : αT α t (fun _ => v) ξ = v :=
  congrFun (αT_nat α .unit t (fun _ => v) (fun _ => PUnit.unit)) ξ

/-- `x.q.a` read through `α` is the attribute `a` of the row `α(q)`. -/
theorem αT_obs (α : HQ ⟶ J) (c : SOb) (q : (Ext.new : TOb) ⟶ .old c) (a : SAtt c) (ξ : Null) :
    αT α (S.srt a) (fun w => w.1 (.old c) q a) ξ = jval c a (α.hom.app (.ent c) q) ξ := by
  have h := congrFun (congrArg jfun
    (natA α (X := .ent c) (Y := .ty (S.srt a)) (S.schema.attr (S.obs (𝟙 c) a)) q)) ξ
  have e1 : (HQ.obj.map (X := .ent c) (Y := .ty (S.srt a)) (S.schema.attr (S.obs (𝟙 c) a)) q :
      HQ.obj.obj (.ty (S.srt a))) =
      TypeCat.ofHom (fun w : T.V.obj .new => w.1 (.old c) (q ≫ 𝟙 (Ext.old c : TOb)) a) := rfl
  have e2 : (fun w : T.V.obj .new => w.1 (.old c) (q ≫ 𝟙 (Ext.old c : TOb)) a) =
      fun w => w.1 (.old c) q a := by
    rw [Category.comp_id]
  have e3 : jfun (J.obj.map (X := .ent c) (Y := .ty (S.srt a)) (S.schema.attr (S.obs (𝟙 c) a))
      (α.hom.app (.ent c) q)) ξ = jval c a (JE.map (𝟙 c) (α.hom.app (.ent c) q)) ξ := rfl
  rw [e1, e2, e3, CategoryTheory.Functor.map_id] at h
  exact h

/-- Build `new ⟶ old c` from a foreign key and an old path. -/
def mkq {c : SOb} (i : QGen) (q : qgen i ⟶ c) : (Ext.new : TOb) ⟶ .old c :=
  show Σ j : QGen, (qgen j ⟶ c) from ⟨i, q⟩

theorem αE_eq (α : HQ ⟶ J) (c : SOb) (i : QGen) (q : qgen i ⟶ c) :
    α.hom.app (.ent c) (mkq i q) = JE.map q (α.hom.app (.ent (qgen i)) (Ext.fk i)) := by
  have h := natA α (X := .ent (qgen i)) (Y := .ent c) q (Ext.fk i)
  have e : (HQ.obj.map (X := .ent (qgen i)) (Y := .ent c) q (Ext.fk i) : HQ.obj.obj (.ent c)) =
      mkq i (𝟙 _ ≫ q) := rfl
  rw [e, Category.id_comp] at h
  exact h

/-- A transform `HQ ⟶ J` read as its `(f, g)` row. -/
def ev (α : HQ ⟶ J) : Fin 7 × Fin 3 := (α.hom.app (.ent .emp) pf, α.hom.app (.ent .dept) pg)

/-- `V_T(QR)` injects into `ℤ`. -/
instance : Finite SOb := Finite.of_injective
  (fun x : SOb => match x with | .emp => (0 : Fin 2) | .dept => 1)
  (by rintro (_ | _) (_ | _) h <;> first | rfl | exact absurd h (by decide))

instance : Finite QGen := Finite.of_injective
  (fun x : QGen => match x with | .f => (0 : Fin 2) | .g => 1)
  (by rintro (_ | _) (_ | _) h <;> first | rfl | exact absurd h (by decide))

instance : Finite TOb := Finite.of_injective
  (fun x : TOb => match x with | .old c => some c | .new => none)
  (by rintro (a | _) (b | _) h <;> cases h <;> rfl)

/-- Index of a normal-form path. -/
def SHom.idx : {a b : SOb} → SHom a b → Fin 8
  | _, _, .idE => 0 | _, _, .mgr => 1 | _, _, .ws => 2 | _, _, .wsm => 3
  | _, _, .wrk => 4 | _, _, .sec => 5 | _, _, .secm => 6 | _, _, .idD => 7

instance (a b : SOb) : Finite (a ⟶ b) := show Finite (SHom a b) from
  Finite.of_injective SHom.idx (by
    intro x y h; cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

instance finNewHom (d : TOb) : Finite ((Ext.new : TOb) ⟶ d) := by
  cases d with
  | old c => exact (inferInstance : Finite (Σ i : QGen, (qgen i ⟶ c)))
  | new => exact (inferInstance : Finite PUnit.{1})

instance (d : TOb) : Finite (TAtt d) := by
  rcases d with (_ | _) | _
  · exact Finite.of_injective (fun a : SAtt .emp => match a with | .sal => (0 : Fin 2) | .last => 1)
      (by intro x y h; cases x <;> cases y <;> first | rfl | exact absurd h (by decide))
  · exact Finite.of_injective (β := Unit) (fun _ : SAtt .dept => ())
      (by intro x y _; cases x; cases y; rfl)
  · exact (inferInstance : Finite PEmpty.{1})

instance : Countable (T.V.obj .new) := by
  have h0 : ∀ (d : TOb) (a : TAtt d), Countable (T.srt a).denote := fun d a => Code.countable _
  have h1 : ∀ d : TOb, Countable (∀ a : TAtt d, (T.srt a).denote) := fun d => inferInstance
  have h2 : ∀ d : TOb, Countable (∀ (_ : (Ext.new : TOb) ⟶ d) (a : TAtt d), (T.srt a).denote) :=
    fun d => inferInstance
  have : Countable (∀ (d : TOb) (_ : (Ext.new : TOb) ⟶ d) (a : TAtt d), (T.srt a).denote) :=
    inferInstance
  exact @Subtype.countable (T.Raw .new) this _

theorem αT_eq (α : HQ ⟶ J) : ∃ σ : Null → T.V.obj .new, ∀ t o, αT α t o = o ∘ σ := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (T.V.obj .new)
  exact natEval (fun w => (f w : ℤ)) (fun a b h => hf (Nat.cast_injective (R := ℤ) h)) (αT α) (αT_nat α)

theorem ev_inj : Function.Injective ev := by
  intro α β h
  have hfk : ∀ i, α.hom.app (.ent (qgen i)) (Ext.fk i) = β.hom.app (.ent (qgen i)) (Ext.fk i) := by
    rintro (_ | _)
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hE : ∀ c (q : (Ext.new : TOb) ⟶ .old c), α.hom.app (.ent c) q = β.hom.app (.ent c) q := by
    intro c q
    rcases q with ⟨i, q⟩
    exact (αE_eq α c i q).trans ((congrArg _ (hfk i)).trans (αE_eq β c i q).symm)
  obtain ⟨σa, ha⟩ := αT_eq α
  obtain ⟨σb, hb⟩ := αT_eq β
  have hσ : σa = σb := by
    funext ξ
    apply Subtype.ext
    funext d p a
    cases d with
    | old c =>
      have e1 := (congrFun (ha _ _) ξ).symm.trans (αT_obs α c p a ξ)
      have e2 := (congrFun (hb _ _) ξ).symm.trans (αT_obs β c p a ξ)
      exact e1.trans ((congrArg (fun x => jval c a x ξ) (hE c p)).trans e2.symm)
    | new => exact PEmpty.elim a
  ext X o
  cases X with
  | ent c => exact hE c o
  | ty t =>
    apply jfun_inj
    funext ξ
    let o' : T.V.obj .new → t.denote := (@id (T.V.obj .new ⟶ ι.obj t) o)
    have := (congrFun (ha t o') ξ).trans
      ((congrArg (fun σ => o' (σ ξ)) hσ).trans (congrFun (hb t o') ξ).symm)
    exact this

/-- Attribute values of a row of `α` are read off the observation point `σ ξ`. -/
theorem ασ (α : HQ ⟶ J) (σ : Null → T.V.obj .new) (ha : ∀ t o, αT α t o = o ∘ σ) (c : SOb)
    (q : (Ext.new : TOb) ⟶ .old c) (a : SAtt c) (ξ : Null) :
    jval c a (α.hom.app (.ent c) q) ξ = (σ ξ).1 (.old c) q a :=
  (αT_obs α c q a ξ).symm.trans (congrFun (ha _ _) ξ)

theorem secEq (α : HQ ⟶ J) :
    α.hom.app (.ent .emp) (pg ≫ psec : (Ext.new : TOb) ⟶ .old .emp) = jsec (α.hom.app (.ent .dept) pg) :=
  natA α (X := .ent .dept) (Y := .ent .emp) SHom.sec pg

theorem wrkEq (α : HQ ⟶ J) :
    α.hom.app (.ent .dept) (pf ≫ pwrk : (Ext.new : TOb) ⟶ .old .dept) = jwrk (α.hom.app (.ent .emp) pf) :=
  natA α (X := .ent .emp) (Y := .ent .dept) SHom.wrk pf

/-- The `QR` condition, on a candidate pair `(e, k)`. -/
def QRcond (e : Fin 7) (k : Fin 3) : Prop :=
  ∀ ξ : Null, @LE.le ℤ _ (jval .emp .sal e ξ) (jval .emp .sal (jsec k) ξ) ∧
    @Eq String (jval .dept .name (jwrk e) ξ) "Admin"

theorem ev_cond (α : HQ ⟶ J) : QRcond (ev α).1 (ev α).2 := by
  intro ξ
  obtain ⟨σ, ha⟩ := αT_eq α
  have hQ := (σ ξ).2 .new (𝟙 _)
  have h1 := ασ α σ ha .emp pf .sal ξ
  have h2 := (congrArg (fun x => jval .emp .sal x ξ) (secEq α)).symm.trans
    (ασ α σ ha .emp (pg ≫ psec) .sal ξ)
  have h3 := (congrArg (fun x => jval .dept .name x ξ) (wrkEq α)).symm.trans
    (ασ α σ ha .dept (pf ≫ pwrk) .name ξ)
  refine ⟨?_, ?_⟩
  · show @LE.le ℤ _ (jval .emp .sal (α.hom.app (.ent .emp) pf) ξ)
      (jval .emp .sal (jsec (α.hom.app (.ent .dept) pg)) ξ)
    rw [h1, h2]; exact hQ.1
  · show @Eq String (jval .dept .name (jwrk (α.hom.app (.ent .emp) pf)) ξ) "Admin"
    rw [h3]; exact hQ.2

/-- The three pairs of the paper's table. -/
abbrev S3 : Set (Fin 7 × Fin 3) := {(1, 0), (5, 0), (5, 1)}

theorem mem_of_cond (e : Fin 7) (k : Fin 3) (h : QRcond e k) : (e, k) ∈ S3 := by
  have a := (h ⟨150, le_rfl⟩).1
  have b := (h ⟨400, (by decide : (150 : ℤ) ≤ 400)⟩).1
  have c := (h ⟨150, le_rfl⟩).2
  fin_cases e <;> fin_cases k <;> simp [jval, jsec, jwrk] at a b c ⊢

theorem cond_of_mem (e : Fin 7) (k : Fin 3) (h : (e, k) ∈ S3) : QRcond e k := by
  rintro ⟨x, hx⟩
  simp only [S3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [jval, jsec, jwrk]

/-- `J` satisfies `S`'s equations (as in its construction). -/
theorem Jcond (c : SOb) (x : JE.obj c) (ξ : Null) :
    S.Q c (fun d p a => jval d a (JE.map p x) ξ) := by
  rcases ξ with ⟨y, hy⟩
  cases c with
  | emp =>
    change Fin 7 at x
    change @LE.le ℤ _ (jval .emp .sal x ⟨y, hy⟩) (jval .emp .sal (jmgr x) ⟨y, hy⟩)
    fin_cases x <;> simp [jval, jmgr] <;> omega
  | dept => trivial

/-- Foreign-key values of a candidate row `(e, k)`. -/
def fkv (e : Fin 7) (k : Fin 3) : (i : QGen) → JE.obj (qgen i)
  | .f => e
  | .g => k

/-- `J` extended by a single `QR` row. -/
def ETobj : TOb → Type
  | .old c => JE.obj c
  | .new => PUnit

@[inherit_doc ETobj]
def ETmap (e : Fin 7) (k : Fin 3) : {X Y : TOb} → Ext.Hom X Y → ETobj X → ETobj Y
  | .old _, .old _, q, x => JE.map q x
  | .new, .new, _, x => x
  | .new, .old _, ⟨i, q⟩, _ => JE.map q (fkv e k i)
  | .old _, .new, q, _ => PEmpty.elim q

@[inherit_doc ETobj]
def ET (e : Fin 7) (k : Fin 3) : TOb ⥤ Type where
  obj := ETobj
  map q := TypeCat.ofHom (ETmap e k q)
  map_id := by
    rintro (c | _)
    · ext x
      show JE.map (𝟙 c) x = x
      rw [CategoryTheory.Functor.map_id]; rfl
    · rfl
  map_comp := by
    rintro (a | _) (b | _) (c | _) f g
    · change a ⟶ b at f; change b ⟶ c at g
      ext x
      show JE.map (f ≫ g) x = JE.map g (JE.map f x)
      rw [CategoryTheory.Functor.map_comp]; rfl
    · exact PEmpty.elim g
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · rcases f with ⟨i, p⟩
      change b ⟶ c at g
      ext x
      show JE.map (p ≫ g) (fkv e k i) = JE.map g (JE.map p (fkv e k i))
      rw [CategoryTheory.Functor.map_comp]; rfl
    · exact PEmpty.elim g
    · rfl
    · rfl

@[inherit_doc ETobj]
def valT (e : Fin 7) (k : Fin 3) : ∀ d (a : T.Att d), (ET e k).obj d → Null → (T.srt a).denote
  | .old c, a, x, ξ => jval c a x ξ
  | .new, a, _, _ => PEmpty.elim a

theorem ETcond (e : Fin 7) (k : Fin 3) (hc : QRcond e k) :
    ∀ c (x : (ET e k).obj c) (ξ : Null), T.Q c (fun d p a => valT e k d a ((ET e k).map p x) ξ) := by
  rintro (c | _) x ξ
  · exact Jcond c x ξ
  · exact hc ξ

/-- The observation point of the new row. -/
def σE (e : Fin 7) (k : Fin 3) (hc : QRcond e k) : Null → T.V.obj .new :=
  T.rowObs (ET e k) (valT e k) (ETcond e k hc) .new PUnit.unit

theorem ET_comp (e : Fin 7) (k : Fin 3) {a b : SOb} (q : (Ext.new : TOb) ⟶ .old a) (m : a ⟶ b) :
    (ET e k).map (q ≫ inclT.map m) PUnit.unit = JE.map m ((ET e k).map q PUnit.unit) := by
  rcases q with ⟨i, p⟩
  show JE.map (p ≫ m) (fkv e k i) = JE.map m (JE.map p (fkv e k i))
  rw [CategoryTheory.Functor.map_comp]; rfl

/-- The transform `HQ ⟶ J` of a candidate row. -/
def mkα (e : Fin 7) (k : Fin 3) (hc : QRcond e k) : HQ ⟶ J := ObjectProperty.homMk
  { app := fun X => match X with
      | .ent c => TypeCat.ofHom fun (q : (Ext.new : TOb) ⟶ .old c) =>
          ((ET e k).map q PUnit.unit : JE.obj c)
      | .ty t => TypeCat.ofHom fun (o : T.V.obj .new ⟶ ι.obj t) =>
          (TypeCat.ofHom (σE e k hc) ≫ o : Null ⟶ ι.obj t)
    naturality := by
      rintro (a | s) (b | t) m
      · ext q
        exact ET_comp e k q m
      · ext q
        change (Ext.new : TOb) ⟶ .old a at q
        apply jfun_inj
        funext ξ
        have h : ρG a ((T.V.map q) (σE e k hc ξ)) =
            S.rowObs JE jval Jcond a ((ET e k).map q PUnit.unit) ξ := by
          apply Subtype.ext
          funext d p a'
          show jval d a' ((ET e k).map (q ≫ inclT.map p) PUnit.unit) ξ =
            jval d a' (JE.map p ((ET e k).map q PUnit.unit)) ξ
          exact congrArg (fun x => jval d a' x ξ) (ET_comp e k q p)
        exact congrArg (fun x => (@id (S.V.obj a ⟶ ι.obj t) m) x) h
      · exact PEmpty.elim m
      · ext o
        rfl }

theorem ev_mkα (e : Fin 7) (k : Fin 3) (hc : QRcond e k) : ev (mkα e k hc) = (e, k) := rfl

theorem range_ev : Set.range ev = S3 := by
  ext ⟨e, k⟩
  constructor
  · rintro ⟨α, hα⟩
    have := ev_cond α
    rw [hα] at this
    exact mem_of_cond e k this
  · intro h
    exact ⟨mkα e k (cond_of_mem e k h), ev_mkα e k _⟩

/-- Rows of `K(QR)` are transforms `HQ ⟶ J`. -/
noncomputable abbrev Φ : K.obj.obj (.ent .new) ≃ (HQ ⟶ J) :=
  piEquiv G (adjPi G) J (.ent .new)

theorem qrRow_eq (r : K.obj.obj (.ent .new)) : qrRow r = ev (Φ r) :=
  Prod.ext (counit_app_map G (adjPi G) J (.ent .new) (.ent .emp) (T.schema.ιE.map pf) r)
    (counit_app_map G (adjPi G) J (.ent .new) (.ent .dept) (T.schema.ιE.map pg) r)

/-- `Π_G` along the full inclusion `G` does not change `J` (paper: "Π_G(J)(Emp) = J(Emp)",
"Its Type-algebra coincides with that of J"). -/
theorem ex_7_8_counit_iso : IsIso ε := counit_isIso_of_fullyFaithful G hG (adjPi G) J

/-- **Example 7.8**: `Π_G(J)(QR)` has three rows. -/
theorem ex_7_8_card : Nat.card (K.obj.obj (.ent .new)) = 3 := by
  rw [Nat.card_congr Φ, Nat.card_congr (Equiv.ofInjective ev ev_inj), range_ev,
    Nat.card_coe_set_eq]
  exact Set.ncard_eq_three.mpr ⟨(1, 0), (5, 0), (5, 1), by decide, by decide, by decide, rfl⟩

/-- **Example 7.8**: they are `(e2,d1)`, `(e6,d1)`, `(e6,d2)`. -/
theorem ex_7_8_rows : Set.range qrRow = {(1, 0), (5, 0), (5, 1)} := by
  have : qrRow = ev ∘ Φ := funext qrRow_eq
  rw [this, Φ.surjective.range_comp, range_ev]

/-- `Δ_F K` (Example 7.10). -/
noncomputable def DK : Instance R.schema := (delta F).obj K

/-- The constant `v` of the type algebra of `J` (`κ ⊆ J_t`). -/
def cst {t : Code} (v : t.denote) : J.obj.obj (.ty t) := TypeCat.ofHom fun _ => v

/-- Value of attribute `a` on a row of `Δ_F K (A)`, read in `J`'s type algebra. -/
noncomputable def aVal (a : RAtt) (r : DK.obj.obj (.ent ⟨⟨⟩⟩)) : J.obj.obj (.ty (R.srt (c := ⟨⟨⟩⟩) a)) :=
  ε.hom.app (.ty _) (DK.obj.map (R.schema.attr (R.obs (𝟙 _) a)) r)

/-- **Example 7.10**: `Δ_F(K)(A)` has three rows. -/
theorem ex_7_10_card : Nat.card (DK.obj.obj (.ent ⟨⟨⟩⟩)) = 3 := ex_7_8_card

/-- The `(emp_last, dept_name, diff)` columns of an `(f, g)` pair. -/
def tri (p : Fin 7 × Fin 3) : J.obj.obj (.ty (R.srt (c := ⟨⟨⟩⟩) .empLast)) ×
    J.obj.obj (.ty (R.srt (c := ⟨⟨⟩⟩) .deptName)) × J.obj.obj (.ty (R.srt (c := ⟨⟨⟩⟩) .diff)) :=
  (TypeCat.ofHom (jval .emp .last p.1), TypeCat.ofHom (jval .dept .name p.2),
   TypeCat.ofHom fun ξ => @HSub.hSub ℤ ℤ ℤ _ (jval .emp .sal (jsec p.2) ξ) (jval .emp .sal p.1 ξ))

theorem aVal_obs (a : RAtt) (r : DK.obj.obj (.ent ⟨⟨⟩⟩)) :
    aVal a r = (Φ r).hom.app (.ty _) (F.collage.map (R.schema.attr (R.obs (𝟙 _) a))) :=
  counit_app_map G (adjPi G) J (.ent .new) (.ty (R.srt (c := ⟨⟨⟩⟩) a)) _ r

theorem aVal_last (r : DK.obj.obj (.ent ⟨⟨⟩⟩)) : aVal .empLast r = (tri (qrRow r)).1 := by
  obtain ⟨σ, ha⟩ := αT_eq (Φ r)
  apply jfun_inj; funext ξ
  refine (congrFun (congrArg jfun (aVal_obs .empLast r)) ξ).trans ?_
  exact (congrFun (ha .str (fun w => w.1 (.old .emp) pf SAtt.last)) ξ).trans
    ((ασ (Φ r) σ ha .emp pf .last ξ).symm.trans
      (congrArg (fun x => jval .emp .last x ξ) (congrArg Prod.fst (qrRow_eq r)).symm))

theorem aVal_name (r : DK.obj.obj (.ent ⟨⟨⟩⟩)) : aVal .deptName r = (tri (qrRow r)).2.1 := by
  obtain ⟨σ, ha⟩ := αT_eq (Φ r)
  apply jfun_inj; funext ξ
  refine (congrFun (congrArg jfun (aVal_obs .deptName r)) ξ).trans ?_
  exact (congrFun (ha .str (fun w => w.1 (.old .dept) pg SAtt.name)) ξ).trans
    ((ασ (Φ r) σ ha .dept pg .name ξ).symm.trans
      (congrArg (fun x => jval .dept .name x ξ) (congrArg Prod.snd (qrRow_eq r)).symm))

theorem aVal_diff (r : DK.obj.obj (.ent ⟨⟨⟩⟩)) : aVal .diff r = (tri (qrRow r)).2.2 := by
  obtain ⟨σ, ha⟩ := αT_eq (Φ r)
  apply jfun_inj; funext ξ
  refine (congrFun (congrArg jfun (aVal_obs .diff r)) ξ).trans ?_
  refine (congrFun (ha .int (fun w => @HSub.hSub ℤ ℤ ℤ _ (w.1 (.old .emp) (pg ≫ psec) SAtt.sal)
    (w.1 (.old .emp) pf SAtt.sal))) ξ).trans ?_
  exact congrArg₂ (@HSub.hSub ℤ ℤ ℤ _)
    ((ασ (Φ r) σ ha .emp (pg ≫ psec) .sal ξ).symm.trans (congrArg (fun x => jval .emp .sal x ξ)
      ((secEq (Φ r)).trans (congrArg (fun p => jsec p.2) (qrRow_eq r).symm))))
    ((ασ (Φ r) σ ha .emp pf .sal ξ).symm.trans
      (congrArg (fun x => jval .emp .sal x ξ) (congrArg Prod.fst (qrRow_eq r).symm)))

/-- **Example 7.10**: its `(emp_last, dept_name, diff)` columns. -/
theorem ex_7_10_rows :
    Set.range (fun r => (aVal .empLast r, aVal .deptName r, aVal .diff r)) =
      {(cst (t := .str) "Noether", cst (t := .str) "HR", cst (t := .int) (100 : ℤ)),
       (cst (t := .str) "Euclid", cst (t := .str) "HR", cst (t := .int) (150 : ℤ)),
       (cst (t := .str) "Euclid", cst (t := .str) "Admin", cst (t := .int) (0 : ℤ))} := by
  have h : (fun r : DK.obj.obj (.ent ⟨⟨⟩⟩) => (aVal .empLast r, aVal .deptName r, aVal .diff r)) =
      tri ∘ qrRow := by
    funext r
    exact Prod.ext (aVal_last r) (Prod.ext (aVal_name r) (aVal_diff r))
  refine (congrArg Set.range h).trans ?_
  have t1 : tri (1, 0) = (cst (t := .str) "Noether", cst (t := .str) "HR", cst (t := .int) (100 : ℤ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply jfun_inj <;> funext ξ <;> first | rfl | decide
  have t2 : tri (5, 0) = (cst (t := .str) "Euclid", cst (t := .str) "HR", cst (t := .int) (150 : ℤ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply jfun_inj <;> funext ξ <;> first | rfl | decide
  have t3 : tri (5, 1) = (cst (t := .str) "Euclid", cst (t := .str) "Admin", cst (t := .int) (0 : ℤ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply jfun_inj <;> funext ξ <;> first | rfl | decide
  refine (Set.range_comp tri qrRow).trans ?_
  refine (congrArg (tri '' ·) ex_7_8_rows).trans ?_
  simp only [Set.image_insert_eq, Set.image_singleton, t1, t2, t3]
  rfl

end AlgDB.Tests.Ex
