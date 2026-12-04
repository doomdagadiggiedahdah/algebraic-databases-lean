import AlgDB.Pres.Schema_R6_7
import AlgDB.Paper.D4_46_aux

/-! # R6_7 (leaf): entity-sort terms of the total signature are graph paths. Edges are the only symbols with entity output sort. -/

universe u

namespace AlgDB.Syntax

namespace SchemaPres

variable {S : Signature.{u}} (P : SchemaPres S)

theorem R6_7_ent_path {a b : P.V} (t : Term P.sig [Sum.inl a] (Sum.inl b)) :
    ∃ p : Term (Signature.ofQuiver P.V) [a] b,
      t = p.translateV (Signature.Hom.toKHom P.prof.sig.inclGraph) := by
  obtain ⟨u, hu⟩ := pure_inl (Γ := [a]) P.prof.sig t b rfl
  exact ⟨u, ((translateV_inclGraph P.prof.sig u).trans (eq_of_heq hu)).symm⟩

end SchemaPres

end AlgDB.Syntax
