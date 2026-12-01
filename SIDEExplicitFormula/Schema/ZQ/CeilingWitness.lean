/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/CeilingWitness.lean
THIS PROGRAMME'S WORK (act b774, ruling (R384)(5)(b), clause (L)(n)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE CEILING WITNESS WITH COMPILED MEMBERS, under W-ORD-CEILING-WITNESS-COMPILED-MEMBERS, from the navigator's draft of
27 November 2026 (not compiled there), read as a proposal.

SIDE-kernel's witness for the ceiling theorem is a model of two points in which "all zeros on the line" is defined by
cases and its failure at the second point is a cited datum. This kernel holds both members as compiled objects of one
type, `WideConfig`:
  `pc_online`       : ∀ ρ ∈ pcConfig.carrier, ρ.re = 1 / 2          (Schema/Wide/PositiveControl.lean :124)
  `zq_offline_zero` : ∃ ρ ∈ zqZeroConfig.carrier, ρ.re ≠ 1 / 2      (Schema/ZQ/OffZero/SP4.lean :32)
The member on the line is the control of two points at 1/2 + i and 1/2 - i, and is not the zeros of zeta; the member off
the line is the Epstein control at discriminant -23, and is not the Davenport-Heilbronn function.

What it proves, read at the statement. `ceiling_of_related` is logic over the two compiled facts: for ANY relation that
holds between the two configurations, no predicate that respects the relation equals "all members on the line". The
relation is a hypothesis of the theorem, chosen by whoever applies it; the theorem does not prove that any particular
set of tools cannot tell the two configurations apart.
-/
import SIDEExplicitFormula.Schema.Wide.PositiveControl
import SIDEExplicitFormula.Schema.ZQ.OffZero.SP4

namespace SIDEExplicitFormula.CeilingWitness

open Schema.Wide Schema.ZQ Schema.ZQ.OffZero
open Schema (WideConfig)

/-- Every member of a configuration lies on the line. -/
def AllOnLine (Z : WideConfig) : Prop := ∀ ρ ∈ Z.carrier, ρ.re = 1 / 2

theorem allOnLine_pc : AllOnLine pcConfig := pc_online

theorem not_allOnLine_zq : ¬ AllOnLine zqZeroConfig := by
  intro h
  obtain ⟨ρ, hρ, hne⟩ := zq_offline_zero
  exact hne (h ρ hρ)

/-- The property separates the two configurations. -/
theorem allOnLine_separates : AllOnLine pcConfig ∧ ¬ AllOnLine zqZeroConfig :=
  ⟨allOnLine_pc, not_allOnLine_zq⟩

/-- For any relation holding between the two-point control and the Epstein control, no predicate
that respects the relation is equal to "all members on the line". -/
theorem ceiling_of_related (r : WideConfig → WideConfig → Prop) (h : r pcConfig zqZeroConfig) :
    ¬ ∃ D : WideConfig → Prop, (∀ x y, r x y → (D x ↔ D y)) ∧ ∀ Z, D Z ↔ AllOnLine Z := by
  rintro ⟨D, hD, hEq⟩
  exact not_allOnLine_zq ((hEq _).mp ((hD _ _ h).mp ((hEq _).mpr allOnLine_pc)))

end SIDEExplicitFormula.CeilingWitness
