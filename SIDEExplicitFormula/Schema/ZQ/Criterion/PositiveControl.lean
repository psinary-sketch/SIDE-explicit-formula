/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/Criterion/PositiveControl.lean
THIS PROGRAMME'S WORK (act b813, ruling (R423)(4)(b), [T](5)(ii)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE POSITIVE CONTROL OF THE TWO HALVES, A CONTROL. The two-point configuration `pcConfig = {1/2 + i, 1/2 - i}` of
Schema/Wide/PositiveControl.lean :51, read as the family's by `ofWide` (Schema/ZQ/Family.lean :93), has every point on the line
(`pc_online`, PositiveControl.lean :124) and the local count (`pc_count`, :91). By the half that uses no strip (Criterion/Halves.lean) its
zero side is at least `0` at every member of classK (`fam_pc_nonneg`), so no member of classK gives it a zero side of negative real part
(`fam_pc_no_negative`): the detector's hypothesis, a point off the line, is met by none of its points (`fam_pc_no_offline`). The same
positivity is read again through the equivalence (`fam_pc_criterion`). With the control at `(1, 1, 6)` (Criterion/Control.lean) the same
probe returns two verdicts at two configurations. The configuration is two points chosen on the line; nothing in this file locates a zero
of any function, and nothing in it proves or refutes the Riemann Hypothesis, or its counterpart, for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.Criterion.Halves
import SIDEExplicitFormula.Schema.Wide.PositiveControl

open scoped ComplexOrder

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- The positive control's configuration read as the family's: every point on the line. -/
theorem fam_pc_online : ∀ ρ ∈ (ofWide Wide.pcConfig).carrier, ρ.re = 1 / 2 :=
  Wide.pc_online

/-- The positive control's configuration read as the family's: the local count with `A₀ = 2`. -/
theorem fam_pc_count : famHCount (ofWide Wide.pcConfig) 2 :=
  Wide.pc_count

/-- **A CONTROL**: no point of the positive control's configuration is off the line, so the detector's hypothesis is met nowhere. -/
theorem fam_pc_no_offline : ¬ ∃ ρ ∈ (ofWide Wide.pcConfig).carrier, ρ.re ≠ 1 / 2 := by
  rintro ⟨ρ, hρ, hoff⟩
  exact hoff (fam_pc_online ρ hρ)

/-- **A CONTROL, THE HALF THAT USES NO STRIP AT THE POSITIVE CONTROL**: the zero side is at least `0` at every member of classK. -/
theorem fam_pc_nonneg : ∀ k : ℝ → ℂ, B321.classK k → 0 ≤ famZeroSide (ofWide Wide.pcConfig) k :=
  fam_online_nonneg _ fam_pc_online

/-- **A CONTROL**: no member of classK gives the positive control's configuration a zero side of negative real part. -/
theorem fam_pc_no_negative : ¬ ∃ k : ℝ → ℂ, B321.classK k ∧ (famZeroSide (ofWide Wide.pcConfig) k).re < 0 := by
  rintro ⟨k, hk, hneg⟩
  have h0 := (Complex.nonneg_iff.mp (fam_pc_nonneg k hk)).1
  linarith

/-- **A CONTROL, THE EQUIVALENCE AT THE POSITIVE CONTROL**: positivity read through `fam_config_criterion` with the count `pc_count`. -/
theorem fam_pc_criterion : ∀ k : ℝ → ℂ, B321.classK k → 0 ≤ famZeroSide (ofWide Wide.pcConfig) k :=
  (fam_config_criterion _ fam_pc_count).mpr fam_pc_online

end ZQFamily
end Schema
end SIDEExplicitFormula
