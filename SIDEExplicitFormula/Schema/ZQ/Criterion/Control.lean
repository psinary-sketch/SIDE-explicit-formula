/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/Criterion/Control.lean
THIS PROGRAMME'S WORK (act b813, ruling (R423)(4)(c), [T](5)(i)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE CONTROL OF THE CRITERION AT THE CONTROL'S FORM (1, 1, 6), A CONTROL. The family's criterion (`fam_criterion_of_represents_one`,
Criterion/Criterion.lean), read at `x² + xy + 6y²` (`control`, Schema/ZQ/Family.lean :55, which represents 1: `famR control 1 = rQ 1 = 2`),
with the zero off the line that the kernel already holds (`zq_offline_zero`, Schema/ZQ/OffZero/SP4.lean :32) carried to the family's
function by `famZeros_control_carrier` (FamZerosControl.lean :40), gives that positivity on classK fails on the arithmetic side with
`famC control` and `famArch control`; by `famC_control_fun` (EF/FamCoeffControl.lean :38) and `famArch_control` (Family.lean :192) this is
the inequality of `zq_weil_positivity_fails` (Schema/Wide/HalfScaleControl.lean :44) word for word (`fam_criterion_control`). That theorem
is not used here: its verdict is reached again from the family's statement, so the same probe that returns positivity at the positive
control (Criterion/PositiveControl.lean) returns its failure here. The zero used is the one the kernel located at an earlier act; nothing
in this file locates a zero or computes at one, and nothing in it proves or refutes the Riemann Hypothesis, or its counterpart, for any
function. It is a statement about the explicit formula of the zeta function of `x² + xy + 6y²` and about no other function.
-/
import SIDEExplicitFormula.Schema.ZQ.Criterion.Criterion
import SIDEExplicitFormula.Schema.ZQ.FamZerosControl
import SIDEExplicitFormula.Schema.ZQ.EF.FamCoeffControl
import SIDEExplicitFormula.Schema.ZQ.OffZero.SP4

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- The control's form represents 1: `famR control 1 = rQ 1 = 2`. -/
theorem famR_control_one_ne_zero : famR control 1 ≠ 0 := by
  rw [famR_control, ZQ.rQ_one]
  norm_num

/-- **A CONTROL**: the family's function at the control's form has a zero off the line, the zero the kernel holds for `ZQ.zqFn`, carried
by `famZeros_control_carrier`. -/
theorem fam_control_offline :
    ∃ ρ ∈ LambdaQZeros (famZqFn control (famShape_of_represents_one control famR_control_one_ne_zero)), ρ.re ≠ 1 / 2 := by
  obtain ⟨ρ₀, h₀, hne⟩ := ZQ.OffZero.zq_offline_zero
  refine ⟨ρ₀, ?_, hne⟩
  show ρ₀ ∈ LambdaQZeros (famZqFn control (famShape_of_a_one_b_one rfl rfl))
  rw [famZeros_control_carrier]
  exact h₀

open scoped ComplexOrder in
/-- **A CONTROL, THE CRITERION READ AT THE CONTROL'S FORM**: it is not the case that `0 ≤ poleTerm k − primeTermQ cQ k + archTermQ k`
for every test function `k` in classK; the inequality of `zq_weil_positivity_fails` (HalfScaleControl.lean :44), word for word, reached
from `fam_criterion_of_represents_one` and the located zero, and not from that theorem. -/
theorem fam_criterion_control :
    ¬ ∀ k : ℝ → ℂ, B321.classK k →
      0 ≤ B321.poleTerm k - primeTermQ (fun n => ZQ.cQ n) k + archTermQ k := by
  intro hpos
  obtain ⟨ρ₀, h₀, hne⟩ := fam_control_offline
  have hall := (fam_criterion_of_represents_one control famR_control_one_ne_zero).mp (by
    rw [famC_control_fun, famArch_control]
    exact hpos)
  exact hne (hall ρ₀ h₀)

end ZQFamily
end Schema
end SIDEExplicitFormula
