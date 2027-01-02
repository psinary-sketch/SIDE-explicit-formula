/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/LastStep/Assembled.lean
THIS PROGRAMME'S WORK (act b875, ruling (R485)(4)(d), [T](4)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE SEVEN IN ONE STATEMENT, AND THE STATEMENT ON THE BOUND. The seven conditions of LastStepConditions (Conditions.lean, the archive's
`PoleData` restated from its public mirror at the commit 3c2640f) hold at the control's `gRampQ`, `PhiQ` and `zqPosZeros`
(`zq_lastStepConditions`): `meas` and `growth` from Ramp.lean, `laplace` from Transform.lean, and `pos`, `diff`, `iso` and `pole` from
PoleSide.lean. On one premise, named, the statement `ArchiveLastStep` of the archive's last step (Conditions.lean), the window bound
fails at the exponent `1/2` for every width (`zq_not_windowBound`), because the set holds the point to the right of the line that
`zq_zero_right_of_line` gives, reached through `zqPosZeros_right_of_line` by its name. The premise is neither proved nor assumed in this
kernel: the second statement is graded INTERFACES. No numeral of the box is written. Nothing here says the archive's argument has an
error, locates a zero of ζ or of an L-function, or proves or refutes the Riemann Hypothesis or its counterpart for any function; the one
zero it names is the one `zq_zero_right_of_line` already names.
-/
import SIDEExplicitFormula.Schema.ZQ.LastStep.Transform

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace LastStep

/-- **[T](4)(i), THE SEVEN CONDITIONS AT THE CONTROL.** -/
theorem zq_lastStepConditions : LastStepConditions gRampQ PhiQ zqPosZeros where
  meas := gRampQ_measurable
  growth := gRampQ_growth
  laplace := zq_laplace
  pos := zq_poleSide.1
  diff := zq_poleSide.2.1
  iso := zq_poleSide.2.2.1
  pole := zq_poleSide.2.2.2

/-- **[T](4)(ii), ON THE ONE NAMED PREMISE**: where the archive's last step holds, the window bound fails at the control at `1/2`. -/
theorem zq_not_windowBound : ArchiveLastStep → ∀ δ : ℝ, 0 < δ → ¬ WindowBound gRampQ (1 / 2) δ := by
  intro hA δ hδ hW
  obtain ⟨ρ, hρ, hre⟩ := zqPosZeros_right_of_line
  have h := hA gRampQ PhiQ zqPosZeros (1 / 2) δ zq_lastStepConditions (by norm_num) (by norm_num) hδ hW ρ hρ
  linarith

end LastStep
end ZQ
end Schema
end SIDEExplicitFormula
