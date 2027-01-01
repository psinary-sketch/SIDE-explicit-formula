/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/OffZero/RightOfLine.lean
THIS PROGRAMME'S WORK (act b872, ruling (R482)(4)(c), [T](3) with the control of [T](5)(v)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE BOX TO THE RIGHT OF THE LINE. [T](3)(i) (`half_lt_x0`): the left side `x0` of box A (Box.lean), in which the control's zero is
located, lies to the right of the line, by norm_num at the corner's definition, as the closing step of `carrier_of_box` (Carrier.lean)
has it. [T](3)(ii) (`zq_zero_right_of_line`, `zq_zero_right_of_line_located`): the control's configuration has a point of its carrier
with real part greater than one half, from `zq_offline_zero_located` (Located.lean) and (i), in one statement, and beside it the box's
four inequalities by the corners' names. The box's corners are named here by their names alone, and no value of them is written
([T](5)(v), a control, read by the route check). No evaluation is added: `zq_offline_zero_located` stands as compiled. Nothing here
locates a zero of ζ, of L(s, χ) or of L(s, ψ), and nothing here proves or refutes the Riemann Hypothesis or its counterpart for any
function.
-/
import SIDEExplicitFormula.Schema.ZQ.OffZero.Located

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace OffZero

/-- **[T](3)(i)**: the left side of box A lies to the right of the line. -/
theorem half_lt_x0 : (1 / 2 : ℝ) < x0 := by
  norm_num [x0]

/-- **[T](3)(ii), WITH THE BOX BESIDE IT**: a point of the control's carrier with real part greater than one half, in the closed box
named by its corners. -/
theorem zq_zero_right_of_line_located :
    ∃ ρ ∈ zqZeroConfig.carrier, 1 / 2 < ρ.re ∧ x0 ≤ ρ.re ∧ ρ.re ≤ x1 ∧ y0 ≤ ρ.im ∧ ρ.im ≤ y1 := by
  obtain ⟨ρ, hρ, hx0, hx1, hy0, hy1⟩ := zq_offline_zero_located
  exact ⟨ρ, hρ, lt_of_lt_of_le half_lt_x0 hx0, hx0, hx1, hy0, hy1⟩

/-- **[T](3)(ii)**: the control's configuration has a point of its carrier with real part greater than one half. -/
theorem zq_zero_right_of_line : ∃ ρ ∈ zqZeroConfig.carrier, 1 / 2 < ρ.re := by
  obtain ⟨ρ, hρ, h, _⟩ := zq_zero_right_of_line_located
  exact ⟨ρ, hρ, h⟩

end OffZero
end ZQ
end Schema
end SIDEExplicitFormula
