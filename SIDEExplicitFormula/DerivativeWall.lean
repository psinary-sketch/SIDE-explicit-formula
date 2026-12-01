/-
SIDE-explicit-formula -- SIDEExplicitFormula/DerivativeWall.lean
THIS PROGRAMME'S WORK (act b774, ruling (R384)(4), clauses (L)(e) and (L)(f)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

From the navigator's draft of the derivative clause typed as a zero-free line for the derivative of zeta (26 and 27
November 2026, not compiled there), read as a proposal.

ROW 4, THE PENCIL. Two functions real on the line, `A` and `B`, and the member `A + lam * B`. At a point where `B` does
not vanish, the member and its derivative both vanish exactly when the Wronskian `A' * B - A * B'` vanishes there and
`lam = -A / B`, so the double zeros of every member are the zeros of one real function. Stated as real arithmetic at one
point: `wronskianAt`, `pencil_double_zero_iff`, `simple_zero_iff_wronskian_ne`.

FROM THE DRAFT'S OPENING SECTION: the point `linePt t` of the critical line and `SpiraStatement`, a definition (Spira's
statement on the line: a zero of the derivative of zeta on the line is a zero of zeta). The draft's five statements on the
premises `SpeiserStatement`, `SpiraStatement` and `RiemannHypothesis` are not taken here.

NOTHING HERE PROVES SIMPLICITY OR RH, OR LOCATES ANY ZERO.
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section

namespace SIDEExplicitFormula
namespace DerivativeWall

open Complex

/-- The point `1/2 + i t` of the critical line. -/
def linePt (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I

/-- **Spira's statement on the line**, as a definition: a zero of the derivative of `riemannZeta` on the critical line
is a zero of `riemannZeta`. -/
def SpiraStatement : Prop :=
  ∀ t : ℝ, deriv riemannZeta (linePt t) = 0 → riemannZeta (linePt t) = 0

/-! ## The pencil: where a member has a double zero on the line

Two functions real on the line, `A` and `B`, and the member `A + lam * B`. A point of the line where `B` does not
vanish is a double zero of the member exactly when the quotient `A / B` takes the value `-lam` there with derivative
zero; equivalently, when the Wronskian `A' * B - A * B'` vanishes there and `lam = -A / B`. So the double zeros of
every member are the zeros of one real function, and a pair of zeros leaving the line passes through one. -/

/-- The Wronskian of two real functions with given derivatives at a point. -/
def wronskianAt (a a' b b' : ℝ) : ℝ := a' * b - a * b'

/-- **The double zero of a member of the pencil**, as real arithmetic at one point: with `b ≠ 0`, the member and its
derivative both vanish exactly when the Wronskian vanishes and `lam = -a / b`. -/
theorem pencil_double_zero_iff (a a' b b' lam : ℝ) (hb : b ≠ 0) :
    (a + lam * b = 0 ∧ a' + lam * b' = 0) ↔ (wronskianAt a a' b b' = 0 ∧ lam = -a / b) := by
  unfold wronskianAt
  have hinv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  constructor
  · rintro ⟨h1, h2⟩
    have hlam : lam = -a / b := by
      rw [eq_div_iff hb]
      linarith
    refine ⟨?_, hlam⟩
    linear_combination b * h2 - b' * h1
  · rintro ⟨hw, hlam⟩
    subst hlam
    refine ⟨?_, ?_⟩
    · linear_combination (-a) * hinv
    · linear_combination b⁻¹ * hw - a' * hinv

/-- **A zero of `A` is simple exactly when the Wronskian does not vanish there**, where `B` does not vanish. -/
theorem simple_zero_iff_wronskian_ne (a' b b' : ℝ) (hb : b ≠ 0) :
    a' ≠ 0 ↔ wronskianAt 0 a' b b' ≠ 0 := by
  unfold wronskianAt
  simp only [zero_mul, sub_zero]
  exact ⟨fun h => mul_ne_zero h hb, fun h => left_ne_zero_of_mul h⟩

end DerivativeWall
end SIDEExplicitFormula
