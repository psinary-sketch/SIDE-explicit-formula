/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/LastStep/PoleSide.lean
THIS PROGRAMME'S WORK (act b874, ruling (R484)(4)(c), [T](3) and the control [T](7)(iii)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE FOUR CONDITIONS ON THE SIDE OF THE POLES, AT THE CONTROL. The set `zqPosZeros` is the zeros of the entire function `aE` with positive
real part, which are the zeros of Z_Q with positive real part (`mem_zqPosZeros_iff`); the transform `PhiQ` is the pole shape of
PoleShape.lean at `E = −aE`, which is `(s − 1)·Z_Q(s)` off `1` (`negAE_eq`), and at `k = 1`. At them the conditions `pos`, `diff`, `iso`
and `pole` of LastStepConditions (Conditions.lean, the archive's `PoleData` restated from the Alpöge archive's public mirror at the commit
3c2640f) are compiled, the fourth to the seventh, in one statement (`zq_poleSide`): a point of the set has positive real part; `PhiQ` is
differentiable on the right half-plane off the set; the set has no accumulation point there; and at each of its points `PhiQ` has a simple
pole with coefficient `−m/(ρ(ρ − 1))`, `m ≥ 1`, real and positive where the point is real, since a real zero lies in `(0, 1)` by
`zq_ne_zero_of_real_one_lt`. Beside them, a control ([T](7)(iii)): the set holds the point to the right of the line that
`zq_zero_right_of_line` gives, reached by its name, no numeral of the box written. WHAT IT USES OF THE CONTROL: that `aE` is entire, its
value at `1`, the absence of a zero on the real axis beyond `1`, the membership of the configuration's carrier and the zero to the right of
the line; no coefficient. WHICH OF THE SEVEN IT REACHES: `pos`, `diff`, `iso` and `pole`, at the control. Nothing here says the archive's
argument has an error, locates a zero of ζ or of an L-function, or proves or refutes the Riemann Hypothesis or its counterpart for any
function; the one zero it names is the one `zq_zero_right_of_line` already names.
-/
import SIDEExplicitFormula.Schema.ZQ.LastStep.Conditions
import SIDEExplicitFormula.Schema.ZQ.LastStep.PoleShape
import SIDEExplicitFormula.Schema.ZQ.Zeros
import SIDEExplicitFormula.Schema.ZQ.RealAxis
import SIDEExplicitFormula.Schema.ZQ.OffZero.RightOfLine

open Filter Topology Set

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace LastStep

/-- **THE SET**: the zeros of `aE` with positive real part. -/
def zqPosZeros : Set ℂ := {ρ : ℂ | 0 < ρ.re ∧ aE ρ = 0}

/-- `−aE`, which is `(s − 1)·Z_Q(s)` off `1`. -/
def negAE (s : ℂ) : ℂ := -aE s

theorem negAE_differentiable : Differentiable ℂ negAE := aE_differentiable.neg

theorem negAE_one_ne : negAE 1 ≠ 0 := by
  unfold negAE
  rw [aE_one, neg_neg]
  exact qBase_ne

theorem negAE_eq {s : ℂ} (hs : s ≠ 1) : negAE s = (s - 1) * zqFn s := by
  unfold negAE
  rw [aE_eq hs]
  ring

theorem negAE_eq_zero_iff {s : ℂ} : negAE s = 0 ↔ aE s = 0 := neg_eq_zero

/-- **THE TRANSFORM**: the pole shape of PoleShape.lean at `E = −aE` and `k = 1`. -/
def PhiQ : ℂ → ℂ := polePhi negAE 1

/-- Off `1`, `PhiQ` is `−[E′/E(s) − s·E′/E(1) + (1 − s)]/(s(s − 1))` at `E = −aE`. -/
theorem PhiQ_eq {s : ℂ} (hs : s ≠ 1) :
    PhiQ s = -(deriv negAE s / negAE s - s * (deriv negAE 1 / negAE 1) + 1 * (1 - s)) / (s * (s - 1)) :=
  polePhi_eq 1 hs

/-- **[T](3)(i)**: the set is the zeros of Z_Q with positive real part. -/
theorem mem_zqPosZeros_iff {ρ : ℂ} : ρ ∈ zqPosZeros ↔ 0 < ρ.re ∧ ρ ≠ 1 ∧ zqFn ρ = 0 := by
  constructor
  · rintro ⟨h0, ha⟩
    have h1 : ρ ≠ 1 := by
      rintro rfl
      rw [aE_one] at ha
      exact qBase_ne (neg_eq_zero.mp ha)
    refine ⟨h0, h1, ?_⟩
    rw [aE_eq h1] at ha
    exact (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr h1.symm)
  · rintro ⟨h0, h1, hz⟩
    exact ⟨h0, by rw [aE_eq h1, hz, mul_zero]⟩

/-- **THE FOURTH CONDITION** (`pos`). -/
theorem zqPosZeros_pos : ∀ ρ ∈ zqPosZeros, 0 < ρ.re := fun _ h => h.1

/-- **THE FIFTH CONDITION** (`diff`): `PhiQ` is differentiable on the right half-plane off the set. -/
theorem PhiQ_diff : DifferentiableOn ℂ PhiQ ({s : ℂ | 0 < s.re} \ zqPosZeros) := by
  rintro s ⟨hs, hn⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have ha : aE s ≠ 0 := fun h => hn ⟨hs, h⟩
  have hE : negAE s ≠ 0 := fun h => ha (negAE_eq_zero_iff.mp h)
  exact (polePhi_analyticAt negAE_differentiable negAE_one_ne 1 hs0 hE).differentiableAt.differentiableWithinAt

/-- **THE SIXTH CONDITION** (`iso`): the set has no accumulation point in the right half-plane. -/
theorem zqPosZeros_iso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ zqPosZeros := by
  intro z _
  filter_upwards [entire_zeros_isolated negAE_differentiable negAE_one_ne z] with w hw
  exact fun h => hw (negAE_eq_zero_iff.mpr h.2)

/-- A real point of the set lies in `(0, 1)`. -/
theorem zqPosZeros_real_lt_one : ∀ x : ℝ, (x : ℂ) ∈ zqPosZeros → 0 < x ∧ x < 1 := by
  intro x h
  obtain ⟨h0, h1, hz⟩ := mem_zqPosZeros_iff.mp h
  rw [Complex.ofReal_re] at h0
  refine ⟨h0, ?_⟩
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact hx
  · exact absurd (by rw [hx, Complex.ofReal_one]) h1
  · exact absurd hz (zq_ne_zero_of_real_one_lt x hx)

/-- **THE SEVENTH CONDITION** (`pole`): at each point of the set, a simple pole with coefficient `−m/(ρ(ρ − 1))`, `m ≥ 1`, real and
positive where the point is real. -/
theorem PhiQ_pole : ∀ ρ ∈ zqPosZeros, ∃ c : ℂ, c ≠ 0 ∧ (ρ.im = 0 → 0 < c.re ∧ c.im = 0) ∧
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ, PhiQ s = c / (s - ρ) + h s := by
  intro ρ hρ
  have h0 : ρ ≠ 0 := by
    rintro rfl
    simp [zqPosZeros] at hρ
  have h1 : ρ ≠ 1 := (mem_zqPosZeros_iff.mp hρ).2.1
  obtain ⟨m, hm, h, hh, hev⟩ := polePhi_pole negAE_differentiable negAE_one_ne 1 h0 (negAE_eq_zero_iff.mpr hρ.2)
  have hq : ρ * (ρ - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  refine ⟨(m : ℂ) * (-1 / (ρ * (ρ - 1))), mul_ne_zero (Nat.cast_ne_zero.mpr hm) (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hq),
    fun him => ?_, h, hh, hev⟩
  have hρx : ρ = ((ρ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hx := zqPosZeros_real_lt_one ρ.re (by rw [← hρx]; exact hρ)
  have hneg : ρ.re * (ρ.re - 1) < 0 := mul_neg_of_pos_of_neg hx.1 (by linarith [hx.2])
  have hpos : 0 < (m : ℝ) * (-1 / (ρ.re * (ρ.re - 1))) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (div_pos_of_neg_of_neg (by norm_num) hneg)
  have e : (m : ℂ) * (-1 / (ρ * (ρ - 1))) = (((m : ℝ) * (-1 / (ρ.re * (ρ.re - 1))) : ℝ) : ℂ) := by
    conv_lhs => rw [hρx]
    push_cast
    try ring
  rw [e, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hpos, rfl⟩

/-- **THE FOUR CONDITIONS ON THE SIDE OF THE POLES, AT THE CONTROL** ([T](3)(vii)), in the words of the fields `pos`, `diff`, `iso` and
`pole` of `LastStepConditions` at `PhiQ` and `zqPosZeros`. -/
theorem zq_poleSide :
    (∀ ρ ∈ zqPosZeros, 0 < ρ.re) ∧
    DifferentiableOn ℂ PhiQ ({s : ℂ | 0 < s.re} \ zqPosZeros) ∧
    (∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ zqPosZeros) ∧
    (∀ ρ ∈ zqPosZeros, ∃ c : ℂ, c ≠ 0 ∧ (ρ.im = 0 → 0 < c.re ∧ c.im = 0) ∧
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ, PhiQ s = c / (s - ρ) + h s) :=
  ⟨zqPosZeros_pos, PhiQ_diff, zqPosZeros_iso, PhiQ_pole⟩

/-- **A CONTROL, [T](7)(iii)**: the set holds the zero to the right of the line, reached through `zq_zero_right_of_line` by its name. -/
theorem zqPosZeros_right_of_line : ∃ ρ ∈ zqPosZeros, 1 / 2 < ρ.re := by
  obtain ⟨ρ, hρ, hre⟩ := OffZero.zq_zero_right_of_line
  obtain ⟨_, h1, _, hz⟩ := mem_C hρ
  exact ⟨ρ, mem_zqPosZeros_iff.mpr ⟨by linarith, h1, hz⟩, hre⟩

end LastStep
end ZQ
end Schema
end SIDEExplicitFormula
