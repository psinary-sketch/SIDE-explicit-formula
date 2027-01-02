/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/LastStep/RampTransform.lean
THIS PROGRAMME'S WORK (act b875, ruling (R485)(4)(b), [T](2)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE TRANSFORM OF THE SMOOTHED SUM, BY THE EXCHANGE. For `Re s > 2`, `u ↦ rampQ(e^u)·e^{−su}` is integrable over `u > 0`
(`rampTransform_integrable`), by the growth `|rampQ y| ≤ (Σ u_Q)·y²` of Ramp.lean, and its integral there is the series of the control's
coefficients divided by `s(s − 1)` (`rampTransform`). The steps: for every `u`, `rampQ(e^u)` is the sum over all `n` of
`c(n)·max(e^u/n − 1, 0)`, each term past the floor of `e^u` being `0`; the integral of the norm of the `n`-th term is
`|c(n)|·n^{−σ}/(σ(σ − 1))` by the real form of TermTransform.lean, `σ` the real part of `s`, summable because the series of `c`
converges absolutely from `3/2` on (`cC_summable`); so the sum and the integral are exchanged, and each term's integral is
`c(n)·n^{−s}/(s(s − 1))` by `termTransform`. WHAT IT USES OF THE COEFFICIENTS: their absolute convergence, and that `c(0)` is `0`; no value of a
coefficient at a number greater than `1` and no sign. Nothing here says the archive's argument has an error, locates a zero of ζ or of an
L-function, or proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.LastStep.TermTransform
import SIDEExplicitFormula.Schema.ZQ.LastStep.Ramp

open Set MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace LastStep

/-- The `n`-th term of the smoothed sum against `e^{−su}`. -/
def rampTerm (s : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  (cQ n : ℂ) * (((max (Real.exp u / n - 1) 0 : ℝ) : ℂ) * Complex.exp (-s * u))

theorem rampTerm_zero (s : ℂ) : rampTerm s 0 = 0 := by
  funext u
  unfold rampTerm
  rw [cQ_le_one (Nat.zero_le 1)]
  simp

theorem rampTerm_integrable {s : ℂ} (hs : 1 < s.re) (n : ℕ) : IntegrableOn (rampTerm s n) (Ioi (0 : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [rampTerm_zero]
    exact integrableOn_zero
  · exact (termTransform_integrable hn hs).const_mul _

theorem rampTerm_integral {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), rampTerm s n u = LSeries.term cC s n / (s * (s - 1)) := by
  have hc0 : cC 0 = 0 := by
    show ((cQ 0 : ℝ) : ℂ) = 0
    rw [cQ_le_one (Nat.zero_le 1), Complex.ofReal_zero]
  rw [LSeries.term_def₀ hc0]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [rampTerm_zero]
    simp [hc0]
  · unfold rampTerm
    rw [integral_const_mul, termTransform hn hs]
    show (cQ n : ℂ) * ((n : ℂ) ^ (-s) / (s * (s - 1))) = (cQ n : ℂ) * (n : ℂ) ^ (-s) / (s * (s - 1))
    ring

theorem rampTerm_norm (s : ℂ) (n : ℕ) (u : ℝ) :
    ‖rampTerm s n u‖ = |cQ n| * (max (Real.exp u / n - 1) 0 * Real.exp (-s.re * u)) := by
  unfold rampTerm
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (le_max_right (Real.exp u / n - 1) 0)]
  simp

theorem rampTerm_integral_norm {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), ‖rampTerm s n u‖ = ‖LSeries.term cC s n‖ / (s.re * (s.re - 1)) := by
  simp_rw [rampTerm_norm]
  rw [integral_const_mul, LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cQ_le_one (Nat.zero_le 1), abs_zero, zero_mul, if_pos rfl, zero_div]
  · rw [termTransform_real hn hs, if_neg hn.ne']
    show |cQ n| * ((n : ℝ) ^ (-s.re) / (s.re * (s.re - 1))) = ‖((cQ n : ℝ) : ℂ)‖ / (n : ℝ) ^ s.re / (s.re * (s.re - 1))
    rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg (Nat.cast_nonneg n)]
    ring

/-- The smoothed sum as the sum over all `n` of its terms. -/
theorem rampTerm_tsum (s : ℂ) (u : ℝ) : ∑' n, rampTerm s n u = ((rampQ (Real.exp u) : ℝ) : ℂ) * Complex.exp (-s * u) := by
  rw [tsum_eq_sum (s := Finset.range (⌊Real.exp u⌋₊ + 1))]
  · unfold rampTerm rampQ
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hlt : Real.exp u < ⌊Real.exp u⌋₊ + 1 := Nat.lt_floor_add_one _
    have hle : ((⌊Real.exp u⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at hle
    have hn0 : (0 : ℝ) < n := by linarith [Real.exp_pos u]
    have hd : Real.exp u / n - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hn0]
      linarith
    unfold rampTerm
    rw [max_eq_right hd]
    simp

theorem rampQ_exp_measurable (s : ℂ) :
    AEStronglyMeasurable (fun u : ℝ => ((rampQ (Real.exp u) : ℝ) : ℂ) * Complex.exp (-s * u)) (volume.restrict (Ioi (0 : ℝ))) :=
  ((Complex.measurable_ofReal.comp (rampQ_measurable.comp Real.measurable_exp)).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable

/-- **[T](2), THE SMOOTHED SUM'S TERM IS INTEGRABLE** over `u > 0` where `Re s > 2`. -/
theorem rampTransform_integrable {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (fun u : ℝ => ((rampQ (Real.exp u) : ℝ) : ℂ) * Complex.exp (-s * u)) (Ioi (0 : ℝ)) := by
  have hg : IntegrableOn (fun u : ℝ => (∑' n, uQ n) * Real.exp (-(s.re - 2) * u)) (Ioi (0 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul _
  refine Integrable.mono' hg (rampQ_exp_measurable s) (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_))
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs]
  have he : (-s * (u : ℂ)).re = -s.re * u := by simp
  rw [he]
  have hr := rampQ_abs_le (Real.one_le_exp hu0)
  have hsq : Real.exp u ^ 2 * Real.exp (-s.re * u) = Real.exp (-(s.re - 2) * u) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc |rampQ (Real.exp u)| * Real.exp (-s.re * u) ≤ (∑' n, uQ n) * Real.exp u ^ 2 * Real.exp (-s.re * u) :=
        mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
    _ = (∑' n, uQ n) * Real.exp (-(s.re - 2) * u) := by rw [mul_assoc, hsq]

/-- **[T](2), THE TRANSFORM OF THE SMOOTHED SUM.** -/
theorem rampTransform {s : ℂ} (hs : 2 < s.re) :
    ∫ u in Ioi (0 : ℝ), ((rampQ (Real.exp u) : ℝ) : ℂ) * Complex.exp (-s * u) =
      LSeries (fun n => (cQ n : ℂ)) s / (s * (s - 1)) := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable fun n => ∫ u in Ioi (0 : ℝ), ‖rampTerm s n u‖ := by
    simp_rw [rampTerm_integral_norm hs1]
    exact (summable_norm_iff.mpr (cC_summable (by linarith) : LSeriesSummable cC s)).div_const _
  have hx := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (rampTerm_integrable hs1) hsum
  simp_rw [rampTerm_tsum, rampTerm_integral hs1] at hx
  rw [← hx, tsum_div_const]
  rfl

end LastStep
end ZQ
end Schema
end SIDEExplicitFormula
