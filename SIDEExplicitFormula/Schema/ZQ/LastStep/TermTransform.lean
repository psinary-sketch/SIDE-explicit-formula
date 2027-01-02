/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/LastStep/TermTransform.lean
THIS PROGRAMME'S WORK (act b875, ruling (R485)(4)(a), [T](1) and the control [T](5)(i)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE TRANSFORM OF ONE TERM. For a whole number `n ≥ 1` and `Re s > 1`, the function `u ↦ max(e^u/n − 1, 0)·e^{−su}` is integrable over
`u > 0` (`termTransform_integrable`) and its integral there is `n^{−s}/(s(s − 1))` (`termTransform`): the term is `0` for `u ≤ log n`
and `e^{(1−s)u}/n − e^{−su}` beyond, whose integrals from `log n` are `n^{−s}/(s − 1)` and `n^{−s}/s`. Beside it, for the exchange of
the next group, the real form (`termTransform_real`): for real `σ > 1` the integral of `max(e^u/n − 1, 0)·e^{−σu}` is
`n^{−σ}/(σ(σ − 1))`. A control ([T](5)(i)): at `n = 1` and `s = 2` the integral is `1/2` (`termTransform_one_two`). The file imports
the library alone and names no object of the control. WHAT IT DOES NOT SAY: anything of a coefficient. Nothing here says the archive's
argument has an error, locates a zero of ζ or of an L-function, or proves or refutes the Riemann Hypothesis or its counterpart for any
function.
-/
import Mathlib

open Set MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace LastStep

/-- The term's exponential part beyond `log n`. -/
def termExp (n : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  Complex.exp ((1 - s) * u) / n - Complex.exp (-s * u)

/-- The term, as the indicator of `u > log n` against its exponential part. -/
theorem term_eq_indicator {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (fun u : ℝ => ((max (Real.exp u / n - 1) 0 : ℝ) : ℂ) * Complex.exp (-s * u)) =
      Set.indicator (Ioi (Real.log n)) (termExp n s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  funext u
  by_cases hu : Real.log n < u
  · rw [Set.indicator_of_mem (show u ∈ Ioi (Real.log n) from hu)]
    have he : (n : ℝ) < Real.exp u := by
      rw [← Real.exp_log hn0]
      exact Real.exp_lt_exp.mpr hu
    have hpos : 0 < Real.exp u / n - 1 := by
      rw [sub_pos, one_lt_div hn0]
      exact he
    rw [max_eq_left hpos.le]
    unfold termExp
    have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have h1 : Complex.exp ((1 - s) * u) = Complex.exp (u : ℂ) * Complex.exp (-s * u) := by
      rw [← Complex.exp_add]
      ring_nf
    rw [h1]
    push_cast
    field_simp
  · rw [Set.indicator_of_notMem (show u ∉ Ioi (Real.log n) from hu)]
    have he : Real.exp u ≤ n := by
      rw [← Real.exp_log hn0]
      exact Real.exp_le_exp.mpr (not_lt.mp hu)
    have hnp : Real.exp u / n - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hn0]
      exact he
    rw [max_eq_right hnp]
    simp

theorem termExp_integrableOn (n : ℕ) {s : ℂ} (hs : 1 < s.re) (a : ℝ) : IntegrableOn (termExp n s) (Ioi a) := by
  have h1 : (1 - s).re < 0 := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have h2 : (-s).re < 0 := by
    rw [Complex.neg_re]
    linarith
  exact ((integrableOn_exp_mul_complex_Ioi h1 a).div_const _).sub (integrableOn_exp_mul_complex_Ioi h2 a)

/-- **[T](1), THE TERM IS INTEGRABLE** over `u > 0`. -/
theorem termTransform_integrable {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => ((max (Real.exp u / n - 1) 0 : ℝ) : ℂ) * Complex.exp (-s * u)) (Ioi (0 : ℝ)) := by
  rw [term_eq_indicator hn s]
  exact ((termExp_integrableOn n hs _).integrable_indicator measurableSet_Ioi).integrableOn

/-- **[T](1), THE TRANSFORM OF ONE TERM.** -/
theorem termTransform {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    ∫ u in Ioi (0 : ℝ), ((max (Real.exp u / n - 1) 0 : ℝ) : ℂ) * Complex.exp (-s * u) =
      (n : ℂ) ^ (-s) / (s * (s - 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have ha : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h1 : (1 - s).re < 0 := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have h2 : (-s).re < 0 := by
    rw [Complex.neg_re]
    linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := sub_eq_zero.mp h
    rw [this, Complex.one_re] at hs
    exact lt_irrefl _ hs
  have h1s : 1 - s ≠ 0 := by
    intro h
    exact hs1 (by rw [← neg_sub, h, neg_zero])
  rw [term_eq_indicator hn s, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right ha]
  unfold termExp
  rw [integral_sub ((integrableOn_exp_mul_complex_Ioi h1 _).div_const _) (integrableOn_exp_mul_complex_Ioi h2 _),
    integral_div, integral_exp_mul_complex_Ioi h1, integral_exp_mul_complex_Ioi h2]
  have hL : ((Real.log n : ℝ) : ℂ) = Complex.log n := by
    rw [Complex.ofReal_log hn0.le, Complex.ofReal_natCast]
  have hE : Complex.exp ((1 - s) * (Real.log n : ℝ)) = n * (n : ℂ) ^ (-s) := by
    rw [hL, Complex.cpow_def_of_ne_zero hn0', sub_mul, one_mul, Complex.exp_sub, Complex.exp_log hn0', mul_neg, Complex.exp_neg,
      mul_comm (Complex.log (n : ℂ)) s]
    try ring
  have hF : Complex.exp (-s * (Real.log n : ℝ)) = (n : ℂ) ^ (-s) := by
    rw [hL, Complex.cpow_def_of_ne_zero hn0', mul_comm (-s)]
  rw [hE, hF]
  field_simp
  ring

/-- **[T](1), THE REAL FORM**, for the exchange: for real `σ > 1`, the integral of `max(e^u/n − 1, 0)·e^{−σu}` over `u > 0`. -/
theorem termTransform_real {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 1 < σ) :
    ∫ u in Ioi (0 : ℝ), max (Real.exp u / n - 1) 0 * Real.exp (-σ * u) = (n : ℝ) ^ (-σ) / (σ * (σ - 1)) := by
  have hc := termTransform hn (s := (σ : ℂ)) (by rw [Complex.ofReal_re]; exact hσ)
  have hf : (fun u : ℝ => ((max (Real.exp u / n - 1) 0 : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * u)) =
      fun u : ℝ => ((max (Real.exp u / n - 1) 0 * Real.exp (-σ * u) : ℝ) : ℂ) := by
    funext u
    push_cast
    rfl
  rw [hf, integral_complex_ofReal] at hc
  have hr : ((n : ℂ) ^ (-(σ : ℂ)) / ((σ : ℂ) * ((σ : ℂ) - 1))) = (((n : ℝ) ^ (-σ) / (σ * (σ - 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    try ring
  rw [hr] at hc
  exact_mod_cast hc

/-- **A CONTROL, [T](5)(i)**: at `n = 1` and `s = 2` the transform is `1/2`. -/
theorem termTransform_one_two :
    ∫ u in Ioi (0 : ℝ), ((max (Real.exp u / (1 : ℕ) - 1) 0 : ℝ) : ℂ) * Complex.exp (-(2 : ℂ) * u) = 1 / 2 := by
  rw [termTransform le_rfl (by norm_num)]
  norm_num

end LastStep
end ZQ
end Schema
end SIDEExplicitFormula
