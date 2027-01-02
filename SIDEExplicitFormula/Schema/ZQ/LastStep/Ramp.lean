/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/LastStep/Ramp.lean
THIS PROGRAMME'S WORK (act b874, ruling (R484)(4)(d), [T](4) and the control [T](7)(iv)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE SMOOTHED SUM AT THE CONTROL, ITS MEASURABILITY AND ITS GROWTH. The constant `κ` is the value at `1` of `E′/E` for `E = −aE`, which is
real (`kappa_real`, since `aE` is real on the real axis); `kappaQ` is its real part. The smoothed sum `rampQ y` is the sum over `n ≤ y` of
the control's coefficient `c(n)` against the ramp `max (y/n − 1) 0`, in the form of the Alpöge archive's `ramp` and `G` for the trivial
character at the commit 3c2640f of its public mirror, with `c(n)` in the place of the von Mangoldt function and `κ` in the place of
Euler's constant (relay data/b874_archive_statements.txt); `GRampQ y := rampQ y − y·log y + (1 + κ)·y` and `gRampQ u := GRampQ (e^u)`.
The first two of the seven conditions are compiled at `gRampQ`: it is measurable (`gRampQ_measurable`), as the pointwise limit of
finite sums each measurable; and `|gRampQ u| ≤ C·e^{2u}` for `u ≥ 0` (`gRampQ_growth`), from `|rampQ y| ≤ (Σ u_Q)·y²` for `y ≥ 1`, the
series `Σ |c(n)|·n^{−3/2}` being summable at the control (`uQ_summable`). Beside them, a control ([T](7)(iv)): `rampQ y = 0` for `y < 2`,
the coefficients at `0` and at `1` being `0` by the recursion's opening case. WHAT IT USES OF THE CONTROL: the coefficients `cQ`, the
summability of `u_Q`, and that `aE` is real on the real axis; no zero. WHICH OF THE SEVEN IT REACHES: `meas` and `growth`, at the
control. Nothing here says the archive's argument has an error, locates a zero of ζ or of an L-function, or proves or refutes the
Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.LastStep.PoleSide
import SIDEExplicitFormula.Schema.ZQ.LogDeriv

open Filter Topology Set MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace LastStep

/-- `−aE` is real on the real axis. -/
theorem negAE_real (x : ℝ) : (negAE (x : ℂ)).im = 0 := by
  by_cases hx : x = 1
  · subst hx
    rw [Complex.ofReal_one]
    unfold negAE
    rw [aE_one, neg_neg, qBase_eq, Complex.ofReal_im]
  · have hx' : (x : ℂ) ≠ 1 := by exact_mod_cast hx
    rw [negAE_eq hx', Complex.mul_im, zqFn_real x hx]
    simp

theorem negAE_one : negAE 1 = (lam : ℂ) := by
  unfold negAE
  rw [aE_one, neg_neg, qBase_eq]

/-- **[T](4)(i), κ IS REAL**: `E′/E(1)` is real for `E = −aE`. -/
theorem kappa_real : (deriv negAE 1 / negAE 1).im = 0 := by
  have hd : HasDerivAt (fun z => Complex.I * negAE z) (Complex.I * deriv negAE 1) ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]
    exact (negAE_differentiable 1).hasDerivAt.const_mul Complex.I
  have hr : HasDerivAt (fun x : ℝ => (Complex.I * negAE x).re) (Complex.I * deriv negAE 1).re 1 := hd.real_of_complex
  have h0 : (fun x : ℝ => (Complex.I * negAE x).re) = fun _ => 0 := by
    funext x
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, negAE_real x]
    ring
  rw [h0] at hr
  have hu := hr.unique (hasDerivAt_const (1 : ℝ) (0 : ℝ))
  rw [Complex.mul_re, Complex.I_re, Complex.I_im] at hu
  have him : (deriv negAE 1).im = 0 := by linarith
  rw [negAE_one, Complex.div_ofReal_im, him, zero_div]

/-- **κ**, the real part of `E′/E(1)`. -/
def kappaQ : ℝ := (deriv negAE 1 / negAE 1).re

theorem kappaQ_eq : ((kappaQ : ℝ) : ℂ) = deriv negAE 1 / negAE 1 :=
  Complex.ext (by simp [kappaQ]) (by rw [Complex.ofReal_im, kappa_real])

/-- **THE SMOOTHED SUM** of the control's coefficients. -/
def rampQ (y : ℝ) : ℝ := ∑ n ∈ Finset.range (⌊y⌋₊ + 1), cQ n * max (y / n - 1) 0

/-- The smoothed sum with the archive's main term. -/
def GRampQ (y : ℝ) : ℝ := rampQ y - y * Real.log y + (1 + kappaQ) * y

/-- In the variable `u = log y`. -/
def gRampQ (u : ℝ) : ℝ := GRampQ (Real.exp u)

/-- **A CONTROL, [T](7)(iv)**: the smoothed sum is `0` below `2`. -/
theorem rampQ_lt_two {y : ℝ} (hy : y < 2) : rampQ y = 0 := by
  unfold rampQ
  apply Finset.sum_eq_zero
  intro n hn
  have hf : ⌊y⌋₊ < 2 := (Nat.floor_lt' (by norm_num : (2 : ℕ) ≠ 0)).mpr (by exact_mod_cast hy)
  have h1 : n ≤ 1 := by
    rw [Finset.mem_range] at hn
    omega
  rw [cQ_le_one h1, zero_mul]

/-- Any longer range gives the same sum. -/
theorem rampQ_eq_partial {y : ℝ} {N : ℕ} (hN : ⌊y⌋₊ + 1 ≤ N) :
    ∑ n ∈ Finset.range N, cQ n * max (y / n - 1) 0 = rampQ y := by
  unfold rampQ
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro n _ hn'
  rw [Finset.mem_range, not_lt] at hn'
  have hlt : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have hle : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
  push_cast at hle
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd : y / n - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hn0]
    linarith
  rw [max_eq_right hd, mul_zero]

/-- **THE SMOOTHED SUM IS MEASURABLE.** -/
theorem rampQ_measurable : Measurable rampQ := by
  have hf : ∀ N : ℕ, Measurable (fun y : ℝ => ∑ n ∈ Finset.range N, cQ n * max (y / n - 1) 0) := by
    intro N
    exact Finset.measurable_sum _ (fun n _ =>
      measurable_const.mul (((measurable_id.div_const _).sub_const 1).max measurable_const))
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun y => ?_)
  exact tendsto_atTop_of_eventually_const (i₀ := ⌊y⌋₊ + 1) (fun N hN => rampQ_eq_partial hN)

theorem GRampQ_measurable : Measurable GRampQ :=
  (rampQ_measurable.sub (measurable_id.mul Real.measurable_log)).add (measurable_const.mul measurable_id)

/-- **[T](4)(iii), THE FIRST CONDITION** (`meas`). -/
theorem gRampQ_measurable : Measurable gRampQ :=
  GRampQ_measurable.comp Real.measurable_exp

/-- A term of the smoothed sum, bounded by `u_Q(n)·y²`. -/
theorem ramp_term_le {y : ℝ} (hy : 1 ≤ y) {n : ℕ} (hn : n ∈ Finset.range (⌊y⌋₊ + 1)) :
    |cQ n * max (y / n - 1) 0| ≤ uQ n * y ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [cQ_le_one (Nat.zero_le 1), zero_mul, abs_zero]
    exact mul_nonneg (uQ_nonneg 0) (sq_nonneg y)
  · have hnf : n ≤ ⌊y⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp hnf
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hpos
    have hn0 : (0 : ℝ) < n := by linarith
    have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
    have hs : Real.sqrt n ≤ y := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hm : max (y / n - 1) 0 ≤ y / n := max_le (by linarith) (div_nonneg (by linarith) hn0.le)
    have hr : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [abs_mul, abs_of_nonneg (le_max_right (y / n - 1) 0)]
    unfold uQ
    rw [hr]
    have e : y / n * (n * Real.sqrt n) = y * Real.sqrt n := by
      field_simp
      try ring
    calc |cQ n| * max (y / n - 1) 0 ≤ |cQ n| * (y / n) := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ ≤ |cQ n| / (n * Real.sqrt n) * y ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hn0 hsq), mul_assoc, e]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)

/-- **THE SMOOTHED SUM GROWS AT MOST AS `y²`.** -/
theorem rampQ_abs_le {y : ℝ} (hy : 1 ≤ y) : |rampQ y| ≤ (∑' n, uQ n) * y ^ 2 := by
  have hsum := uQ_summable vQ_summable
  unfold rampQ
  calc |∑ n ∈ Finset.range (⌊y⌋₊ + 1), cQ n * max (y / n - 1) 0|
      ≤ ∑ n ∈ Finset.range (⌊y⌋₊ + 1), |cQ n * max (y / n - 1) 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (⌊y⌋₊ + 1), uQ n * y ^ 2 := Finset.sum_le_sum (fun n hn => ramp_term_le hy hn)
    _ = (∑ n ∈ Finset.range (⌊y⌋₊ + 1), uQ n) * y ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' n, uQ n) * y ^ 2 :=
        mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ (fun n _ => uQ_nonneg n)) (sq_nonneg y)

/-- **[T](4)(iv), THE SECOND CONDITION** (`growth`). -/
theorem gRampQ_growth : ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |gRampQ u| ≤ C * Real.exp (2 * u) := by
  refine ⟨(∑' n, uQ n) + 1 + |1 + kappaQ|, fun u hu => ?_⟩
  have hy2 : Real.exp (2 * u) = Real.exp u ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  unfold gRampQ GRampQ
  rw [hy2]
  set y := Real.exp u with hy
  have hy1 : 1 ≤ y := Real.one_le_exp hu
  have hlog : |y * Real.log y| ≤ y ^ 2 := by
    have h0 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have h1 : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [abs_of_nonneg (mul_nonneg (by linarith) h0)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ y)]
  have hlin : |(1 + kappaQ) * y| ≤ |1 + kappaQ| * y ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  have hr := rampQ_abs_le hy1
  obtain ⟨a1, a2⟩ := abs_le.mp hr
  obtain ⟨b1, b2⟩ := abs_le.mp hlog
  obtain ⟨c1, c2⟩ := abs_le.mp hlin
  rw [abs_le]
  constructor <;> nlinarith

end LastStep
end ZQ
end Schema
end SIDEExplicitFormula
