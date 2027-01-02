/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/LastStep/Transform.lean
THIS PROGRAMME'S WORK (act b875, ruling (R485)(4)(c), [T](3) and the control [T](5)(ii)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE TRANSFORM'S IDENTITY AT THE CONTROL, THE THIRD CONDITION. For `Re s > 2`, `PhiQ s` is the integral over `u > 0` of `gRampQ u · e^{−su}`
(`zq_laplace`), the field `laplace` of LastStepConditions (Conditions.lean) at `gRampQ` and `PhiQ`, word for word. The steps: the main
terms' transforms, `∫ u·e^{−(s−1)u} = 1/(s − 1)²` (`mainTerm_log`, by the fundamental theorem on `u > 0`) and `∫ e^{−(s−1)u} = 1/(s − 1)`
(`mainTerm_lin`); the smoothed sum's transform of RampTransform.lean; `E′/E = 1/(s − 1) + Z_Q′/Z_Q` for `E = −aE` where `Re s ≥ 3/2`
(`negAE_logDeriv`, from `negAE_eq`, the control's function having no zero there by `zq_ne_zero_of_three_halves_le`); the series of `c` as
`−Z_Q′/Z_Q` there (`zq_logDeriv`); and the algebra, both sides giving the series over `s(s − 1)` plus `(s − 2)/(s − 1)²` less the
constant's part. A control ([T](5)(ii)): the algebra at `s = 3`, the main part of each side `1/4` (`mainPart_three`). WHAT IT USES OF THE
CONTROL: the series of its coefficients and its logarithmic derivative where `Re s ≥ 3/2`, and the form of `E` off `1`; no zero and no
value of a coefficient. Nothing here says the archive's argument has an error, locates a zero of ζ or of an L-function, or proves or
refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.LastStep.RampTransform

open Set MeasureTheory Filter Topology

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace LastStep

/-- The antiderivative of `u·e^{−wu}`. -/
theorem hasDerivAt_mainLog {w : ℂ} (hw : w ≠ 0) (x : ℝ) :
    HasDerivAt (fun u : ℝ => -((u : ℂ) / w + 1 / w ^ 2) * Complex.exp (-w * u)) ((x : ℂ) * Complex.exp (-w * x)) x := by
  have hA : HasDerivAt (fun z : ℂ => -(z / w + 1 / w ^ 2)) (-(1 / w)) (x : ℂ) := by
    have h := ((hasDerivAt_id' (x : ℂ)).div_const w).add_const (1 / w ^ 2)
    exact h.neg
  have hE : HasDerivAt (fun z : ℂ => Complex.exp (-w * z)) (Complex.exp (-w * x) * (-w)) (x : ℂ) := by
    have h := (hasDerivAt_id' (x : ℂ)).const_mul (-w)
    exact h.cexp.congr_deriv (by ring)
  have hM := (hA.mul hE).congr_deriv (show -(1 / w) * Complex.exp (-w * x) + -((x : ℂ) / w + 1 / w ^ 2) * (Complex.exp (-w * x) * (-w))
      = (x : ℂ) * Complex.exp (-w * x) by field_simp; ring)
  exact hM.comp_ofReal

theorem norm_mainLog_le {w : ℂ} {u : ℝ} (hu : 0 ≤ u) :
    ‖(u : ℂ) * Complex.exp (-w * u)‖ ≤ Real.exp (-(w.re - 1) * u) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, Complex.norm_exp]
  have he : (-w * (u : ℂ)).re = -w.re * u := by simp
  rw [he]
  have hx : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc u * Real.exp (-w.re * u) ≤ Real.exp u * Real.exp (-w.re * u) := mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (-(w.re - 1) * u) := by rw [← Real.exp_add]; ring_nf

theorem mainLog_integrable {w : ℂ} (hw : 1 < w.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) * Complex.exp (-w * u)) (Ioi (0 : ℝ)) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 (by linarith : (0 : ℝ) < w.re - 1))
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_))
  exact norm_mainLog_le (le_of_lt hu)

theorem mainLog_tendsto {w : ℂ} (hw : 1 < w.re) :
    Tendsto (fun u : ℝ => -((u : ℂ) / w + 1 / w ^ 2) * Complex.exp (-w * u)) atTop (𝓝 0) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
    linarith
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set C : ℝ := 1 / ‖w‖ + 1 / ‖w‖ ^ 2
  have hb : Tendsto (fun u : ℝ => C * Real.exp (-(w.re - 1) * u)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(w.re - 1) < 0))).const_mul C
    simpa using h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall (fun u => norm_nonneg _)) ?_ hb)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [norm_mul, norm_neg, Complex.norm_exp]
  have he : (-w * (u : ℂ)).re = -w.re * u := by simp
  rw [he]
  have hx : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hnorm : ‖(u : ℂ) / w + 1 / w ^ 2‖ ≤ C * Real.exp u := by
    calc ‖(u : ℂ) / w + 1 / w ^ 2‖ ≤ ‖(u : ℂ) / w‖ + ‖1 / w ^ 2‖ := norm_add_le _ _
      _ = u / ‖w‖ + 1 / ‖w‖ ^ 2 := by
        rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, norm_one, norm_pow]
      _ ≤ Real.exp u / ‖w‖ + Real.exp u / ‖w‖ ^ 2 := by
        gcongr
        exact le_trans (by simp) h1
      _ = C * Real.exp u := by ring
  calc ‖(u : ℂ) / w + 1 / w ^ 2‖ * Real.exp (-w.re * u) ≤ C * Real.exp u * Real.exp (-w.re * u) :=
        mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le
    _ = C * Real.exp (-(w.re - 1) * u) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- **THE MAIN TERM `u·e^u`'s TRANSFORM**: `∫ u·e^{−(s−1)u} = 1/(s − 1)²`, written at `w = s − 1`. -/
theorem mainTerm_log {w : ℂ} (hw : 1 < w.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) * Complex.exp (-w * u) = 1 / w ^ 2 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
    linarith
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hasDerivAt_mainLog hw0 x) (mainLog_integrable hw)
    (mainLog_tendsto hw)]
  simp

/-- **THE MAIN TERM `e^u`'s TRANSFORM**: `∫ e^{−(s−1)u} = 1/(s − 1)`, written at `w = s − 1`. -/
theorem mainTerm_lin {w : ℂ} (hw : 0 < w.re) : ∫ u in Ioi (0 : ℝ), Complex.exp (-w * u) = 1 / w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hr : (-w).re < 0 := by
    rw [Complex.neg_re]
    linarith
  rw [integral_exp_mul_complex_Ioi hr 0]
  field_simp
  simp

/-- `E′/E = 1/(s − 1) + Z_Q′/Z_Q` for `E = −aE`, where `Re s ≥ 3/2`. -/
theorem negAE_logDeriv {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    deriv negAE s / negAE s = 1 / (s - 1) + deriv zqFn s / zqFn s := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [Complex.one_re] at hs
    linarith
  have hz := zq_ne_zero_of_three_halves_le s hs
  have hw : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hnb : {z : ℂ | z ≠ 1} ∈ 𝓝 s := isOpen_ne.mem_nhds hs1
  have hev : negAE =ᶠ[𝓝 s] fun z => (z - 1) * zqFn z := by
    filter_upwards [hnb] with z hz'
    exact negAE_eq hz'
  have hd : DifferentiableAt ℂ zqFn s := (zqFn_holomorphic s hs1).differentiableAt hnb
  have hD : HasDerivAt (fun z => (z - 1) * zqFn z) (1 * zqFn s + (s - 1) * deriv zqFn s) s :=
    ((hasDerivAt_id' s).sub_const 1).mul hd.hasDerivAt
  rw [hev.deriv_eq, hD.deriv, negAE_eq hs1]
  field_simp
  ring

/-- The integrand of the third condition, split into the smoothed sum and the two main terms. -/
theorem gRampQ_integrand (s : ℂ) (u : ℝ) :
    (gRampQ u : ℂ) * Complex.exp (-s * u) =
      ((rampQ (Real.exp u) : ℝ) : ℂ) * Complex.exp (-s * u) - (u : ℂ) * Complex.exp (-(s - 1) * u) +
        ((1 + kappaQ : ℝ) : ℂ) * Complex.exp (-(s - 1) * u) := by
  have h : Complex.exp (u : ℂ) * Complex.exp (-s * u) = Complex.exp (-(s - 1) * u) := by
    rw [← Complex.exp_add]
    ring_nf
  unfold gRampQ GRampQ
  rw [Real.log_exp]
  push_cast
  linear_combination (-(u : ℂ) + (1 + (kappaQ : ℂ))) * h

/-- **THE MAIN PART OF THE IDENTITY**, the algebra on both sides with the series written `L`. -/
theorem mainPart {s L k : ℂ} (hs0 : s ≠ 0) (hs1 : s - 1 ≠ 0) :
    -(1 / (s - 1) - L - s * k + 1 * (1 - s)) / (s * (s - 1)) = L / (s * (s - 1)) - 1 / (s - 1) ^ 2 + (1 + k) * (1 / (s - 1)) := by
  field_simp
  ring

/-- **A CONTROL, [T](5)(ii)**: the algebra at `s = 3`, with the series and the constant at `0`, gives `1/4` on each side. -/
theorem mainPart_three :
    -(1 / ((3 : ℂ) - 1) - 0 - 3 * 0 + 1 * (1 - 3)) / (3 * (3 - 1)) = 1 / 4 ∧
      (0 : ℂ) / (3 * (3 - 1)) - 1 / ((3 : ℂ) - 1) ^ 2 + (1 + 0) * (1 / ((3 : ℂ) - 1)) = 1 / 4 := by
  constructor <;> norm_num

/-- **[T](3), THE THIRD CONDITION** (`laplace`) at `gRampQ` and `PhiQ`. -/
theorem zq_laplace : ∀ s : ℂ, 2 < s.re → PhiQ s = ∫ u in Set.Ioi (0 : ℝ), (gRampQ u : ℂ) * Complex.exp (-s * u) := by
  intro s hs
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [Complex.one_re] at hs
    linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hs
    linarith
  have hw : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hwr : (s - 1).re = s.re - 1 := by simp
  have hR := rampTransform_integrable hs
  have hB := mainLog_integrable (w := s - 1) (by rw [hwr]; linarith)
  have hnr : (-(s - 1)).re < 0 := by
    rw [Complex.neg_re, hwr]
    linarith
  have hC : IntegrableOn (fun u : ℝ => ((1 + kappaQ : ℝ) : ℂ) * Complex.exp (-(s - 1) * u)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi hnr 0).const_mul _
  have hw1 : 1 < (s - 1).re := by
    rw [hwr]
    linarith
  have hw0 : 0 < (s - 1).re := by
    rw [hwr]
    linarith
  have hs32 : (3 : ℝ) / 2 ≤ s.re := by linarith
  have hRB : IntegrableOn (fun u : ℝ => ((rampQ (Real.exp u) : ℝ) : ℂ) * Complex.exp (-s * u) - (u : ℂ) * Complex.exp (-(s - 1) * u))
      (Ioi (0 : ℝ)) := hR.sub hB
  simp_rw [gRampQ_integrand s]
  rw [integral_add hRB hC, integral_sub hR hB, integral_const_mul, rampTransform hs,
    mainTerm_log hw1, mainTerm_lin hw0,
    PhiQ_eq hs1, ← kappaQ_eq, negAE_logDeriv hs32, zq_logDeriv s hs32]
  rw [show 1 / (s - 1) + deriv zqFn s / zqFn s = 1 / (s - 1) - -(deriv zqFn s / zqFn s) by ring]
  push_cast
  exact mainPart hs0 hw

end LastStep
end ZQ
end Schema
end SIDEExplicitFormula
