/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Duplication.lean
THIS PROGRAMME'S WORK (act b825, ruling (R435)(4)(b), [T](2)(i), route B of [T](5)(iv)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE DUPLICATION FORMULA OF THE DIGAMMA FUNCTION, PROVED FROM THE GAMMA FUNCTION'S. Mathlib at the kernel's pin states the duplication
formula of the Gamma function, `Γ(s) Γ(s + 1/2) = Γ(2s) 2^(1 − 2s) √π` (`Complex.Gamma_mul_Gamma_add_half`), and no duplication formula
for `ψ = Γ′/Γ` (`Complex.digamma`). Here:
  (i) `digamma_add_digamma_add_half`: for `re z > 0`, `ψ(z) + ψ(z + 1/2) = 2 ψ(2z) − 2 log 2`, by the logarithmic derivative of the two
      sides of Mathlib's formula (`logDeriv_mul`, `logDeriv_comp`, `logDeriv_mul_const`), the three Gamma values at `z`, `z + 1/2` and `2z`
      nonzero and differentiable since their real parts are positive;
  (ii) `digamma_re_dup`: at `z = 1/4 + ir/2`, for every real `r`, the real parts:
      `Re ψ(1/4 + ir/2) + Re ψ(3/4 + ir/2) = 2 Re ψ(1/2 + ir) − 2 log 2`;
  (iii) `log_brackets_23`: the constants of the two brackets at the field of discriminant −23,
      `−log π + log(23/π) − 2 log 2 = −2 log(2π/√23)`.
THE CLASSICAL IDENTITY CITED: Legendre's duplication formula of the Gamma function, compiled in Mathlib and used here as Mathlib states
it; nothing is assumed. This file imports Mathlib alone. Nothing here locates a zero of any function, and nothing here proves or refutes
the Riemann Hypothesis or its counterpart for any function.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LogDeriv

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open Complex

/-- A complex number of positive real part is not a nonpositive integer. -/
theorem ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -m := by
  intro m h
  have h' : z.re = -(m : ℝ) := by
    rw [h]
    simp
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The Gamma function is differentiable at a point of positive real part. -/
theorem differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z :=
  differentiableAt_Gamma z (ne_neg_nat_of_re_pos hz)

/-- A power of 2 is not 0. -/
theorem two_cpow_ne_zero (w : ℂ) : (2 : ℂ) ^ w ≠ 0 := by
  rw [cpow_def_of_ne_zero two_ne_zero]
  exact exp_ne_zero _

/-- The derivative of `w ↦ 2^(1 − 2w)`. -/
theorem hasDerivAt_two_cpow (z : ℂ) :
    HasDerivAt (fun w : ℂ => (2 : ℂ) ^ (1 - 2 * w)) ((2 : ℂ) ^ (1 - 2 * z) * Complex.log 2 * (-(2 * 1))) z :=
  (((hasDerivAt_id' z).const_mul (2 : ℂ)).const_sub (1 : ℂ)).const_cpow (Or.inl two_ne_zero)

/-- **(i) THE DUPLICATION FORMULA OF THE DIGAMMA FUNCTION**, for `re z > 0`: `ψ(z) + ψ(z + 1/2) = 2 ψ(2z) − 2 log 2`, from Mathlib's
`Complex.Gamma_mul_Gamma_add_half` by the logarithmic derivative of its two sides. -/
theorem digamma_add_digamma_add_half {z : ℂ} (hz : 0 < z.re) :
    digamma z + digamma (z + 1 / 2) = 2 * digamma (2 * z) - 2 * Complex.log 2 := by
  have hz2 : 0 < (z + 1 / 2).re := by
    have e : (z + 1 / 2).re = z.re + 1 / 2 := by
      first
        | (simp; done)
        | (norm_num; done)
        | (rw [add_re]; norm_num)
    rw [e]
    linarith
  have hz3 : 0 < (2 * z).re := by
    have e : (2 * z).re = 2 * z.re := by
      first
        | (simp; done)
        | (norm_num; done)
        | (rw [mul_re]; norm_num)
    rw [e]
    linarith
  have hG1 := differentiableAt_Gamma_of_re_pos hz
  have hG2 := differentiableAt_Gamma_of_re_pos hz2
  have hG3 := differentiableAt_Gamma_of_re_pos hz3
  have hn1 : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos hz
  have hn2 : Gamma (z + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hz2
  have hn3 : Gamma (2 * z) ≠ 0 := Gamma_ne_zero_of_re_pos hz3
  have hdA0 : HasDerivAt (fun s : ℂ => s + 1 / 2) 1 z := (hasDerivAt_id' z).add_const (1 / 2 : ℂ)
  have hdB0 : HasDerivAt (fun s : ℂ => 2 * s) (2 * 1) z := (hasDerivAt_id' z).const_mul (2 : ℂ)
  have hdA : DifferentiableAt ℂ (fun s : ℂ => Gamma (s + 1 / 2)) z := hG2.comp z hdA0.differentiableAt
  have hdB : DifferentiableAt ℂ (fun s : ℂ => Gamma (2 * s)) z := hG3.comp z hdB0.differentiableAt
  have hdC : DifferentiableAt ℂ (fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s)) z := (hasDerivAt_two_cpow z).differentiableAt
  have hc : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hfun : (fun s : ℂ => Gamma s * Gamma (s + 1 / 2)) =
      fun s : ℂ => Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ) :=
    funext Gamma_mul_Gamma_add_half
  have L : logDeriv (fun s : ℂ => Gamma s * Gamma (s + 1 / 2)) z =
      logDeriv (fun s : ℂ => Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ)) z :=
    congrArg (fun F : ℂ → ℂ => logDeriv F z) hfun
  have eL : logDeriv (fun s : ℂ => Gamma s * Gamma (s + 1 / 2)) z =
      logDeriv Gamma z + logDeriv (fun s : ℂ => Gamma (s + 1 / 2)) z :=
    logDeriv_mul (f := Gamma) (g := fun s : ℂ => Gamma (s + 1 / 2)) z hn1 hn2 hG1 hdA
  have eA : logDeriv (fun s : ℂ => Gamma (s + 1 / 2)) z = digamma (z + 1 / 2) := by
    have h := logDeriv_comp (f := Gamma) (g := fun s : ℂ => s + 1 / 2) (x := z) hG2 hdA0.differentiableAt
    have e : logDeriv (fun s : ℂ => Gamma (s + 1 / 2)) z = logDeriv (Gamma ∘ fun s : ℂ => s + 1 / 2) z := rfl
    rw [e, h, hdA0.deriv, mul_one, digamma_def]
  have eR1 : logDeriv (fun s : ℂ => Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ)) z =
      logDeriv (fun s : ℂ => Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s)) z :=
    logDeriv_mul_const (f := fun s : ℂ => Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s)) z _ hc
  have eR2 : logDeriv (fun s : ℂ => Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s)) z =
      logDeriv (fun s : ℂ => Gamma (2 * s)) z + logDeriv (fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s)) z :=
    logDeriv_mul (f := fun s : ℂ => Gamma (2 * s)) (g := fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s)) z hn3 (two_cpow_ne_zero _) hdB hdC
  have eB : logDeriv (fun s : ℂ => Gamma (2 * s)) z = digamma (2 * z) * (2 * 1) := by
    have h := logDeriv_comp (f := Gamma) (g := fun s : ℂ => 2 * s) (x := z) hG3 hdB0.differentiableAt
    have e : logDeriv (fun s : ℂ => Gamma (2 * s)) z = logDeriv (Gamma ∘ fun s : ℂ => 2 * s) z := rfl
    rw [e, h, hdB0.deriv, digamma_def]
  have eC : logDeriv (fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s)) z = Complex.log 2 * (-(2 * 1)) := by
    rw [logDeriv_apply, (hasDerivAt_two_cpow z).deriv, mul_assoc]
    exact mul_div_cancel_left₀ _ (two_cpow_ne_zero _)
  have e0 : logDeriv Gamma z = digamma z := by rw [digamma_def]
  rw [eL, eA, e0, eR1, eR2, eB, eC] at L
  linear_combination L

/-- **(ii) AT `z = 1/4 + ir/2`, THE REAL PARTS**: `Re ψ(1/4 + ir/2) + Re ψ(3/4 + ir/2) = 2 Re ψ(1/2 + ir) − 2 log 2`. -/
theorem digamma_re_dup (r : ℝ) :
    (digamma (1 / 4 + I * r / 2)).re + (digamma (3 / 4 + I * r / 2)).re =
      2 * (digamma (1 / 2 + I * r)).re - 2 * Real.log 2 := by
  have hz : 0 < (1 / 4 + I * (r : ℂ) / 2).re := by
    first
      | (norm_num; done)
      | (simp; done)
      | (simp; norm_num)
  have h := digamma_add_digamma_add_half hz
  have e1 : (1 / 4 + I * (r : ℂ) / 2) + 1 / 2 = 3 / 4 + I * r / 2 := by ring
  have e2 : 2 * (1 / 4 + I * (r : ℂ) / 2) = 1 / 2 + I * r := by ring
  rw [e1, e2] at h
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [ofReal_log (by norm_num)]
    norm_num
  rw [hlog] at h
  have hre := congrArg Complex.re h
  have e3 : (2 * digamma (1 / 2 + I * (r : ℂ)) - 2 * ((Real.log 2 : ℝ) : ℂ)).re =
      2 * (digamma (1 / 2 + I * r)).re - 2 * Real.log 2 := by
    rw [sub_re, mul_re, mul_re, ofReal_re, ofReal_im]
    first
      | (norm_num; done)
      | (simp only [re_ofNat, im_ofNat]; ring)
      | (simp only [Complex.ofNat_re, Complex.ofNat_im]; ring)
      | (norm_num; ring)
  rw [add_re, e3] at hre
  exact hre

/-- **(iii) THE CONSTANTS OF THE TWO BRACKETS**: `−log π + log(23/π) − 2 log 2 = −2 log(2π/√23)`. -/
theorem log_brackets_23 :
    -Real.log Real.pi + Real.log (23 / Real.pi) - 2 * Real.log 2 = -2 * Real.log (2 * Real.pi / Real.sqrt 23) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.log_div (by norm_num) hpi.ne', Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hpi.ne',
    Real.log_sqrt (by norm_num)]
  ring

end Field23
end Schema
end SIDEExplicitFormula
