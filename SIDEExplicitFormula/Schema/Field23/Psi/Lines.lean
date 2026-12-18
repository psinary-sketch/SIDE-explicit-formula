/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Lines.lean
THIS PROGRAMME'S WORK (act b831, ruling (R441)(4)(b), [T](2)(i)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE LINE OF THE COEFFICIENTS AT `psiFn`, BY THE ROUTE THAT TAKES NO PREMISE, following FamLines.lean at v0.62 (:41 to :190) with the
coefficients `lc psiA` (as `psiCc`, LogDeriv.lean :165) in the place of the form's `famCc Q`, and b829's series of the logarithmic
derivative (`psiFn_logDeriv_of_edge`, LogDeriv.lean :232) and its absolute convergence (`psi_lc_summable`, :168) in the place of
`famZqFn_logDeriv_of_edge` and `famC_summable`. [T](2)(i): for every edge `E` of `psiA` and every real `c ≥ E`,
`(1/2π)∫ H(c + it)·(−psiFn′/psiFn)(c + it) dt = Σ lc psiA(n) n^{−1/2} k(log n)` (`psi_prime_side_line`). The family's statements bind
`famR Q 1 ≠ 0`; here none is bound: `psiA 1 = 1` is a theorem of b829 and is used inside b829's series, not taken as a hypothesis.
In the place of the census's rows (relay data/b825_census.txt :228 to :232): `famNeg_logDeriv_eq`, `famZq_integrand_eq_tsum`,
`famZq_per_n_line_integral`, `famZq_line_integral_swap`, `famZq_prime_side_line`, each written again at `psiCc`, its proof as it stands.
No theorem here takes a hypothesis that is a statement about the function. The hypotheses bound are the variables, an edge
(`SignedEdge`, Edge.lean :45) and the test function with its class.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann
Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Rectangle
import SIDEExplicitFormula.Schema.Field23.Psi.LogDeriv
import SIDEExplicitFormula.Schema.ZQ.EF.FamLines

open Complex Topology Filter MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily Zeta23 Zeta23.WeilEF

/-- On `Re s ≥ E`, `E` an edge: `−psiFn′/psiFn(s) = L(lc psiA, s)`. -/
theorem psiNeg_logDeriv_eq {E : ℝ} (hE : SignedEdge psiA E) {s : ℂ} (hs : E ≤ s.re) :
    -logDeriv psiFn s = LSeries psiCc s := by
  have h : LSeries psiCc s = -(deriv psiFn s / psiFn s) := (psiFn_logDeriv_of_edge hE s hs).2
  rw [h, logDeriv_apply]

/-- Step 1 (pointwise on the line `Re s = c ≥ E`). -/
theorem psi_integrand_eq_tsum {E : ℝ} (hE : SignedEdge psiA E) {k : ℝ → ℂ} {c : ℝ} (hc1 : E ≤ c) (t : ℝ) :
    Hfn k (c + t * I) * (-logDeriv psiFn (c + t * I))
      = ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t * LSeries.term psiCc (c + t * I) n := by
  have hre : E ≤ ((c : ℂ) + t * I).re := by simpa using hc1
  rw [Hfn_line, psiNeg_logDeriv_eq hE hre, LSeries, ← tsum_mul_left]

/-- Step 2 (the line integral of one term): `(1/2π)∫ paperFT(tilt k b) t · term_n(c + it) dt = lc psiA(n) n^{−1/2} k(log n)`. -/
theorem psi_per_n_line_integral {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (n : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        paperFT (tilt k (c - 1/2)) t * LSeries.term psiCc (c + t * I) n
      = psiCc n * ((1 / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    set a : ℂ := psiCc n with haa
    have hterm : ∀ t : ℝ, LSeries.term psiCc (c + t * I) n
        = a * (((n:ℝ) ^ (-c) : ℝ) : ℂ) * cexp (-I * t * Real.log n) := by
      intro t
      rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← Complex.cpow_neg]
      have hsplit : (-((c:ℂ) + t * I)) = (-(c:ℂ)) + (-(I * t)) := by ring
      rw [hsplit, Complex.cpow_add _ _ hnC]
      have h1 : (n:ℂ) ^ (-(c:ℂ)) = (((n:ℝ) ^ (-c) : ℝ) : ℂ) := by
        rw [show ((n:ℂ)) = (((n:ℝ):ℂ)) by push_cast; rfl,
          show (-(c:ℂ)) = ((-c : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hn0.le]
      have h2 : (n:ℂ) ^ (-(I * t)) = cexp (-I * t * Real.log n) := by
        rw [Complex.cpow_def_of_ne_zero hnC]
        congr 1
        rw [show ((n:ℂ)) = (((n:ℝ):ℂ)) by push_cast; rfl, ← Complex.ofReal_log hn0.le]
        ring
      rw [h1, h2, haa]
      ring
    simp_rw [hterm]
    have hre : (fun t : ℝ => paperFT (tilt k (c - 1/2)) t
        * (a * (((n:ℝ) ^ (-c) : ℝ) : ℂ) * cexp (-I * t * Real.log n)))
        = fun t : ℝ => (a * (((n:ℝ) ^ (-c) : ℝ) : ℂ))
          * (paperFT (tilt k (c - 1/2)) t * cexp (-I * t * Real.log n)) := by
      funext t
      ring
    rw [hre, Zeta23.EF.cintegral_const_mul]
    rw [show (1 / (2 * (Real.pi : ℂ))) * ((a * (((n:ℝ) ^ (-c) : ℝ) : ℂ))
        * ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t * cexp (-I * t * Real.log n))
        = (a * (((n:ℝ) ^ (-c) : ℝ) : ℂ))
          * ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
            * cexp (-I * t * Real.log n)) from by ring]
    rw [tilted_inversion hk hkc (c - 1/2) (Real.log n)]
    have hexp : Real.exp ((c - 1/2) * Real.log n) = (n:ℝ) ^ (c - 1/2) := by
      rw [Real.rpow_def_of_pos hn0]
      ring_nf
    have hpow : ((n:ℝ) ^ (-c) : ℝ) * ((n:ℝ) ^ (c - 1/2) : ℝ) = ((n:ℝ) ^ (-(1/2) : ℝ) : ℝ) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    have hsqrt : ((n:ℝ) ^ (-(1/2) : ℝ) : ℝ) = 1 / Real.sqrt n := by
      rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow]
      exact (one_div _).symm
    calc a * (((n:ℝ) ^ (-c) : ℝ) : ℂ) * (k (Real.log n) * ((Real.exp ((c - 1/2) * Real.log n) : ℝ) : ℂ))
        = a * (((n:ℝ) ^ (-c) : ℝ) : ℂ) * (k (Real.log n) * (((n:ℝ) ^ (c - 1/2) : ℝ) : ℂ)) := by rw [hexp]
      _ = a * ((((n:ℝ) ^ (-c) * (n:ℝ) ^ (c - 1/2)) : ℝ) : ℂ) * k (Real.log n) := by
          push_cast
          ring
      _ = a * ((1 / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
          rw [hpow, hsqrt]

/-- Step 3 (the exchange of the sum and the integral): dominated by `‖paperFT (tilt k b)‖ ∈ L¹` times `Σ |lc psiA(n)| n^{−c} < ∞`, at
`c ≥ E`. -/
theorem psi_line_integral_swap {E : ℝ} (hE : SignedEdge psiA E)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc1 : E ≤ c) :
    ∫ t : ℝ, (∑' n : ℕ, paperFT (tilt k (c - 1/2)) t * LSeries.term psiCc (c + t * I) n)
      = ∑' n : ℕ, ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t * LSeries.term psiCc (c + t * I) n := by
  have hkb2 : ContDiff ℝ 2 (tilt k (c - 1/2)) := tilt_contDiff hk _
  have hkbc : HasCompactSupport (tilt k (c - 1/2)) := tilt_hasCompactSupport hkc _
  have hFkb := Zeta23.EF.integrable_fourier_of_contDiff_two hkb2 hkbc
  have hpfi : Integrable (fun t : ℝ => paperFT (tilt k (c - 1/2)) t) :=
    Zeta23.EF.integrable_paperFT_ofReal hFkb
  have hre : ∀ t : ℝ, ((c:ℂ) + t * I).re = c := by
    intro t
    simp
  have hnorm : ∀ (n : ℕ) (t : ℝ), ‖LSeries.term psiCc ((c:ℂ) + t * I) n‖
      = if n = 0 then (0:ℝ) else ‖psiCc n‖ * ((n:ℝ) ^ (-c)) := by
    intro n t
    rw [LSeries.norm_term_eq, hre, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hcont : ∀ n : ℕ, Continuous (fun t : ℝ => LSeries.term psiCc ((c:ℂ) + t * I) n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [LSeries.term_zero] using continuous_const
    · simp only [LSeries.term_of_ne_zero hn]
      refine continuous_const.div ?_ (fun t => ?_)
      · refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
        exact_mod_cast hn
      · exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn))
  have hint : ∀ n : ℕ, Integrable (fun t : ℝ => paperFT (tilt k (c - 1/2)) t
      * LSeries.term psiCc ((c:ℂ) + t * I) n) := by
    intro n
    refine hpfi.mul_bdd (c := if n = 0 then (0:ℝ) else ‖psiCc n‖ * ((n:ℝ) ^ (-c)))
      (hcont n).aestronglyMeasurable ?_
    filter_upwards with t
    rw [hnorm n t]
  have heval : ∀ n : ℕ, (∫ t : ℝ, ‖paperFT (tilt k (c - 1/2)) t
      * LSeries.term psiCc ((c:ℂ) + t * I) n‖)
      = (∫ t : ℝ, ‖paperFT (tilt k (c - 1/2)) t‖)
        * (if n = 0 then (0:ℝ) else ‖psiCc n‖ * ((n:ℝ) ^ (-c))) := by
    intro n
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [norm_mul, hnorm n t]
  have hcn : Summable (fun n : ℕ => if n = 0 then (0:ℝ) else ‖psiCc n‖ * ((n:ℝ) ^ (-c))) := by
    have hns : Summable (fun n : ℕ => ‖LSeries.term psiCc (c : ℂ) n‖) :=
      psi_lc_summable hE (by simpa using hc1)
    refine hns.congr fun n => ?_
    simpa using hnorm n 0
  have hsum : Summable (fun n : ℕ => ∫ t : ℝ, ‖paperFT (tilt k (c - 1/2)) t
      * LSeries.term psiCc ((c:ℂ) + t * I) n‖) := by
    refine ((hcn.mul_left (∫ t : ℝ, ‖paperFT (tilt k (c - 1/2)) t‖)).congr fun n => ?_)
    rw [heval n]
  exact (MeasureTheory.hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq.symm

/-- **[T](2)(i) THE LINE OF THE COEFFICIENTS** at `psiFn`, on `Re s = c ≥ E`, `E` an edge:
`(1/2π)∫ H(c + it)·(−psiFn′/psiFn)(c + it) dt = Σ_n lc psiA(n) n^{−1/2} k(log n)`. -/
theorem psi_prime_side_line {E : ℝ} (hE : SignedEdge psiA E)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc1 : E ≤ c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k (c + t * I) * (-logDeriv psiFn (c + t * I))
      = ∑' n : ℕ, psiCc n * ((1 / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
  have h1 : ∀ t : ℝ, Hfn k (c + t * I) * (-logDeriv psiFn (c + t * I))
      = ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t * LSeries.term psiCc (c + t * I) n :=
    fun t => psi_integrand_eq_tsum hE hc1 t
  calc (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k (c + t * I) * (-logDeriv psiFn (c + t * I))
      = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term psiCc (c + t * I) n := by
        rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
    _ = (1 / (2 * Real.pi) : ℂ) * ∑' n : ℕ, ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term psiCc (c + t * I) n := by
        rw [psi_line_integral_swap hE hk hkc hc1]
    _ = ∑' n : ℕ, (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term psiCc (c + t * I) n := by
        rw [← tsum_mul_left]
    _ = ∑' n : ℕ, psiCc n * ((1 / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) :=
        tsum_congr fun n => psi_per_n_line_integral hk hkc n

end Field23
end Schema
end SIDEExplicitFormula
