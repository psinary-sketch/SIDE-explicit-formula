/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamLines.lean
THIS PROGRAMME'S WORK (act b802, ruling (R412)(4)(a), the plan's group 10b, the build T1-e of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE LINES FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, following Lines.lean (the control, `c = 6`) with the form's edge `E` in the place of
`3/2`, the form's coefficients `famC Q` in the place of `cQ` and the form's base `famLam Q` in the place of `2π/√23`. [T](1):
* (i) THE LINE OF THE COEFFICIENTS (`famZq_prime_side_line`): for every edge `E` of the form and every real `c ≥ E`,
  `(1/2π)∫ H(c + it)·(−Z'/Z)(c + it) dt = Σ c(m) m^{−1/2} k(log m)`, Lines.lean :169's proof with `famC_summable` and
  `famZqFn_logDeriv_of_edge` (FamLogDeriv.lean :206, :253) in the place of `cC_summable` and `zq_logDeriv`.
* (ii) THE GAMMA LINE (`famGamma_line_shift`), naming no form: for every natural `n` and `1 < c ≤ 3/2 + n`,
  `∫ (H(c + it) + H(1 − c − it))·ψ(c + it) dt = ∫ h(t)·(ψ(1/2 + it) + ψ(1/2 − it)) dt`, Lines.lean :190's shift with the majorant by
  the two bounds on the form's strip (FamWide.lean): the decay of `H` on `−1/2 − n ≤ σ ≤ 3/2 + n`, read at `σ` and at `1 − σ` for
  `1/2 ≤ σ ≤ c`, and the digamma bound on `1/4 ≤ Re s ≤ 2 + n`.
* (iii) THE CONSTANT'S LINE (`famConductor_line_shift`), naming no form: for every natural `n` and `1/2 ≤ c ≤ 3/2 + n`,
  `∫ H(1 − c − it) dt = ∫ h(r) dr`, Chi/Main.lean :194's shift with the decay of `H` on the form's strip.
* (iv) THE BRACKET (`famZq_bracket`): `ψ(1/2 + ir) + ψ(1/2 − ir) − 2 log(famLam Q) = famBracket Q r`.
The edge is any edge of the form; nothing here asks for the least one. The definitions of Family.lean are used as they stand. Nothing
here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
SINCE ACT b808 ((R418)(4)(c), [T](3), design (A)): the three statements that pass through the series of `−Z'/Z`
(`famNeg_logDeriv_eq`, `famZq_integrand_eq_tsum`, `famZq_prime_side_line`) take the hypothesis `famR Q 1 ≠ 0` beside the bundle and hand it
to `famZqFn_logDeriv_of_edge` (FamLogDeriv.lean); the others stand as they were.
-/
import SIDEExplicitFormula.Schema.ZQ.FamLogDeriv
import SIDEExplicitFormula.Schema.ZQ.EF.FamWide
import SIDEExplicitFormula.Schema.ZQ.EF.Lines

open Complex Topology Filter MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

open Zeta23 Zeta23.WeilEF

/-- On `Re s ≥ E`, `E` an edge: `−Z'/Z(s) = L(c, s)`. -/
theorem famNeg_logDeriv_eq {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) {E : ℝ} (hE : FamEdge Q E) {s : ℂ}
    (hs : E ≤ s.re) :
    -logDeriv (famZqFn Q hShape) s = LSeries (famCc Q) s := by
  have h : LSeries (famCc Q) s = -(deriv (famZqFn Q hShape) s / famZqFn Q hShape s) :=
    famZqFn_logDeriv_of_edge hShape hQ1 hE s hs
  rw [h, logDeriv_apply]

/-- Step 1 (pointwise on the line `Re s = c ≥ E`). -/
theorem famZq_integrand_eq_tsum {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) {E : ℝ} (hE : FamEdge Q E)
    {k : ℝ → ℂ} {c : ℝ} (hc1 : E ≤ c) (t : ℝ) :
    Hfn k (c + t * I) * (-logDeriv (famZqFn Q hShape) (c + t * I))
      = ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t * LSeries.term (famCc Q) (c + t * I) n := by
  have hre : E ≤ ((c : ℂ) + t * I).re := by simpa using hc1
  rw [Hfn_line, famNeg_logDeriv_eq hShape hQ1 hE hre, LSeries, ← tsum_mul_left]

/-- Step 2 (the line integral of one term): `(1/2π)∫ paperFT(tilt k b) t · term_n(c + it) dt = c(n) n^{−1/2} k(log n)`. -/
theorem famZq_per_n_line_integral (Q : BinForm) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (n : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        paperFT (tilt k (c - 1/2)) t * LSeries.term (famCc Q) (c + t * I) n
      = famCc Q n * ((1 / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    set a : ℂ := famCc Q n with haa
    have hterm : ∀ t : ℝ, LSeries.term (famCc Q) (c + t * I) n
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

/-- Step 3 (the exchange of the sum and the integral): dominated by `‖paperFT (tilt k b)‖ ∈ L¹` times `Σ |c(n)| n^{−c} < ∞`, at `c ≥ E`. -/
theorem famZq_line_integral_swap {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc1 : E ≤ c) :
    ∫ t : ℝ, (∑' n : ℕ, paperFT (tilt k (c - 1/2)) t * LSeries.term (famCc Q) (c + t * I) n)
      = ∑' n : ℕ, ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t * LSeries.term (famCc Q) (c + t * I) n := by
  have hkb2 : ContDiff ℝ 2 (tilt k (c - 1/2)) := tilt_contDiff hk _
  have hkbc : HasCompactSupport (tilt k (c - 1/2)) := tilt_hasCompactSupport hkc _
  have hFkb := Zeta23.EF.integrable_fourier_of_contDiff_two hkb2 hkbc
  have hpfi : Integrable (fun t : ℝ => paperFT (tilt k (c - 1/2)) t) :=
    Zeta23.EF.integrable_paperFT_ofReal hFkb
  have hre : ∀ t : ℝ, ((c:ℂ) + t * I).re = c := by
    intro t
    simp
  have hnorm : ∀ (n : ℕ) (t : ℝ), ‖LSeries.term (famCc Q) ((c:ℂ) + t * I) n‖
      = if n = 0 then (0:ℝ) else ‖famCc Q n‖ * ((n:ℝ) ^ (-c)) := by
    intro n t
    rw [LSeries.norm_term_eq, hre, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hcont : ∀ n : ℕ, Continuous (fun t : ℝ => LSeries.term (famCc Q) ((c:ℂ) + t * I) n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [LSeries.term_zero] using continuous_const
    · simp only [LSeries.term_of_ne_zero hn]
      refine continuous_const.div ?_ (fun t => ?_)
      · refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
        exact_mod_cast hn
      · exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn))
  have hint : ∀ n : ℕ, Integrable (fun t : ℝ => paperFT (tilt k (c - 1/2)) t
      * LSeries.term (famCc Q) ((c:ℂ) + t * I) n) := by
    intro n
    refine hpfi.mul_bdd (c := if n = 0 then (0:ℝ) else ‖famCc Q n‖ * ((n:ℝ) ^ (-c)))
      (hcont n).aestronglyMeasurable ?_
    filter_upwards with t
    rw [hnorm n t]
  have heval : ∀ n : ℕ, (∫ t : ℝ, ‖paperFT (tilt k (c - 1/2)) t
      * LSeries.term (famCc Q) ((c:ℂ) + t * I) n‖)
      = (∫ t : ℝ, ‖paperFT (tilt k (c - 1/2)) t‖)
        * (if n = 0 then (0:ℝ) else ‖famCc Q n‖ * ((n:ℝ) ^ (-c))) := by
    intro n
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [norm_mul, hnorm n t]
  have hcn : Summable (fun n : ℕ => if n = 0 then (0:ℝ) else ‖famCc Q n‖ * ((n:ℝ) ^ (-c))) := by
    have hs : LSeriesSummable (famCc Q) (c : ℂ) := famC_summable hShape hE (by simpa using hc1)
    have hns : Summable (fun n : ℕ => ‖LSeries.term (famCc Q) (c : ℂ) n‖) := summable_norm_iff.mpr hs
    refine hns.congr fun n => ?_
    simpa using hnorm n 0
  have hsum : Summable (fun n : ℕ => ∫ t : ℝ, ‖paperFT (tilt k (c - 1/2)) t
      * LSeries.term (famCc Q) ((c:ℂ) + t * I) n‖) := by
    refine ((hcn.mul_left (∫ t : ℝ, ‖paperFT (tilt k (c - 1/2)) t‖)).congr fun n => ?_)
    rw [heval n]
  exact (MeasureTheory.hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq.symm

/-- **[T](1)(i) THE LINE OF THE COEFFICIENTS** for the form, on `Re s = c ≥ E`, `E` an edge:
`(1/2π)∫ H(c + it)·(−Z'/Z)(c + it) dt = Σ_m c(m) m^{−1/2} k(log m)`. -/
theorem famZq_prime_side_line {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) {E : ℝ} (hE : FamEdge Q E)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc1 : E ≤ c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k (c + t * I) * (-logDeriv (famZqFn Q hShape) (c + t * I))
      = ∑' n : ℕ, famCc Q n * ((1 / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
  have h1 : ∀ t : ℝ, Hfn k (c + t * I) * (-logDeriv (famZqFn Q hShape) (c + t * I))
      = ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t * LSeries.term (famCc Q) (c + t * I) n :=
    fun t => famZq_integrand_eq_tsum hShape hQ1 hE hc1 t
  calc (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k (c + t * I) * (-logDeriv (famZqFn Q hShape) (c + t * I))
      = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term (famCc Q) (c + t * I) n := by
        rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
    _ = (1 / (2 * Real.pi) : ℂ) * ∑' n : ℕ, ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term (famCc Q) (c + t * I) n := by
        rw [famZq_line_integral_swap hShape hE hk hkc hc1]
    _ = ∑' n : ℕ, (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term (famCc Q) (c + t * I) n := by
        rw [← tsum_mul_left]
    _ = ∑' n : ℕ, famCc Q n * ((1 / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) :=
        tsum_congr fun n => famZq_per_n_line_integral Q hk hkc n

/-- **[T](1)(ii) THE GAMMA LINE ON THE FORM'S STRIP**, naming no form: the digamma part of the two vertical lines at `1 < c ≤ 3/2 + n`
shifts to the critical line; Lines.lean :190's proof with the majorant by `famHfn_decay` and `famDigamma_growth` (FamWide.lean). -/
theorem famGamma_line_shift {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (n : ℕ)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2 + (n : ℝ)) :
    ∫ t : ℝ, (Hfn k (c + t * I) + Hfn k (1 - c - t * I)) * Complex.digamma (c + t * I)
      = ∫ t : ℝ, paperFT k t
        * (Complex.digamma (1/2 + t * I) + Complex.digamma (1/2 - t * I)) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set G := Complex.digamma with hG
  -- differentiability
  have hHd : Differentiable ℂ (Hfn k) := by
    have h := differentiable_paperFT hk.continuous hkc
    show Differentiable ℂ (fun s => paperFT k ((s - 1/2) / I))
    exact h.comp ((differentiable_id.sub_const _).div_const I)
  have hGd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ G s := fun s hs => ZQ.EF.digamma_differentiableAt hs
  set f₁ : ℂ → ℂ := fun s => Hfn k s * G s with hf₁
  set f₂ : ℂ → ℂ := fun s => Hfn k (1 - s) * G s with hf₂
  have hf₁d : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → DifferentiableAt ℂ f₁ s := fun s h1 _ =>
    (hHd s).mul (hGd s (by linarith))
  have hf₂d : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → DifferentiableAt ℂ f₂ s := fun s h1 _ =>
    ((hHd (1 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id)).mul (hGd s (by linarith))
  -- the majorant, by the two bounds on the form's strip
  obtain ⟨C, hC0, hC⟩ := famHfn_decay hk hkc n
  obtain ⟨CG, hCG, hψ⟩ := famDigamma_growth n
  have hGb : ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ c → ‖G (σ + t * I)‖ ≤ CG * Real.log (2 + |t|) := by
    intro σ t h1 h2
    have h := hψ ((σ : ℂ) + t * I) (by simp; linarith) (by simp; linarith)
    rw [show ((σ : ℂ) + t * I).im = t by simp] at h
    exact h
  set M : ℝ := C * CG * 6 with hM
  have hM0 : 0 ≤ M := by positivity
  set φ : ℝ → ℝ := fun t => M * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) with hφ
  have hφi : Integrable φ := by
    have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3/2)
      (by rw [Module.finrank_self]; norm_num)).const_mul M
    exact this
  have hφlim : Filter.Tendsto (fun x : ℝ => M * (1 + x) ^ (-(3 / 2 : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => (1 + x) ^ (-(3 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)
    simpa using h1.const_mul M
  have hφtop : Filter.Tendsto φ Filter.atTop (nhds 0) := by
    have : φ = (fun x : ℝ => M * (1 + x) ^ (-(3 / 2 : ℝ))) ∘ (fun t : ℝ => ‖t‖) := by
      funext t; simp [hφ]
    rw [this]
    exact hφlim.comp (by simpa using Filter.tendsto_abs_atTop_atTop)
  have hφbot : Filter.Tendsto φ Filter.atBot (nhds 0) := by
    have : φ = (fun x : ℝ => M * (1 + x) ^ (-(3 / 2 : ℝ))) ∘ (fun t : ℝ => ‖t‖) := by
      funext t; simp [hφ]
    rw [this]
    exact hφlim.comp (by simpa using Filter.tendsto_abs_atBot_atTop)
  -- the two bounds on the lines: H at σ and at 1 − σ, each inside −1/2 − n ≤ · ≤ 3/2 + n for 1/2 ≤ σ ≤ c
  have hb₁ : ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ c → ‖f₁ (σ + t * I)‖ ≤ φ t := by
    intro σ t h1 h2
    have hH := hC σ t (by linarith) (by linarith)
    have hGG := hGb σ t h1 h2
    have hl := log_two_add_div_le (abs_nonneg t)
    calc ‖f₁ (σ + t * I)‖ = ‖Hfn k (σ + t * I)‖ * ‖G (σ + t * I)‖ := by simp only [hf₁, norm_mul]
      _ ≤ (C / (1 + t ^ 2)) * (CG * Real.log (2 + |t|)) :=
          mul_le_mul hH hGG (norm_nonneg _) (by positivity)
      _ = (C * CG) * (Real.log (2 + |t|) / (1 + |t| ^ 2)) := by
          rw [sq_abs]; ring
      _ ≤ (C * CG) * (6 * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = φ t := by simp only [hφ, hM, Real.norm_eq_abs]; ring
  have hb₂ : ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ c → ‖f₂ (σ + t * I)‖ ≤ φ t := by
    intro σ t h1 h2
    have e : (1 : ℂ) - ((σ : ℂ) + t * I) = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    have hH := hC (1 - σ) (-t) (by linarith) (by linarith)
    rw [neg_sq] at hH
    have hGG := hGb σ t h1 h2
    have hl := log_two_add_div_le (abs_nonneg t)
    calc ‖f₂ (σ + t * I)‖ = ‖Hfn k (((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)‖ * ‖G (σ + t * I)‖ := by
          simp only [hf₂, norm_mul]; rw [e]
      _ ≤ (C / (1 + t ^ 2)) * (CG * Real.log (2 + |t|)) :=
          mul_le_mul hH hGG (norm_nonneg _) (by positivity)
      _ = (C * CG) * (Real.log (2 + |t|) / (1 + |t| ^ 2)) := by
          rw [sq_abs]; ring
      _ ≤ (C * CG) * (6 * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = φ t := by simp only [hφ, hM, Real.norm_eq_abs]; ring
  -- shift both lines
  have hab : (1:ℝ) / 2 ≤ c := by linarith
  have hs₁ := vertical_line_shift hab hf₁d hφi hb₁ hφtop hφbot
  have hs₂ := vertical_line_shift hab hf₂d hφi hb₂ hφtop hφbot
  -- integrability on the lines
  have hi₁c : Integrable (fun t : ℝ => f₁ (c + t * I)) :=
    integrable_line (fun t => hf₁d _ (by simp; linarith) (by simp)) hφi (fun t => hb₁ c t hab le_rfl)
  have hi₂c : Integrable (fun t : ℝ => f₂ (c + t * I)) :=
    integrable_line (fun t => hf₂d _ (by simp; linarith) (by simp)) hφi (fun t => hb₂ c t hab le_rfl)
  have hi₁h : Integrable (fun t : ℝ => f₁ ((1/2 : ℝ) + t * I)) :=
    integrable_line (fun t => hf₁d _ (by simp) (by simp; linarith)) hφi (fun t => hb₁ (1/2) t le_rfl hab)
  have hi₂h : Integrable (fun t : ℝ => f₂ ((1/2 : ℝ) + t * I)) :=
    integrable_line (fun t => hf₂d _ (by simp) (by simp; linarith)) hφi (fun t => hb₂ (1/2) t le_rfl hab)
  -- the left side as ∫ f₁(c+it) + ∫ f₂(c+it)
  have hL : ∫ t : ℝ, (Hfn k (c + t * I) + Hfn k (1 - c - t * I)) * G (c + t * I)
      = (∫ t : ℝ, f₁ (c + t * I)) + ∫ t : ℝ, f₂ (c + t * I) := by
    rw [← integral_add hi₁c hi₂c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hf₁, hf₂]
    rw [show (1 : ℂ) - (↑c + ↑t * I) = 1 - ↑c - ↑t * I by ring]
    ring
  rw [hL, hs₁, hs₂]
  -- evaluate on the critical line
  have e₁ : ∀ t : ℝ, f₁ ((1/2 : ℝ) + t * I) = paperFT k t * G (1/2 + t * I) := by
    intro t
    simp only [hf₁, Hfn]
    congr 2
    · push_cast; field_simp; ring
    · push_cast; ring
  have e₂ : ∀ t : ℝ, f₂ ((1/2 : ℝ) + t * I) = paperFT k (((-t : ℝ) : ℂ)) * G (1/2 + t * I) := by
    intro t
    simp only [hf₂, Hfn]
    congr 2
    · push_cast; field_simp; ring
    · push_cast; ring
  simp_rw [e₁, e₂]
  -- t ↦ −t in the second integral
  have hneg : ∫ t : ℝ, paperFT k (((-t : ℝ) : ℂ)) * G (1/2 + t * I)
      = ∫ t : ℝ, paperFT k t * G (1/2 - t * I) := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [neg_neg]
    push_cast
    ring_nf
  rw [hneg, ← integral_add]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    ring
  · have := hi₁h; simp_rw [e₁] at this; exact this
  · have := hi₂h; simp_rw [e₂] at this
    have h2 := this.comp_neg
    simp only [neg_neg] at h2
    refine (h2.congr (Filter.Eventually.of_forall fun t => ?_))
    push_cast; ring_nf

/-- **[T](1)(iii) THE CONSTANT'S LINE ON THE FORM'S STRIP**, naming no form: `∫ H(1−c−it) dt = ∫ h(r) dr` for `1/2 ≤ c ≤ 3/2 + n`;
Chi/Main.lean :194's proof with the decay of `H` on `−1/2 − n ≤ σ ≤ 3/2 + n` (`famHfn_decay`) read at `1 − σ`. -/
theorem famConductor_line_shift {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (n : ℕ) {c : ℝ}
    (hc1 : 1 / 2 ≤ c) (hc2 : c ≤ 3 / 2 + (n : ℝ)) :
    ∫ t : ℝ, Hfn k (1 - c - t * I) = ∫ t : ℝ, paperFT k t := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hHd : Differentiable ℂ (Hfn k) := by
    have h := differentiable_paperFT hk.continuous hkc
    show Differentiable ℂ (fun s => paperFT k ((s - 1/2) / I))
    exact h.comp ((differentiable_id.sub_const _).div_const I)
  obtain ⟨C, hC0, hC⟩ := famHfn_decay hk hkc n
  set f : ℂ → ℂ := fun s => Hfn k (1 - s) with hf
  have hfd : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → DifferentiableAt ℂ f s := fun s _ _ =>
    (hHd (1 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id)
  set φ : ℝ → ℝ := fun t => C * (1 + t ^ 2)⁻¹ with hφ
  have hφi : Integrable φ := integrable_inv_one_add_sq.const_mul C
  have hb : ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ c → ‖f (σ + t * I)‖ ≤ φ t := by
    intro σ t h1 h2
    have e : (1 : ℂ) - (σ + t * I) = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    have := hC (1 - σ) (-t) (by linarith) (by linarith)
    rw [neg_sq, div_eq_mul_inv] at this
    simp only [hf, hφ]
    rw [e]
    exact this
  have hsq : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
  have hsq' : Tendsto (fun t : ℝ => 1 + t ^ 2) atBot atTop := by
    refine tendsto_atTop_add_const_left _ 1 ?_
    have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
    refine this.congr fun t => ?_
    simp
  have htop : Tendsto φ atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul C
  have hbot : Tendsto φ atBot (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsq').const_mul C
  have hshift := vertical_line_shift (f := f) (a := 1/2) (b := c) hc1 hfd hφi hb htop hbot
  have hL : (fun t : ℝ => Hfn k (1 - c - t * I)) = fun t : ℝ => f (c + t * I) := by
    funext t
    simp only [hf]
    congr 1
    ring
  have hR : (fun t : ℝ => f (((1/2 : ℝ) : ℂ) + t * I)) = fun t : ℝ => paperFT k ((-t : ℝ) : ℂ) := by
    funext t
    simp only [hf]
    unfold Hfn
    congr 1
    rw [div_eq_iff I_ne_zero]
    push_cast; ring
  rw [hL, hshift, hR]
  exact integral_neg_eq_self (fun t : ℝ => paperFT k (t : ℂ)) volume

/-- **[T](1)(iv) THE BRACKET** with the form's base: `ψ(1/2 + ir) + ψ(1/2 − ir) − 2 log(famLam Q) = famBracket Q r`. -/
theorem famZq_bracket (Q : BinForm) (r : ℝ) :
    Complex.digamma (1 / 2 + r * I) + Complex.digamma (1 / 2 - r * I) - 2 * (Real.log (famLam Q) : ℂ)
      = (famBracket Q r : ℂ) := by
  have hconj : (1 / 2 : ℂ) - r * I = (starRingEnd ℂ) (1 / 2 + r * I) := by
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hl : famLam Q = 2 * Real.pi / Real.sqrt (-(Q.disc : ℝ)) := rfl
  rw [hconj, Zeta23.digamma_conj, Complex.add_conj]
  unfold famBracket
  rw [show (1 / 2 : ℂ) + I * (r : ℂ) = 1 / 2 + r * I by ring, hl]
  push_cast
  ring

end ZQFamily
end Schema
end SIDEExplicitFormula
