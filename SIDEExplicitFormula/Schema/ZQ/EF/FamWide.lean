/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamWide.lean
THIS PROGRAMME'S WORK (act b801, ruling (R411)(4)(a), the plan's group 10a, the build T1-d of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE TWO BOUNDS ON THE FORM'S STRIP ([T](2)), each a new theorem beside the one it widens, for every natural `n`; neither file widened is
edited, as Chi/GammaWide.lean was written at b570.
* (i) THE DECAY OF `H` (`famHfn_decay`): a constant depending on `k` and `n` with `‖H(σ + it)‖ ≤ C/(1 + t²)` for every real `t` and
  `−1/2 − n ≤ σ ≤ 3/2 + n`. It widens Zeta23's `norm_Hfn_le` (Zeta23/WeilEF/FullLine.lean :53, `−1 ≤ σ ≤ 2`): the same proof, whose
  strip enters once as `|Im z| ≤ 3/2` for `z = t + i(1/2 − σ)`, read as `|Im z| ≤ 1 + n`, the constant carrying `exp((1 + n)B)`.
* (ii) THE DIGAMMA FUNCTION (`famDigamma_growth`): a constant depending on `n` with `‖ψ(s)‖ ≤ C log(2 + |Im s|)` for
  `1/4 ≤ Re s ≤ 2 + n`. It widens `digamma_growth_strip_wide` (Chi/GammaWide.lean :23, `1/4 ≤ Re s ≤ 2`): the same proof, the compact
  rectangle `[1/4, 2 + n] × [−1/2, 1/2]` and `‖s‖ ≤ (2 + n) + |Im s| ≤ (2 + n)(2 + |Im s|)`, the constant carrying `log(2 + n)`.
Nothing here is a statement about any zero; nothing here locates a zero or proves RH or GRH for any function.
-/
import Zeta23.WeilEF.FullLine
import SIDEExplicitFormula.Chi.GammaWide

open Complex MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **[T](2)(i) THE DECAY OF `H` ON THE FORM'S STRIP**: `‖H(σ + it)‖ ≤ C/(1 + t²)` on `−1/2 − n ≤ σ ≤ 3/2 + n`; the proof of
Zeta23's `norm_Hfn_le` (FullLine.lean :53) with `|Im z| ≤ 1 + n` in the place of `|Im z| ≤ 3/2`. -/
theorem famHfn_decay {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, -1 / 2 - (n : ℝ) ≤ σ → σ ≤ 3 / 2 + (n : ℝ) →
      ‖Zeta23.WeilEF.Hfn k ((σ : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨Λ₁, hΛ₁⟩ := Zeta23.EF.exists_abs_le_of_hasCompactSupport hkc
  set B : ℝ := max Λ₁ 0 with hB
  have hsupp : ∀ u, k u ≠ 0 → |u| ≤ B := fun u hu => (hΛ₁ u hu).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  set A : ℝ := Real.exp ((1 + (n : ℝ)) * B) * ((∫ u, ‖k u‖) + ∫ u, ‖deriv (deriv k) u‖) with hA
  have hI1 : 0 ≤ ∫ u, ‖k u‖ := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ ∫ u, ‖deriv (deriv k) u‖ := integral_nonneg fun _ => norm_nonneg _
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * A, by positivity, fun σ t hσ1 hσ2 => ?_⟩
  rw [Zeta23.WeilEF.Hfn_apply]
  set z : ℂ := (t : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * I with hz
  have hzim : z.im = 1 / 2 - σ := by simp [hz]
  have hzre : z.re = t := by simp [hz]
  have him : |z.im| ≤ 1 + (n : ℝ) := by
    rw [hzim, abs_le]
    constructor <;> linarith
  have hexp : Real.exp (|z.im| * B) ≤ Real.exp ((1 + (n : ℝ)) * B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right him hB0)
  have hzn : |t| ≤ ‖z‖ := by
    rw [← hzre]
    exact Complex.abs_re_le_norm z
  have ht2 : 0 < 1 + t ^ 2 := by positivity
  by_cases ht : |t| ≤ 1
  · -- small t: the L¹ bound
    have h1 := Zeta23.norm_paperFT_le hki hsupp z
    calc ‖Zeta23.paperFT k z‖ ≤ Real.exp (|z.im| * B) * ∫ u, ‖k u‖ := h1
      _ ≤ Real.exp ((1 + (n : ℝ)) * B) * ∫ u, ‖k u‖ := by gcongr
      _ ≤ A := by rw [hA]; nlinarith [Real.exp_pos ((1 + (n : ℝ)) * B)]
      _ ≤ 2 * A / (1 + t ^ 2) := by
          rw [le_div_iff₀ ht2]
          have : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
          nlinarith
  · -- large t: the second-derivative bound
    have ht' : 1 < |t| := not_le.mp ht
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hzn
      linarith
    have h2 := Zeta23.norm_paperFT_le_div hk hsupp hz0
    have hzsq : t ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hzn 2
    have ht1 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    calc ‖Zeta23.paperFT k z‖ ≤ Real.exp (|z.im| * B) * (∫ u, ‖deriv (deriv k) u‖) / ‖z‖ ^ 2 := h2
      _ ≤ Real.exp ((1 + (n : ℝ)) * B) * (∫ u, ‖deriv (deriv k) u‖) / t ^ 2 := by
          gcongr
      _ ≤ A / t ^ 2 := by
          gcongr; rw [hA]; nlinarith [Real.exp_pos ((1 + (n : ℝ)) * B)]
      _ ≤ 2 * A / (1 + t ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) ht2]; nlinarith

/-- **[T](2)(ii) THE DIGAMMA FUNCTION ON THE FORM'S STRIP**: `‖ψ(s)‖ ≤ C log(2 + |Im s|)` on `1/4 ≤ Re s ≤ 2 + n`; the proof of
`digamma_growth_strip_wide` (Chi/GammaWide.lean :23) with `2 + n` in the place of `2`. -/
theorem famDigamma_growth (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 + (n : ℝ) →
    ‖Complex.digamma s‖ ≤ C * Real.log (2 + |s.im|) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- differentiability of ψ on the right half-plane
  have hdiff : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ Complex.digamma s := by
    intro s hs
    have hzero : ∀ m : ℕ, s ≠ -(m : ℂ) := by
      intro m h
      rw [h] at hs
      simp only [Complex.neg_re, Complex.natCast_re] at hs
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hΓan : AnalyticAt ℂ Complex.Gamma s := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [hopen.mem_nhds hs] with w hw
      refine Complex.differentiableAt_Gamma w fun m => ?_
      intro h
      rw [h] at hw
      simp only [Complex.neg_re, Complex.natCast_re] at hw
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hΓne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hzero
    have hψan : AnalyticAt ℂ Complex.digamma s := by
      have h1 : AnalyticAt ℂ (deriv Complex.Gamma) s := hΓan.deriv
      have h2 := h1.div hΓan hΓne
      exact h2.congr (by
        filter_upwards with w
        rw [Complex.digamma_def, logDeriv_apply]
        rfl)
    exact hψan.differentiableAt
  -- bound on the compact rectangle [1/4, 2 + n] × [−1/2, 1/2]
  have hK : IsCompact (Complex.reProdIm (Set.Icc (1/4 : ℝ) (2 + (n : ℝ))) (Set.Icc (-(1/2) : ℝ) (1/2))) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcontK : ContinuousOn Complex.digamma
      (Complex.reProdIm (Set.Icc (1/4 : ℝ) (2 + (n : ℝ))) (Set.Icc (-(1/2) : ℝ) (1/2))) := by
    intro s hs
    have hsre : 1/4 ≤ s.re := (Complex.mem_reProdIm.mp hs).1.1
    exact ((hdiff s (by linarith)).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcontK
  have hM0 : (0 : ℝ) ≤ M := by
    have h := hM (1/2 : ℂ) (by
      rw [Complex.mem_reProdIm]
      constructor
      · simp only [Complex.div_ofNat_re, Complex.one_re]
        rw [Set.mem_Icc]
        constructor <;> linarith
      · simp only [Complex.div_ofNat_im, Complex.one_im]
        norm_num)
    exact le_trans (norm_nonneg _) h
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlogW : (0 : ℝ) ≤ Real.log (2 + (n : ℝ)) := Real.log_nonneg (by linarith)
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 14 + Real.pi + Real.log 4 + Real.log (2 + (n : ℝ)) := ⟨_, rfl⟩
  have hK₀0 : (0 : ℝ) < K₀ := by
    rw [hK₀]
    linarith
  have hKl : 0 < K₀ / Real.log 2 := div_pos hK₀0 hlog2
  have hCpos : 0 < max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1 := by
    have := le_max_right (M / Real.log 2) (1 + K₀ / Real.log 2)
    linarith
  refine ⟨max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1, hCpos, fun s hre1 hre2 => ?_⟩
  have hlogmono : Real.log 2 ≤ Real.log (2 + |s.im|) := by
    apply Real.log_le_log (by norm_num)
    have := abs_nonneg s.im
    linarith
  have hlogpos : (0 : ℝ) < Real.log (2 + |s.im|) := lt_of_lt_of_le hlog2 hlogmono
  rcases le_or_gt (|s.im|) (1/2) with him | him
  · -- compact part
    have hsK : s ∈ Complex.reProdIm (Set.Icc (1/4 : ℝ) (2 + (n : ℝ))) (Set.Icc (-(1/2) : ℝ) (1/2)) := by
      rw [Complex.mem_reProdIm]
      refine ⟨⟨hre1, hre2⟩, ?_⟩
      rw [Set.mem_Icc]
      constructor <;> [linarith [neg_abs_le s.im]; linarith [le_abs_self s.im]]
    calc ‖Complex.digamma s‖ ≤ M := hM s hsK
      _ = (M / Real.log 2) * Real.log 2 := by
          field_simp
      _ ≤ (max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1) * Real.log (2 + |s.im|) := by
          apply mul_le_mul ?_ hlogmono hlog2.le hCpos.le
          calc M / Real.log 2 ≤ max (M / Real.log 2) (1 + K₀ / Real.log 2) := le_max_left _ _
            _ ≤ max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1 := by linarith
  · -- Stirling part: ‖ψ‖ ≤ ‖ψ − log s + (1/2)/s‖ + ‖log s‖ + ‖(1/2)/s‖
    have hsre0 : (0 : ℝ) < s.re := by linarith
    have hst := Zeta23.StirlingVert.digamma_stirling (w := s) hsre0 (by linarith)
    have hsnorm_lo : (1/4 : ℝ) ≤ ‖s‖ :=
      le_trans hre1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm s))
    have hsnorm0 : (0 : ℝ) < ‖s‖ := by linarith
    have hsnorm_hi : ‖s‖ ≤ (2 + (n : ℝ)) + |s.im| := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ (2 + (n : ℝ)) + |s.im| := by
            have : |s.re| ≤ 2 + (n : ℝ) := by
              rw [abs_le]
              constructor <;> linarith
            linarith
    have hprod : (2 + (n : ℝ)) + |s.im| ≤ (2 + (n : ℝ)) * (2 + |s.im|) := by
      nlinarith [abs_nonneg s.im, mul_nonneg hn0 (abs_nonneg s.im)]
    have hlogsplit : Real.log ((2 + (n : ℝ)) * (2 + |s.im|)) = Real.log (2 + (n : ℝ)) + Real.log (2 + |s.im|) :=
      Real.log_mul (by positivity) (by positivity)
    -- ‖log s‖ ≤ |log ‖s‖| + π ≤ (log 4 + log(2 + n) + log(2+|im|)) + π
    have hlog_s : ‖Complex.log s‖ ≤ |Real.log ‖s‖| + Real.pi := by
      calc ‖Complex.log s‖ ≤ |(Complex.log s).re| + |(Complex.log s).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ |Real.log ‖s‖| + Real.pi := by
            rw [Complex.log_re, Complex.log_im]
            have := Complex.abs_arg_le_pi s
            linarith [abs_nonneg (Complex.arg s)]
    have hlog_abs : |Real.log ‖s‖| ≤ Real.log 4 + Real.log (2 + (n : ℝ)) + Real.log (2 + |s.im|) := by
      rcases le_or_gt (Real.log ‖s‖) 0 with hneg | hpos
      · -- ‖s‖ ≤ 1-ish: |log| = −log ≤ log 4 since ‖s‖ ≥ 1/4
        have h1 : Real.log (1/4 : ℝ) ≤ Real.log ‖s‖ := Real.log_le_log (by norm_num) hsnorm_lo
        have h2 : Real.log (1/4 : ℝ) = -Real.log 4 := by
          rw [show (1/4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]
        rw [abs_of_nonpos hneg]
        have h3 : (0 : ℝ) ≤ Real.log (2 + |s.im|) := by
          apply Real.log_nonneg
          have := abs_nonneg s.im
          linarith
        linarith
      · rw [abs_of_pos hpos]
        have h1 : Real.log ‖s‖ ≤ Real.log ((2 + (n : ℝ)) * (2 + |s.im|)) := by
          apply Real.log_le_log hsnorm0
          linarith
        linarith
    have hinv_s : ‖(1/2 : ℂ) / s‖ ≤ 2 := by
      rw [norm_div]
      have h1 : ‖(1/2 : ℂ)‖ = 1/2 := by
        rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rw [h1, div_le_iff₀ hsnorm0]
      linarith
    have him2 : 3 / s.im ^ 2 ≤ 12 := by
      have h1 : (1/4 : ℝ) ≤ s.im ^ 2 := by
        have h2 : (1/2 : ℝ) ≤ |s.im| := him.le
        nlinarith [abs_nonneg s.im, sq_abs s.im]
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    have htot : ‖Complex.digamma s‖ ≤ Real.log (2 + |s.im|) + K₀ := by
      have h1 : ‖Complex.digamma s‖
          ≤ ‖Complex.digamma s - Complex.log s + (1/2 : ℂ) / s‖ + ‖Complex.log s‖
            + ‖(1/2 : ℂ) / s‖ := by
        have h2 : Complex.digamma s = (Complex.digamma s - Complex.log s + (1/2 : ℂ) / s)
            + Complex.log s - (1/2 : ℂ) / s := by ring
        calc ‖Complex.digamma s‖
            = ‖(Complex.digamma s - Complex.log s + (1/2 : ℂ) / s)
                + Complex.log s - (1/2 : ℂ) / s‖ := by rw [← h2]
          _ ≤ ‖(Complex.digamma s - Complex.log s + (1/2 : ℂ) / s) + Complex.log s‖
              + ‖(1/2 : ℂ) / s‖ := norm_sub_le _ _
          _ ≤ ‖Complex.digamma s - Complex.log s + (1/2 : ℂ) / s‖ + ‖Complex.log s‖
              + ‖(1/2 : ℂ) / s‖ := by
              have := norm_add_le (Complex.digamma s - Complex.log s + (1/2 : ℂ) / s)
                (Complex.log s)
              linarith
      rw [hK₀]
      have hπ4 : Real.pi < 4 := Real.pi_lt_four
      calc ‖Complex.digamma s‖
          ≤ ‖Complex.digamma s - Complex.log s + (1/2 : ℂ) / s‖ + ‖Complex.log s‖
            + ‖(1/2 : ℂ) / s‖ := h1
        _ ≤ 3 / s.im ^ 2 + (|Real.log ‖s‖| + Real.pi) + 2 := by
            have := hst
            linarith [hlog_s, hinv_s]
        _ ≤ 12 + ((Real.log 4 + Real.log (2 + (n : ℝ)) + Real.log (2 + |s.im|)) + Real.pi) + 2 := by
            linarith [him2, hlog_abs]
        _ ≤ Real.log (2 + |s.im|) + (14 + Real.pi + Real.log 4 + Real.log (2 + (n : ℝ))) := by linarith
    calc ‖Complex.digamma s‖ ≤ Real.log (2 + |s.im|) + K₀ := htot
      _ ≤ Real.log (2 + |s.im|) + (K₀ / Real.log 2) * Real.log (2 + |s.im|) := by
          have h3 : K₀ / Real.log 2 * Real.log 2 ≤ K₀ / Real.log 2 * Real.log (2 + |s.im|) :=
            mul_le_mul_of_nonneg_left hlogmono hKl.le
          have h4 : K₀ / Real.log 2 * Real.log 2 = K₀ := by field_simp
          linarith
      _ = (1 + K₀ / Real.log 2) * Real.log (2 + |s.im|) := by ring
      _ ≤ (max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1) * Real.log (2 + |s.im|) := by
          apply mul_le_mul_of_nonneg_right ?_ hlogpos.le
          calc (1 + K₀ / Real.log 2) ≤ max (M / Real.log 2) (1 + K₀ / Real.log 2) :=
                le_max_right _ _
            _ ≤ max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1 := by linarith

end ZQFamily
end Schema
end SIDEExplicitFormula
