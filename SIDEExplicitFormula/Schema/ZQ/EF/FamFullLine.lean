/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamFullLine.lean
THIS PROGRAMME'S WORK (act b802, ruling (R412)(4)(c), the plan's group 10b, the build T1-e of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE FULL LINE FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, AT THE ABSCISSA `E = 3/2 + n`, an edge of the form, following FullLine.lean (the
control, at `3/2`) with the completed function `famXi Q` (EF/FamXi.lean) in the place of `lamQ`, the form's coefficients in the place of
`cC`, the two bounds on the form's strip (EF/FamWide.lean) in the place of the narrow ones, and b801's rectangle, horizontals and good
heights (EF/FamContour.lean, EF/FamHeights.lean). [T](3):
* (i) ON THE LINE `Re s = E`: `Z'/Z` is bounded (`famNorm_logDeriv_zqFn_line_le`, at any `c ≥ E`, by `famC_summable`);
  `‖Λ'/Λ(E + it)‖ ≤ A + B log(2 + |t|)` (`famNorm_logDeriv_famXi_line_le`, by `logDeriv_famXi` and `famDigamma_growth`);
  `t ↦ Λ'/Λ(E + it)` is continuous (`famContinuous_logDeriv_famXi_line`); and the full-line integrand
  `F(t) = (H(E + it) + H(1 − E − it))·Λ'/Λ(E + it)` (`famFline`) is integrable (`integrable_famFline`, by `famHfn_decay` at `E` and
  `1 − E`, the two edges of its strip).
* (ii) THE FOLD (`famZq_verticals_eq`): for every real `R` the integral up `Re s = E` from `−R` to `R` of `H·Λ'/Λ`, less the one up
  `Re s = 1 − E`, is `i` times `∫_{−R}^{R} F`, by `logDeriv_famXi_one_sub`.
* (iii) THE FULL-LINE IDENTITY (`famZq_full_line_identity`): `(1/2π)∫ F = Σ_ρ m_ρ H(ρ) − H(0) − H(1)` over the configuration
  `famZeroConfig` at the edge, along the good heights `j + 6n + 7 ≤ R_j ≤ j + 6n + 8`, the horizontal sides vanishing, the zero sums
  tending to the whole by FamZeroSum.lean.
The definitions of Family.lean are used as they stand. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
SINCE ACT b808 ((R418)(4)(c), [T](3), design (A)): the five statements that pass through the series of `−Z'/Z`
(`famNorm_logDeriv_zqFn_line_le`, `famNorm_logDeriv_famXi_line_le`, `integrable_famFline`, `tendsto_interval_famFline`,
`famZq_full_line_identity`) take the hypothesis `famR Q 1 ≠ 0` beside the bundle and hand it on; the others stand as they were.
-/
import SIDEExplicitFormula.Schema.ZQ.FamLogDeriv
import SIDEExplicitFormula.Schema.ZQ.EF.FamZeroSum
import SIDEExplicitFormula.Schema.ZQ.EF.FamContour
import SIDEExplicitFormula.Schema.ZQ.EF.FullLine

open Complex Topology Filter Set MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

open Zeta23 Zeta23.WeilEF

/-- **[T](3)(i)** `Z'/Z` is bounded on `Re s = c ≥ E`, `E` an edge, by the absolutely convergent series of the form's coefficients. -/
theorem famNorm_logDeriv_zqFn_line_le {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) {E : ℝ} (hE : FamEdge Q E)
    {c : ℝ}
    (hc : E ≤ c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I)‖ ≤ M := by
  have hre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := fun t => by simp
  have hre0 : E ≤ ((c : ℂ)).re := by simpa using hc
  have hsum : Summable (fun m : ℕ => ‖LSeries.term (famCc Q) (c : ℂ) m‖) :=
    summable_norm_iff.mpr (famC_summable hShape hE hre0)
  refine ⟨∑' m : ℕ, ‖LSeries.term (famCc Q) (c : ℂ) m‖, tsum_nonneg fun _ => norm_nonneg _, fun t => ?_⟩
  have hre1 : E ≤ ((c : ℂ) + t * I).re := by rw [hre]; exact hc
  have h1 : logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I) = -LSeries (famCc Q) ((c : ℂ) + t * I) := by
    have h' : LSeries (famCc Q) ((c : ℂ) + t * I)
        = -(deriv (famZqFn Q hShape) ((c : ℂ) + t * I) / famZqFn Q hShape ((c : ℂ) + t * I)) :=
      famZqFn_logDeriv_of_edge hShape hQ1 hE _ hre1
    rw [h', neg_neg, logDeriv_apply]
  have hnorm : ∀ m : ℕ, ‖LSeries.term (famCc Q) ((c : ℂ) + t * I) m‖ = ‖LSeries.term (famCc Q) (c : ℂ) m‖ := by
    intro m
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hre, Complex.ofReal_re]
  have hsum' : Summable (fun m : ℕ => ‖LSeries.term (famCc Q) ((c : ℂ) + t * I) m‖) := by
    simp_rw [hnorm]; exact hsum
  rw [h1, norm_neg, LSeries]
  calc ‖∑' m, LSeries.term (famCc Q) ((c : ℂ) + t * I) m‖
      ≤ ∑' m, ‖LSeries.term (famCc Q) ((c : ℂ) + t * I) m‖ := norm_tsum_le_tsum_norm hsum'
    _ = ∑' m, ‖LSeries.term (famCc Q) (c : ℂ) m‖ := by simp_rw [hnorm]

/-- **[T](3)(i)** `‖Λ'/Λ(c + it)‖ ≤ A + B log(2 + |t|)` on `c = 3/2 + n`. -/
theorem famNorm_logDeriv_famXi_line_le {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) (n : ℕ)
    (hE : FamEdge Q (3 / 2 + n))
    {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ t : ℝ, ‖logDeriv (famXi Q hShape) ((c : ℂ) + t * I)‖ ≤ A + B * Real.log (2 + |t|) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨M, hM0, hM⟩ := famNorm_logDeriv_zqFn_line_le hShape hQ1 hE (c := c) hc.ge
  obtain ⟨CG, hCG, hψ⟩ := famDigamma_growth n
  refine ⟨‖(Real.log (famLam Q) : ℂ)‖ + M, CG, by positivity, hCG.le, fun t => ?_⟩
  have hre : ((c : ℂ) + t * I).re = c := by simp
  have him : ((c : ℂ) + t * I).im = t := by simp
  have hc1 : 1 < c := by rw [hc]; linarith
  have hz := famZqFn_ne_zero_of_edge_le hShape hE ((c : ℂ) + t * I) (by rw [hre]; exact hc.ge)
  rw [logDeriv_famXi hShape (by rw [hre]; linarith) (ZQ.EF.line_ne_one hc1 t) hz]
  have hg := hψ ((c : ℂ) + t * I) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [him] at hg
  calc ‖-(Real.log (famLam Q) : ℂ) + Complex.digamma ((c : ℂ) + t * I) + logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I)‖
      ≤ ‖-(Real.log (famLam Q) : ℂ)‖ + ‖Complex.digamma ((c : ℂ) + t * I)‖
          + ‖logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I)‖ := norm_add₃_le
    _ ≤ ‖(Real.log (famLam Q) : ℂ)‖ + CG * Real.log (2 + |t|) + M := by
        rw [norm_neg]
        exact add_le_add (add_le_add le_rfl hg) (hM t)
    _ = ‖(Real.log (famLam Q) : ℂ)‖ + M + CG * Real.log (2 + |t|) := by ring

/-- **[T](3)(i)** `t ↦ Λ'/Λ(c + it)` is continuous on `c = 3/2 + n`. -/
theorem famContinuous_logDeriv_famXi_line {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n))
    {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) :
    Continuous (fun t : ℝ => logDeriv (famXi Q hShape) ((c : ℂ) + t * I)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc1 : 1 < c := by rw [hc]; linarith
  have hline : Continuous (fun t : ℝ => ((c : ℂ) + t * I)) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hre : ((c : ℂ) + t * I).re = c := by simp
  have hne : famXi Q hShape ((c : ℂ) + t * I) ≠ 0 :=
    famXi_ne_zero_of_edge_le hShape hE (by rw [hre]; exact hc.ge)
  have han := famXi_analyticAt hShape (ZQ.EF.line_ne_zero hc1 t) (ZQ.EF.line_ne_one hc1 t)
  have : ContinuousAt (fun s => deriv (famXi Q hShape) s / famXi Q hShape s) ((c : ℂ) + t * I) :=
    han.deriv.continuousAt.div han.continuousAt hne
  show ContinuousAt ((fun s => deriv (famXi Q hShape) s / famXi Q hShape s) ∘ (fun t : ℝ => (c : ℂ) + t * I)) t
  exact ContinuousAt.comp this hline.continuousAt

/-- **The full-line integrand for the form**: `(H(c+it) + H(1−c−it))·Λ'/Λ(c+it)`, `Λ = famXi Q` being self-dual. -/
def famFline (Q : BinForm) (hShape : FamShape Q) (k : ℝ → ℂ) (c : ℝ) (t : ℝ) : ℂ :=
  (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * logDeriv (famXi Q hShape) ((c : ℂ) + t * I)

/-- **[T](3)(i) THE INTEGRABILITY** of the full-line integrand on `c = 3/2 + n`, by the decay of `H` on the form's strip at `c` and
`1 − c`. -/
theorem integrable_famFline {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) (n : ℕ) (hE : FamEdge Q (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) :
    Integrable (famFline Q hShape k c) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨C, hC0, hC⟩ := famHfn_decay hk hkc n
  have hd1 : ∀ t : ℝ, ‖Hfn k ((c : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2) := fun t => hC c t (by linarith) (by linarith)
  have hd2 : ∀ t : ℝ, ‖Hfn k (1 - c - t * I)‖ ≤ C / (1 + t ^ 2) := by
    intro t
    have h2 := hC (1 - c) (-t) (by linarith) (by linarith)
    rw [← one_sub_cast, neg_sq] at h2
    exact h2
  obtain ⟨A, B, hA, hB, hψ⟩ := famNorm_logDeriv_famXi_line_le hShape hQ1 n hE hc
  have i1 := GRHWeil.integrable_mul_of_decay_log (continuous_Hfn_line hk hkc c) hC0 hd1
    (famContinuous_logDeriv_famXi_line hShape n hE hc) hA hB hψ
  have i2 := GRHWeil.integrable_mul_of_decay_log (continuous_Hfn_reflect hk hkc c) hC0 hd2
    (famContinuous_logDeriv_famXi_line hShape n hE hc) hA hB hψ
  refine (i1.add i2).congr (Eventually.of_forall fun t => ?_)
  simp only [famFline, Pi.add_apply]
  ring

/-- **[T](3)(ii) THE FOLD**: for every `R`, `V_f(c; −R, R) − V_f(1−c; −R, R) = I • ∫_{−R}^{R} F`, `f := H·Λ'/Λ`, at `c = 3/2 + n`. -/
theorem famZq_verticals_eq {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) (R : ℝ) :
    VIntegral (fun s => Hfn k s * logDeriv (famXi Q hShape) s) c (-R) R
      - VIntegral (fun s => Hfn k s * logDeriv (famXi Q hShape) s) (1 - c) (-R) R
      = I • ∫ t in (-R)..R, famFline Q hShape k c t := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc1 : 1 < c := by rw [hc]; linarith
  have hLc := famContinuous_logDeriv_famXi_line hShape n hE hc
  have hHc := continuous_Hfn_line hk hkc c
  have hH2 : Continuous (fun t : ℝ => Hfn k (1 - c - t * I)) := continuous_Hfn_reflect hk hkc c
  -- the left-line integrand, pointwise, through the reflection
  have hleft : ∀ y : ℝ, Hfn k (((1 - c : ℝ) : ℂ) + y * I) * logDeriv (famXi Q hShape) (((1 - c : ℝ) : ℂ) + y * I)
      = -(Hfn k (1 - c - ((-y : ℝ) : ℂ) * I) * logDeriv (famXi Q hShape) ((c : ℂ) + ((-y : ℝ) : ℂ) * I)) := by
    intro y
    have hs : ((1 - c : ℝ) : ℂ) + y * I = 1 - ((c : ℂ) + ((-y : ℝ) : ℂ) * I) := by push_cast; ring
    rw [hs, logDeriv_famXi_one_sub hShape (ZQ.EF.line_ne_zero hc1 (-y)) (ZQ.EF.line_ne_one hc1 (-y))]
    have : (1:ℂ) - ((c : ℂ) + ((-y:ℝ):ℂ) * I) = 1 - c - ((-y : ℝ) : ℂ) * I := by ring
    rw [this]; ring
  have hI1 : IntervalIntegrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * logDeriv (famXi Q hShape) ((c : ℂ) + t * I))
      volume (-R) R := (hHc.mul hLc).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun t : ℝ => Hfn k (1 - c - t * I) * logDeriv (famXi Q hShape) ((c : ℂ) + t * I))
      volume (-R) R := (hH2.mul hLc).intervalIntegrable _ _
  have hfold : (∫ y in (-R)..R, Hfn k (((1 - c : ℝ) : ℂ) + y * I) * logDeriv (famXi Q hShape) (((1 - c : ℝ) : ℂ) + y * I))
      = -∫ t in (-R)..R, Hfn k (1 - c - t * I) * logDeriv (famXi Q hShape) ((c : ℂ) + t * I) := by
    simp_rw [hleft]
    rw [intervalIntegral.integral_neg]
    have h := intervalIntegral.integral_comp_neg (a := -R) (b := R)
      (fun t : ℝ => Hfn k (1 - c - t * I) * logDeriv (famXi Q hShape) ((c : ℂ) + t * I))
    simp only [neg_neg] at h
    rw [← h]
  dsimp only [VIntegral]
  rw [hfold, ← smul_sub, sub_neg_eq_add, ← intervalIntegral.integral_add hI1 hI2]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [famFline]
  ring

/-- The truncated integrals converge to the full-line integral along any `R_j → ∞`. -/
theorem tendsto_interval_famFline {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) (n : ℕ)
    (hE : FamEdge Q (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ))
    {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) ≤ R j) :
    Tendsto (fun j : ℕ => ∫ t in (-R j)..R j, famFline Q hShape k c t) atTop (𝓝 (∫ t, famFline Q hShape k c t)) := by
  have hRtop : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
  exact intervalIntegral_tendsto_integral (integrable_famFline hShape hQ1 n hE hk hkc hc)
    (tendsto_neg_atTop_atBot.comp hRtop) hRtop

/-- **[T](3)(iii) THE FULL-LINE IDENTITY** at `c = 3/2 + n` (`R → ∞` along the good heights; the horizontal pieces vanish). -/
theorem famZq_full_line_identity {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) (n : ℕ)
    (hE : FamEdge Q (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, famFline Q hShape k c t
      = (∑' ρ : (famZeroConfig Q hShape hE).carrier, ((famZeroConfig Q hShape hE).mult ρ : ℂ) * Hfn k ρ)
        - Hfn k 0 - Hfn k 1 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hJ : ((6 * n + 7 : ℕ) : ℝ) = 6 * (n : ℝ) + 7 := by push_cast; ring
  obtain ⟨Cg, hCg, R, hR⟩ := famZq_good_heights hShape n hE
  set f : ℂ → ℂ := fun s => Hfn k s * logDeriv (famXi Q hShape) s with hf
  -- the rectangle identity at every height R_j
  have hrect : ∀ j : ℕ, ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | ρ ∈ (famZeroConfig Q hShape hE).carrier ∧ -R j < ρ.im ∧ ρ.im < R j}) ∧
      RectangleIntegral' f (((1 - c : ℝ) : ℂ) - R j * I) ((c : ℝ) + R j * I)
        = (∑ ρ ∈ Z, ((famZeroConfig Q hShape hE).mult ρ : ℂ) * Hfn k ρ) - Hfn k 0 - Hfn k 1 := by
    intro j
    obtain ⟨h1', h2, h3⟩ := hR j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact famZq_rectangle_identity hShape n hE hk hkc hc (R := R j) (by linarith)
      (famXi_ne_zero_on_horizontals (E := c) (R := R j) hShape
        (fun s him hr1 hr2 => (h3 s him hr1 (by linarith)).1))
  choose Z hZ hEq using hrect
  -- the three limits
  obtain ⟨hHtop, hHbot⟩ := famZq_horizontal_vanish hShape n hk hkc hc hCg hR
  have hZlim := famZq_zero_sum_limit hShape n hE hk hkc (R := R) (fun j => ⟨(hR j).1, (hR j).2.1⟩) hZ
  have hV := tendsto_interval_famFline hShape hQ1 n hE hk hkc hc (R := R) (fun j => by linarith [(hR j).1])
  -- decomposition of the normalized rectangle integral
  have hdec : ∀ j : ℕ, RectangleIntegral' f (((1 - c : ℝ) : ℂ) - R j * I) ((c : ℝ) + R j * I)
      = (1 / (2 * Real.pi * I) : ℂ) * (HIntegral f (1 - c) c (-(R j)) - HIntegral f (1 - c) c (R j))
        + (1 / (2 * Real.pi) : ℂ) * ∫ t in (-R j)..R j, famFline Q hShape k c t := by
    intro j
    obtain ⟨e1, e2, e3, e4⟩ := corner_re_im c (R j)
    rw [RectangleIntegral', RectangleIntegral, smul_eq_mul, e1, e2, e3, e4]
    have hv := famZq_verticals_eq hShape n hE hk hkc hc (R j)
    rw [hf]
    rw [show ∀ A B V₁ V₂ : ℂ, A - B + V₁ - V₂ = (A - B) + (V₁ - V₂) from fun _ _ _ _ => by ring, hv,
      smul_eq_mul, mul_add, inv_two_pi_I_mul_I]
  -- LHS → (1/2π) ∫ F
  have hL : Tendsto (fun j : ℕ => RectangleIntegral' f (((1 - c : ℝ) : ℂ) - R j * I) ((c : ℝ) + R j * I))
      atTop (𝓝 ((1 / (2 * Real.pi) : ℂ) * ∫ t, famFline Q hShape k c t)) := by
    have h := ((hHbot.sub hHtop).const_mul (1 / (2 * Real.pi * I) : ℂ)).add
      (hV.const_mul (1 / (2 * Real.pi) : ℂ))
    simp only [sub_zero, mul_zero, zero_add] at h
    refine h.congr fun j => ?_
    rw [hdec j]
  have hL' : Tendsto (fun j : ℕ => (∑ ρ ∈ Z j, ((famZeroConfig Q hShape hE).mult ρ : ℂ) * Hfn k ρ) - Hfn k 0 - Hfn k 1)
      atTop (𝓝 ((1 / (2 * Real.pi) : ℂ) * ∫ t, famFline Q hShape k c t)) :=
    hL.congr fun j => hEq j
  exact tendsto_nhds_unique hL' ((hZlim.sub tendsto_const_nhds).sub tendsto_const_nhds)

end ZQFamily
end Schema
end SIDEExplicitFormula
