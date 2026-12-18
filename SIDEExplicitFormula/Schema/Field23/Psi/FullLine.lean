/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/FullLine.lean
THIS PROGRAMME'S WORK (act b831, ruling (R441)(4)(b), [T](2)(iii)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE FULL LINE AT `psiLam`, AT THE ABSCISSA `c = 3/2 + n` OF AN EDGE, BY THE ROUTE THAT TAKES NO PREMISE, following FamFullLine.lean at
v0.62 with the entire function `psiLam` in the place of `famXi Q`, b829's series (`psi_lc_summable`) in the place of the form's, the
logarithmic derivative of Rectangle.lean (`logDeriv_psiLam`, `logDeriv_psiLam_one_sub`) in the place of the family's two, and the contour of
Rectangle.lean (`psi_contour`) with the sum over the zeros of ZeroSum.lean (`psi_zero_sum_limit`). [T](2)(iii):
  ON THE LINE: `psiFn′/psiFn` is bounded on `Re s = c ≥ E` (`psi_norm_logDeriv_psiFn_line_le`); `‖psiLam′/psiLam(c + it)‖ ≤ A +
      B log(2 + |t|)` (`psi_norm_logDeriv_psiLam_line_le`); `t ↦ psiLam′/psiLam(c + it)` is continuous (`psi_continuous_logDeriv_psiLam_line`);
      the full-line integrand `F(t) = (H(c + it) + H(1 − c − it))·psiLam′/psiLam(c + it)` (`psiFline`) is integrable (`integrable_psiFline`).
  THE FOLD (`psi_verticals_eq`): the integral up `Re s = c` less the one up `Re s = 1 − c` is `i ∫ F`, by the reflection.
  THE FULL LINE (`psi_full_line_identity`): `(1/2π)∫ F = Σ m_ρ H(ρ)` over the configuration `psiConfig hE`, with NO `−H(0) − H(1)`.
In the place of the census's rows (relay data/b825_census.txt :205 to :211), each at `psiLam` with no condition off `0` and `1`, the
statement of :211 restated without the pole terms (the control of [T](5)(i)).
No theorem here takes a hypothesis that is a statement about the function. The hypotheses bound are the variables, an edge
(`SignedEdge`, Edge.lean :45), the abscissa and the test function with its class.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann
Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.ZeroSum
import SIDEExplicitFormula.Schema.ZQ.EF.FamFullLine

open Complex Topology Filter Set MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily Zeta23 Zeta23.WeilEF

/-- `psiFn′/psiFn` is bounded on `Re s = c ≥ E`, `E` an edge, by the absolutely convergent series of `lc psiA`. -/
theorem psi_norm_logDeriv_psiFn_line_le {E : ℝ} (hE : SignedEdge psiA E) {c : ℝ} (hc : E ≤ c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖logDeriv psiFn ((c : ℂ) + t * I)‖ ≤ M := by
  have hre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := fun t => by simp
  have hsum : Summable (fun m : ℕ => ‖LSeries.term psiCc (c : ℂ) m‖) := psi_lc_summable hE (by simpa using hc)
  refine ⟨∑' m : ℕ, ‖LSeries.term psiCc (c : ℂ) m‖, tsum_nonneg fun _ => norm_nonneg _, fun t => ?_⟩
  have hre1 : E ≤ ((c : ℂ) + t * I).re := by rw [hre]; exact hc
  have h1 : logDeriv psiFn ((c : ℂ) + t * I) = -LSeries psiCc ((c : ℂ) + t * I) := by
    rw [← psiNeg_logDeriv_eq hE hre1, neg_neg]
  have hnorm : ∀ m : ℕ, ‖LSeries.term psiCc ((c : ℂ) + t * I) m‖ = ‖LSeries.term psiCc (c : ℂ) m‖ := by
    intro m
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hre, Complex.ofReal_re]
  have hsum' : Summable (fun m : ℕ => ‖LSeries.term psiCc ((c : ℂ) + t * I) m‖) := by
    simp_rw [hnorm]; exact hsum
  rw [h1, norm_neg, LSeries]
  calc ‖∑' m, LSeries.term psiCc ((c : ℂ) + t * I) m‖
      ≤ ∑' m, ‖LSeries.term psiCc ((c : ℂ) + t * I) m‖ := norm_tsum_le_tsum_norm hsum'
    _ = ∑' m, ‖LSeries.term psiCc (c : ℂ) m‖ := by simp_rw [hnorm]

/-- `‖psiLam′/psiLam(c + it)‖ ≤ A + B log(2 + |t|)` on `c = 3/2 + n`. -/
theorem psi_norm_logDeriv_psiLam_line_le (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n))
    {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ t : ℝ, ‖logDeriv psiLam ((c : ℂ) + t * I)‖ ≤ A + B * Real.log (2 + |t|) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨M, hM0, hM⟩ := psi_norm_logDeriv_psiFn_line_le hE (c := c) hc.ge
  obtain ⟨CG, hCG, hψ⟩ := famDigamma_growth n
  refine ⟨‖(Real.log (famLam ZQFamily.control) : ℂ)‖ + M, CG, by positivity, hCG.le, fun t => ?_⟩
  have hre : ((c : ℂ) + t * I).re = c := by simp
  have him : ((c : ℂ) + t * I).im = t := by simp
  have hz := psiFn_ne_zero_of_edge_le hE (s := (c : ℂ) + t * I) (by rw [hre]; exact hc.ge)
  rw [logDeriv_psiLam (by rw [hre]; linarith) hz]
  have hg := hψ ((c : ℂ) + t * I) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [him] at hg
  calc ‖-(Real.log (famLam ZQFamily.control) : ℂ) + Complex.digamma ((c : ℂ) + t * I) + logDeriv psiFn ((c : ℂ) + t * I)‖
      ≤ ‖-(Real.log (famLam ZQFamily.control) : ℂ)‖ + ‖Complex.digamma ((c : ℂ) + t * I)‖
          + ‖logDeriv psiFn ((c : ℂ) + t * I)‖ := norm_add₃_le
    _ ≤ ‖(Real.log (famLam ZQFamily.control) : ℂ)‖ + CG * Real.log (2 + |t|) + M := by
        rw [norm_neg]
        exact add_le_add (add_le_add le_rfl hg) (hM t)
    _ = ‖(Real.log (famLam ZQFamily.control) : ℂ)‖ + M + CG * Real.log (2 + |t|) := by ring

/-- `t ↦ psiLam′/psiLam(c + it)` is continuous on `c = 3/2 + n`. -/
theorem psi_continuous_logDeriv_psiLam_line (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n))
    {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) :
    Continuous (fun t : ℝ => logDeriv psiLam ((c : ℂ) + t * I)) := by
  have hline : Continuous (fun t : ℝ => ((c : ℂ) + t * I)) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hre : ((c : ℂ) + t * I).re = c := by simp
  have hne : psiLam ((c : ℂ) + t * I) ≠ 0 :=
    psiLam_ne_zero_of_edge_le hE (by rw [hre]; exact hc.ge)
  have han := psiLam_analyticAt ((c : ℂ) + t * I)
  have : ContinuousAt (fun s => deriv psiLam s / psiLam s) ((c : ℂ) + t * I) :=
    han.deriv.continuousAt.div han.continuousAt hne
  show ContinuousAt ((fun s => deriv psiLam s / psiLam s) ∘ (fun t : ℝ => (c : ℂ) + t * I)) t
  exact ContinuousAt.comp this hline.continuousAt

/-- **The full-line integrand at `psiLam`**: `(H(c+it) + H(1−c−it))·psiLam′/psiLam(c+it)`, `psiLam` being self-dual. -/
def psiFline (k : ℝ → ℂ) (c : ℝ) (t : ℝ) : ℂ :=
  (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * logDeriv psiLam ((c : ℂ) + t * I)

/-- The integrability of the full-line integrand on `c = 3/2 + n`, by the decay of `H` at `c` and `1 − c`. -/
theorem integrable_psiFline (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) :
    Integrable (psiFline k c) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨C, hC0, hC⟩ := famHfn_decay hk hkc n
  have hd1 : ∀ t : ℝ, ‖Hfn k ((c : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2) := fun t => hC c t (by linarith) (by linarith)
  have hd2 : ∀ t : ℝ, ‖Hfn k (1 - c - t * I)‖ ≤ C / (1 + t ^ 2) := by
    intro t
    have h2 := hC (1 - c) (-t) (by linarith) (by linarith)
    rw [← one_sub_cast, neg_sq] at h2
    exact h2
  obtain ⟨A, B, hA, hB, hψ⟩ := psi_norm_logDeriv_psiLam_line_le n hE hc
  have i1 := GRHWeil.integrable_mul_of_decay_log (continuous_Hfn_line hk hkc c) hC0 hd1
    (psi_continuous_logDeriv_psiLam_line n hE hc) hA hB hψ
  have i2 := GRHWeil.integrable_mul_of_decay_log (continuous_Hfn_reflect hk hkc c) hC0 hd2
    (psi_continuous_logDeriv_psiLam_line n hE hc) hA hB hψ
  refine (i1.add i2).congr (Eventually.of_forall fun t => ?_)
  simp only [psiFline, Pi.add_apply]
  ring

/-- **THE FOLD**: for every `R`, `V_f(c; −R, R) − V_f(1−c; −R, R) = I • ∫_{−R}^{R} F`, `f := H·psiLam′/psiLam`, at `c = 3/2 + n`. -/
theorem psi_verticals_eq (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) (R : ℝ) :
    VIntegral (fun s => Hfn k s * logDeriv psiLam s) c (-R) R
      - VIntegral (fun s => Hfn k s * logDeriv psiLam s) (1 - c) (-R) R
      = I • ∫ t in (-R)..R, psiFline k c t := by
  have hLc := psi_continuous_logDeriv_psiLam_line n hE hc
  have hHc := continuous_Hfn_line hk hkc c
  have hH2 : Continuous (fun t : ℝ => Hfn k (1 - c - t * I)) := continuous_Hfn_reflect hk hkc c
  -- the left-line integrand, pointwise, through the reflection
  have hleft : ∀ y : ℝ, Hfn k (((1 - c : ℝ) : ℂ) + y * I) * logDeriv psiLam (((1 - c : ℝ) : ℂ) + y * I)
      = -(Hfn k (1 - c - ((-y : ℝ) : ℂ) * I) * logDeriv psiLam ((c : ℂ) + ((-y : ℝ) : ℂ) * I)) := by
    intro y
    have hs : ((1 - c : ℝ) : ℂ) + y * I = 1 - ((c : ℂ) + ((-y : ℝ) : ℂ) * I) := by push_cast; ring
    rw [hs, logDeriv_psiLam_one_sub]
    have : (1:ℂ) - ((c : ℂ) + ((-y:ℝ):ℂ) * I) = 1 - c - ((-y : ℝ) : ℂ) * I := by ring
    rw [this]; ring
  have hI1 : IntervalIntegrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * logDeriv psiLam ((c : ℂ) + t * I))
      volume (-R) R := (hHc.mul hLc).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun t : ℝ => Hfn k (1 - c - t * I) * logDeriv psiLam ((c : ℂ) + t * I))
      volume (-R) R := (hH2.mul hLc).intervalIntegrable _ _
  have hfold : (∫ y in (-R)..R, Hfn k (((1 - c : ℝ) : ℂ) + y * I) * logDeriv psiLam (((1 - c : ℝ) : ℂ) + y * I))
      = -∫ t in (-R)..R, Hfn k (1 - c - t * I) * logDeriv psiLam ((c : ℂ) + t * I) := by
    simp_rw [hleft]
    rw [intervalIntegral.integral_neg]
    have h := intervalIntegral.integral_comp_neg (a := -R) (b := R)
      (fun t : ℝ => Hfn k (1 - c - t * I) * logDeriv psiLam ((c : ℂ) + t * I))
    simp only [neg_neg] at h
    rw [← h]
  dsimp only [VIntegral]
  rw [hfold, ← smul_sub, sub_neg_eq_add, ← intervalIntegral.integral_add hI1 hI2]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [psiFline]
  ring

/-- The truncated integrals converge to the full-line integral along any `R_j → ∞`. -/
theorem tendsto_interval_psiFline (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ))
    {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) ≤ R j) :
    Tendsto (fun j : ℕ => ∫ t in (-R j)..R j, psiFline k c t) atTop (𝓝 (∫ t, psiFline k c t)) := by
  have hRtop : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
  exact intervalIntegral_tendsto_integral (integrable_psiFline n hE hk hkc hc)
    (tendsto_neg_atTop_atBot.comp hRtop) hRtop

/-- **[T](2)(iii) THE FULL LINE AT `psiLam`** at `c = 3/2 + n`, NO TERM AT `0` OR AT `1`: `(1/2π)∫ F = Σ m_ρ H(ρ)` over the
configuration `psiConfig hE` (`R → ∞` along the heights of `psi_contour`; the horizontal sides vanish). -/
theorem psi_full_line_identity (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, psiFline k c t
      = ∑' ρ : (psiConfig hE).carrier, ((psiConfig hE).mult ρ : ℂ) * Hfn k ρ := by
  obtain ⟨R, hR, hC⟩ := psi_contour n hE hc
  obtain ⟨hrect, hHtop, hHbot⟩ := hC k hk hkc
  set f : ℂ → ℂ := fun s => Hfn k s * logDeriv psiLam s with hf
  choose Z hZ hEq using hrect
  have hZlim := psi_zero_sum_limit n hE hk hkc (R := R) hR hZ
  have hV := tendsto_interval_psiFline n hE hk hkc hc (R := R) (fun j => by
    have h1 := (hR j).1
    have hJ0 : (0 : ℝ) ≤ ((6 * n + 7 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)
  -- decomposition of the normalized rectangle integral
  have hdec : ∀ j : ℕ, RectangleIntegral' f (((1 - c : ℝ) : ℂ) - R j * I) ((c : ℝ) + R j * I)
      = (1 / (2 * Real.pi * I) : ℂ) * (HIntegral f (1 - c) c (-(R j)) - HIntegral f (1 - c) c (R j))
        + (1 / (2 * Real.pi) : ℂ) * ∫ t in (-R j)..R j, psiFline k c t := by
    intro j
    obtain ⟨e1, e2, e3, e4⟩ := corner_re_im c (R j)
    rw [RectangleIntegral', RectangleIntegral, smul_eq_mul, e1, e2, e3, e4]
    have hv := psi_verticals_eq n hE hk hkc hc (R j)
    rw [hf]
    rw [show ∀ A B V₁ V₂ : ℂ, A - B + V₁ - V₂ = (A - B) + (V₁ - V₂) from fun _ _ _ _ => by ring, hv,
      smul_eq_mul, mul_add, inv_two_pi_I_mul_I]
  -- LHS → (1/2π) ∫ F
  have hL : Tendsto (fun j : ℕ => RectangleIntegral' f (((1 - c : ℝ) : ℂ) - R j * I) ((c : ℝ) + R j * I))
      atTop (𝓝 ((1 / (2 * Real.pi) : ℂ) * ∫ t, psiFline k c t)) := by
    have h := ((hHbot.sub hHtop).const_mul (1 / (2 * Real.pi * I) : ℂ)).add
      (hV.const_mul (1 / (2 * Real.pi) : ℂ))
    simp only [sub_zero, mul_zero, zero_add] at h
    refine h.congr fun j => ?_
    rw [hdec j]
  have hL' : Tendsto (fun j : ℕ => ∑ ρ ∈ Z j, ((psiConfig hE).mult ρ : ℂ) * Hfn k ρ)
      atTop (𝓝 ((1 / (2 * Real.pi) : ℂ) * ∫ t, psiFline k c t)) :=
    hL.congr fun j => hEq j
  exact tendsto_nhds_unique hL' hZlim

end Field23
end Schema
end SIDEExplicitFormula
