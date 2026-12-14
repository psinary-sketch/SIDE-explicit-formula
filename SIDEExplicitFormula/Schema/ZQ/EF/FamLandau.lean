/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamLandau.lean
THIS PROGRAMME'S WORK (act b801, ruling (R411)(4)(b), the plan's group 10a, the build T1-d of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

LANDAU'S PARTIAL FRACTION AT AN EDGE `3/2 + n` OF EACH FORM `x² + xy + cy²`, `c ≥ 1` ([T](3)), Landau.lean's proof (the control) from Zeta23's
generic `logDeriv_partial_fraction_disk`, with the centre `(2 + n) + it` in the place of `2 + it`, the radius `(91/50)(1 + n)` in the
place of `91/50`, the bound `|t| ≥ 6(1 + n)` in the place of `|t| ≥ 6`, the lower bound at the centre `famZqFn_norm_ge` (FamBound.lean) in
the place of `zq_norm_ge`, and the growth bound `famA_growth` (FamGrowth.lean) with its exponent `2n + 3` in the place of the cube. The
zeros' disc has radius `(22/25)(91/50)(1 + n)`; the partial fraction holds on the disc of radius `3/2 + n`, which holds every `s` with
`Im s = t` and `1/2 ≤ Re s ≤ 2 + n`. Every point of the large disc has `|Im s| ≥ 1`, so a zero there is in the zero set
(`famLandau_zero_mem`), with no condition on its real part. The proof is cut into named steps (`famLandau_im_ge`, `famLandau_re_ge`,
`famLandau_norm_add_le`, `famZq_norm_le_famA`). Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
SINCE ACT b808 ((R418)(4)(c), [T](3), [T](7)(v)): the lower bound at the centre reads `(r(m) − tail)/m^{2+n}` with `m = famLead Q`
(FamLead.lean), from `famZqFn_norm_ge` as FamBound.lean now states it; the statements stand as they were and need no hypothesis that the
form represents 1.
-/
import SIDEExplicitFormula.Schema.ZQ.EF.FamXi
import SIDEExplicitFormula.Schema.ZQ.EF.Landau
import SIDEExplicitFormula.Schema.ZQ.FamGrowth

open Complex Set Filter Topology

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- A point with `|Im s| ≥ 1` at which `Z` vanishes is in the zero set: it is none of `0`, `1` and the negative whole numbers. -/
theorem famMem_zeroSet_of_im {Q : BinForm} (hShape : FamShape Q) {ρ : ℂ} (h1 : 1 ≤ |ρ.im|)
    (hz : famZqFn Q hShape ρ = 0) : ρ ∈ LambdaQZeros (famZqFn Q hShape) := by
  have hρ0 : ρ ≠ 0 := fun e => by
    rw [e, Complex.zero_im, abs_zero] at h1
    linarith
  have hρ1 : ρ ≠ 1 := fun e => by
    rw [e, Complex.one_im, abs_zero] at h1
    linarith
  have hneg : ∀ m : ℕ, ρ ≠ -((m : ℂ) + 1) := fun m e => by
    have him : (-((m : ℂ) + 1)).im = 0 := by simp
    rw [e, him, abs_zero] at h1
    linarith
  show ρ ≠ 0 ∧ ρ ≠ 1 ∧ (∀ n : ℕ, ρ ≠ -((n : ℂ) + 1)) ∧ famZqFn Q hShape ρ = 0
  exact ⟨hρ0, hρ1, hneg, hz⟩

/-- Off the pole, with `|Im s| ≥ 1`: `|Z(s)| ≤ |A(s)|`, since `|1 − s| ≥ 1`. -/
theorem famZq_norm_le_famA {Q : BinForm} (hShape : FamShape Q) {s : ℂ} (him : 1 ≤ |s.im|) :
    ‖famZqFn Q hShape s‖ ≤ ‖famA Q hShape s‖ := by
  have hs1 : s ≠ 1 := fun h => by
    rw [h, Complex.one_im, abs_zero] at him
    linarith
  have hge : 1 ≤ ‖1 - s‖ := by
    have h := Complex.abs_im_le_norm (1 - s)
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at h
    linarith
  have hn : ‖famA Q hShape s‖ = ‖1 - s‖ * ‖famZqFn Q hShape s‖ := by
    rw [famA_eq hShape hs1, norm_mul]
  have h0 : 0 ≤ ‖famZqFn Q hShape s‖ := norm_nonneg _
  rw [hn]
  nlinarith

/-- Every point of the disc of radius `(91/50)(1 + n)` about `(2 + n) + it`, `|t| ≥ 6(1 + n)`, has `|Im s| ≥ 1`. -/
theorem famLandau_im_ge {n : ℕ} {t : ℝ} (ht : 6 * (1 + (n : ℝ)) ≤ |t|) {w : ℂ}
    (hw : w ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (91 / 50 * (1 + (n : ℝ)))) : 1 ≤ |w.im| := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 := Complex.abs_im_le_norm (w - (((2 + (n : ℝ) : ℝ) : ℂ) + t * I))
  have him : (w - (((2 + (n : ℝ) : ℝ) : ℂ) + t * I)).im = w.im - t := by simp
  rw [him] at h1
  have h3 : |t| - |w.im| ≤ |t - w.im| := abs_sub_abs_le_abs_sub t w.im
  have h4 : |t - w.im| = |w.im - t| := abs_sub_comm t w.im
  linarith

/-- The disc of radius `(24/25)(91/50)(1 + n)` about `(2 + n) + it` lies in `Re s ≥ −1/2 − n`, where the growth bound holds. -/
theorem famLandau_re_ge {n : ℕ} {t : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (24 / 25 * (91 / 50 * (1 + (n : ℝ))))) :
    -1 / 2 - (n : ℝ) ≤ w.re := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 := Complex.abs_re_le_norm (w - (((2 + (n : ℝ) : ℝ) : ℂ) + t * I))
  have hre : (w - (((2 + (n : ℝ) : ℝ) : ℂ) + t * I)).re = w.re - (2 + (n : ℝ)) := by simp
  rw [hre, abs_le] at h1
  linarith [h1.1]

/-- On the disc of radius `(91/50)(1 + n)` about `(2 + n) + it`: `|s + 2n + 2| ≤ 6(1 + n) + |t|`. -/
theorem famLandau_norm_add_le {n : ℕ} {t : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (91 / 50 * (1 + (n : ℝ)))) :
    ‖w + (famShift n : ℂ)‖ ≤ 6 * (1 + (n : ℝ)) + |t| := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 : ‖w + (famShift n : ℂ)‖
      ≤ ‖w - (((2 + (n : ℝ) : ℝ) : ℂ) + t * I)‖ + ‖(((2 + (n : ℝ) : ℝ) : ℂ) + t * I) + (famShift n : ℂ)‖ := by
    have e : w + (famShift n : ℂ)
        = (w - (((2 + (n : ℝ) : ℝ) : ℂ) + t * I)) + ((((2 + (n : ℝ) : ℝ) : ℂ) + t * I) + (famShift n : ℂ)) := by ring
    rw [e]
    exact norm_add_le _ _
  have h43 : (0 : ℝ) < 4 + 3 * (n : ℝ) := by linarith
  have h2 : ‖(((2 + (n : ℝ) : ℝ) : ℂ) + t * I) + (famShift n : ℂ)‖ ≤ (4 + 3 * (n : ℝ)) + |t| := by
    have e : (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) + (famShift n : ℂ) = (((4 + 3 * (n : ℝ)) : ℝ) : ℂ) + t * I := by
      simp only [famShift]
      push_cast
      ring
    rw [e]
    calc ‖(((4 + 3 * (n : ℝ)) : ℝ) : ℂ) + t * I‖ ≤ ‖(((4 + 3 * (n : ℝ)) : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = (4 + 3 * (n : ℝ)) + |t| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos h43]
  linarith

/-- A zero of `Z` in the zeros' disc, radius `(22/25)(91/50)(1 + n)` about `(2 + n) + it` with `|t| ≥ 6(1 + n)`, is in the zero set. -/
theorem famLandau_zero_mem {Q : BinForm} (hShape : FamShape Q) {n : ℕ} {t : ℝ} (ht : 6 * (1 + (n : ℝ)) ≤ |t|) {ρ : ℂ}
    (hρ : ρ ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (22 / 25 * (91 / 50 * (1 + (n : ℝ)))))
    (hz : famZqFn Q hShape ρ = 0) : ρ ∈ LambdaQZeros (famZqFn Q hShape) :=
  famMem_zeroSet_of_im hShape
    (famLandau_im_ge ht (Metric.closedBall_subset_closedBall (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hρ)) hz

/-- **[T](3) LANDAU'S PARTIAL FRACTION AT AN EDGE** `3/2 + n` (`|t| ≥ 6(1 + n)`): the finite set `Z` of the zeros within
`(22/25)(91/50)(1 + n)` of `(2 + n) + it`, their orders summing to at most `C log(|t| + 3)`, and on the disc of radius `3/2 + n` about
the same centre, away from zeros, `Z'/Z(s) = Σ_{ρ ∈ Z} m_ρ/(s − ρ) + O(log(|t| + 3))`. -/
theorem famZq_logDeriv_partial_fraction {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 6 * (1 + (n : ℝ)) ≤ |t| →
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (22 / 25 * (91 / 50 * (1 + (n : ℝ)))) |
        famZqFn Q hShape ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt (famZqFn Q hShape) ρ : ℝ)) ≤ C * Real.log (|t| + 3)) ∧
      ∀ s ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (3 / 2 + (n : ℝ)), famZqFn Q hShape s ≠ 0 →
        ‖logDeriv (famZqFn Q hShape) s - ∑ ρ ∈ Z, (analyticOrderNatAt (famZqFn Q hShape) ρ : ℂ) / (s - ρ)‖
          ≤ C * Real.log (|t| + 3) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨M₀, hM₀0, hM₀⟩ := famA_growth hShape n hE
  have hmp : (0 : ℝ) < (famLead Q : ℝ) ^ (2 + (n : ℝ)) := Real.rpow_pos_of_pos (famLead_pos_real Q) _
  set δ : ℝ := ((famR Q (famLead Q) : ℝ) - famTail Q (3 / 2 + n)) / (famLead Q : ℝ) ^ (2 + (n : ℝ)) with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.mpr hE.2) hmp
  have hδne : δ ≠ 0 := hδ0.ne'
  set K : ℝ := M₀ / δ + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ M₀ / δ := div_nonneg hM₀0 hδ0.le
    rw [hK]
    linarith
  have hK0 : K ≠ 0 := (lt_of_lt_of_le one_pos hK1).ne'
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  set L : ℝ := 6 * (1 + (n : ℝ)) with hL
  have hL6 : 6 ≤ L := by
    rw [hL]
    linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  set N : ℕ := 2 * n + 3 with hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  set D : ℝ := Real.log K + (N : ℝ) * Real.log L + (N : ℝ) with hD
  have hD0 : 0 < D := by
    have : 0 ≤ (N : ℝ) * Real.log L := mul_nonneg hN0 hlogL
    rw [hD]
    linarith
  set R0 : ℝ := 91 / 50 * (1 + (n : ℝ)) with hR0
  have hR0pos : 0 < R0 := by
    rw [hR0]
    linarith
  refine ⟨(44795000 * 50 / 91) * D, mul_pos (by norm_num) hD0, fun t ht => ?_⟩
  set s₀ : ℂ := ((2 + (n : ℝ) : ℝ) : ℂ) + t * I with hs₀
  have hs₀re : s₀.re = 2 + (n : ℝ) := by simp [hs₀]
  have hlow : δ ≤ ‖famZqFn Q hShape s₀‖ := by
    have h := famZqFn_norm_ge hShape hE.1 s₀ (by rw [hs₀re]; linarith)
    rw [hs₀re] at h
    rw [hδ, div_le_iff₀ hmp, mul_comm]
    exact h
  have hzs₀ : famZqFn Q hShape s₀ ≠ 0 := famZqFn_ne_zero_of_edge_le hShape hE s₀ (by rw [hs₀re]; linarith)
  have hfa : AnalyticOnNhd ℂ (famZqFn Q hShape) (Metric.closedBall s₀ R0) := by
    intro w hw
    refine famZq_analyticAt hShape (fun h => ?_)
    have h1 := famLandau_im_ge ht hw
    rw [h, Complex.one_im, abs_zero] at h1
    linarith
  set P : ℝ := L + |t| with hP
  have hP6 : 6 ≤ P := by
    rw [hP]
    linarith [abs_nonneg t]
  have hPN : P ≤ P ^ N := le_self_pow₀ (by linarith) (by omega)
  set B : ℝ := K * P ^ N with hB
  have hB2 : 2 ≤ B := by
    have h1 : 1 * P ^ N ≤ K * P ^ N := mul_le_mul_of_nonneg_right hK1 (pow_nonneg (by linarith) N)
    rw [hB]
    linarith
  have hfB : ∀ w ∈ Metric.closedBall s₀ (24 / 25 * R0), ‖famZqFn Q hShape w‖ ≤ B * ‖famZqFn Q hShape s₀‖ := by
    intro w hw
    have hwR : w ∈ Metric.closedBall s₀ R0 := Metric.closedBall_subset_closedBall (by rw [hR0]; linarith) hw
    have h1 := famZq_norm_le_famA hShape (famLandau_im_ge ht hwR)
    have h2 := hM₀ w (famLandau_re_ge hw)
    have h3 : ‖w + (famShift n : ℂ)‖ ^ N ≤ P ^ N :=
      pow_le_pow_left₀ (norm_nonneg _) (famLandau_norm_add_le hwR) N
    have hPN0 : 0 ≤ P ^ N := pow_nonneg (by linarith) N
    calc ‖famZqFn Q hShape w‖ ≤ ‖famA Q hShape w‖ := h1
      _ ≤ M₀ * ‖w + (famShift n : ℂ)‖ ^ (2 * n + 3) := h2
      _ ≤ M₀ * P ^ N := mul_le_mul_of_nonneg_left h3 hM₀0
      _ = (M₀ / δ * δ) * P ^ N := by rw [div_mul_cancel₀ M₀ hδne]
      _ = (M₀ / δ) * P ^ N * δ := by ring
      _ ≤ K * P ^ N * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ0.le
          refine mul_le_mul_of_nonneg_right ?_ hPN0
          rw [hK]
          linarith
      _ ≤ B * ‖famZqFn Q hShape s₀‖ := by
          rw [hB]
          exact mul_le_mul_of_nonneg_left hlow (mul_nonneg (by linarith) hPN0)
  obtain ⟨Z, hZset, hZcount, hZpf⟩ := Zeta23.WeilEF.logDeriv_partial_fraction_disk (f := famZqFn Q hShape)
    hR0pos hfa hzs₀ hB2 hfB
  set X : ℝ := Real.log (|t| + 3) with hX
  have hX1 : 1 ≤ X := by
    rw [hX, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have hlogB : Real.log B ≤ D * X := by
    have hP0 : P ≠ 0 := (show (0 : ℝ) < P by linarith).ne'
    have hBeq : Real.log B = Real.log K + (N : ℝ) * Real.log P := by
      rw [hB, Real.log_mul hK0 (pow_ne_zero N hP0), Real.log_pow]
    have hmul : Real.log (L * (|t| + 3)) = Real.log L + Real.log (|t| + 3) :=
      Real.log_mul (show (0 : ℝ) < L by linarith).ne' (show (0 : ℝ) < |t| + 3 by linarith [abs_nonneg t]).ne'
    have hlogP : Real.log P ≤ Real.log L + X := by
      rw [hX, ← hmul]
      apply Real.log_le_log (by linarith)
      rw [hP]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L - 1) (abs_nonneg t)]
    have e1 : (N : ℝ) * Real.log P ≤ (N : ℝ) * (Real.log L + X) := mul_le_mul_of_nonneg_left hlogP hN0
    have e2 : 0 ≤ (Real.log K + (N : ℝ) * Real.log L) * (X - 1) :=
      mul_nonneg (add_nonneg hlogK (mul_nonneg hN0 hlogL)) (by linarith)
    rw [hBeq, hD]
    nlinarith [e1, e2]
  have hlogBnn : (0 : ℝ) ≤ Real.log B := Real.log_nonneg (by linarith)
  refine ⟨Z, hZset, ?_, ?_⟩
  · refine hZcount.trans ?_
    have hratio : ((24 / 25 : ℝ)) / (22 / 25) = 12 / 11 := by norm_num
    have hlog1211 : (1 : ℝ) / 12 ≤ Real.log ((24 / 25) / (22 / 25)) := by
      rw [hratio]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11 / 12 by norm_num)
      rw [show (11 / 12 : ℝ) = (12 / 11)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hlogpos : (0 : ℝ) < Real.log ((24 / 25) / (22 / 25)) := by
      rw [hratio]
      exact Real.log_pos (by norm_num)
    calc 1 / Real.log ((24 / 25) / (22 / 25)) * Real.log B ≤ 12 * Real.log B := by
          refine mul_le_mul_of_nonneg_right ?_ hlogBnn
          rw [div_le_iff₀ hlogpos]
          linarith
      _ ≤ 12 * (D * X) := mul_le_mul_of_nonneg_left hlogB (by norm_num)
      _ ≤ 44795000 * 50 / 91 * D * X := by
          nlinarith [mul_pos hD0 (by linarith : (0 : ℝ) < X)]
  · intro s hs hzs
    have hs' : s ∈ Metric.closedBall s₀ (83 / 100 * R0) :=
      Metric.closedBall_subset_closedBall (by rw [hR0]; linarith) hs
    refine (hZpf s hs' hzs).trans ?_
    have hdiv : 44795000 / R0 ≤ 44795000 * 50 / 91 := by
      rw [div_le_iff₀ hR0pos, hR0]
      nlinarith
    calc 44795000 / R0 * Real.log B ≤ (44795000 * 50 / 91) * Real.log B :=
          mul_le_mul_of_nonneg_right hdiv hlogBnn
      _ ≤ (44795000 * 50 / 91) * (D * X) := mul_le_mul_of_nonneg_left hlogB (by norm_num)
      _ = (44795000 * 50 / 91) * D * X := by ring

end ZQFamily
end Schema
end SIDEExplicitFormula
