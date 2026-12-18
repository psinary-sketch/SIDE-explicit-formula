/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Landau.lean
THIS PROGRAMME'S WORK (act b830, ruling (R440)(4)(c), [T](3)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

LANDAU'S PARTIAL FRACTION AT AN EDGE `3/2 + n` OF `psiA`, BY THE ROUTE THAT TAKES NO PREMISE, following FamLandau.lean at v0.62
(`famZq_logDeriv_partial_fraction`, :122) with `psiFn` in the place of the family's function, from Zeta23's generic
`logDeriv_partial_fraction_disk`: the centre `(2 + n) + it`, the radius `(91/50)(1 + n)`, the bound `|t| ≥ 6(1 + n)`, the lower bound at the
centre `1 − absTail psiA (3/2 + n)` (`psiFn_norm_bounds`, Edge.lean), and the growth bound `psiFn_growth` (Growth.lean) with its exponent
`2n + 2`. `psiFn` being entire, no point is put out of the disc, and the step of FamLandau.lean :49 (`famZq_norm_le_famA`) falls away, the
growth being stated at `psiFn` itself. The geometric steps `famLandau_im_ge`, `famLandau_re_ge` and `famLandau_norm_add_le`
(FamLandau.lean :65, :77, :88) are called as they stand.
  (i) `psiFn_logDeriv_partial_fraction`: the statement at `psiFn` and its zeros in the disc.
  (ii) `psi_zero_of_im`, `psi_orderNat_of_im`: at `|Im ρ| ≥ 1` a zero of `psiFn` is a zero of `psiLam`, and the two orders are equal
      (Count.lean's `psi_zero_not_psiLam` and `psi_order_eq`).
  (iii) `psi_logDeriv_partial_fraction`: the same statement with the zeros of `psiLam` in the disc, every one, none excluded, counted
      with the orders of `psiLam`, and the points `s` off the zeros of `psiLam`.
No theorem here takes a hypothesis that is a statement about the function: no Euler product, no multiplicativity, no value or
nonvanishing at `0` or at `1`, nothing on the real axis. The hypotheses bound are the variables, an edge (`SignedEdge`) and the height.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function: the partial fraction sums over whatever zeros the
disc holds and says nothing of where they lie; and nothing here proves or refutes the Riemann Hypothesis or its counterpart for any
function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Count
import SIDEExplicitFormula.Schema.ZQ.EF.FamLandau

open Complex Set Filter Topology

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily

/-! ## (i) The partial fraction at `psiFn` -/

/-- **[T](3)(i) LANDAU'S PARTIAL FRACTION AT `psiFn`** at an edge `3/2 + n` (`|t| ≥ 6(1 + n)`): the finite set `Z` of the zeros of
`psiFn` within `(22/25)(91/50)(1 + n)` of `(2 + n) + it`, their orders summing to at most `C log(|t| + 3)`, and on the disc of radius
`3/2 + n` about the same centre, away from zeros, `psiFn'/psiFn(s) = Σ_{ρ ∈ Z} m_ρ/(s − ρ) + O(log(|t| + 3))`. -/
theorem psiFn_logDeriv_partial_fraction (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 6 * (1 + (n : ℝ)) ≤ |t| →
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (22 / 25 * (91 / 50 * (1 + (n : ℝ)))) | psiFn ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt psiFn ρ : ℝ)) ≤ C * Real.log (|t| + 3)) ∧
      ∀ s ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (3 / 2 + (n : ℝ)), psiFn s ≠ 0 →
        ‖logDeriv psiFn s - ∑ ρ ∈ Z, (analyticOrderNatAt psiFn ρ : ℂ) / (s - ρ)‖ ≤ C * Real.log (|t| + 3) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨M₀, hM₀0, hM₀⟩ := psiFn_growth n hE
  set δ : ℝ := 1 - absTail psiA (3 / 2 + n) with hδ
  have hδ0 : 0 < δ := (psiFn_norm_bounds hE (((3 / 2 + (n : ℝ)) : ℝ) : ℂ) (by simp)).2.2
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
  set N : ℕ := 2 * n + 2 with hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  set D : ℝ := Real.log K + (N : ℝ) * Real.log L + (N : ℝ) with hD
  have hD0 : 0 < D := by
    have : 0 ≤ (N : ℝ) * Real.log L := mul_nonneg hN0 hlogL
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := by omega
      exact_mod_cast this
    rw [hD]
    linarith
  set R0 : ℝ := 91 / 50 * (1 + (n : ℝ)) with hR0
  have hR0pos : 0 < R0 := by
    rw [hR0]
    linarith
  refine ⟨(44795000 * 50 / 91) * D, mul_pos (by norm_num) hD0, fun t ht => ?_⟩
  set s₀ : ℂ := ((2 + (n : ℝ) : ℝ) : ℂ) + t * I with hs₀
  have hs₀re : s₀.re = 2 + (n : ℝ) := by simp [hs₀]
  have hs₀E : 3 / 2 + (n : ℝ) ≤ s₀.re := by
    rw [hs₀re]
    linarith
  have hlow : δ ≤ ‖psiFn s₀‖ := (psiFn_norm_bounds hE s₀ hs₀E).1
  have hzs₀ : psiFn s₀ ≠ 0 := psiFn_ne_zero_of_edge_le hE hs₀E
  have hfa : AnalyticOnNhd ℂ psiFn (Metric.closedBall s₀ R0) := fun w _ => psiFn_differentiable.analyticAt w
  set P : ℝ := L + |t| with hP
  have hP6 : 6 ≤ P := by
    rw [hP]
    linarith [abs_nonneg t]
  set B : ℝ := K * P ^ N with hB
  have hPN1 : 1 ≤ P ^ N := one_le_pow₀ (by linarith)
  have hB2 : 2 ≤ B := by
    have hPN : P ≤ P ^ N := le_self_pow₀ (by linarith) (by omega)
    have h1 : 1 * P ^ N ≤ K * P ^ N := mul_le_mul_of_nonneg_right hK1 (pow_nonneg (by linarith) N)
    rw [hB]
    linarith
  have hfB : ∀ w ∈ Metric.closedBall s₀ (24 / 25 * R0), ‖psiFn w‖ ≤ B * ‖psiFn s₀‖ := by
    intro w hw
    have hwR : w ∈ Metric.closedBall s₀ R0 := Metric.closedBall_subset_closedBall (by rw [hR0]; linarith) hw
    have h2 := hM₀ w (famLandau_re_ge hw)
    have h3 : ‖w + (famShift n : ℂ)‖ ^ N ≤ P ^ N :=
      pow_le_pow_left₀ (norm_nonneg _) (famLandau_norm_add_le hwR) N
    have hPN0 : 0 ≤ P ^ N := pow_nonneg (by linarith) N
    calc ‖psiFn w‖ ≤ M₀ * ‖w + (famShift n : ℂ)‖ ^ (2 * n + 2) := h2
      _ ≤ M₀ * P ^ N := mul_le_mul_of_nonneg_left h3 hM₀0
      _ = (M₀ / δ * δ) * P ^ N := by rw [div_mul_cancel₀ M₀ hδne]
      _ = (M₀ / δ) * P ^ N * δ := by ring
      _ ≤ K * P ^ N * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ0.le
          refine mul_le_mul_of_nonneg_right ?_ hPN0
          rw [hK]
          linarith
      _ ≤ B * ‖psiFn s₀‖ := by
          rw [hB]
          exact mul_le_mul_of_nonneg_left hlow (mul_nonneg (by linarith) hPN0)
  obtain ⟨Z, hZset, hZcount, hZpf⟩ := Zeta23.WeilEF.logDeriv_partial_fraction_disk (f := psiFn)
    hR0pos hfa hzs₀ hB2 hfB
  set X : ℝ := Real.log (|t| + 3) with hX
  have hX1 : 1 ≤ X := by
    rw [hX, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith [abs_nonneg t]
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

/-! ## (ii) Off the real axis the two functions have the same zeros and the same orders -/

/-- A point off the real axis is not `0` and not a negative whole number. -/
theorem psi_ne_neg_nat_of_im {ρ : ℂ} (h1 : 1 ≤ |ρ.im|) : ∀ m : ℕ, ρ ≠ -m := fun m e => by
  have him : (-(m : ℂ)).im = 0 := by simp
  rw [e, him, abs_zero] at h1
  linarith

/-- **(ii)** At `|Im ρ| ≥ 1` a zero of `psiFn` is a zero of `psiLam`. -/
theorem psi_zero_of_im {ρ : ℂ} (h1 : 1 ≤ |ρ.im|) (hz : psiFn ρ = 0) : psiLam ρ = 0 := by
  by_contra h'
  obtain ⟨m, hm⟩ := psi_zero_not_psiLam hz h'
  exact psi_ne_neg_nat_of_im h1 m hm

/-- **(ii)** At `|Im ρ| ≥ 1` the orders of `psiLam` and `psiFn` are equal. -/
theorem psi_orderNat_of_im {ρ : ℂ} (h1 : 1 ≤ |ρ.im|) : analyticOrderNatAt psiLam ρ = analyticOrderNatAt psiFn ρ := by
  unfold analyticOrderNatAt
  rw [psi_order_eq (psi_ne_neg_nat_of_im h1)]

/-! ## (iii) The partial fraction over the zeros of `psiLam` -/

/-- **[T](3) LANDAU'S PARTIAL FRACTION OVER THE ZEROS OF `psiLam`** at an edge `3/2 + n` (`|t| ≥ 6(1 + n)`): the finite set `Z` of the
zeros of `psiLam`, every one, none excluded, within `(22/25)(91/50)(1 + n)` of `(2 + n) + it`, their orders summing to at most
`C log(|t| + 3)`, and on the disc of radius `3/2 + n` about the same centre, off the zeros of `psiLam`,
`psiFn'/psiFn(s) = Σ_{ρ ∈ Z} m_ρ/(s − ρ) + O(log(|t| + 3))`, `m_ρ` the order of `psiLam` at `ρ`. -/
theorem psi_logDeriv_partial_fraction (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 6 * (1 + (n : ℝ)) ≤ |t| →
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (22 / 25 * (91 / 50 * (1 + (n : ℝ)))) | psiLam ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt psiLam ρ : ℝ)) ≤ C * Real.log (|t| + 3)) ∧
      ∀ s ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (3 / 2 + (n : ℝ)), psiLam s ≠ 0 →
        ‖logDeriv psiFn s - ∑ ρ ∈ Z, (analyticOrderNatAt psiLam ρ : ℂ) / (s - ρ)‖ ≤ C * Real.log (|t| + 3) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨C, hC, h⟩ := psiFn_logDeriv_partial_fraction n hE
  refine ⟨C, hC, fun t ht => ?_⟩
  obtain ⟨Z, hZ, hc, hpf⟩ := h t ht
  have him2 : ∀ ρ ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (22 / 25 * (91 / 50 * (1 + (n : ℝ)))),
      1 ≤ |ρ.im| := fun ρ hρ =>
    famLandau_im_ge ht (Metric.closedBall_subset_closedBall (by linarith) hρ)
  have him3 : ∀ s ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (3 / 2 + (n : ℝ)), 1 ≤ |s.im| := fun s hs =>
    famLandau_im_ge ht (Metric.closedBall_subset_closedBall (by linarith) hs)
  have hord : ∀ ρ ∈ Z, analyticOrderNatAt psiLam ρ = analyticOrderNatAt psiFn ρ := by
    intro ρ hρ
    have hρ' : ρ ∈ (↑Z : Set ℂ) := Finset.mem_coe.mpr hρ
    rw [hZ] at hρ'
    exact psi_orderNat_of_im (him2 ρ hρ'.1)
  refine ⟨Z, ?_, ?_, ?_⟩
  · rw [hZ]
    ext ρ
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hb, hz⟩
      exact ⟨hb, psi_zero_of_im (him2 ρ hb) hz⟩
    · rintro ⟨hb, hz⟩
      exact ⟨hb, psiFn_zero_of_psiLam hz⟩
  · calc (∑ ρ ∈ Z, (analyticOrderNatAt psiLam ρ : ℝ)) = ∑ ρ ∈ Z, (analyticOrderNatAt psiFn ρ : ℝ) :=
          Finset.sum_congr rfl (fun ρ hρ => by rw [hord ρ hρ])
      _ ≤ C * Real.log (|t| + 3) := hc
  · intro s hs hzs
    have e : ∑ ρ ∈ Z, (analyticOrderNatAt psiLam ρ : ℂ) / (s - ρ) = ∑ ρ ∈ Z, (analyticOrderNatAt psiFn ρ : ℂ) / (s - ρ) :=
      Finset.sum_congr rfl (fun ρ hρ => by rw [hord ρ hρ])
    rw [e]
    exact hpf s hs (fun hz => hzs (psi_zero_of_im (him3 s hs) hz))

end Field23
end Schema
end SIDEExplicitFormula
