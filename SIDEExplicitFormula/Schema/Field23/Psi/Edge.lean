/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Edge.lean
THIS PROGRAMME'S WORK (act b829, ruling (R439)(4)(b), [T](2)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE EDGE OF THE SEQUENCE OF TWO SIGNS AND THE TWO HALF-PLANES OF THE COMPLETED FUNCTION, BY THE ROUTE THAT TAKES NO PREMISE.
Over a real sequence `a`: `absTail a σ`, the sum over `k ≥ 2` of `|a k|/k^σ` (that is, of `|a k|·k^(−σ)`), and `SignedEdge a E`, that `1 < E`
and `absTail a E < |a 1|`. The family's edge (FamBound.lean `FamEdge`) is a tail of counts below the count at the leading value; at `psiA`
the leading index is 1, `psiA 1 = 1`, and the tail is taken over the absolute values, as the census's column (C) gives it row by row
(relay data/b825_census.txt :318-:341).
  (i) `|psiA k| ≤ (r₀(k) + r₁(k))/2` at every `k` (`psiA_abs_le`), and `absTail psiA σ` converges for `σ > 1` (`psi_absTail_summable`).
  (ii) THERE IS AN EDGE (`psi_exists_edge`): the tail at `3/2 + n` is at most the tail at `3/2` over `2^n` (`psi_absTail_le_pow`).
  (iii) THE RIGHT HALF-PLANE: for an edge `E` and `Re s ≥ E`, `|psiFn s − 1| ≤ absTail psiA E` (`psiFn_sub_one_le`), so
       `1 − absTail psiA E ≤ |psiFn s| ≤ 1 + absTail psiA E` with the lower bound more than 0 (`psiFn_norm_bounds`), and
       `psiFn s ≠ 0` (`psiFn_ne_zero_of_edge_le`).
  (iv) THE TWO HALF-PLANES OF THE COMPLETED FUNCTION: for an edge `E`, `psiLam s ≠ 0` where `Re s ≥ E` (`psiLam_ne_zero_of_edge_le`)
       and where `Re s ≤ 1 − E` (`psiLam_ne_zero_of_re_le`), the second by the functional equation of Completed.lean.
  THE CONTROL OF [T](5)(ii): `SignedEdge` read at the control's own counts is the family's edge: `SignedEdge (famR control) E` holds
  exactly when `FamEdge control E` does (`signedEdge_control_iff`); one definition returns the compiled edge at a sequence of one sign.
No theorem here takes a hypothesis that is a statement about the function: no Euler product, no multiplicativity, no value or
nonvanishing at `0` or at `1`, nothing on the real axis between `1` and the edge.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
`L(s, ψ)` for a character ψ of order 3 of the class group. Nothing here rests on it. Nothing here locates a zero of any function, and
nothing here proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Completed

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily

/-! ## The definitions -/

/-- The term of the tail at `σ` of a real sequence: `|a k|/k^σ` for `k ≥ 2`, and `0` at `k = 0` and `k = 1`. -/
def absTailTerm (a : ℕ → ℝ) (σ : ℝ) (k : ℕ) : ℝ := if k < 2 then 0 else |a k| / (k : ℝ) ^ σ

/-- **The tail** of a real sequence at `σ`: the sum over `k ≥ 2` of `|a k|·k^(−σ)`. -/
def absTail (a : ℕ → ℝ) (σ : ℝ) : ℝ := ∑' k : ℕ, absTailTerm a σ k

/-- **An edge** of a real sequence: a real `E > 1` at which the tail is less than `|a 1|`. -/
def SignedEdge (a : ℕ → ℝ) (E : ℝ) : Prop := 1 < E ∧ absTail a E < |a 1|

theorem absTailTerm_nonneg (a : ℕ → ℝ) (σ : ℝ) (k : ℕ) : 0 ≤ absTailTerm a σ k := by
  unfold absTailTerm
  split_ifs
  · exact le_refl 0
  · exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) σ)

/-- `a / b ≤ a / c` for `0 ≤ a` and `0 < c ≤ b`. -/
theorem psi_div_le_div {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a / b ≤ a / c := by
  rw [div_eq_mul_one_div a b, div_eq_mul_one_div a c]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hc h) ha

/-! ## (i) The bound by the two forms' counts, and the tail converges -/

/-- **(i)** `|psiA k| ≤ (r₀(k) + r₁(k))/2` at every `k`. -/
theorem psiA_abs_le (k : ℕ) :
    |psiA k| ≤ ((famR ZQFamily.control k : ℝ) + (famR formTwoOneThree k : ℝ)) / 2 := by
  have h0 : (0 : ℝ) ≤ (famR ZQFamily.control k : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (famR formTwoOneThree k : ℝ) := Nat.cast_nonneg _
  unfold psiA
  rw [abs_le]
  constructor <;> linarith

theorem psi_absTailTerm_le (σ : ℝ) (k : ℕ) :
    absTailTerm psiA σ k ≤ (((famR ZQFamily.control k : ℝ) + (famR formTwoOneThree k : ℝ)) / 2) / (k : ℝ) ^ σ := by
  have h0 : (0 : ℝ) ≤ (famR ZQFamily.control k : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (famR formTwoOneThree k : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg k) σ
  unfold absTailTerm
  split_ifs
  · exact div_nonneg (by linarith) hk
  · have h2 := psiA_abs_le k
    first
      | exact div_le_div_of_nonneg_right h2 hk
      | (gcongr)

/-- **(i)** The tail of `psiA` converges at every `σ > 1`. -/
theorem psi_absTail_summable {σ : ℝ} (hσ : 1 < σ) : Summable (absTailTerm psiA σ) := by
  have hc := (famShape_all ZQFamily.control).famR_term_summable hσ
  have hf := (famShape_all formTwoOneThree).famR_term_summable hσ
  have h : Summable (fun k : ℕ =>
      (((famR ZQFamily.control k : ℝ) + (famR formTwoOneThree k : ℝ)) / 2) / (k : ℝ) ^ σ) := by
    refine ((hc.add hf).div_const 2).congr (fun k => ?_)
    ring
  exact Summable.of_nonneg_of_le (absTailTerm_nonneg psiA σ) (psi_absTailTerm_le σ) h

/-! ## (ii) There is an edge -/

/-- Each term of the tail at `3/2 + n` is at most its term at `3/2` over `2^n`: `k ≥ 2` in every term. -/
theorem psi_absTailTerm_le_pow (n : ℕ) (k : ℕ) :
    absTailTerm psiA (3 / 2 + n) k ≤ absTailTerm psiA (3 / 2) k / 2 ^ n := by
  unfold absTailTerm
  split_ifs with hk
  · simp
  · have hk' : 2 ≤ k := by omega
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk'
    have hk0 : (0 : ℝ) < k := by linarith
    have e : (k : ℝ) ^ ((3 / 2 : ℝ) + n) = (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ n := by
      rw [Real.rpow_add hk0, Real.rpow_natCast]
    have hp : (2 : ℝ) ^ n ≤ (k : ℝ) ^ n := by
      first
        | exact pow_le_pow_left (by norm_num) hk2 n
        | exact pow_le_pow_left₀ (by norm_num) hk2 n
    have h32 : (0 : ℝ) < (k : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk0 _
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hc : (0 : ℝ) < (k : ℝ) ^ (3 / 2 : ℝ) * 2 ^ n := mul_pos h32 h2n
    have hcb : (k : ℝ) ^ (3 / 2 : ℝ) * 2 ^ n ≤ (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hp h32.le
    rw [e, div_div]
    exact psi_div_le_div (abs_nonneg _) hc hcb

/-- The tail at `3/2 + n` is at most the tail at `3/2` over `2^n`. -/
theorem psi_absTail_le_pow (n : ℕ) : absTail psiA (3 / 2 + n) ≤ absTail psiA (3 / 2) / 2 ^ n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : Summable (absTailTerm psiA (3 / 2)) := psi_absTail_summable (by norm_num)
  have hs' : Summable (absTailTerm psiA (3 / 2 + n)) := psi_absTail_summable (by linarith)
  exact hasSum_le (psi_absTailTerm_le_pow n) hs'.hasSum (hs.hasSum.div_const (2 ^ n))

/-- **(ii)** An edge of the form `3/2 + n`. -/
theorem psi_exists_edge_nat : ∃ n : ℕ, SignedEdge psiA (3 / 2 + n) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (absTail psiA (3 / 2)) (by norm_num : (1 : ℝ) < 2)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨n, by linarith, ?_⟩
  have hle := psi_absTail_le_pow n
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hlt : absTail psiA (3 / 2) / 2 ^ n < 1 := (div_lt_one hp).mpr hn
  rw [psiA_one, abs_one]
  linarith

/-- **(ii) THERE IS AN EDGE.** -/
theorem psi_exists_edge : ∃ E : ℝ, SignedEdge psiA E := by
  obtain ⟨n, hn⟩ := psi_exists_edge_nat
  exact ⟨_, hn⟩

/-! ## (iii) The right half-plane -/

/-- **(iii)** For `E > 1` and `Re s ≥ E`, `|psiFn s − 1| ≤ absTail psiA E`. -/
theorem psiFn_sub_one_le {E : ℝ} (hE : 1 < E) (s : ℂ) (hs : E ≤ s.re) :
    ‖psiFn s - 1‖ ≤ absTail psiA E := by
  have hs1 : 1 < s.re := by linarith
  obtain ⟨_, hL⟩ := psiFn_LSeries hs1
  have hsum : HasSum (LSeries.term (fun n => (psiA n : ℂ)) s) (psiFn s) := by
    rw [hL]
    exact (psiA_hasSum hs1).summable.hasSum
  have hE' : HasSum (fun k => LSeries.term (fun n => (psiA n : ℂ)) s k - if k = 1 then (1 : ℂ) else 0)
      (psiFn s - 1) :=
    hsum.sub (hasSum_ite_eq 1 (1 : ℂ))
  have hb : ∀ k, ‖LSeries.term (fun n => (psiA n : ℂ)) s k - (if k = 1 then (1 : ℂ) else 0)‖ ≤
      absTailTerm psiA E k := by
    intro k
    unfold absTailTerm
    rcases Nat.lt_or_ge k 2 with hk | hk
    · rw [if_pos hk]
      interval_cases k
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero one_ne_zero]
        simp [psiA_one]
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk2 : ¬ k < 2 := by omega
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [if_neg hk1, if_neg hk2, sub_zero, LSeries.norm_term_eq, if_neg hk0]
      have hn : ‖((psiA k : ℝ) : ℂ)‖ = |psiA k| := by
        first
          | (rw [Complex.norm_real, Real.norm_eq_abs])
          | (simp)
      show ‖((psiA k : ℝ) : ℂ)‖ / (k : ℝ) ^ s.re ≤ |psiA k| / (k : ℝ) ^ E
      rw [hn]
      exact psi_div_le_div (abs_nonneg _) (Real.rpow_pos_of_pos (by linarith) E)
        (Real.rpow_le_rpow_of_exponent_le hkr hs)
  rw [← hE'.tsum_eq]
  exact tsum_of_norm_bounded (psi_absTail_summable hE).hasSum hb

/-- **(iii)** At an edge `E` and `Re s ≥ E`: `1 − absTail psiA E ≤ |psiFn s| ≤ 1 + absTail psiA E`, the lower bound more than 0. -/
theorem psiFn_norm_bounds {E : ℝ} (hE : SignedEdge psiA E) (s : ℂ) (hs : E ≤ s.re) :
    1 - absTail psiA E ≤ ‖psiFn s‖ ∧ ‖psiFn s‖ ≤ 1 + absTail psiA E ∧ 0 < 1 - absTail psiA E := by
  have h := psiFn_sub_one_le hE.1 s hs
  have hlt : absTail psiA E < 1 := by
    have h2 := hE.2
    rwa [psiA_one, abs_one] at h2
  refine ⟨?_, ?_, by linarith⟩
  · have e : (1 : ℂ) = (1 - psiFn s) + psiFn s := by ring
    have h3 := norm_add_le (1 - psiFn s) (psiFn s)
    rw [← e, norm_one, norm_sub_rev] at h3
    linarith
  · have h3 := norm_add_le (psiFn s - 1) 1
    rw [sub_add_cancel, norm_one] at h3
    linarith

/-- **(iii)** At an edge `E`, `psiFn s ≠ 0` where `Re s ≥ E`. -/
theorem psiFn_ne_zero_of_edge_le {E : ℝ} (hE : SignedEdge psiA E) {s : ℂ} (hs : E ≤ s.re) : psiFn s ≠ 0 := by
  obtain ⟨h1, _, h3⟩ := psiFn_norm_bounds hE s hs
  intro h
  rw [h, norm_zero] at h1
  linarith

/-! ## (iv) The two half-planes of the completed function -/

/-- **(iv)** At an edge `E`, `psiLam s ≠ 0` where `Re s ≥ E`. -/
theorem psiLam_ne_zero_of_edge_le {E : ℝ} (hE : SignedEdge psiA E) {s : ℂ} (hs : E ≤ s.re) : psiLam s ≠ 0 := by
  intro h
  apply psiFn_ne_zero_of_edge_le hE hs
  unfold psiFn
  rw [h, mul_zero, mul_zero]

/-- **(iv)** At an edge `E`, `psiLam s ≠ 0` where `Re s ≤ 1 − E`. -/
theorem psiLam_ne_zero_of_re_le {E : ℝ} (hE : SignedEdge psiA E) {s : ℂ} (hs : s.re ≤ 1 - E) : psiLam s ≠ 0 := by
  have h1 : E ≤ (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  rw [← psiLam_one_sub]
  exact psiLam_ne_zero_of_edge_le hE h1

/-! ## The control of [T](5)(ii) -/

/-- **THE CONTROL OF [T](5)(ii)**: `SignedEdge` at the casts of the control's counts is the family's edge of the control. -/
theorem signedEdge_control_iff (E : ℝ) :
    SignedEdge (fun k => (famR ZQFamily.control k : ℝ)) E ↔ FamEdge ZQFamily.control E := by
  have hl : famLead ZQFamily.control = 1 := famLead_eq_one (by rw [famR_control, ZQ.rQ_one]; norm_num)
  have ht : absTail (fun k => (famR ZQFamily.control k : ℝ)) E = famTail ZQFamily.control E := by
    unfold absTail famTail
    refine tsum_congr (fun k => ?_)
    unfold absTailTerm famTailTerm
    try beta_reduce
    rw [hl]
    rcases Nat.lt_or_ge k 2 with hk | hk
    · rw [if_pos hk]
      interval_cases k
      · simp [famR_zero]
      · simp
    · have hk1 : k ≠ 1 := by omega
      have hk2 : ¬ k < 2 := by omega
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hr : (0 : ℝ) ≤ (famR ZQFamily.control k : ℝ) := Nat.cast_nonneg _
      rw [if_neg hk2, if_neg hk1, abs_of_nonneg hr, Nat.cast_one, Real.div_rpow zero_le_one hk0, Real.one_rpow]
      ring
  have hr1 : (0 : ℝ) ≤ (famR ZQFamily.control 1 : ℝ) := Nat.cast_nonneg _
  unfold SignedEdge FamEdge
  try beta_reduce
  rw [ht, hl, abs_of_nonneg hr1]

end Field23
end Schema
end SIDEExplicitFormula
