/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/LogDeriv.lean
THIS PROGRAMME'S WORK (act b829, ruling (R439)(4)(d), [T](4)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE SERIES OF THE LOGARITHMIC DERIVATIVE OF THE FUNCTION OF THE SERIES, BY THE ROUTE THAT TAKES NO PREMISE.
For an edge `E` of `psiA` (Edge.lean `SignedEdge`) and every `s` with `Re s ≥ E`, the series `Σ lc psiA(n) n^(−s)` converges absolutely
(`psi_lc_summable`) and its sum is `−psiFn′(s)/psiFn(s)` (`psiFn_logDeriv_of_edge`). `lc` is the recursion of MultLogDeriv.lean :36,
`lc a n = a n log n − Σ_{d | n, d < n} lc a d · a (n/d)` for `n ≥ 2`, which solves `lc ⍟ a = log · a` where `a 1 = 1` (`lc_conv`); at
`psiA`, `psiA 1 = 1`. The proof is FamLogDeriv.lean's at a form with `|psiA|` in the place of the counts in every majorant, as the census's
column (C) gives it (relay data/b825_census.txt :348-:359, the lead [T](6)(viii)): one step of the recursion in absolute value
(`psi_Ut_step`), the partial sums of `Σ |lc psiA k|/k^E` at most `V/(1 − absTail psiA E)`, `V` the sum of `|psiA k| log k / k^E`
(`psi_Ut_sum_le`), and the Dirichlet convolution of the two series. The bound `|lc psiA(n)| ≤ Λ(n)(1 + χ(n))` is not stated: it holds by
multiplicativity at every pair of coprime indices, which is Hecke's and is not compiled ([C] (gm)).
THE CONTROL OF [T](5)(iv), CITED AND NOT PROVED AGAIN: the kernel holds that `lc` of the control's halved counts is the control's
coefficient sequence (`cQ_eq_lc`, MultLogDeriv.lean :195), so the statement at the control's sequence is the family's own
(`famZqFn_logDeriv_of_edge`, FamLogDeriv.lean :280).
No theorem here takes a hypothesis that is a statement about the function.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
`L(s, ψ)` for a character ψ of order 3 of the class group. Nothing here rests on it. Nothing here locates a zero of any function, and
nothing here proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Config
import SIDEExplicitFormula.Schema.ZQ.FamLogDeriv
import SIDEExplicitFormula.Schema.ZQ.MultLogDeriv

open scoped LSeries.notation

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily ZQ.MultLogDeriv

/-! ## The majorants -/

/-- The term of the absolute series of `psiA` at `E`. -/
def psiWt (E : ℝ) (k : ℕ) : ℝ := |psiA k| / (k : ℝ) ^ E

/-- The term of the absolute series of `lc psiA` at `E`. -/
def psiUt (E : ℝ) (k : ℕ) : ℝ := |lc psiA k| / (k : ℝ) ^ E

/-- The term of the absolute series of `psiA · log` at `E`. -/
def psiVt (E : ℝ) (k : ℕ) : ℝ := |psiA k| * Real.log k / (k : ℝ) ^ E

theorem psiWt_nonneg (E : ℝ) (k : ℕ) : 0 ≤ psiWt E k :=
  div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem psiUt_nonneg (E : ℝ) (k : ℕ) : 0 ≤ psiUt E k :=
  div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem psiVt_nonneg (E : ℝ) (k : ℕ) : 0 ≤ psiVt E k :=
  div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg k)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-! ## One step of the recursion, in absolute value -/

theorem psi_Ut_step (E : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    psiUt E n ≤ psiVt E n + ∑ d ∈ n.properDivisors, psiUt E d * psiWt E (n / d) := by
  have hP : 0 < (n : ℝ) ^ E := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hS : |∑ d ∈ n.properDivisors, lc psiA d * psiA (n / d)|
      ≤ ∑ d ∈ n.properDivisors, |lc psiA d| * |psiA (n / d)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun d _ => abs_mul _ _)
  have hab : |lc psiA n| ≤ |psiA n| * Real.log n + ∑ d ∈ n.properDivisors, |lc psiA d| * |psiA (n / d)| := by
    rw [lc_eq psiA hn]
    have h := ZQ.abs_sub_le_add (psiA n * Real.log n) (∑ d ∈ n.properDivisors, lc psiA d * psiA (n / d))
    rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg n)] at h
    linarith
  have hterm : ∀ d ∈ n.properDivisors,
      |lc psiA d| * |psiA (n / d)| / (n : ℝ) ^ E = psiUt E d * psiWt E (n / d) := by
    intro d hd
    have hdvd := (Nat.mem_properDivisors.mp hd).1
    have e : (n : ℝ) ^ E = (d : ℝ) ^ E * ((n / d : ℕ) : ℝ) ^ E := by
      rw [← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg (n / d)), ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    unfold psiUt psiWt
    rw [e, div_mul_div_comm]
  calc psiUt E n = |lc psiA n| / (n : ℝ) ^ E := rfl
    _ ≤ (|psiA n| * Real.log n + ∑ d ∈ n.properDivisors, |lc psiA d| * |psiA (n / d)|) / (n : ℝ) ^ E := by
        first
          | exact div_le_div_of_nonneg_right hab hP.le
          | (gcongr)
    _ = psiVt E n + ∑ d ∈ n.properDivisors, psiUt E d * psiWt E (n / d) := by
        unfold psiVt
        rw [add_div, Finset.sum_div, Finset.sum_congr rfl hterm]

theorem psi_Ut_sum_eq (E : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, psiUt E n = ∑ n ∈ ZQ.tQ N, psiUt E n := by
  unfold ZQ.tQ
  refine (Finset.sum_filter_of_ne (fun x _ hx => ?_)).symm
  show 2 ≤ x
  by_contra h
  have h1 : x ≤ 1 := by omega
  exact hx (by
    unfold psiUt
    rw [lc_le_one psiA h1, abs_zero, zero_div])

/-- The terms of the absolute series of `psiA` at `E` over `2 ≤ k < N` sum to at most the tail at `E`. -/
theorem psi_Wt_tQ_le {E : ℝ} (hE : 1 < E) (N : ℕ) : ∑ k ∈ ZQ.tQ N, psiWt E k ≤ absTail psiA E := by
  have e : ∑ k ∈ ZQ.tQ N, psiWt E k = ∑ k ∈ ZQ.tQ N, absTailTerm psiA E k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have h2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    have h2' : ¬ k < 2 := by omega
    unfold psiWt absTailTerm
    rw [if_neg h2']
  rw [e]
  exact (psi_absTail_summable hE).sum_le_tsum _ (fun i _ => absTailTerm_nonneg psiA E i)

/-- **The partial sums of the absolute series of `lc psiA` at an edge `E`**, at most `V/(1 − absTail psiA E)`. -/
theorem psi_Ut_sum_le {E : ℝ} (hE : SignedEdge psiA E) (hv : Summable (psiVt E)) (N : ℕ) :
    ∑ n ∈ Finset.range N, psiUt E n ≤ (∑' k, psiVt E k) / (1 - absTail psiA E) := by
  have hE2 : absTail psiA E < 1 := by
    have h := hE.2
    rwa [psiA_one, abs_one] at h
  have hpos : 0 < 1 - absTail psiA E := sub_pos.mpr hE2
  rw [le_div_iff₀ hpos]
  have hS : 0 ≤ ∑ n ∈ Finset.range N, psiUt E n := Finset.sum_nonneg (fun n _ => psiUt_nonneg E n)
  have hT := psi_Wt_tQ_le hE.1 N
  have hV : ∑ n ∈ ZQ.tQ N, psiVt E n ≤ ∑' k, psiVt E k := hv.sum_le_tsum _ (fun i _ => psiVt_nonneg E i)
  have h1' : ∑ n ∈ ZQ.tQ N, psiUt E n
      ≤ ∑ n ∈ ZQ.tQ N, (psiVt E n + ∑ d ∈ n.properDivisors, psiUt E d * psiWt E (n / d)) :=
    Finset.sum_le_sum (fun n hn => psi_Ut_step E (Finset.mem_filter.mp hn).2)
  have e2 : ∑ n ∈ ZQ.tQ N, (psiVt E n + ∑ d ∈ n.properDivisors, psiUt E d * psiWt E (n / d))
      = ∑ n ∈ ZQ.tQ N, psiVt E n + ∑ n ∈ ZQ.tQ N, ∑ d ∈ n.properDivisors, psiUt E d * psiWt E (n / d) :=
    Finset.sum_add_distrib
  rw [← psi_Ut_sum_eq, e2] at h1'
  have h2 := ZQ.double_le (fun a b => psiUt E a * psiWt E b)
    (fun a b => mul_nonneg (psiUt_nonneg E a) (psiWt_nonneg E b)) N
  have e3 := Finset.sum_mul_sum (Finset.range N) (ZQ.tQ N) (psiUt E) (psiWt E)
  have h3 : ∑ n ∈ ZQ.tQ N, ∑ d ∈ n.properDivisors, psiUt E d * psiWt E (n / d)
      ≤ (∑ n ∈ Finset.range N, psiUt E n) * ∑ k ∈ ZQ.tQ N, psiWt E k := by
    rw [e3]
    exact h2
  have h4 := mul_le_mul_of_nonneg_left hT hS
  nlinarith [h1', h3, h4, hV]

/-! ## The series of `psiA · log` converges absolutely -/

theorem psi_Vt_le (E : ℝ) (k : ℕ) :
    psiVt E k ≤ (famVt ZQFamily.control E k + famVt formTwoOneThree E k) / 2 := by
  have hl : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hk : 0 ≤ (k : ℝ) ^ E := Real.rpow_nonneg (Nat.cast_nonneg k) E
  have h := mul_le_mul_of_nonneg_right (psiA_abs_le k) hl
  have h2 : |psiA k| * Real.log k / (k : ℝ) ^ E ≤
      ((famR ZQFamily.control k : ℝ) + (famR formTwoOneThree k : ℝ)) / 2 * Real.log k / (k : ℝ) ^ E := by
    first
      | exact div_le_div_of_nonneg_right h hk
      | (gcongr)
  unfold psiVt famVt
  refine h2.trans (le_of_eq ?_)
  ring

theorem psi_Vt_summable {E : ℝ} (hE : 1 < E) : Summable (psiVt E) := by
  have hc := famVt_summable (famShape_all ZQFamily.control) hE
  have hf := famVt_summable (famShape_all formTwoOneThree) hE
  exact Summable.of_nonneg_of_le (psiVt_nonneg E) (psi_Vt_le E) ((hc.add hf).div_const 2)

/-! ## The series of `lc psiA` converges absolutely beyond the edge -/

/-- `psiA` as complex coefficients. -/
abbrev psiAc (k : ℕ) : ℂ := (psiA k : ℂ)

/-- `lc psiA` as complex coefficients. -/
abbrev psiCc (k : ℕ) : ℂ := (lc psiA k : ℂ)

/-- **[T](4)** For an edge `E`, the series `Σ lc psiA(n) n^(−s)` converges absolutely on `Re s ≥ E`. -/
theorem psi_lc_summable {E : ℝ} (hE : SignedEdge psiA E) {s : ℂ} (hs : E ≤ s.re) :
    Summable (fun n => ‖LSeries.term psiCc s n‖) := by
  have hn : Summable (fun n => ‖LSeries.term psiCc ((E : ℝ) : ℂ) n‖) := by
    refine (summable_of_sum_range_le (psiUt_nonneg E) (psi_Ut_sum_le hE (psi_Vt_summable hE.1))).congr (fun n => ?_)
    rw [LSeries.norm_term_eq, Complex.ofReal_re]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl]
      unfold psiUt
      rw [lc_le_one psiA (Nat.zero_le 1), abs_zero, zero_div]
    · rw [if_neg hn]
      show psiUt E n = ‖((lc psiA n : ℝ) : ℂ)‖ / (n : ℝ) ^ E
      rw [Complex.norm_real, Real.norm_eq_abs]
      rfl
  have h0 : LSeriesSummable psiCc ((E : ℝ) : ℂ) := Summable.of_norm hn
  have h1 : LSeriesSummable psiCc s := h0.of_re_le_re (by
    rw [Complex.ofReal_re]
    exact hs)
  first
    | exact summable_norm_iff.mpr h1
    | exact (summable_norm_iff (E := ℂ)).mpr h1

/-! ## The convolution, the derivative, and the series of the logarithmic derivative -/

theorem psi_conv_eq {n : ℕ} (hn : n ≠ 0) : (psiCc ⍟ psiAc) n = LSeries.logMul psiAc n := by
  rw [LSeries.convolution_def]
  show ∑ p ∈ n.divisorsAntidiagonal, ((lc psiA p.1 : ℝ) : ℂ) * ((psiA p.2 : ℝ) : ℂ) = Complex.log (n : ℂ) * ((psiA n : ℝ) : ℂ)
  have e : ∑ p ∈ n.divisorsAntidiagonal, ((lc psiA p.1 : ℝ) : ℂ) * ((psiA p.2 : ℝ) : ℂ)
      = ((∑ p ∈ n.divisorsAntidiagonal, lc psiA p.1 * psiA p.2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun p _ => by rw [Complex.ofReal_mul])
  have e2 : ∑ p ∈ n.divisorsAntidiagonal, lc psiA p.1 * psiA p.2 = ∑ d ∈ n.divisors, lc psiA d * psiA (n / d) :=
    Nat.sum_divisorsAntidiagonal (fun a b => lc psiA a * psiA b)
  rw [e, e2, lc_conv psiA psiA_one hn, Complex.ofReal_mul, Complex.natCast_log, Complex.ofReal_natCast, mul_comm]

theorem psiA_LSeriesSummable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable psiAc s :=
  (psiA_hasSum hs).summable

theorem psiA_abscissa {E : ℝ} (hE : 1 < E) {s : ℂ} (hs : E ≤ s.re) : LSeries.abscissaOfAbsConv psiAc < s.re := by
  have h : LSeriesSummable psiAc (((1 + E) / 2 : ℝ) : ℂ) := psiA_LSeriesSummable (by
    rw [Complex.ofReal_re]
    linarith)
  refine h.abscissaOfAbsConv_le.trans_lt ?_
  rw [Complex.ofReal_re]
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

theorem psi_series {E : ℝ} (hE : SignedEdge psiA E) {s : ℂ} (hs : E ≤ s.re) :
    LSeries psiCc s * LSeries psiAc s = LSeries (LSeries.logMul psiAc) s := by
  have hC : LSeriesSummable psiCc s := Summable.of_norm (psi_lc_summable hE hs)
  have hA : LSeriesSummable psiAc s := psiA_LSeriesSummable (by linarith [hE.1])
  rw [← LSeries_convolution' hC hA]
  exact LSeries_congr (fun hn => psi_conv_eq hn) s

theorem psiFn_deriv {E : ℝ} (hE : 1 < E) {s : ℂ} (hs : E ≤ s.re) :
    deriv psiFn s = -LSeries (LSeries.logMul psiAc) s := by
  have hs1 : 1 < s.re := by linarith
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h : Filter.EventuallyEq (nhds s) psiFn (LSeries psiAc) := by
    filter_upwards [hopen.mem_nhds hs1] with z hz
    exact (psiFn_LSeries hz).2
  rw [h.deriv_eq, LSeries_deriv (psiA_abscissa hE hs)]

/-- **[T](4) THE SERIES OF THE LOGARITHMIC DERIVATIVE**: for an edge `E` and every `s` with `Re s ≥ E`, the series
`Σ lc psiA(n) n^(−s)` converges absolutely and its sum is `−psiFn′(s)/psiFn(s)`. -/
theorem psiFn_logDeriv_of_edge {E : ℝ} (hE : SignedEdge psiA E) (s : ℂ) (hs : E ≤ s.re) :
    Summable (fun n => ‖LSeries.term (fun n => (lc psiA n : ℂ)) s n‖) ∧
      LSeries (fun n => (lc psiA n : ℂ)) s = -(deriv psiFn s / psiFn s) := by
  refine ⟨psi_lc_summable hE hs, ?_⟩
  show LSeries psiCc s = _
  have h0 := psiFn_ne_zero_of_edge_le hE hs
  have hA : psiFn s = LSeries psiAc s := (psiFn_LSeries (by linarith [hE.1])).2
  have e : deriv psiFn s / psiFn s = -LSeries psiCc s := by
    rw [psiFn_deriv hE.1 hs, ← psi_series hE hs, ← hA, neg_div, mul_div_assoc, div_self h0, mul_one]
  rw [e, neg_neg]

end Field23
end Schema
end SIDEExplicitFormula
