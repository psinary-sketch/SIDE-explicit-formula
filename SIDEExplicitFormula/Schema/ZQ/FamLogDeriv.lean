/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamLogDeriv.lean
THIS PROGRAMME'S WORK (act b798, ruling (R408)(4)(b), the plan's group 9 of the build T1-b of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE LOGARITHMIC DERIVATIVE'S SERIES, FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, following LogDeriv.lean (the control, `c = 6`) with the
count at 1 in the place of its `2` and an edge of FamBound.lean in the place of its `3/2`. The function has no Euler product; the
coefficients `c` solve `c ⍟ r = log · r` by recursion, `c(n) = 0` for `n ≤ 1` and `r(1) c(n) = r(n) log n − Σ_{d | n, d < n} c(d) r(n/d)`
(`famC`, `famC_conv`). At an edge `E` the partial sums of `Σ |c(k)|/k^E` are at most `V/(r(1) − tail(E))`, `V` the sum of
`r(k) log k / k^E` ([T](6)(iv), `famUt_sum_le`), so the series of `c` converges absolutely on `Re s ≥ E` (`famC_summable`), and there it
is `−Z'/Z` (`famZqFn_logDeriv_of_edge`). THE ACT'S ONE TARGET STATEMENT, [T](3): for every form with `a = 1` and `b = 1` there are real
coefficients and a real `σ₁` with the series equal to `−Z'/Z` on `Re s ≥ σ₁` (`exists_famLogDeriv`), `σ₁` any edge. `Z` is FamCont.lean's
`famZqFn`; the definitions of Family.lean are used as they stand. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
SINCE ACT b808 ((R418)(4)(c), [T](3), design (A)): the bundle no longer holds `r(1) ≥ 1`; the theorems whose proofs divide by `r(1)` or
read the edge at the term at 1 take `famR Q 1 ≠ 0` beside the bundle (`famWt_tQ_le`, `famUt_sum_le`, `famZq_series`,
`famZqFn_logDeriv_of_edge`, `exists_famLogDeriv`), where the leading value of FamLead.lean is 1 and the edge reads as at v0.59; the
absolute convergence of the coefficients' series (`famC_summable`) keeps its words, since where `r(1) = 0` every coefficient is `0`
(`famC_eq_zero_of_famR_one`).
-/
import SIDEExplicitFormula.Schema.ZQ.FamBound
import SIDEExplicitFormula.Schema.ZQ.LogDeriv

open scoped LSeries.notation

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **The coefficients of `−Z'/Z`** for the form, by recursion from `r`, dividing by the count at 1. -/
def famC (Q : BinForm) (n : ℕ) : ℝ :=
  if _h : n ≤ 1 then 0
  else ((famR Q n : ℝ) * Real.log n -
    ∑ d ∈ n.properDivisors, if _h' : d < n then famC Q d * (famR Q (n / d) : ℝ) else 0) / (famR Q 1 : ℝ)
termination_by n

theorem famC_le_one (Q : BinForm) {n : ℕ} (h : n ≤ 1) : famC Q n = 0 := by
  rw [famC.eq_def, dif_pos h]

/-- Where `r(1) = 0` the recursion divides by `0` and every coefficient is `0`. -/
theorem famC_eq_zero_of_famR_one {Q : BinForm} (h : famR Q 1 = 0) (n : ℕ) : famC Q n = 0 := by
  by_cases h0 : n ≤ 1
  · exact famC_le_one Q h0
  · rw [famC.eq_def, dif_neg h0, h, Nat.cast_zero, div_zero]

theorem famC_eq {Q : BinForm} (h1 : (famR Q 1 : ℝ) ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (famR Q 1 : ℝ) * famC Q n = (famR Q n : ℝ) * Real.log n - ∑ d ∈ n.properDivisors, famC Q d * (famR Q (n / d) : ℝ) := by
  have h0 : ¬ n ≤ 1 := by omega
  have e := famC.eq_def Q n
  rw [dif_neg h0] at e
  have es : ∑ d ∈ n.properDivisors, (if _h' : d < n then famC Q d * (famR Q (n / d) : ℝ) else 0)
      = ∑ d ∈ n.properDivisors, famC Q d * (famR Q (n / d) : ℝ) :=
    Finset.sum_congr rfl (fun d hd => dif_pos (Nat.mem_properDivisors.mp hd).2)
  rw [es] at e
  rw [e]
  first
    | (field_simp; done)
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ h1])
    | (field_simp; ring)

/-- **`c ⍟ r = log · r`** off `0`, where the count at 1 is not zero. -/
theorem famC_conv {Q : BinForm} (h1 : (famR Q 1 : ℝ) ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.divisorsAntidiagonal, famC Q p.1 * (famR Q p.2 : ℝ) = (famR Q n : ℝ) * Real.log n := by
  have e : ∑ p ∈ n.divisorsAntidiagonal, famC Q p.1 * (famR Q p.2 : ℝ) = ∑ d ∈ n.divisors, famC Q d * (famR Q (n / d) : ℝ) :=
    Nat.sum_divisorsAntidiagonal (fun a b => famC Q a * (famR Q b : ℝ))
  rw [e]
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h2
  · rw [Nat.divisors_one, Finset.sum_singleton, famC_le_one Q le_rfl, Nat.cast_one, Real.log_one]
    ring
  · have h3 := famC_eq h1 h2
    rw [← Nat.insert_self_properDivisors hn, Finset.sum_insert Nat.self_notMem_properDivisors, Nat.div_self (by omega)]
    linear_combination h3

/-- The term of the series of `r` at `E`. -/
def famWt (Q : BinForm) (E : ℝ) (k : ℕ) : ℝ := (famR Q k : ℝ) / (k : ℝ) ^ E

/-- The term of the absolute series of `c` at `E`. -/
def famUt (Q : BinForm) (E : ℝ) (k : ℕ) : ℝ := |famC Q k| / (k : ℝ) ^ E

/-- The term of `−Z'(E)`. -/
def famVt (Q : BinForm) (E : ℝ) (k : ℕ) : ℝ := (famR Q k : ℝ) * Real.log k / (k : ℝ) ^ E

theorem famWt_nonneg (Q : BinForm) (E : ℝ) (k : ℕ) : 0 ≤ famWt Q E k :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem famUt_nonneg (Q : BinForm) (E : ℝ) (k : ℕ) : 0 ≤ famUt Q E k :=
  div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem famVt_nonneg (Q : BinForm) (E : ℝ) (k : ℕ) : 0 ≤ famVt Q E k :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg k)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- One step of the recursion, in absolute value. -/
theorem famUt_step {Q : BinForm} (h1 : 0 < (famR Q 1 : ℝ)) (E : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (famR Q 1 : ℝ) * famUt Q E n ≤ famVt Q E n + ∑ d ∈ n.properDivisors, famUt Q E d * famWt Q E (n / d) := by
  have hP : 0 < (n : ℝ) ^ E := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hR : 0 ≤ (famR Q n : ℝ) * Real.log n := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
  have hS : |∑ d ∈ n.properDivisors, famC Q d * (famR Q (n / d) : ℝ)|
      ≤ ∑ d ∈ n.properDivisors, |famC Q d| * (famR Q (n / d) : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (famR Q (n / d) : ℝ))]
  have hab : (famR Q 1 : ℝ) * |famC Q n|
      ≤ (famR Q n : ℝ) * Real.log n + ∑ d ∈ n.properDivisors, |famC Q d| * (famR Q (n / d) : ℝ) := by
    have e : (famR Q 1 : ℝ) * |famC Q n| = |(famR Q 1 : ℝ) * famC Q n| := by rw [abs_mul, abs_of_pos h1]
    rw [e, famC_eq h1.ne' hn]
    have h := ZQ.abs_sub_le_add ((famR Q n : ℝ) * Real.log n) (∑ d ∈ n.properDivisors, famC Q d * (famR Q (n / d) : ℝ))
    rw [abs_of_nonneg hR] at h
    linarith
  have hterm : ∀ d ∈ n.properDivisors,
      |famC Q d| * (famR Q (n / d) : ℝ) / (n : ℝ) ^ E = famUt Q E d * famWt Q E (n / d) := by
    intro d hd
    have hdvd := (Nat.mem_properDivisors.mp hd).1
    have e : (n : ℝ) ^ E = (d : ℝ) ^ E * ((n / d : ℕ) : ℝ) ^ E := by
      rw [← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg (n / d)), ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    unfold famUt famWt
    rw [e, div_mul_div_comm]
  calc (famR Q 1 : ℝ) * famUt Q E n = ((famR Q 1 : ℝ) * |famC Q n|) / (n : ℝ) ^ E := by
        unfold famUt
        ring
    _ ≤ ((famR Q n : ℝ) * Real.log n + ∑ d ∈ n.properDivisors, |famC Q d| * (famR Q (n / d) : ℝ)) / (n : ℝ) ^ E :=
        div_le_div_of_nonneg_right hab hP.le
    _ = famVt Q E n + ∑ d ∈ n.properDivisors, famUt Q E d * famWt Q E (n / d) := by
        unfold famVt
        rw [add_div, Finset.sum_div, Finset.sum_congr rfl hterm]

theorem famUt_sum_eq (Q : BinForm) (E : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, famUt Q E n = ∑ n ∈ ZQ.tQ N, famUt Q E n := by
  unfold ZQ.tQ
  refine (Finset.sum_filter_of_ne (fun x _ hx => ?_)).symm
  show 2 ≤ x
  by_contra h
  have h1 : x ≤ 1 := by omega
  exact hx (by
    unfold famUt
    rw [famC_le_one Q h1, abs_zero, zero_div])

/-- The terms of the series of `r` at `E` past the first, over `2 ≤ k < N`, sum to at most the tail at `E`. -/
theorem famWt_tQ_le {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) {E : ℝ} (hE : 1 < E) (N : ℕ) :
    ∑ k ∈ ZQ.tQ N, famWt Q E k ≤ famTail Q E := by
  have hL := famLead_eq_one hQ1
  have e : ∑ k ∈ ZQ.tQ N, famWt Q E k = ∑ k ∈ ZQ.tQ N, famTailTerm Q E k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have h2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    have hk1 : k ≠ 1 := by omega
    unfold famWt famTailTerm
    rw [hL, if_neg hk1, Nat.cast_one, Real.div_rpow zero_le_one (Nat.cast_nonneg _), Real.one_rpow, mul_one_div]
  rw [e]
  exact (famTailTerm_summable hShape hE).sum_le_tsum _ (fun i _ => famTailTerm_nonneg Q E i)

/-- **The partial sums of the absolute series of `c` at an edge `E`**, bounded by `V/(r(1) − tail(E))` ([T](6)(iv)). -/
theorem famUt_sum_le {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) {E : ℝ} (hE : FamEdge Q E)
    (hv : Summable (famVt Q E))
    (N : ℕ) : ∑ n ∈ Finset.range N, famUt Q E n ≤ (∑' k, famVt Q E k) / ((famR Q 1 : ℝ) - famTail Q E) := by
  have h1 : (1 : ℝ) ≤ famR Q 1 := by exact_mod_cast famR_one_pos hQ1
  have hE2 : famTail Q E < (famR Q 1 : ℝ) := by
    have h := hE.2
    rwa [famLead_eq_one hQ1] at h
  have hpos : 0 < (famR Q 1 : ℝ) - famTail Q E := sub_pos.mpr hE2
  rw [le_div_iff₀ hpos]
  have hS : 0 ≤ ∑ n ∈ Finset.range N, famUt Q E n := Finset.sum_nonneg (fun n _ => famUt_nonneg Q E n)
  have hT := famWt_tQ_le hShape hQ1 hE.1 N
  have hV : ∑ n ∈ ZQ.tQ N, famVt Q E n ≤ ∑' k, famVt Q E k := hv.sum_le_tsum _ (fun i _ => famVt_nonneg Q E i)
  have h1' : ∑ n ∈ ZQ.tQ N, (famR Q 1 : ℝ) * famUt Q E n
      ≤ ∑ n ∈ ZQ.tQ N, (famVt Q E n + ∑ d ∈ n.properDivisors, famUt Q E d * famWt Q E (n / d)) :=
    Finset.sum_le_sum (fun n hn => famUt_step (by linarith) E (Finset.mem_filter.mp hn).2)
  have e1 : ∑ n ∈ ZQ.tQ N, (famR Q 1 : ℝ) * famUt Q E n = (famR Q 1 : ℝ) * ∑ n ∈ Finset.range N, famUt Q E n := by
    rw [famUt_sum_eq, Finset.mul_sum]
  have e2 : ∑ n ∈ ZQ.tQ N, (famVt Q E n + ∑ d ∈ n.properDivisors, famUt Q E d * famWt Q E (n / d))
      = ∑ n ∈ ZQ.tQ N, famVt Q E n + ∑ n ∈ ZQ.tQ N, ∑ d ∈ n.properDivisors, famUt Q E d * famWt Q E (n / d) :=
    Finset.sum_add_distrib
  rw [e1, e2] at h1'
  have h2 := ZQ.double_le (fun a b => famUt Q E a * famWt Q E b)
    (fun a b => mul_nonneg (famUt_nonneg Q E a) (famWt_nonneg Q E b)) N
  have e3 := Finset.sum_mul_sum (Finset.range N) (ZQ.tQ N) (famUt Q E) (famWt Q E)
  have h3 : ∑ n ∈ ZQ.tQ N, ∑ d ∈ n.properDivisors, famUt Q E d * famWt Q E (n / d)
      ≤ (∑ n ∈ Finset.range N, famUt Q E n) * ∑ k ∈ ZQ.tQ N, famWt Q E k := by
    rw [e3]
    exact h2
  have h4 := mul_le_mul_of_nonneg_left hT hS
  nlinarith [h1', h3, h4, hV]

/-- `r` as complex coefficients. -/
abbrev famAc (Q : BinForm) (k : ℕ) : ℂ := (famR Q k : ℂ)

/-- `c` as complex coefficients. -/
abbrev famCc (Q : BinForm) (k : ℕ) : ℂ := (famC Q k : ℂ)

theorem famA_abscissa {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : 1 < E) {s : ℂ} (hs : E ≤ s.re) :
    LSeries.abscissaOfAbsConv (famAc Q) < s.re := by
  have h : LSeriesSummable (famAc Q) (((1 + E) / 2 : ℝ) : ℂ) := hShape.fam_summable _ (by
    rw [Complex.ofReal_re]
    linarith)
  refine h.abscissaOfAbsConv_le.trans_lt ?_
  rw [Complex.ofReal_re]
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

theorem famLogMul_norm (Q : BinForm) (n : ℕ) : ‖LSeries.logMul (famAc Q) n‖ = (famR Q n : ℝ) * Real.log n := by
  have e : LSeries.logMul (famAc Q) n = (((famR Q n : ℝ) * Real.log n : ℝ) : ℂ) := by
    show Complex.log (n : ℂ) * (famR Q n : ℂ) = _
    rw [Complex.ofReal_mul, Complex.natCast_log, Complex.ofReal_natCast, mul_comm]
  rw [e, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))]

/-- **`−Z'(E)` converges absolutely** for `E > 1`. -/
theorem famVt_summable {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : 1 < E) : Summable (famVt Q E) := by
  have h0 : LSeriesSummable (LSeries.logMul (famAc Q)) ((E : ℝ) : ℂ) :=
    LSeriesSummable_logMul_of_lt_re (famA_abscissa hShape hE (Complex.ofReal_re _).ge)
  have h : Summable fun n => ‖LSeries.term (LSeries.logMul (famAc Q)) ((E : ℝ) : ℂ) n‖ :=
    summable_norm_iff.mpr h0
  refine h.congr (fun n => ?_)
  show ‖LSeries.term (LSeries.logMul (famAc Q)) ((E : ℝ) : ℂ) n‖ = famVt Q E n
  rw [LSeries.norm_term_eq, Complex.ofReal_re, famLogMul_norm]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl]
    unfold famVt
    rw [famR_zero, Nat.cast_zero, zero_mul, zero_div]
  · rw [if_neg hn]
    rfl

/-- **The series of `c` converges absolutely on `Re s ≥ E`**, for an edge `E`. -/
theorem famC_summable {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) {s : ℂ} (hs : E ≤ s.re) :
    LSeriesSummable (famCc Q) s := by
  by_cases hQ0 : famR Q 1 = 0
  · show Summable (LSeries.term (famCc Q) s)
    refine summable_zero.congr (fun n => ?_)
    by_cases hn : n = 0
    · rw [hn, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn]
      show (0 : ℂ) = ((famC Q n : ℝ) : ℂ) / (n : ℂ) ^ s
      rw [famC_eq_zero_of_famR_one hQ0 n, Complex.ofReal_zero, zero_div]
  have h0 : LSeriesSummable (famCc Q) ((E : ℝ) : ℂ) := by
    refine Summable.of_norm ((summable_of_sum_range_le (famUt_nonneg Q E)
      (famUt_sum_le hShape hQ0 hE (famVt_summable hShape hE.1))).congr (fun n => ?_))
    show famUt Q E n = ‖LSeries.term (famCc Q) ((E : ℝ) : ℂ) n‖
    rw [LSeries.norm_term_eq, Complex.ofReal_re]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl]
      unfold famUt
      rw [famC_le_one Q (Nat.zero_le 1), abs_zero, zero_div]
    · rw [if_neg hn]
      show famUt Q E n = ‖((famC Q n : ℝ) : ℂ)‖ / (n : ℝ) ^ E
      rw [Complex.norm_real, Real.norm_eq_abs]
      rfl
  exact h0.of_re_le_re (by
    rw [Complex.ofReal_re]
    exact hs)

theorem famConv_eq {Q : BinForm} (h1 : (famR Q 1 : ℝ) ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (famCc Q ⍟ famAc Q) n = LSeries.logMul (famAc Q) n := by
  rw [LSeries.convolution_def]
  show ∑ p ∈ n.divisorsAntidiagonal, ((famC Q p.1 : ℝ) : ℂ) * ((famR Q p.2 : ℕ) : ℂ) = Complex.log (n : ℂ) * (famR Q n : ℂ)
  have e : ∑ p ∈ n.divisorsAntidiagonal, ((famC Q p.1 : ℝ) : ℂ) * ((famR Q p.2 : ℕ) : ℂ)
      = ((∑ p ∈ n.divisorsAntidiagonal, famC Q p.1 * (famR Q p.2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun p _ => by rw [Complex.ofReal_mul, Complex.ofReal_natCast])
  rw [e, famC_conv h1 hn, Complex.ofReal_mul, Complex.natCast_log, Complex.ofReal_natCast, mul_comm]

theorem famZq_series {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) {E : ℝ} (hE : FamEdge Q E) {s : ℂ}
    (hs : E ≤ s.re) :
    LSeries (famCc Q) s * LSeries (famAc Q) s = LSeries (LSeries.logMul (famAc Q)) s := by
  have h1 : (1 : ℝ) ≤ famR Q 1 := by exact_mod_cast famR_one_pos hQ1
  have hA : LSeriesSummable (famAc Q) s := hShape.fam_summable s (by linarith [hE.1])
  rw [← LSeries_convolution' (famC_summable hShape hE hs) hA]
  exact LSeries_congr (fun hn => famConv_eq (by linarith : (0 : ℝ) < famR Q 1).ne' hn) s

theorem famDeriv {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : 1 < E) {s : ℂ} (hs : E ≤ s.re) :
    deriv (famZqFn Q hShape) s = -LSeries (LSeries.logMul (famAc Q)) s := by
  have hs1 : 1 < s.re := by linarith
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h : Filter.EventuallyEq (nhds s) (famZqFn Q hShape) (LSeries (famAc Q)) := by
    filter_upwards [hopen.mem_nhds hs1] with z hz
    exact famZqFn_agrees hShape z hz
  rw [h.deriv_eq, LSeries_deriv (famA_abscissa hShape hE hs)]

/-- **THE SERIES AT AN EDGE**: for an edge `E`, `Σ c(n) n^{−s} = −Z'(s)/Z(s)` on `Re s ≥ E`. -/
theorem famZqFn_logDeriv_of_edge {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) {E : ℝ} (hE : FamEdge Q E) :
    ∀ s : ℂ, E ≤ s.re → LSeries (fun n => (famC Q n : ℂ)) s = -(deriv (famZqFn Q hShape) s / famZqFn Q hShape s) := by
  intro s hs
  show LSeries (famCc Q) s = _
  have h0 := famZqFn_ne_zero_of_edge_le hShape hE s hs
  have hA : famZqFn Q hShape s = LSeries (famAc Q) s := famZqFn_agrees hShape s (by linarith [hE.1])
  have e : deriv (famZqFn Q hShape) s / famZqFn Q hShape s = -LSeries (famCc Q) s := by
    rw [famDeriv hShape hE.1 hs, ← famZq_series hShape hQ1 hE hs, ← hA, neg_div, mul_div_assoc, div_self h0, mul_one]
  rw [e, neg_neg]

/-- **THE ACT'S ONE TARGET STATEMENT** ((R408)(4)(b), [T](3)): for every form `Q` of Family.lean with `a = 1` and `b = 1`, that is every
`x² + xy + cy²` with `c ≥ 1`, there are real coefficients `c(n)` and a real `σ₁` such that at every `s` with `Re s ≥ σ₁` the series of
`c(n)/n^s` is minus the derivative of `famZqFn Q` at `s` over `famZqFn Q s`. The coefficients are `famC Q`; `σ₁` is an edge. -/
theorem exists_famLogDeriv : (Q : BinForm) → (hShape : FamShape Q) → famR Q 1 ≠ 0 → ∃ c : ℕ → ℝ, ∃ σ₁ : ℝ, ∀ s : ℂ,
    σ₁ ≤ s.re → LSeries (fun n => (c n : ℂ)) s = -(deriv (famZqFn Q hShape) s / famZqFn Q hShape s) := by
  intro Q hShape hQ1
  obtain ⟨E, hE⟩ := exists_famEdge Q hShape
  exact ⟨famC Q, E, famZqFn_logDeriv_of_edge hShape hQ1 hE⟩

end ZQFamily
end Schema
end SIDEExplicitFormula
