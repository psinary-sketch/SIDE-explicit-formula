/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/MultLogDeriv.lean
THIS PROGRAMME'S WORK (act b785, ruling (R395)(4)(f)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

MULTIPLICATIVE COEFFICIENTS AND THE LOGARITHMIC DERIVATIVE, beside Schema/ZQ/LogDeriv.lean. The form built is the recursion's
(the library carries no Dirichlet inverse of a general arithmetic function): for a real sequence `a` with `a 1 = 1`, `lc a 1 = 0`
and, for `n ≥ 2`, `lc a n = a n · log n − Σ_{d a proper divisor of n} lc a d · a (n/d)` -- the recursion of `cQ_eq`
(LogDeriv.lean :71) with `a = r_Q/2` (`cQ_eq_lc`), and for the constant 1 von Mangoldt's function.
  (i) FORWARD, `lc_eq_zero_of_not_isPrimePow`: if `a` is multiplicative then `lc a n = 0` for every `n ≥ 2` that is not a prime
      power; its step, `lc_coprime`, is `lc a (m n) = 0` for coprime `m, n ≥ 2`, by the split of the divisors of `m n`.
  (iii) AT THE CONTROL, `rQ_half_not_multiplicative_of_lc`: `cQ 6 = 2 log 6` (`cQ_six`) is not 0 and `6 = 2 · 3`, so by (i) `r_Q/2`
      is not multiplicative -- a second proof of `zq_coeff_not_multiplicative`.
  (iv) AT ζ, `lc_one_eq_zero_of_not_isPrimePow`: the instance of (i) at the constant 1.
  (ii) CONVERSE, `mul_of_lc_eq_zero`: if `lc a n = 0` for every `n ≥ 2` that is not a prime power, then `a` is multiplicative;
      its step, `mul_of_lc_coprime`, by the same split of the divisors of `m n` and strong induction on `m n`;
      `lc_eq_zero_iff_mul` states (i) and (ii) together.
Nothing here proves RH or GRH or locates any zero.
-/
import SIDEExplicitFormula.Schema.ZQ.Mechanism.CoeffSign
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.IsPrimePow

open scoped Pointwise

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace MultLogDeriv

/-- **The coefficients of the logarithmic derivative of `Σ a n n^{−s}`**, by the recursion of `cQ_eq`. -/
def lc (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if _h : n ≤ 1 then 0
  else a n * Real.log n - ∑ d ∈ n.properDivisors, if _h' : d < n then lc a d * a (n / d) else 0
termination_by n

theorem lc_le_one (a : ℕ → ℝ) {n : ℕ} (h : n ≤ 1) : lc a n = 0 := by
  rw [lc.eq_def, dif_pos h]

theorem lc_eq (a : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    lc a n = a n * Real.log n - ∑ d ∈ n.properDivisors, lc a d * a (n / d) := by
  have h0 : ¬ n ≤ 1 := by omega
  have e := lc.eq_def a n
  rw [dif_neg h0] at e
  rw [e]
  congr 1
  exact Finset.sum_congr rfl (fun d hd => dif_pos (Nat.mem_properDivisors.mp hd).2)

/-- **`lc ⍟ a = log · a`** off `0`, for `a 1 = 1`. -/
theorem lc_conv (a : ℕ → ℝ) (ha1 : a 1 = 1) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, lc a d * a (n / d) = a n * Real.log n := by
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h2
  · rw [Nat.divisors_one, Finset.sum_singleton, lc_le_one a le_rfl, Nat.cast_one, Real.log_one]
    ring
  · rw [← Nat.insert_self_properDivisors hn, Finset.sum_insert Nat.self_notMem_properDivisors,
      Nat.div_self (by omega), ha1, lc_eq a h2]
    ring

/-- The divisors of a coprime product, as a double sum. -/
theorem sum_divisors_coprime_mul {m n : ℕ} (hcop : Nat.Coprime m n) (F : ℕ → ℝ) :
    ∑ d ∈ (m * n).divisors, F d = ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors, F (d1 * d2) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hcop.mul_injOn_divisors]
  exact Finset.sum_product (s := m.divisors) (t := n.divisors) (f := fun p => F (p.1 * p.2))

/-- **THE STEP OF (i)**: for multiplicative `a`, `lc a (m n) = 0` for coprime `m, n ≥ 2`. -/
theorem lc_coprime (a : ℕ → ℝ) (ha1 : a 1 = 1) (hmul : ∀ m n, Nat.Coprime m n → a (m * n) = a m * a n) :
    ∀ N m n, m * n = N → Nat.Coprime m n → 2 ≤ m → 2 ≤ n → lc a (m * n) = 0 := by
  intro N
  refine Nat.strong_induction_on N ?_
  intro N ih m n hN hcop hm hn
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hl1 : lc a 1 = 0 := lc_le_one a le_rfl
  have hterm : ∀ d1 ∈ m.divisors, ∀ d2 ∈ n.divisors,
      lc a (d1 * d2) * a (m * n / (d1 * d2))
        = ((if d2 = 1 then lc a d1 else 0) + (if d1 = 1 then lc a d2 else 0)
            + (if d1 = m then (if d2 = n then lc a (m * n) else 0) else 0)) * (a (m / d1) * a (n / d2)) := by
    intro d1 hd1 d2 hd2
    have h1 : d1 ∣ m := Nat.dvd_of_mem_divisors hd1
    have h2 : d2 ∣ n := Nat.dvd_of_mem_divisors hd2
    have hd10 : 0 < d1 := Nat.pos_of_mem_divisors hd1
    have hd20 : 0 < d2 := Nat.pos_of_mem_divisors hd2
    have h1le : d1 ≤ m := Nat.le_of_dvd (by omega) h1
    have h2le : d2 ≤ n := Nat.le_of_dvd (by omega) h2
    have ea : a (m * n / (d1 * d2)) = a (m / d1) * a (n / d2) := by
      rw [← Nat.div_mul_div_comm h1 h2]
      exact hmul _ _ (Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd h1) (Nat.div_dvd_of_dvd h2) hcop)
    have hlc : lc a (d1 * d2) = (if d2 = 1 then lc a d1 else 0) + (if d1 = 1 then lc a d2 else 0)
        + (if d1 = m then (if d2 = n then lc a (m * n) else 0) else 0) := by
      by_cases e1 : d1 = 1
      · by_cases e2 : d2 = 1
        · rw [if_pos e2, if_pos e1, if_neg (by omega : ¬ d1 = m), e1, e2, mul_one, hl1]
          ring
        · rw [if_neg e2, if_pos e1, if_neg (by omega : ¬ d1 = m), e1, one_mul]
          ring
      · by_cases e2 : d2 = 1
        · rw [if_pos e2, if_neg e1, if_neg (by omega : ¬ d2 = n), ite_self, e2, mul_one]
          ring
        · have hd1' : 2 ≤ d1 := by omega
          have hd2' : 2 ≤ d2 := by omega
          have hcop' : Nat.Coprime d1 d2 := Nat.Coprime.of_dvd h1 h2 hcop
          by_cases e4 : d1 = m
          · by_cases e5 : d2 = n
            · rw [if_neg e2, if_neg e1, if_pos e4, if_pos e5, e4, e5]
              ring
            · have hlt : d1 * d2 < N := by
                rw [← hN]
                have hlt2 : d2 < n := lt_of_le_of_ne h2le e5
                rw [e4]
                nlinarith
              rw [ih (d1 * d2) hlt d1 d2 rfl hcop' hd1' hd2', if_neg e2, if_neg e1, if_pos e4, if_neg e5]
              ring
          · have hlt : d1 * d2 < N := by
              rw [← hN]
              have hlt1 : d1 < m := lt_of_le_of_ne h1le e4
              nlinarith
            rw [ih (d1 * d2) hlt d1 d2 rfl hcop' hd1' hd2', if_neg e2, if_neg e1, if_neg e4]
            ring
    rw [ea, hlc]
  have T1 : ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors, (if d2 = 1 then lc a d1 else 0) * (a (m / d1) * a (n / d2))
      = a n * (a m * Real.log m) := by
    rw [← lc_conv a ha1 hm0, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d1 _ => ?_)
    rw [Finset.sum_eq_single 1]
    · rw [if_pos rfl, Nat.div_one]
      ring
    · intro d2 _ h
      rw [if_neg h, zero_mul]
    · intro h
      exact absurd (Nat.one_mem_divisors.mpr hn0) h
  have T2 : ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors, (if d1 = 1 then lc a d2 else 0) * (a (m / d1) * a (n / d2))
      = a m * (a n * Real.log n) := by
    rw [Finset.sum_eq_single 1]
    · rw [← lc_conv a ha1 hn0, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d2 _ => ?_)
      rw [if_pos rfl, Nat.div_one]
      ring
    · intro d1 _ h
      exact Finset.sum_eq_zero (fun d2 _ => by rw [if_neg h, zero_mul])
    · intro h
      exact absurd (Nat.one_mem_divisors.mpr hm0) h
  have T3 : ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors,
      (if d1 = m then (if d2 = n then lc a (m * n) else 0) else 0) * (a (m / d1) * a (n / d2)) = lc a (m * n) := by
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single n]
      · rw [if_pos rfl, if_pos rfl, Nat.div_self (by omega), Nat.div_self (by omega), ha1]
        ring
      · intro d2 _ h
        rw [if_pos rfl, if_neg h, zero_mul]
      · intro h
        exact absurd (Nat.mem_divisors_self n hn0) h
    · intro d1 _ h
      exact Finset.sum_eq_zero (fun d2 _ => by rw [if_neg h, zero_mul])
    · intro h
      exact absurd (Nat.mem_divisors_self m hm0) h
  have hS2 : ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors, lc a (d1 * d2) * a (m * n / (d1 * d2))
      = ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors,
          ((if d2 = 1 then lc a d1 else 0) + (if d1 = 1 then lc a d2 else 0)
            + (if d1 = m then (if d2 = n then lc a (m * n) else 0) else 0)) * (a (m / d1) * a (n / d2)) :=
    Finset.sum_congr rfl (fun d1 hd1 => Finset.sum_congr rfl (fun d2 hd2 => hterm d1 hd1 d2 hd2))
  have hS := lc_conv a ha1 (Nat.mul_ne_zero hm0 hn0)
  rw [sum_divisors_coprime_mul hcop (fun d => lc a d * a (m * n / d)), hS2] at hS
  simp only [add_mul, Finset.sum_add_distrib] at hS
  rw [T1, T2, T3, hmul m n hcop, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hm0) (Nat.cast_ne_zero.mpr hn0)] at hS
  linear_combination hS

/-- **(i) FORWARD**: if `a` is multiplicative (`a 1 = 1` and `a (m n) = a m a n` for coprime `m, n`), then `lc a n = 0` for
every `n ≥ 2` that is not a prime power. -/
theorem lc_eq_zero_of_not_isPrimePow (a : ℕ → ℝ) (ha1 : a 1 = 1)
    (hmul : ∀ m n, Nat.Coprime m n → a (m * n) = a m * a n) :
    ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → lc a n = 0 := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _ h
    exact absurd ((Nat.Prime.isPrimePow hp).pow hk.ne') h
  | zero =>
    intro h
    omega
  | one =>
    intro h
    omega
  | coprime m k hm hk hmk _ _ =>
    intro _ _
    exact lc_coprime a ha1 hmul (m * k) m k rfl hmk (by omega) (by omega)

/-! ## (iii) At the control -/

/-- The control's coefficients are `lc` at `r_Q/2`. -/
theorem cQ_eq_lc : ∀ n : ℕ, cQ n = lc (fun k => (rQ k : ℝ) / 2) n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  rcases (by omega : n ≤ 1 ∨ 2 ≤ n) with h | h
  · rw [cQ_le_one h, lc_le_one _ h]
  · have e1 := cQ_eq h
    rw [lc_eq _ h]
    have hs : ∑ d ∈ n.properDivisors, lc (fun k => (rQ k : ℝ) / 2) d * ((rQ (n / d) : ℝ) / 2)
        = (∑ d ∈ n.properDivisors, cQ d * (rQ (n / d) : ℝ)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [← ih d (Nat.mem_properDivisors.mp hd).2]
      ring
    show cQ n = (rQ n : ℝ) / 2 * Real.log n
      - ∑ d ∈ n.properDivisors, lc (fun k => (rQ k : ℝ) / 2) d * ((rQ (n / d) : ℝ) / 2)
    rw [hs]
    linarith

/-- **(iii) AT THE CONTROL**: `r_Q/2` is not multiplicative, by (i)'s step at `6 = 2 · 3` and `cQ 6 = 2 log 6 ≠ 0` -- a second
proof of `zq_coeff_not_multiplicative`. -/
theorem rQ_half_not_multiplicative_of_lc :
    ¬ ArithmeticFunction.IsMultiplicative (⟨fun n => (rQ n : ℝ) / 2, by simp [rQ_zero]⟩ : ArithmeticFunction ℝ) := by
  intro h
  have ha1 : (fun k => (rQ k : ℝ) / 2) 1 = 1 := rQ_half_one
  have hmul : ∀ m n, Nat.Coprime m n →
      (fun k => (rQ k : ℝ) / 2) (m * n) = (fun k => (rQ k : ℝ) / 2) m * (fun k => (rQ k : ℝ) / 2) n :=
    fun m n hmn => h.map_mul_of_coprime hmn
  have h0 := lc_coprime (fun k => (rQ k : ℝ) / 2) ha1 hmul (2 * 3) 2 3 rfl (by norm_num) le_rfl (by norm_num)
  rw [← cQ_eq_lc] at h0
  have h6 : cQ 6 = 0 := h0
  have hl : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have := cQ_six
  linarith

/-! ## (iv) At ζ -/

/-- **(iv) AT ζ**: the instance of (i) at the constant 1, whose `lc` is von Mangoldt's function. -/
theorem lc_one_eq_zero_of_not_isPrimePow : ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → lc (fun _ => (1 : ℝ)) n = 0 :=
  lc_eq_zero_of_not_isPrimePow (fun _ => (1 : ℝ)) rfl (fun _ _ _ => (one_mul (1 : ℝ)).symm)

/-! ## (ii) The converse -/

/-- A product of coprime factors, each at least 2, is not a prime power. -/
theorem not_isPrimePow_coprime_mul {d1 d2 : ℕ} (h : Nat.Coprime d1 d2) (h1 : 2 ≤ d1) (h2 : 2 ≤ d2) :
    ¬ IsPrimePow (d1 * d2) := by
  intro hp
  rcases (Nat.Coprime.isPrimePow_dvd_mul h hp).mp (dvd_refl _) with h' | h'
  · have := Nat.le_of_dvd (by omega) h'
    nlinarith
  · have := Nat.le_of_dvd (by omega) h'
    nlinarith

/-- **THE STEP OF (ii)**: if `lc a` vanishes off the prime powers, then `a (m n) = a m · a n` for coprime `m, n`. -/
theorem mul_of_lc_coprime (a : ℕ → ℝ) (ha1 : a 1 = 1) (hz : ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → lc a n = 0) :
    ∀ N m n, m * n = N → Nat.Coprime m n → a (m * n) = a m * a n := by
  intro N
  refine Nat.strong_induction_on N ?_
  intro N ih m n hN hcop
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm
  · have h1 : n = 1 := by simpa using hcop
    subst h1
    simp [ha1]
  · simp [ha1]
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · have h1 : m = 1 := by simpa using hcop
    omega
  · simp [ha1]
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hl1 : lc a 1 = 0 := lc_le_one a le_rfl
  have hterm : ∀ d1 ∈ m.divisors, ∀ d2 ∈ n.divisors,
      lc a (d1 * d2) * a (m * n / (d1 * d2))
        = (if d2 = 1 then lc a d1 * a (m / d1) else 0) * a n
          + (if d1 = 1 then lc a d2 * a (n / d2) else 0) * a m := by
    intro d1 hd1 d2 hd2
    have h1 : d1 ∣ m := Nat.dvd_of_mem_divisors hd1
    have h2 : d2 ∣ n := Nat.dvd_of_mem_divisors hd2
    have hd10 : 0 < d1 := Nat.pos_of_mem_divisors hd1
    have hd20 : 0 < d2 := Nat.pos_of_mem_divisors hd2
    rw [← Nat.div_mul_div_comm h1 h2]
    by_cases e1 : d1 = 1
    · by_cases e2 : d2 = 1
      · subst e1
        subst e2
        simp [hl1]
      · subst e1
        have hq : n / d2 < n := Nat.div_lt_self (by omega) (by omega)
        have hlt : m * (n / d2) < N := by
          rw [← hN]
          nlinarith
        have hc : Nat.Coprime m (n / d2) := Nat.Coprime.of_dvd (dvd_refl m) (Nat.div_dvd_of_dvd h2) hcop
        rw [Nat.div_one, one_mul, ih (m * (n / d2)) hlt m (n / d2) rfl hc, if_neg e2, if_pos rfl]
        ring
    · by_cases e2 : d2 = 1
      · subst e2
        have hq : m / d1 < m := Nat.div_lt_self (by omega) (by omega)
        have hlt : m / d1 * n < N := by
          rw [← hN]
          nlinarith
        have hc : Nat.Coprime (m / d1) n := Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd h1) (dvd_refl n) hcop
        rw [Nat.div_one, mul_one, ih (m / d1 * n) hlt (m / d1) n rfl hc, if_pos rfl, if_neg e1]
        ring
      · have hd1' : 2 ≤ d1 := by omega
        have hd2' : 2 ≤ d2 := by omega
        have hcop' : Nat.Coprime d1 d2 := Nat.Coprime.of_dvd h1 h2 hcop
        rw [hz (d1 * d2) (by nlinarith) (not_isPrimePow_coprime_mul hcop' hd1' hd2'), if_neg e2, if_neg e1]
        ring
  have T1 : ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors, (if d2 = 1 then lc a d1 * a (m / d1) else 0) * a n
      = a n * (a m * Real.log m) := by
    rw [← lc_conv a ha1 hm0, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d1 _ => ?_)
    rw [Finset.sum_eq_single 1]
    · rw [if_pos rfl]
      ring
    · intro d2 _ h
      rw [if_neg h, zero_mul]
    · intro h
      exact absurd (Nat.one_mem_divisors.mpr hn0) h
  have T2 : ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors, (if d1 = 1 then lc a d2 * a (n / d2) else 0) * a m
      = a m * (a n * Real.log n) := by
    rw [Finset.sum_eq_single 1]
    · rw [← lc_conv a ha1 hn0, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d2 _ => ?_)
      rw [if_pos rfl]
      ring
    · intro d1 _ h
      exact Finset.sum_eq_zero (fun d2 _ => by rw [if_neg h, zero_mul])
    · intro h
      exact absurd (Nat.one_mem_divisors.mpr hm0) h
  have hS2 : ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors, lc a (d1 * d2) * a (m * n / (d1 * d2))
      = ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors,
          ((if d2 = 1 then lc a d1 * a (m / d1) else 0) * a n
            + (if d1 = 1 then lc a d2 * a (n / d2) else 0) * a m) :=
    Finset.sum_congr rfl (fun d1 hd1 => Finset.sum_congr rfl (fun d2 hd2 => hterm d1 hd1 d2 hd2))
  have hS := lc_conv a ha1 (Nat.mul_ne_zero hm0 hn0)
  rw [sum_divisors_coprime_mul hcop (fun d => lc a d * a (m * n / d)), hS2] at hS
  simp only [Finset.sum_add_distrib] at hS
  rw [T1, T2, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hm0) (Nat.cast_ne_zero.mpr hn0)] at hS
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hpos : 0 < Real.log m + Real.log n := add_pos (Real.log_pos hm1) (Real.log_pos hn1)
  have key : (a (m * n) - a m * a n) * (Real.log m + Real.log n) = 0 := by
    linear_combination (-1 : ℝ) * hS
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

/-- **(ii) CONVERSE**: if `a 1 = 1` and `lc a n = 0` for every `n ≥ 2` that is not a prime power, then `a` is multiplicative. -/
theorem mul_of_lc_eq_zero (a : ℕ → ℝ) (ha1 : a 1 = 1) (hz : ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → lc a n = 0) :
    ∀ m n, Nat.Coprime m n → a (m * n) = a m * a n :=
  fun m n h => mul_of_lc_coprime a ha1 hz (m * n) m n rfl h

/-- **(i) AND (ii) TOGETHER**: for `a 1 = 1`, `a` is multiplicative exactly when `lc a` vanishes off the prime powers. -/
theorem lc_eq_zero_iff_mul (a : ℕ → ℝ) (ha1 : a 1 = 1) :
    (∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → lc a n = 0) ↔ ∀ m n, Nat.Coprime m n → a (m * n) = a m * a n :=
  ⟨mul_of_lc_eq_zero a ha1, lc_eq_zero_of_not_isPrimePow a ha1⟩

end MultLogDeriv
end ZQ
end Schema
end SIDEExplicitFormula
