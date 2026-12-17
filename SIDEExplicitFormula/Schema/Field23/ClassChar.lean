/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/ClassChar.lean
THIS PROGRAMME'S WORK (act b825, ruling (R435)(4)(a), [T](1)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE CLASS CHARACTER'S COEFFICIENTS AT DISCRIMINANT −23, AS HALF THE DIFFERENCE OF THE TWO FORMS' COUNTS. The field of discriminant −23
has class number 3 and two reduced forms, the control `x² + xy + 6y²` (`ZQFamily.control`) and `2x² + xy + 3y²`
(`ZQFamily.formTwoOneThree`). `psiA n = (r₀(n) − r₁(n))/2`, with `r₀ = famR control` and `r₁ = famR formTwoOneThree`.
  (a) THE VALUES: `psiA` at 1, 2, 3, 4, 6, 8 is 1, −1, −1, 0, 1, 1; the second form's counts at 2, 3, 4, 6, 8 are each 2, by
      `8·(2x² + xy + 3y²) = (4x + y)² + 23y²`, which bounds a solution of value at most 8 to `|y| ≤ 1`, `|x| ≤ 2`, and a reading of
      the fifteen pairs; the control's counts are the kernel's (`rQ_one` to `rQ_eight`).
  (b) THE PRIME SIDE HAS BOTH SIGNS: the logarithmic-derivative coefficients `lc psiA` (MultLogDeriv.lean :36) at 2, 3, 4, 8 are
      `−log 2`, `−log 3`, `−log 2`, `2 log 2`.
  (c) MULTIPLICATIVE AT THE PAIR 2, 3, WHERE THE CONTROL IS NOT: `psiA 6 = psiA 2 · psiA 3` and `lc psiA 6 = 0`, beside the kernel's
      `rQ_six_ne` and `cQ 6 = 2 log 6 ≠ 0`; and, a control, the same `lc` at the control's own sequence `rQ/2` returns `cQ 2 = 0` and
      `cQ 6 = 2 log 6`, so that one probe returns two verdicts at two sequences of the same field.
  (d) BESIDE THE FIELD AND THE CONTROL: the field's prime-side coefficient is at least 0 at every n (`field23_coeff_nonneg`), the
      control's is negative at 48 (`Window.cQ_least_negative`), and `lc psiA` is negative at 2 and positive at 8.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem the sequence `psiA` is the coefficient
sequence of the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and so multiplicative at every pair of coprime
indices; this file states multiplicativity at the one pair it proves. These are finite facts about two counts. Nothing here locates a
zero of any function, and nothing here proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23
import SIDEExplicitFormula.Schema.ZQ.MultLogDeriv
import SIDEExplicitFormula.Schema.ZQ.EF.FamStatement
import Mathlib.Tactic.IntervalCases

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQ ZQ.MultLogDeriv ZQFamily

/-! ## The definition and the second form's counts -/

/-- **The class character's coefficients**: half the difference of the control's count and the second form's, as a real number. -/
def psiA (n : ℕ) : ℝ := ((famR ZQFamily.control n : ℝ) - (famR formTwoOneThree n : ℝ)) / 2

/-- The second form's value. -/
theorem eval213 (x y : ℤ) : formTwoOneThree.eval x y = 2 * x ^ 2 + x * y + 3 * y ^ 2 := by
  first
    | (simp only [BinForm.eval, formTwoOneThree]; ring)
    | (unfold BinForm.eval formTwoOneThree; ring)

/-- **The bound**: a value at most 8 of the second form leaves `|y| ≤ 1` and `|x| ≤ 2`, by `8·Q = (4x + y)² + 23y²`. -/
theorem bound213 {x y n : ℤ} (h : 2 * x ^ 2 + x * y + 3 * y ^ 2 = n) (hn : n ≤ 8) :
    -2 < y ∧ y < 2 ∧ -3 < x ∧ x < 3 := by
  have h8 : (4 * x + y) ^ 2 + 23 * y ^ 2 = 8 * n := by linear_combination 8 * h
  have hb1 : y < 2 := by nlinarith [sq_nonneg (4 * x + y), sq_nonneg (y - 2)]
  have hb2 : -2 < y := by nlinarith [sq_nonneg (4 * x + y), sq_nonneg (y + 2)]
  have ha1 : 4 * x + y < 9 := by nlinarith [sq_nonneg y, sq_nonneg (4 * x + y - 9)]
  have ha2 : -9 < 4 * x + y := by nlinarith [sq_nonneg y, sq_nonneg (4 * x + y + 9)]
  exact ⟨hb2, hb1, by omega, by omega⟩

/-- The second form's count at a nonzero value, read as the size of a finite set of pairs. -/
theorem famR213_of {n : ℕ} (hn : n ≠ 0) (S : Finset (ℤ × ℤ))
    (hS : ∀ p : ℤ × ℤ, 2 * p.1 ^ 2 + p.1 * p.2 + 3 * p.2 ^ 2 = (n : ℤ) ↔ p ∈ S) :
    famR formTwoOneThree n = S.card := by
  have hE : {p : ℤ × ℤ | formTwoOneThree.eval p.1 p.2 = (n : ℤ)} = ↑S := by
    ext p
    rw [Set.mem_setOf_eq, eval213, Finset.mem_coe]
    exact hS p
  first
    | (unfold famR; rw [if_neg hn, hE, Set.ncard_coe_finset])
    | (rw [famR, if_neg hn, hE, Set.ncard_coe_finset])
    | (simp only [famR, hn, if_false]; rw [hE, Set.ncard_coe_finset])

theorem famR213_two : famR formTwoOneThree 2 = 2 := by
  rw [famR213_of (n := 2) two_ne_zero {(1, 0), (-1, 0)} ?_]
  · first | rfl | decide | simp
  · rintro ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy1, hy2, hx1, hx2⟩ := bound213 h (by norm_num)
      interval_cases y <;> interval_cases x <;> first | (norm_num at h ⊢; done) | (simp_all; done) | omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem famR213_three : famR formTwoOneThree 3 = 2 := by
  rw [famR213_of (n := 3) (by norm_num) {(0, 1), (0, -1)} ?_]
  · first | rfl | decide | simp
  · rintro ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy1, hy2, hx1, hx2⟩ := bound213 h (by norm_num)
      interval_cases y <;> interval_cases x <;> first | (norm_num at h ⊢; done) | (simp_all; done) | omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem famR213_four : famR formTwoOneThree 4 = 2 := by
  rw [famR213_of (n := 4) (by norm_num) {(-1, 1), (1, -1)} ?_]
  · first | rfl | decide | simp
  · rintro ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy1, hy2, hx1, hx2⟩ := bound213 h (by norm_num)
      interval_cases y <;> interval_cases x <;> first | (norm_num at h ⊢; done) | (simp_all; done) | omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem famR213_six : famR formTwoOneThree 6 = 2 := by
  rw [famR213_of (n := 6) (by norm_num) {(1, 1), (-1, -1)} ?_]
  · first | rfl | decide | simp
  · rintro ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy1, hy2, hx1, hx2⟩ := bound213 h (by norm_num)
      interval_cases y <;> interval_cases x <;> first | (norm_num at h ⊢; done) | (simp_all; done) | omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem famR213_eight : famR formTwoOneThree 8 = 2 := by
  rw [famR213_of (n := 8) (by norm_num) {(2, 0), (-2, 0)} ?_]
  · first | rfl | decide | simp
  · rintro ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy1, hy2, hx1, hx2⟩ := bound213 h (by norm_num)
      interval_cases y <;> interval_cases x <;> first | (norm_num at h ⊢; done) | (simp_all; done) | omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ## (a) The values -/

theorem psiA_one : psiA 1 = 1 := by
  unfold psiA
  rw [famR_control, rQ_one, famR_formTwoOneThree_one]
  norm_num

theorem psiA_two : psiA 2 = -1 := by
  unfold psiA
  rw [famR_control, rQ_two, famR213_two]
  norm_num

theorem psiA_three : psiA 3 = -1 := by
  unfold psiA
  rw [famR_control, rQ_three, famR213_three]
  norm_num

theorem psiA_four : psiA 4 = 0 := by
  unfold psiA
  rw [famR_control, rQ_four, famR213_four]
  norm_num

theorem psiA_six : psiA 6 = 1 := by
  unfold psiA
  rw [famR_control, rQ_six, famR213_six]
  norm_num

theorem psiA_eight : psiA 8 = 1 := by
  unfold psiA
  rw [famR_control, rQ_eight, famR213_eight]
  norm_num

/-- **[T](1)(a), THE VALUES IN ONE STATEMENT.** -/
theorem psiA_values :
    psiA 1 = 1 ∧ psiA 2 = -1 ∧ psiA 3 = -1 ∧ psiA 4 = 0 ∧ psiA 6 = 1 ∧ psiA 8 = 1 :=
  ⟨psiA_one, psiA_two, psiA_three, psiA_four, psiA_six, psiA_eight⟩

/-! ## (b) The prime side, by the recursion of `lc` -/

theorem lc_psiA_one : lc psiA 1 = 0 := lc_le_one psiA le_rfl

theorem lc_psiA_two : lc psiA 2 = -Real.log 2 := by
  have h := lc_eq psiA (n := 2) (by norm_num)
  rw [show Nat.properDivisors 2 = {1} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide] at h
  norm_num [lc_psiA_one, psiA_one, psiA_two] at h
  linarith

theorem lc_psiA_three : lc psiA 3 = -Real.log 3 := by
  have h := lc_eq psiA (n := 3) (by norm_num)
  rw [show Nat.properDivisors 3 = {1} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide] at h
  norm_num [lc_psiA_one, psiA_one, psiA_three] at h
  linarith

theorem lc_psiA_four : lc psiA 4 = -Real.log 2 := by
  have h := lc_eq psiA (n := 4) (by norm_num)
  rw [show Nat.properDivisors 4 = {1, 2} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide] at h
  norm_num [Finset.sum_insert, lc_psiA_one, lc_psiA_two, psiA_one, psiA_two, psiA_four] at h
  linarith

theorem lc_psiA_six : lc psiA 6 = 0 := by
  have h := lc_eq psiA (n := 6) (by norm_num)
  rw [show Nat.properDivisors 6 = {1, 2, 3} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide] at h
  norm_num [Finset.sum_insert, lc_psiA_one, lc_psiA_two, lc_psiA_three, psiA_one, psiA_two, psiA_three, psiA_six] at h
  linarith [logQ_six]

theorem lc_psiA_eight : lc psiA 8 = 2 * Real.log 2 := by
  have h := lc_eq psiA (n := 8) (by norm_num)
  rw [show Nat.properDivisors 8 = {1, 2, 4} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide] at h
  norm_num [Finset.sum_insert, lc_psiA_one, lc_psiA_two, lc_psiA_four, psiA_one, psiA_two, psiA_four, psiA_eight] at h
  linarith [logQ_eight]

/-- **[T](1)(b), THE PRIME SIDE'S VALUES IN ONE STATEMENT.** -/
theorem lc_psiA_values :
    lc psiA 2 = -Real.log 2 ∧ lc psiA 3 = -Real.log 3 ∧ lc psiA 4 = -Real.log 2 ∧ lc psiA 8 = 2 * Real.log 2 :=
  ⟨lc_psiA_two, lc_psiA_three, lc_psiA_four, lc_psiA_eight⟩

/-- **[T](1)(b), BOTH SIGNS**: `lc psiA 2 < 0 < lc psiA 8`. -/
theorem lc_psiA_both_signs : lc psiA 2 < 0 ∧ 0 < lc psiA 8 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lc_psiA_two, lc_psiA_eight]
  constructor <;> linarith

/-! ## (c) Multiplicative at the pair 2, 3, where the control is not -/

theorem psiA_six_mul : psiA 6 = psiA 2 * psiA 3 := by
  rw [psiA_six, psiA_two, psiA_three]
  norm_num

theorem cQ_six_ne_zero : cQ 6 ≠ 0 := by
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  rw [cQ_six]
  exact mul_ne_zero two_ne_zero h6.ne'

/-- **[T](1)(c), MULTIPLICATIVE WHERE THE CONTROL IS NOT**, in one statement beside the kernel's own: `psiA 6 = psiA 2 · psiA 3` and
`lc psiA 6 = 0`, while `rQ 6/2 ≠ (rQ 2/2)·(rQ 3/2)` (`rQ_six_ne`) and `cQ 6 ≠ 0` (`cQ_six`). -/
theorem psiA_mul_where_control_not :
    (psiA 6 = psiA 2 * psiA 3 ∧ lc psiA 6 = 0) ∧
      ((rQ 6 : ℝ) / 2 ≠ ((rQ 2 : ℝ) / 2) * ((rQ 3 : ℝ) / 2) ∧ cQ 6 ≠ 0) :=
  ⟨⟨psiA_six_mul, lc_psiA_six⟩, ⟨rQ_six_ne, cQ_six_ne_zero⟩⟩

/-- **[T](4)(i), A CONTROL**: the same function `lc` read at the control's own sequence `rQ/2` returns the compiled values `cQ 2 = 0`
and `cQ 6 = 2 log 6` (`cQ_eq_lc` with `cQ_two` and `cQ_six`), and at 6 it is not 0 where `lc psiA 6` is: one probe, two verdicts at two
sequences of the same field. -/
theorem control_lc_two_sequences :
    lc (fun k => (rQ k : ℝ) / 2) 2 = 0 ∧ lc (fun k => (rQ k : ℝ) / 2) 6 = 2 * Real.log 6 ∧
      lc (fun k => (rQ k : ℝ) / 2) 6 ≠ 0 ∧ lc psiA 6 = 0 := by
  refine ⟨?_, ?_, ?_, lc_psiA_six⟩
  · rw [← cQ_eq_lc]
    exact cQ_two
  · rw [← cQ_eq_lc]
    exact cQ_six
  · rw [← cQ_eq_lc]
    exact cQ_six_ne_zero

/-! ## (d) Beside the field and the control -/

open scoped ComplexOrder in
/-- **[T](1)(d), BESIDE THE FIELD AND THE CONTROL**, in one statement: the field's prime-side coefficient is at least 0 at every `n`
(`field23_coeff_nonneg`), the control's is negative at 48 (`Window.cQ_least_negative`), and `lc psiA` is negative at 2 and positive at 8:
a sequence multiplicative at the pair 2, 3 need not have a prime side of one sign. -/
theorem psiA_beside_field_and_control :
    (∀ n : ℕ, 0 ≤ field23Coeff n) ∧ cQ 48 < 0 ∧ lc psiA 2 < 0 ∧ 0 < lc psiA 8 :=
  ⟨field23_coeff_nonneg, Window.cQ_least_negative.1, lc_psiA_both_signs.1, lc_psiA_both_signs.2⟩

end Field23
end Schema
end SIDEExplicitFormula
