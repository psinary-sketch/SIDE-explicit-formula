/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/ThreeWeightsHigh.lean
THIS PROGRAMME'S WORK (act b872, ruling (R482)(4)(d), [T](4) with the control of [T](5)(vi)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE WEIGHTS OF THE THREE AT 12, 16, 24 AND 48, BESIDE THE CONTROL'S. In named steps:
  (i) THE SECOND FORM'S COUNTS: the count of `2x² + xy + 3y²` at 12, 16, 24 and 48 is 4, 4, 6 and 6 (`famR213_twelve` to
      `famR213_forty_eight`), by `famR213_of` (ClassChar.lean :59) with the bound `bound213_high`: a value at most 48 leaves `|y| ≤ 4`
      and `|x| ≤ 5`, by `8·Q = (4x + y)² + 23y²`.
  (ii) THE SEQUENCE: `psiA` at 12, 16, 24 and 48 is 0, −1, −1 and 1, from (i) and the control's counts 4, 2, 4 and 8 there
      (CoeffSign.lean :178 to :190).
  (iii) THE CLASS CHARACTER'S WEIGHTS: `lc psiA` at 12, 16, 24 and 48 is 0, `−log 2`, 0 and 0, by the recursion of `lc` over the proper
      divisors, each one of 1, 2, 3, 4, 6, 8, 12, 16 and 24.
  (iv) THE FIELD'S WEIGHTS: `c23` at 12, 16, 24 and 48 is 0, `2 log 2`, 0 and 0: 16 is `4²`, the quadratic character modulo 23 is 1
      there and the von Mangoldt function is `log 2`; the other three are no prime powers, and their zeros are `c23_off_primePow`
      (PrimeTermAlone.lean).
  (v) THE WEIGHT OF THE THREE (ThreeWeights.lean :44) at 12, 16, 24 and 48 is 0 at each (`threeWeight_high_values`).
  (vi) BESIDE THE CONTROL'S, IN ONE STATEMENT (`threeWeight_high_beside_control`): 0 at 12 while `cQ 12 = 2 log 12`; 0 at 16 while
      `cQ 16 = 2 log 2`; 0 at 24, where `cQ 24 = 0`; and 0 at 48 while `cQ 48 = −8 log 2 − 2 log 3`, which is negative, by
      `Window.cQ_least_negative` (Window/CQLeast.lean :30) cited by name and not proved again ([T](5)(vi), a control).
NOT STATED: that the weight of the three is at least 0 at every index to 48. THE READING, CLASSICAL AND CITED, COMPILED NOWHERE AND THE
HYPOTHESIS OF NO THEOREM HERE: as at ThreeWeights.lean's head. These are finite facts about the kernel's sequences. Nothing here locates a
zero of ζ, of L(s, χ) or of L(s, ψ), and nothing here proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.PrimeTermAlone
import SIDEExplicitFormula.Window.CQLeast

open Complex

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQ ZQ.MultLogDeriv ZQFamily

/-! ### (i) The second form's counts -/

/-- **The bound**: a value at most 48 of the second form leaves `|y| ≤ 4` and `|x| ≤ 5`, by `8·Q = (4x + y)² + 23y²`. -/
theorem bound213_high {x y n : ℤ} (h : 2 * x ^ 2 + x * y + 3 * y ^ 2 = n) (hn : n ≤ 48) :
    -5 < y ∧ y < 5 ∧ -6 < x ∧ x < 6 := by
  have h8 : (4 * x + y) ^ 2 + 23 * y ^ 2 = 8 * n := by linear_combination 8 * h
  have hb1 : y < 5 := by nlinarith [sq_nonneg (4 * x + y), sq_nonneg (y - 5)]
  have hb2 : -5 < y := by nlinarith [sq_nonneg (4 * x + y), sq_nonneg (y + 5)]
  have ha1 : 4 * x + y < 20 := by nlinarith [sq_nonneg y, sq_nonneg (4 * x + y - 20)]
  have ha2 : -20 < 4 * x + y := by nlinarith [sq_nonneg y, sq_nonneg (4 * x + y + 20)]
  exact ⟨hb2, hb1, by omega, by omega⟩

theorem famR213_twelve : famR formTwoOneThree 12 = 4 := by
  rw [famR213_of (n := 12) (by norm_num) {(-1, 2), (0, -2), (0, 2), (1, -2)} ?_]
  · first | rfl | decide | simp
  · rintro ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy1, hy2, hx1, hx2⟩ := bound213_high h (by norm_num)
      interval_cases y <;> interval_cases x <;> first | (norm_num at h ⊢; done) | (simp_all; done) | omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem famR213_sixteen : famR formTwoOneThree 16 = 4 := by
  rw [famR213_of (n := 16) (by norm_num) {(-2, 2), (-1, -2), (1, 2), (2, -2)} ?_]
  · first | rfl | decide | simp
  · rintro ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy1, hy2, hx1, hx2⟩ := bound213_high h (by norm_num)
      interval_cases y <;> interval_cases x <;> first | (norm_num at h ⊢; done) | (simp_all; done) | omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem famR213_twenty_four : famR formTwoOneThree 24 = 6 := by
  rw [famR213_of (n := 24) (by norm_num) {(-3, -1), (-3, 2), (-2, -2), (2, 2), (3, -2), (3, 1)} ?_]
  · first | rfl | decide | simp
  · rintro ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy1, hy2, hx1, hx2⟩ := bound213_high h (by norm_num)
      interval_cases y <;> interval_cases x <;> first | (norm_num at h ⊢; done) | (simp_all; done) | omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem famR213_forty_eight : famR formTwoOneThree 48 = 6 := by
  rw [famR213_of (n := 48) (by norm_num) {(-5, 1), (-2, 4), (0, -4), (0, 4), (2, -4), (5, -1)} ?_]
  · first | rfl | decide | simp
  · rintro ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy1, hy2, hx1, hx2⟩ := bound213_high h (by norm_num)
      interval_cases y <;> interval_cases x <;> first | (norm_num at h ⊢; done) | (simp_all; done) | omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### (ii) The sequence -/

theorem psiA_twelve : psiA 12 = 0 := by
  unfold psiA
  rw [famR_control, rQ_twelve, famR213_twelve]
  norm_num

theorem psiA_sixteen : psiA 16 = -1 := by
  unfold psiA
  rw [famR_control, rQ_sixteen, famR213_sixteen]
  norm_num

theorem psiA_twenty_four : psiA 24 = -1 := by
  unfold psiA
  rw [famR_control, rQ_twenty_four, famR213_twenty_four]
  norm_num

theorem psiA_forty_eight : psiA 48 = 1 := by
  unfold psiA
  rw [famR_control, rQ_forty_eight, famR213_forty_eight]
  norm_num

/-! ### (iii) The class character's weights -/

theorem lc_psiA_twelve : lc psiA 12 = 0 := by
  have h := lc_eq psiA (n := 12) (by norm_num)
  rw [show Nat.properDivisors 12 = {1, 2, 3, 4, 6} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide | rfl] at h
  norm_num [Finset.sum_insert, lc_psiA_one, lc_psiA_two, lc_psiA_three, lc_psiA_four, lc_psiA_six, psiA_one, psiA_two,
    psiA_three, psiA_four, psiA_six, psiA_twelve] at h
  linarith

theorem lc_psiA_sixteen : lc psiA 16 = -Real.log 2 := by
  have h := lc_eq psiA (n := 16) (by norm_num)
  rw [show Nat.properDivisors 16 = {1, 2, 4, 8} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide | rfl] at h
  norm_num [Finset.sum_insert, lc_psiA_one, lc_psiA_two, lc_psiA_four, lc_psiA_eight, psiA_one, psiA_two, psiA_four,
    psiA_eight, psiA_sixteen] at h
  linarith [logQ_sixteen]

theorem lc_psiA_twenty_four : lc psiA 24 = 0 := by
  have h := lc_eq psiA (n := 24) (by norm_num)
  rw [show Nat.properDivisors 24 = {1, 2, 3, 4, 6, 8, 12} by
    first | (simp only [Nat.properDivisors_ofNat]; done) | decide | rfl] at h
  norm_num [Finset.sum_insert, lc_psiA_one, lc_psiA_two, lc_psiA_three, lc_psiA_four, lc_psiA_six, lc_psiA_eight,
    lc_psiA_twelve, psiA_one, psiA_two, psiA_three, psiA_four, psiA_six, psiA_eight, psiA_twelve, psiA_twenty_four] at h
  linarith [logQ_twenty_four]

theorem lc_psiA_forty_eight : lc psiA 48 = 0 := by
  have h := lc_eq psiA (n := 48) (by norm_num)
  rw [show Nat.properDivisors 48 = {1, 2, 3, 4, 6, 8, 12, 16, 24} by
    first | (simp only [Nat.properDivisors_ofNat]; done) | decide | rfl] at h
  norm_num [Finset.sum_insert, lc_psiA_one, lc_psiA_two, lc_psiA_three, lc_psiA_four, lc_psiA_six, lc_psiA_eight,
    lc_psiA_twelve, lc_psiA_sixteen, lc_psiA_twenty_four, psiA_one, psiA_two, psiA_three, psiA_four, psiA_six, psiA_eight,
    psiA_twelve, psiA_sixteen, psiA_twenty_four, psiA_forty_eight] at h
  linarith [logQ_forty_eight]

/-! ### (iv) The field's weights -/

theorem not_isPrimePow_twelve : ¬ IsPrimePow 12 := by
  have h := ZQ.MultLogDeriv.not_isPrimePow_coprime_mul (d1 := 4) (d2 := 3) (by first | decide | norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem not_isPrimePow_twenty_four : ¬ IsPrimePow 24 := by
  have h := ZQ.MultLogDeriv.not_isPrimePow_coprime_mul (d1 := 8) (d2 := 3) (by first | decide | norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem not_isPrimePow_forty_eight : ¬ IsPrimePow 48 := by
  have h := ZQ.MultLogDeriv.not_isPrimePow_coprime_mul (d1 := 16) (d2 := 3) (by first | decide | norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem quad23_sixteen : quadraticChar (ZMod 23) ((16 : ℕ) : ZMod 23) = 1 := by
  rw [show ((16 : ℕ) : ZMod 23) = (4 : ZMod 23) ^ 2 by first | decide | rfl]
  exact quadraticChar_sq_one (show (4 : ZMod 23) ≠ 0 by first | decide | norm_num)

theorem vonMangoldt_sixteen : ArithmeticFunction.vonMangoldt 16 = Real.log 2 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

theorem c23_twelve : c23 12 = 0 := c23_off_primePow 12 not_isPrimePow_twelve

theorem c23_sixteen : c23 16 = 2 * Real.log 2 := by
  unfold c23
  rw [quad23_sixteen, vonMangoldt_sixteen]
  push_cast
  ring

theorem c23_twenty_four : c23 24 = 0 := c23_off_primePow 24 not_isPrimePow_twenty_four

theorem c23_forty_eight : c23 48 = 0 := c23_off_primePow 48 not_isPrimePow_forty_eight

/-! ### (v) The weight of the three -/

theorem threeWeight_twelve : threeWeight 12 = 0 := by
  unfold threeWeight
  rw [c23_twelve, lc_psiA_twelve]
  ring

theorem threeWeight_sixteen : threeWeight 16 = 0 := by
  unfold threeWeight
  rw [c23_sixteen, lc_psiA_sixteen]
  ring

theorem threeWeight_twenty_four : threeWeight 24 = 0 := by
  unfold threeWeight
  rw [c23_twenty_four, lc_psiA_twenty_four]
  ring

theorem threeWeight_forty_eight : threeWeight 48 = 0 := by
  unfold threeWeight
  rw [c23_forty_eight, lc_psiA_forty_eight]
  ring

/-- **[T](4)(v), IN ONE STATEMENT**: the weight of the three at 12, 16, 24 and 48 is 0 at each. -/
theorem threeWeight_high_values :
    threeWeight 12 = 0 ∧ threeWeight 16 = 0 ∧ threeWeight 24 = 0 ∧ threeWeight 48 = 0 :=
  ⟨threeWeight_twelve, threeWeight_sixteen, threeWeight_twenty_four, threeWeight_forty_eight⟩

/-! ### (vi) Beside the control's -/

/-- **[T](4)(vi) BESIDE THE CONTROL'S, IN ONE STATEMENT**: the weight of the three is 0 at 12 while `cQ 12 = 2 log 12`, 0 at 16 while
`cQ 16 = 2 log 2`, 0 at 24 where `cQ 24 = 0`, and 0 at 48 while `cQ 48 = −8 log 2 − 2 log 3 < 0`; the last is `Window.cQ_least_negative`,
cited by name and not proved again ([T](5)(vi), a control). -/
theorem threeWeight_high_beside_control :
    (threeWeight 12 = 0 ∧ cQ 12 = 2 * Real.log 12) ∧ (threeWeight 16 = 0 ∧ cQ 16 = 2 * Real.log 2) ∧
      (threeWeight 24 = 0 ∧ cQ 24 = 0) ∧
      (threeWeight 48 = 0 ∧ cQ 48 = -(8 * Real.log 2) - 2 * Real.log 3 ∧ cQ 48 < 0) :=
  ⟨⟨threeWeight_twelve, cQ_twelve⟩, ⟨threeWeight_sixteen, cQ_sixteen⟩, ⟨threeWeight_twenty_four, cQ_twenty_four⟩,
    ⟨threeWeight_forty_eight, cQ_forty_eight, SIDEExplicitFormula.Window.cQ_least_negative.1⟩⟩

end Field23
end Schema
end SIDEExplicitFormula
