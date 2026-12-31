/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/ThreeWeights.lean
THIS PROGRAMME'S WORK (act b871, ruling (R481)(4)(c), [T](3)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE WEIGHTS OF THE THREE CLASS CHARACTERS AT SMALL INDICES, BESIDE THE CONTROL'S. [T](3)(i) (`threeWeight`, `threeWeight_primeTerm`):
the weight of the three, `c23 n + 2 · lc psiA n`, and at every `k` of classK the two prime terms joined into one, `primeTermQ c23 k +
2 · primeTermQ (lc psiA) k = primeTermQ threeWeight k`, by `primeTermQ_combo` (AdmissibleWeights.lean :31) at the constants 1 and 2 and
a bound of the support, so that the arithmetic side of `three_explicitFormula` (Schema/Field23/ThreeChars.lean) reads
`poleTerm k − primeTermQ threeWeight k + 3 · famArch control k` (`three_side_joined`). [T](3)(ii) (`c23_two` to `c23_eight`): the
field's weights at 2, 3, 4, 6 and 8 are `2 log 2`, `2 log 3`, `2 log 2`, `0` and `2 log 2`: the von Mangoldt function there is
`log 2`, `log 3`, `log 2`, `0` and `log 2`, and the quadratic character modulo 23 is `1` at 2, 3, 4 and 8, each the square of 5, 7,
2 and 10 modulo 23. [T](3)(iii) (`threeWeight_two` to `threeWeight_eight`, `threeWeight_values`): the weight of the three at 2, 3, 4,
6 and 8 is `0`, `0`, `0`, `0` and `6 log 2`, from (ii) and the compiled values of `lc psiA` (Schema/Field23/ClassChar.lean :167 to
:191). [T](3)(iv) (`threeWeight_beside_control`): it is `0` at 6 where `cQ 6 = 2 log 6`, `0` at 4 where `cQ 4 = 2 log 2`, and equal
to `cQ` at 2, 3 and 8, by `cQ_two` to `cQ_eight` (Schema/ZQ/Mechanism/CoeffSign.lean :227 to :253); and (`threeWeight_cancels_two`)
`lc psiA 2 < 0` while the weight of the three at 2 is `0`. THE CONTROL OF [T](6)(v), ONE PROBE AND TWO VERDICTS AT 6
(`threeWeight_six_probe`): `lc` at the control's own sequence `rQ/2` returns the compiled `cQ` (`cQ_eq_lc`), `2 log 6` at 6, where the
weight of the three is `0`.
THE READING, CLASSICAL AND CITED, COMPILED NOWHERE AND THE HYPOTHESIS OF NO THEOREM HERE: the weight of the three at `n` is three times
the sum of `log N(P)` over the powers of prime ideals `P` of the field that are principal of norm `n`, the coefficient of minus the
logarithmic derivative of the zeta function of the Hilbert class field. Nothing here rests on it. These are finite facts about the
kernel's sequences. Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann Hypothesis or its
counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.ThreeChars
import SIDEExplicitFormula.Schema.Field23.ClassChar
import SIDEExplicitFormula.AdmissibleWeights
import SIDEExplicitFormula.Schema.ZQ.Mechanism.CoeffSign

open Complex

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open B321 ZQFamily ZQ.MultLogDeriv

/-! ### [T](3)(i) The weight of the three, and the prime terms joined -/

/-- **[T](3)(i) THE WEIGHT OF THE THREE**: the field's weight and twice the class character's. -/
def threeWeight (n : ℕ) : ℝ := c23 n + 2 * lc psiA n

theorem threeWeight_eq_combo : threeWeight = (1 : ℝ) • c23 + (2 : ℝ) • lc psiA := by
  funext n
  simp only [threeWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **[T](3)(i)**: at every `k` of classK the two prime terms joined into one, at the weight of the three. -/
theorem threeWeight_primeTerm {k : ℝ → ℂ} (hk : B321.classK k) :
    primeTermQ c23 k + 2 * primeTermQ (lc psiA) k = primeTermQ threeWeight k := by
  obtain ⟨L, hL⟩ := Zeta23.EF.exists_abs_le_of_hasCompactSupport hk.2.2.1
  have hz : ∀ u : ℝ, L < |u| → k u = 0 := fun u hu => by
    by_contra h
    exact absurd (hL u h) (not_le.mpr hu)
  rw [threeWeight_eq_combo, B321.primeTermQ_combo c23 (lc psiA) 1 2 k L hz]
  push_cast
  ring

/-- **[T](3)(i)**: the arithmetic side of the three with the prime terms joined. -/
theorem three_side_joined {k : ℝ → ℂ} (hk : B321.classK k) :
    poleTerm k - primeTermQ c23 k - 2 * primeTermQ (lc psiA) k + 3 * famArch ZQFamily.control k =
      poleTerm k - primeTermQ threeWeight k + 3 * famArch ZQFamily.control k := by
  rw [← threeWeight_primeTerm hk]
  ring

/-! ### [T](3)(ii) The field's weights -/

theorem quad23_two : quadraticChar (ZMod 23) ((2 : ℕ) : ZMod 23) = 1 := by
  rw [show ((2 : ℕ) : ZMod 23) = (5 : ZMod 23) ^ 2 by first | decide | rfl]
  exact quadraticChar_sq_one (show (5 : ZMod 23) ≠ 0 by first | decide | norm_num)

theorem quad23_three : quadraticChar (ZMod 23) ((3 : ℕ) : ZMod 23) = 1 := by
  rw [show ((3 : ℕ) : ZMod 23) = (7 : ZMod 23) ^ 2 by first | decide | rfl]
  exact quadraticChar_sq_one (show (7 : ZMod 23) ≠ 0 by first | decide | norm_num)

theorem quad23_four : quadraticChar (ZMod 23) ((4 : ℕ) : ZMod 23) = 1 := by
  rw [show ((4 : ℕ) : ZMod 23) = (2 : ZMod 23) ^ 2 by first | decide | rfl]
  exact quadraticChar_sq_one (show (2 : ZMod 23) ≠ 0 by first | decide | norm_num)

theorem quad23_eight : quadraticChar (ZMod 23) ((8 : ℕ) : ZMod 23) = 1 := by
  rw [show ((8 : ℕ) : ZMod 23) = (10 : ZMod 23) ^ 2 by first | decide | rfl]
  exact quadraticChar_sq_one (show (10 : ZMod 23) ≠ 0 by first | decide | norm_num)

theorem vonMangoldt_four : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

theorem vonMangoldt_eight : ArithmeticFunction.vonMangoldt 8 = Real.log 2 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

theorem not_isPrimePow_six : ¬ IsPrimePow 6 := by
  have h := ZQ.MultLogDeriv.not_isPrimePow_coprime_mul (d1 := 2) (d2 := 3) (by first | decide | norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem vonMangoldt_six : ArithmeticFunction.vonMangoldt 6 = 0 := by
  first
    | exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr not_isPrimePow_six
    | rw [ArithmeticFunction.vonMangoldt_apply, if_neg not_isPrimePow_six]

/-- **[T](3)(ii)**: `c23 2 = 2 log 2`. -/
theorem c23_two : c23 2 = 2 * Real.log 2 := by
  unfold c23
  rw [quad23_two, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  ring

/-- **[T](3)(ii)**: `c23 3 = 2 log 3`. -/
theorem c23_three : c23 3 = 2 * Real.log 3 := by
  unfold c23
  rw [quad23_three, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  push_cast
  ring

/-- **[T](3)(ii)**: `c23 4 = 2 log 2`. -/
theorem c23_four : c23 4 = 2 * Real.log 2 := by
  unfold c23
  rw [quad23_four, vonMangoldt_four]
  push_cast
  ring

/-- **[T](3)(ii)**: `c23 6 = 0`. -/
theorem c23_six : c23 6 = 0 := by
  unfold c23
  rw [vonMangoldt_six, zero_mul]

/-- **[T](3)(ii)**: `c23 8 = 2 log 2`. -/
theorem c23_eight : c23 8 = 2 * Real.log 2 := by
  unfold c23
  rw [quad23_eight, vonMangoldt_eight]
  push_cast
  ring

/-! ### [T](3)(iii) The weight of the three at 2, 3, 4, 6 and 8 -/

theorem threeWeight_two : threeWeight 2 = 0 := by
  unfold threeWeight
  rw [c23_two, lc_psiA_two]
  ring

theorem threeWeight_three : threeWeight 3 = 0 := by
  unfold threeWeight
  rw [c23_three, lc_psiA_three]
  ring

theorem threeWeight_four : threeWeight 4 = 0 := by
  unfold threeWeight
  rw [c23_four, lc_psiA_four]
  ring

theorem threeWeight_six : threeWeight 6 = 0 := by
  unfold threeWeight
  rw [c23_six, lc_psiA_six]
  ring

theorem threeWeight_eight : threeWeight 8 = 6 * Real.log 2 := by
  unfold threeWeight
  rw [c23_eight, lc_psiA_eight]
  ring

/-- **[T](3)(iii), IN ONE STATEMENT**: the weight of the three at 2, 3, 4, 6 and 8 is `0`, `0`, `0`, `0` and `6 log 2`. -/
theorem threeWeight_values :
    threeWeight 2 = 0 ∧ threeWeight 3 = 0 ∧ threeWeight 4 = 0 ∧ threeWeight 6 = 0 ∧ threeWeight 8 = 6 * Real.log 2 :=
  ⟨threeWeight_two, threeWeight_three, threeWeight_four, threeWeight_six, threeWeight_eight⟩

/-! ### [T](3)(iv) Beside the control's -/

/-- **[T](3)(iv) BESIDE THE CONTROL'S, IN ONE STATEMENT**: the weight of the three is `0` at 6 where `cQ 6 = 2 log 6`, `0` at 4 where
`cQ 4 = 2 log 2`, and equal to `cQ` at 2, at 3 and at 8, where each is `0`, `0` and `6 log 2`. -/
theorem threeWeight_beside_control :
    (threeWeight 6 = 0 ∧ ZQ.cQ 6 = 2 * Real.log 6) ∧ (threeWeight 4 = 0 ∧ ZQ.cQ 4 = 2 * Real.log 2) ∧
      (threeWeight 2 = ZQ.cQ 2 ∧ threeWeight 3 = ZQ.cQ 3 ∧ threeWeight 8 = ZQ.cQ 8) := by
  refine ⟨⟨threeWeight_six, ZQ.cQ_six⟩, ⟨threeWeight_four, ZQ.cQ_four⟩, ?_, ?_, ?_⟩
  · rw [threeWeight_two, ZQ.cQ_two]
  · rw [threeWeight_three, ZQ.cQ_three]
  · rw [threeWeight_eight, ZQ.cQ_eight]

/-- **[T](3)(iv), IN ONE STATEMENT**: the class character's own weight is negative at 2, and the three together cancel it. -/
theorem threeWeight_cancels_two : lc psiA 2 < 0 ∧ threeWeight 2 = 0 :=
  ⟨lc_psiA_both_signs.1, threeWeight_two⟩

/-- **[T](6)(v), A CONTROL: ONE PROBE AND TWO VERDICTS AT 6**: `lc` at the control's own sequence `rQ/2` returns the compiled `cQ`
(`cQ_eq_lc`), which is `2 log 6` at 6, where the weight of the three is `0`; this is [T](3)(iv) at 6. -/
theorem threeWeight_six_probe :
    lc (fun k => (Schema.rQ k : ℝ) / 2) 6 = 2 * Real.log 6 ∧ threeWeight 6 = 0 := by
  refine ⟨?_, threeWeight_six⟩
  rw [← ZQ.MultLogDeriv.cQ_eq_lc 6]
  exact ZQ.cQ_six

end Field23
end Schema
end SIDEExplicitFormula
