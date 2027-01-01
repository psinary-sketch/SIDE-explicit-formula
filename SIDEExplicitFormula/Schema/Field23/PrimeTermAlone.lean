/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/PrimeTermAlone.lean
THIS PROGRAMME'S WORK (act b872, ruling (R482)(4)(b), [T](2) with the control of [T](5)(iv)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE TWO ARITHMETIC SIDES PARTED BY THE PRIME TERM ALONE, AND WHAT PARTS THE WEIGHTS. In named steps:
  (i) THE FIELD'S WEIGHT OFF THE PRIME POWERS: `c23 n = 0` at every n that is no prime power (`c23_off_primePow`), the von Mangoldt
      function being 0 there; `c23` of FamSide.lean :183.
  (ii) THE CONTROL'S WEIGHT AND THE PRODUCT RULE: the control's weight `famC control` vanishes at every index from 2 that is no prime
      power exactly when its halved counts `rQ/2` obey the product rule at every coprime pair (`control_weight_iff_mul`), from
      `famC_control`, `cQ_eq_lc` and `lc_eq_zero_iff_mul` (MultLogDeriv.lean :350) at `rQ_half_one`.
  (iii) NEITHER SIDE OF (ii) HOLDS: 6 is no prime power and the control's weight at 6 is not 0 (`control_weight_six`), from
      `not_isPrimePow_six` and `cQ_six_ne_zero`, the latter cited and not proved again ([T](5)(iv), a control).
  (iv) THE JOINING STATEMENT, IN ONE THEOREM (`prime_term_alone`): at every k of the test class the field's arithmetic side less the
      control's is the control's prime term less the field's, called from `field23_minus_control` (FamSide.lean :242); together with
      (i), (ii) and (iii). Read together: the two sides carry the same pole term and the same archimedean term and differ in the prime
      term alone; the field's weight is supported on the prime powers; the control's is not, at 6; and for the control's sequence that
      support is the same thing as the product rule at every coprime pair.
THE HYPOTHESIS ON k: membership of `B321.classK` alone. WHAT THE FILE DOES NOT SAY: that the field's side is at least 0 on the test class;
that a weight supported on the prime powers has one sign, which the class character's has not (ClassChar.lean :221). THE CLASSICAL
IDENTITIES CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: that the schema's sum is the Dedekind zeta function of the field, and
that its coefficients obey the product rule at every coprime pair. Nothing here locates a zero of ζ, of L(s, χ) or of L(s, ψ), and nothing
here proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.ThreeWeights

open Complex

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open B321 GRHWeil Zeta23 Zeta23.WeilEF

/-- **[T](2)(i) THE FIELD'S WEIGHT OFF THE PRIME POWERS**: `c23 n = 0` at every `n` that is no prime power. -/
theorem c23_off_primePow : ∀ n : ℕ, ¬ IsPrimePow n → c23 n = 0 := by
  intro n hn
  have h : ArithmeticFunction.vonMangoldt n = 0 := by
    first
      | exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
      | rw [ArithmeticFunction.vonMangoldt_apply, if_neg hn]
  unfold c23
  rw [h, zero_mul]

/-- **[T](2)(ii) THE CONTROL'S WEIGHT AND THE PRODUCT RULE**: the control's weight vanishes off the prime powers from 2 exactly when its
halved counts obey the product rule at every coprime pair. -/
theorem control_weight_iff_mul :
    (∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → ZQFamily.famC ZQFamily.control n = 0) ↔
      ∀ m n : ℕ, Nat.Coprime m n → (rQ (m * n) : ℝ) / 2 = ((rQ m : ℝ) / 2) * ((rQ n : ℝ) / 2) := by
  have e : ZQFamily.famC ZQFamily.control = ZQ.MultLogDeriv.lc (fun k => (rQ k : ℝ) / 2) := by
    rw [ZQFamily.famC_control_fun]
    exact funext ZQ.MultLogDeriv.cQ_eq_lc
  rw [e]
  exact ZQ.MultLogDeriv.lc_eq_zero_iff_mul (fun k => (rQ k : ℝ) / 2) ZQ.rQ_half_one

/-- **[T](2)(iii) NEITHER SIDE OF (ii) HOLDS**: 6 is no prime power, and the control's weight at 6 is not 0; `cQ_six_ne_zero`
(ClassChar.lean :214) is cited by name and not proved again ([T](5)(iv), a control). -/
theorem control_weight_six : ¬ IsPrimePow 6 ∧ ZQFamily.famC ZQFamily.control 6 ≠ 0 := by
  refine ⟨not_isPrimePow_six, ?_⟩
  rw [ZQFamily.famC_control]
  exact cQ_six_ne_zero

/-- **[T](2)(iv) THE JOINING STATEMENT, IN ONE THEOREM**: at every `k` of the test class the field's arithmetic side less the control's is
the difference of the prime terms alone (`field23_minus_control`, FamSide.lean :242); the field's weight vanishes off the prime powers;
the control's weight vanishes off them exactly when its halved counts obey the product rule; and at 6 neither holds. -/
theorem prime_term_alone {k : ℝ → ℂ} (hk : classK k) :
    (field23Config.rhs k - (poleTerm k - primeTermQ (ZQFamily.famC ZQFamily.control) k + ZQFamily.famArch ZQFamily.control k)
        = primeTermQ (ZQFamily.famC ZQFamily.control) k - primeTermQ c23 k) ∧
      (∀ n : ℕ, ¬ IsPrimePow n → c23 n = 0) ∧
      ((∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → ZQFamily.famC ZQFamily.control n = 0) ↔
        ∀ m n : ℕ, Nat.Coprime m n → (rQ (m * n) : ℝ) / 2 = ((rQ m : ℝ) / 2) * ((rQ n : ℝ) / 2)) ∧
      (¬ IsPrimePow 6 ∧ ZQFamily.famC ZQFamily.control 6 ≠ 0) :=
  ⟨field23_minus_control hk, c23_off_primePow, control_weight_iff_mul, control_weight_six⟩

end Field23
end Schema
end SIDEExplicitFormula
