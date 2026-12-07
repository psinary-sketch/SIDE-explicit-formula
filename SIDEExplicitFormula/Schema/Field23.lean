/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23.lean
THIS PROGRAMME'S WORK (act b785, ruling (R395)(4)(e), Part 1 of the order entered beneath Seed 18's successor by b784) -- NOT
VENDORED. SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE FIELD'S ZETA FUNCTION BESIDE THE CONTROL. K is the imaginary quadratic field of discriminant −23, whose zeta function is
ζ times the L-function of the quadratic character modulo 23.
  (i) `chi23`: the quadratic character modulo 23 as a Dirichlet character, Mathlib's `quadraticChar (ZMod 23)` carried to ℂ;
      `chi23_ne_one` (not the trivial one, by `quadraticChar_ne_one`) and `chi23_isPrimitive` (23 is prime, as
      `primitive_of_ne_one_three` at the modulus 3).
  (ii) `field23Config`: ζ's configuration summed with the character's (`Product.sum`), and `field23_instance`: it is Weil-positive
      on classK exactly when RH and the Generalized Hypothesis at `chi23` both hold, by the product lemma, as `dedekind_instance`.
  (iii) `field23_coeff_nonneg`: the prime-side coefficient of this configuration, `Λ(n)(1 + χ(n))`, is nonnegative for every n;
      `field23_beside_control` states it beside `Window.cQ_least_negative`, the control's coefficient negative at 48.
The configuration is the schema's sum; nothing here identifies it with the Dedekind zeta function of K, which Mathlib does not
carry, and nothing here proves RH or GRH or locates any zero.
-/
import SIDEExplicitFormula.Schema.Dedekind
import SIDEExplicitFormula.Window.CQLeast
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.NormNum.Prime

open Complex
open scoped ComplexOrder

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open B321 GRHWeil

/-- 23 is prime. -/
theorem prime_23 : Nat.Prime 23 := by
  first
    | norm_num
    | decide

instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨prime_23⟩

/-! ## (i) The quadratic character modulo 23 -/

/-- **The quadratic character modulo 23**, Mathlib's `quadraticChar (ZMod 23)` (values in ℤ) carried to ℂ. -/
def chi23 : DirichletCharacter ℂ 23 := (quadraticChar (ZMod 23)).ringHomComp (Int.castRingHom ℂ)

/-- Its value at `a` is the integer value of the quadratic character. -/
theorem chi23_apply (a : ZMod 23) : chi23 a = ((quadraticChar (ZMod 23) a : ℤ) : ℂ) := rfl

/-- **Not the trivial character.** -/
theorem chi23_ne_one : chi23 ≠ 1 := by
  have hF : ringChar (ZMod 23) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b h => by simpa using h
  exact (MulChar.ringHomComp_ne_one_iff hinj).mpr (quadraticChar_ne_one hF)

/-- **Primitive**: its conductor divides the prime 23 and is not 1. -/
theorem chi23_isPrimitive : chi23.IsPrimitive := by
  have hd : chi23.conductor ∣ 23 := chi23.conductor_dvd_level
  rcases (prime_23.eq_one_or_self_of_dvd _ hd) with h1 | h23
  · exact absurd (chi23.eq_one_iff_conductor_eq_one.mpr h1) chi23_ne_one
  · exact h23

/-! ## (ii) The configuration of ζ_K as ζ's summed with the character's -/

/-- **ζ's configuration summed with the character's**: the schema's configuration of the field of discriminant −23. -/
def field23Config : WeilConfig :=
  Product.sum zetaWeilConfig (chiWeilConfig chi23 chi23_isPrimitive chi23_ne_one)

/-- Its arithmetic side is ζ's plus the character's. -/
theorem field23_rhs (k : ℝ → ℂ) :
    field23Config.rhs k = zetaWeilConfig.rhs k + (chiWeilConfig chi23 chi23_isPrimitive chi23_ne_one).rhs k :=
  Product.sum_rhs _ _ k

/-- **THE INSTANCE**: Weil positivity of the summed configuration holds exactly when RH and the Generalized Hypothesis at the
quadratic character modulo 23 both hold, by the product lemma, as `dedekind_instance` is. -/
theorem field23_instance : h2_sign_cfg field23Config ↔ RiemannHypothesis ∧ GRH_chi chi23 :=
  (Product.productLemma_holds zetaWeilConfig (chiWeilConfig chi23 chi23_isPrimitive chi23_ne_one)).trans
    (and_congr (h2_sign_cfg_iff_target zetaWeilConfig) (h2_sign_cfg_iff_target _))

/-! ## (iii) The prime side has one sign -/

/-- The quadratic character takes the values `0`, `1` and `−1` only. -/
theorem quad23_cases (a : ZMod 23) :
    quadraticChar (ZMod 23) a = 0 ∨ quadraticChar (ZMod 23) a = 1 ∨ quadraticChar (ZMod 23) a = -1 := by
  by_cases ha : a = 0
  · left
    rw [ha, quadraticChar_zero]
  · right
    exact quadraticChar_dichotomy ha

/-- **The prime-side coefficient of the field's configuration**: `Λ(n)(1 + χ(n))`, the von Mangoldt function times one plus the
quadratic character modulo 23. -/
def field23Coeff (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) * (1 + chi23 n)

/-- **(iii), THE ONE SIGN**: the coefficient is a nonnegative real at every `n`. -/
theorem field23_coeff_nonneg (n : ℕ) : 0 ≤ field23Coeff n := by
  have hq : (0 : ℝ) ≤ 1 + ((quadraticChar (ZMod 23) (n : ZMod 23) : ℤ) : ℝ) := by
    rcases quad23_cases (n : ZMod 23) with h | h | h <;> rw [h] <;> norm_num
  have e : field23Coeff n =
      ((ArithmeticFunction.vonMangoldt n * (1 + ((quadraticChar (ZMod 23) (n : ZMod 23) : ℤ) : ℝ)) : ℝ) : ℂ) := by
    unfold field23Coeff
    rw [chi23_apply]
    push_cast
    ring
  rw [e]
  exact Complex.zero_le_real.mpr (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hq)

/-- **BESIDE THE CONTROL**: at the field the prime side has one sign; the control's coefficient `cQ` is negative at 48
(`Window.cQ_least_negative`). -/
theorem field23_beside_control : (∀ n : ℕ, 0 ≤ field23Coeff n) ∧ Schema.ZQ.cQ 48 < 0 :=
  ⟨field23_coeff_nonneg, Window.cQ_least_negative.1⟩

end Field23
end Schema
end SIDEExplicitFormula
