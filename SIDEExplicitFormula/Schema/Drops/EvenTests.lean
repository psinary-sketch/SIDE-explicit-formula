/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Drops/EvenTests.lean
THIS PROGRAMME'S WORK (act b873, ruling (R483)(4)(b)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE ROW (K1) WHERE THE EXPLICIT FORMULA IS GIVEN AT EVERY TEST. `classK_noK1` is the test class `B321.classK` (H2Sign.lean :24)
with its conjunct of evenness removed; classK lies inside it (`classK_sub_noK1`). `WeilConfigAllTests` is a zero configuration
with an arithmetic side, the explicit formula at every twice continuously differentiable, compactly supported test (the field ef
of Schema/Config.lean :28 with its hypothesis of evenness removed), the count and the target; every one gives a `WeilConfig`
(`WeilConfigAllTests.toWeilConfig`).

THE ROW (K1) -- HOLDS WITHOUT IT OVER THAT STRUCTURE, COMPILED (`drop_K1_holds_allTests`): positivity over the class with
evenness removed is the strip form. From left to right by `h2_sign_cfg_imp_online` (Schema/Converse.lean :237), called by name;
from right to left by the argument of `online_imp_h2_sign_cfg` (Schema/Config.lean :52), whose one use of evenness is its call of
the formula, which here takes none. (K1) and the formula's clause of evenness are one hypothesis stated in two places.
The structure is a hypothesis of the statement: nothing here says that a function's explicit formula holds at tests that are not
even. Nothing here proves or refutes RH or GRH or locates any zero.
-/
import SIDEExplicitFormula.Schema.Converse

open Complex
open scoped ComplexOrder ComplexConjugate

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Drops

/-! ## The class with evenness removed -/

/-- classK with (K1) removed: C², compactly supported, of the form `weilTest h h`. -/
def classK_noK1 (k : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 k ∧ HasCompactSupport k ∧ ∃ h : ℝ → ℂ, ContDiff ℝ 2 h ∧ HasCompactSupport h ∧ k = Zeta23.EF.weilTest h h

/-- Every member of classK is a member of the class with (K1) removed. -/
theorem classK_sub_noK1 {k : ℝ → ℂ} (hk : B321.classK k) : classK_noK1 k := by
  obtain ⟨-, hc, hs, h, hh, hhs, rfl⟩ := hk
  exact ⟨hc, hs, h, hh, hhs, rfl⟩

/-! ## The configuration with the formula at every test -/

/-- A zero configuration with an arithmetic side, the explicit formula at every C², compactly supported test, the count and the
target. -/
structure WeilConfigAllTests extends Zeta23.ZeroConfig where
  rhs : (ℝ → ℂ) → ℂ
  efAll : ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    (∑' ρ : carrier, (mult ρ : ℂ) * Zeta23.paperFT k (Zeta23.gammaOf ρ)) = rhs k
  count : ∃ A₀ : ℝ, B321.HCount ⟨carrier, mult, one_le_mult, strip, reflect_mem, mult_reflect, finite_window⟩ A₀
  target : Prop
  target_iff : target ↔ ∀ ρ ∈ carrier, ρ.re = 1 / 2

/-- It gives a `WeilConfig`, keeping each field, the formula at the even tests. -/
def WeilConfigAllTests.toWeilConfig (C : WeilConfigAllTests) : WeilConfig where
  toZeroConfig := C.toZeroConfig
  rhs := C.rhs
  ef := fun k hk hs _ => C.efAll k hk hs
  count := C.count
  target := C.target
  target_iff := C.target_iff

/-! ## The row (K1): the criterion holds without it -/

/-- **THE ROW (K1), HOLDS WITHOUT IT OVER `WeilConfigAllTests`, COMPILED.** Positivity over the class with evenness removed is the
strip form. -/
theorem drop_K1_holds_allTests (C : WeilConfigAllTests) :
    (∀ k : ℝ → ℂ, classK_noK1 k → 0 ≤ C.rhs k) ↔ ∀ ρ ∈ C.carrier, ρ.re = 1 / 2 := by
  constructor
  · intro hpos
    exact h2_sign_cfg_imp_online C.toWeilConfig (fun k hk => hpos k (classK_sub_noK1 hk))
  · intro hstrip k hk
    obtain ⟨hc, hs, h, hh, hhs, rfl⟩ := hk
    rw [← C.efAll _ hc hs]
    refine tsum_nonneg fun ρ => ?_
    have hre : (ρ : ℂ).re = 1 / 2 := hstrip (ρ : ℂ) ρ.2
    have him : (Zeta23.gammaOf (ρ : ℂ)).im = 0 := by
      unfold Zeta23.gammaOf
      rw [Complex.div_I, Complex.neg_im, Complex.mul_I_im, Complex.sub_re, hre]
      rw [Complex.div_ofNat_re, Complex.one_re, sub_self, neg_zero]
    have hcj : conj (Zeta23.gammaOf (ρ : ℂ)) = Zeta23.gammaOf (ρ : ℂ) :=
      Complex.conj_eq_iff_im.mpr him
    have hterm : Zeta23.paperFT (Zeta23.EF.weilTest h h) (Zeta23.gammaOf (ρ : ℂ))
        = ((Complex.normSq (Zeta23.paperFT h (Zeta23.gammaOf (ρ : ℂ))) : ℝ) : ℂ) := by
      rw [Zeta23.EF.paperFT_weilTest hh.continuous hh.continuous hhs hhs, hcj,
        Complex.mul_conj (Zeta23.paperFT h (Zeta23.gammaOf (ρ : ℂ)))]
    have hm : (0 : ℂ) ≤ (C.mult (ρ : ℂ) : ℂ) := by
      exact Nat.cast_nonneg _
    have hnn : (0 : ℂ) ≤ (C.mult (ρ : ℂ) : ℂ) * Zeta23.paperFT (Zeta23.EF.weilTest h h) (Zeta23.gammaOf (ρ : ℂ)) := by
      rw [hterm]
      exact mul_nonneg hm (Complex.zero_le_real.mpr (Complex.normSq_nonneg _))
    exact hnn

/-- **CONTROL: THE COMPILED CRITERION IS RECOVERED.** Over `WeilConfigAllTests`, positivity on classK at the configuration it
gives is the strip form: `h2_sign_cfg_iff_online` (Schema/Converse.lean :260), called by name. -/
theorem allTests_classK_iff_online (C : WeilConfigAllTests) :
    (∀ k : ℝ → ℂ, B321.classK k → 0 ≤ C.rhs k) ↔ ∀ ρ ∈ C.carrier, ρ.re = 1 / 2 :=
  h2_sign_cfg_iff_online C.toWeilConfig

end Drops
end Schema
end SIDEExplicitFormula
