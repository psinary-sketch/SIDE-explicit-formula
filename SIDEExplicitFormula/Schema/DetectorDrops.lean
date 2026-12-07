/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/DetectorDrops.lean
THIS PROGRAMME'S WORK (act b785, ruling (R395)(4)(c)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

EACH HYPOTHESIS OF THE CRITERION OVER CONFIGURATIONS DROPPED IN TURN. The criterion is `h2_sign_cfg_iff_online`
(Schema/Converse.lean :260): for a `WeilConfig` C, Weil positivity on classK is the strip form. Its two halves are
`online_imp_h2_sign_cfg` (Schema/Config.lean :52) and `h2_sign_cfg_imp_online` (Schema/Converse.lean :238; the detector's form
`not_h2_sign_cfg_of_offline`, Schema/Detector.lean :120). The hypotheses: of the zero configuration (Zeta23/Defs.lean :136)
one_le_mult, strip, reflect_mem, mult_reflect, finite_window; of `WeilConfig` (Schema/Config.lean :24) ef, count, target_iff; of
the test class `B321.classK` (H2Sign.lean :24) its four conjuncts, (K1) evenness, (K2) `ContDiff ℝ 2`, (K3) compact support,
(K4) `k = weilTest h h` for a C², compactly supported `h`.

THE ROWS COMPILED HERE:
  ef -- WITNESS COMPILED (`drop_ef_witness`): the toy configuration's zero configuration, count and target with the arithmetic
    side `−1`; every other field holds, ef fails, the strip form holds and positivity on classK fails (at the test `0`).
  target_iff -- HOLDS WITHOUT IT, COMPILED (`drop_target_iff_holds`): the equivalence over a structure with no target.
  (K2) -- HOLDS WITHOUT IT, COMPILED (`drop_K2_holds`): (K4) gives (K2) by `weilTest_contDiff`, so the class is unchanged.
  (K3) -- HOLDS WITHOUT IT, COMPILED (`drop_K3_holds`): (K4) gives (K3) by `weilTest_hasCompactSupport`.
The other rows are entered by the act's bank with the step each stops at; none is stated here.
Nothing here proves or refutes RH or GRH or locates any zero.
-/
import SIDEExplicitFormula.Schema.Converse
import SIDEExplicitFormula.SaltCheckSimplicity

open Complex
open scoped ComplexOrder

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace DetectorDrops

/-! ## The test `0` is in classK -/

/-- The zero function is in classK: even, C², compactly supported, and `weilTest 0 0`. -/
theorem classK_zero : B321.classK (0 : ℝ → ℂ) := by
  refine ⟨fun _ => rfl, contDiff_zero_fun, HasCompactSupport.zero, 0, contDiff_zero_fun, HasCompactSupport.zero, ?_⟩
  unfold Zeta23.EF.weilTest
  rw [MeasureTheory.zero_convolution]

/-! ## The row ef: a witness -/

/-- A `WeilConfig` with the field `ef` removed: the zero configuration, an arithmetic side, the count and the target. -/
structure WeilConfigNoEF extends Zeta23.ZeroConfig where
  rhs : (ℝ → ℂ) → ℂ
  count : ∃ A₀ : ℝ, B321.HCount ⟨carrier, mult, one_le_mult, strip, reflect_mem, mult_reflect, finite_window⟩ A₀
  target : Prop
  target_iff : target ↔ ∀ ρ ∈ carrier, ρ.re = 1 / 2

/-- The toy configuration (SaltCheckSimplicity.lean :84) with its arithmetic side replaced by the constant `−1`. -/
def efFails : WeilConfigNoEF where
  toZeroConfig := (Simplicity.SaltCheck.toyCfg 1 le_rfl).toZeroConfig
  rhs := fun _ => -1
  count := (Simplicity.SaltCheck.toyCfg 1 le_rfl).count
  target := (Simplicity.SaltCheck.toyCfg 1 le_rfl).target
  target_iff := (Simplicity.SaltCheck.toyCfg 1 le_rfl).target_iff

/-- **THE ROW ef, WITNESS COMPILED.** At `efFails` every field but ef holds (it is a `WeilConfigNoEF`), ef fails, every point is
on the line, and Weil positivity on classK fails: the equivalence fails in the direction strip form ⟹ positivity. -/
theorem drop_ef_witness :
    (∀ ρ ∈ efFails.carrier, ρ.re = 1 / 2) ∧
      ¬ (∀ k : ℝ → ℂ, B321.classK k → 0 ≤ efFails.rhs k) ∧
      ¬ (∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k → (∀ x : ℝ, k (-x) = k x) →
          (∑' ρ : efFails.carrier, (efFails.mult ρ : ℂ) * Zeta23.paperFT k (Zeta23.gammaOf ρ)) = efFails.rhs k) := by
  refine ⟨Simplicity.SaltCheck.toy_online 1 le_rfl, ?_, ?_⟩
  · intro h
    have h1 := (Complex.nonneg_iff.mp (h 0 classK_zero)).1
    change (0 : ℝ) ≤ (-1 : ℂ).re at h1
    norm_num at h1
  · intro h
    have h0 := h 0 contDiff_zero_fun HasCompactSupport.zero (fun _ => rfl)
    have hl : (∑' ρ : efFails.carrier, (efFails.mult ρ : ℂ) * Zeta23.paperFT (0 : ℝ → ℂ) (Zeta23.gammaOf ρ)) = 0 := by
      simp [Zeta23.paperFT]
    rw [hl] at h0
    change (0 : ℂ) = -1 at h0
    norm_num at h0

/-! ## The row target_iff: the equivalence holds without it -/

/-- A `WeilConfig` with the fields `target` and `target_iff` removed. -/
structure WeilConfigNoTarget extends Zeta23.ZeroConfig where
  rhs : (ℝ → ℂ) → ℂ
  ef : ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k → (∀ x : ℝ, k (-x) = k x) →
    (∑' ρ : carrier, (mult ρ : ℂ) * Zeta23.paperFT k (Zeta23.gammaOf ρ)) = rhs k
  count : ∃ A₀ : ℝ, B321.HCount ⟨carrier, mult, one_le_mult, strip, reflect_mem, mult_reflect, finite_window⟩ A₀

/-- It completes to a `WeilConfig` with the strip form as its target. -/
def WeilConfigNoTarget.toWeilConfig (C : WeilConfigNoTarget) : WeilConfig where
  toZeroConfig := C.toZeroConfig
  rhs := C.rhs
  ef := C.ef
  count := C.count
  target := ∀ ρ ∈ C.carrier, ρ.re = 1 / 2
  target_iff := Iff.rfl

/-- **THE ROW target_iff, HOLDS WITHOUT IT, COMPILED.** Over a structure with no target, Weil positivity on classK is the strip
form. -/
theorem drop_target_iff_holds (C : WeilConfigNoTarget) :
    (∀ k : ℝ → ℂ, B321.classK k → 0 ≤ C.rhs k) ↔ ∀ ρ ∈ C.carrier, ρ.re = 1 / 2 :=
  h2_sign_cfg_iff_online C.toWeilConfig

/-! ## The rows (K2) and (K3): the class is unchanged -/

/-- classK with (K2) removed. -/
def classK_noK2 (k : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, k (-x) = k x) ∧ HasCompactSupport k ∧
    ∃ h : ℝ → ℂ, ContDiff ℝ 2 h ∧ HasCompactSupport h ∧ k = Zeta23.EF.weilTest h h

/-- classK with (K3) removed. -/
def classK_noK3 (k : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, k (-x) = k x) ∧ ContDiff ℝ 2 k ∧
    ∃ h : ℝ → ℂ, ContDiff ℝ 2 h ∧ HasCompactSupport h ∧ k = Zeta23.EF.weilTest h h

/-- (K4) gives (K2): the class with (K2) removed is classK. -/
theorem classK_noK2_iff (k : ℝ → ℂ) : classK_noK2 k ↔ B321.classK k := by
  constructor
  · rintro ⟨he, hs, h, hh, hhs, rfl⟩
    exact ⟨he, Zeta23.EF.weilTest_contDiff hh hh.continuous hhs, hs, h, hh, hhs, rfl⟩
  · rintro ⟨he, -, hs, h, hh, hhs, rfl⟩
    exact ⟨he, hs, h, hh, hhs, rfl⟩

/-- (K4) gives (K3): the class with (K3) removed is classK. -/
theorem classK_noK3_iff (k : ℝ → ℂ) : classK_noK3 k ↔ B321.classK k := by
  constructor
  · rintro ⟨he, hc, h, hh, hhs, rfl⟩
    exact ⟨he, hc, Zeta23.EF.weilTest_hasCompactSupport hhs hhs, h, hh, hhs, rfl⟩
  · rintro ⟨he, hc, -, h, hh, hhs, rfl⟩
    exact ⟨he, hc, h, hh, hhs, rfl⟩

/-- **THE ROW (K2), HOLDS WITHOUT IT, COMPILED.** -/
theorem drop_K2_holds (C : WeilConfig) :
    (∀ k : ℝ → ℂ, classK_noK2 k → 0 ≤ C.rhs k) ↔ online C := by
  constructor
  · intro h
    exact h2_sign_cfg_imp_online C (fun k hk => h k ((classK_noK2_iff k).mpr hk))
  · intro h k hk
    exact online_imp_h2_sign_cfg C h k ((classK_noK2_iff k).mp hk)

/-- **THE ROW (K3), HOLDS WITHOUT IT, COMPILED.** -/
theorem drop_K3_holds (C : WeilConfig) :
    (∀ k : ℝ → ℂ, classK_noK3 k → 0 ≤ C.rhs k) ↔ online C := by
  constructor
  · intro h
    exact h2_sign_cfg_imp_online C (fun k hk => h k ((classK_noK3_iff k).mpr hk))
  · intro h k hk
    exact online_imp_h2_sign_cfg C h k ((classK_noK3_iff k).mp hk)

end DetectorDrops
end Schema
end SIDEExplicitFormula
