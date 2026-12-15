/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/Criterion/Halves.lean
THIS PROGRAMME'S WORK (act b813, ruling (R423)(4)(b), [T](2)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE TWO HALVES OVER THE FAMILY'S CONFIGURATION, AND THEIR EQUIVALENCE. For a configuration `Z` of the family (`FamConfig`,
Schema/ZQ/Family.lean :82) with the local count, a point off the line gives a test function in classK at which the zero side of `Z`
(`famZeroSide`, Family.lean :123) has negative real part (`fam_detector`): the schema's detector (Schema/Detector.lean :99) at the image
of `Z` under the scale map with a whole factor (Criterion/Scale.lean), the sum carried back by the dilate, as `wide_detector`
(Schema/Wide/HalfScale.lean :277) is at the factor 2. Where every point of `Z` is on the line, the zero side at every member of classK
is at least `0` in the order of `ℂ` in which `B321.h2_sign` is written (`fam_online_nonneg`), with no count and no edge as a
hypothesis: the proof of Schema/Config.lean :52 with `famZeroSide` in the place of the schema's zero side. For `Z` with the count the
two are one equivalence (`fam_config_criterion`). Nothing in this file locates a zero of any function; nothing in it proves or refutes
the Riemann Hypothesis, or its counterpart, for any function. Every statement is over an arbitrary configuration.
-/
import SIDEExplicitFormula.Schema.ZQ.Criterion.Scale

open scoped ComplexOrder ComplexConjugate

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **THE DETECTOR OVER THE FAMILY'S CONFIGURATION**: for a configuration of the family with the local count, a point `ρ₀` off the line
gives a test function in classK at which the zero side has negative real part. -/
theorem fam_detector (Z : FamConfig) {A₀ : ℝ} (hc : famHCount Z A₀) (ρ₀ : ℂ) (h₀ : ρ₀ ∈ Z.carrier)
    (hoff : ρ₀.re ≠ 1 / 2) :
    ∃ k : ℝ → ℂ, B321.classK k ∧ (famZeroSide Z k).re < 0 := by
  obtain ⟨N, hN, hE⟩ := exists_scale Z
  obtain ⟨a, j, hk, -, hneg⟩ :=
    detector (scWeil Z hN hE hc) (scMap N ρ₀) (scMap_mem (hN := hN) (hE := hE) h₀) (scMap_re_ne hN hoff)
  refine ⟨dilN N _, dilN_classK hN hk, ?_⟩
  unfold famZeroSide
  rw [← scConfig_sum Z hN hE]
  exact hneg

/-- **THE HALF THAT USES NO STRIP**: where every point of a configuration of the family is on the line, its zero side is at least `0` at
every member of classK, in the order of `ℂ`; no count and no edge is a hypothesis. -/
theorem fam_online_nonneg (Z : FamConfig) (hon : ∀ ρ ∈ Z.carrier, ρ.re = 1 / 2) :
    ∀ k : ℝ → ℂ, B321.classK k → 0 ≤ famZeroSide Z k := by
  intro k hk
  obtain ⟨-, -, -, h, hh, hhs, rfl⟩ := hk
  unfold famZeroSide
  refine tsum_nonneg fun ρ => ?_
  have hre : (ρ : ℂ).re = 1 / 2 := hon (ρ : ℂ) ρ.2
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
  have hm : (0 : ℂ) ≤ (Z.mult (ρ : ℂ) : ℂ) := by
    exact Nat.cast_nonneg _
  rw [hterm]
  exact mul_nonneg hm (Complex.zero_le_real.mpr (Complex.normSq_nonneg _))

/-- **THE EQUIVALENCE OVER A CONFIGURATION OF THE FAMILY**: for a configuration with the local count, its zero side is at least `0` at
every member of classK exactly when every point of it has real part `1/2`. -/
theorem fam_config_criterion (Z : FamConfig) {A₀ : ℝ} (hc : famHCount Z A₀) :
    (∀ k : ℝ → ℂ, B321.classK k → 0 ≤ famZeroSide Z k) ↔ ∀ ρ ∈ Z.carrier, ρ.re = 1 / 2 := by
  refine ⟨fun hpos => ?_, fam_online_nonneg Z⟩
  intro ρ₀ h₀
  by_contra hoff
  obtain ⟨k, hk, hneg⟩ := fam_detector Z hc ρ₀ h₀ hoff
  have h0 := (Complex.nonneg_iff.mp (hpos k hk)).1
  linarith

end ZQFamily
end Schema
end SIDEExplicitFormula
