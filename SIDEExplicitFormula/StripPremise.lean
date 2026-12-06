/-
SIDE-explicit-formula -- SIDEExplicitFormula/StripPremise.lean
THIS PROGRAMME'S WORK (act b783, ruling (R393)(4)(a), row 12; W-ORD-PREMISE-NONTRIVIALZEROEXISTSINSTRIP) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE STRIP PREMISE, FROM zeta_box. SIDE-lv-conservation carries `NontrivialZeroExistsInStrip`
(SIDELvConservation/RegisterPentagon.lean :311 at v0.15.0 = 803b29d) as a named premise: a nontrivial zero of `riemannZeta`
with real part strictly between 0 and 1. This kernel compiles `Schema.ZetaBox.zeta_box` (Schema/ZetaBox/Box.lean :21): a zero
of `riemannZeta` with real part 1/2 and ordinate in (12, 16). In the form of ResidueDischarge.lean, lv's two definitions are
RESTATED here with their bodies unchanged, and not imported (no kernel requires the other):
(S1) `is_xi_zero` (RegisterPentagon.lean :118);
(S2) `NontrivialZeroExistsInStrip` (RegisterPentagon.lean :311);
(S3) `is_xi_zero_half`: `is_xi_zero (1 / 2)`, at the ordinate of zeta_box's zero, which is no trivial zero and not the pole;
(S4) `nontrivialZeroExistsInStrip`: the premise, at real part 1/2.
No file of SIDE-lv-conservation is edited; the premise there stays a premise of lv's statements. Nothing here proves RH.
-/
import SIDEExplicitFormula.Schema.ZetaBox.Box

noncomputable section

namespace SIDEExplicitFormula
namespace StripPremise

open Complex

/-- **(S1)** SIDE-lv-conservation's `RegisterPentagon.is_xi_zero` (RegisterPentagon.lean :118 at 803b29d), restated with its
body unchanged: a nontrivial zero of `riemannZeta` at real part `sigma` (excludes trivial zeros and the pole at 1). -/
def is_xi_zero (sigma : Real) : Prop :=
  Exists (fun t : Real =>
    riemannZeta (⟨sigma, t⟩ : ℂ) = 0 ∧
    (Not (Exists (fun n : Nat => (⟨sigma, t⟩ : ℂ) = -2 * (↑n + 1)))) ∧
    (⟨sigma, t⟩ : ℂ) ≠ 1)

/-- **(S2)** SIDE-lv-conservation's `RegisterPentagon.NontrivialZeroExistsInStrip` (RegisterPentagon.lean :311 at 803b29d),
restated with its body unchanged: a nontrivial ζ-zero exists with real part strictly inside the critical strip. -/
def NontrivialZeroExistsInStrip : Prop :=
  ∃ σ : ℝ, is_xi_zero σ ∧ 0 < σ ∧ σ < 1

/-- **(S3)** `is_xi_zero (1 / 2)`: zeta_box's zero, at its ordinate `t ∈ (12, 16)`; `t ≠ 0` rules out each trivial zero
`-2(n + 1)` and the pole `1`, both real. -/
theorem is_xi_zero_half : is_xi_zero (1 / 2) := by
  obtain ⟨ρ, hz, hre, h12, _⟩ := Schema.ZetaBox.zeta_box
  have hρ : (⟨1 / 2, ρ.im⟩ : ℂ) = ρ := Complex.ext hre.symm rfl
  have him : (0 : ℝ) < ρ.im := by linarith
  refine ⟨ρ.im, ?_, ?_, ?_⟩
  · rw [hρ]
    exact hz
  · rintro ⟨n, hn⟩
    have h := congrArg Complex.im hn
    simp at h
    linarith
  · intro h1
    have h := congrArg Complex.im h1
    simp at h
    linarith

/-- **(S4) THE STRIP PREMISE, COMPILED.** `NontrivialZeroExistsInStrip` holds, at real part `1 / 2`, from zeta_box. -/
theorem nontrivialZeroExistsInStrip : NontrivialZeroExistsInStrip :=
  ⟨1 / 2, is_xi_zero_half, by norm_num, by norm_num⟩

end StripPremise
end SIDEExplicitFormula
