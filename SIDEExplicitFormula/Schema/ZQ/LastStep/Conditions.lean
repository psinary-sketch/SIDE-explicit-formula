/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/LastStep/Conditions.lean
THIS PROGRAMME'S WORK (act b874, ruling (R484)(4)(a), [T](1) and the controls [T](7)(i), (ii)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE SEVEN CONDITIONS, THE WINDOW BOUND AND THE ARCHIVE'S LAST STEP, STATED. The three definitions restate, in this kernel's words, three
statements of the Alpöge archive as its public mirror holds them at the commit 3c2640f (the mirror of the release of 20 November 2026 that
the paper pins): the structure `PoleData`, the definition `WindowHypU` and the theorem `landau_window`, each in the file
LandauZeroFreeCriterion.lean or LandauTheorems/landauWindow.lean of the archive's folder of Dedekind L-functions (relay
data/b874_archive_statements.txt). They are the source of the form and no more: nothing of the archive is imported, opened or copied as a
proof, and each field follows the archive's text at the pin. `LastStepConditions` holds the seven conditions on a function `g`, its
transform `Φ` and a set `Z` of poles; `WindowBound` is the window bound at an exponent `θ` and a width `δ`; `ArchiveLastStep` is the
statement of the archive's last step with its hypotheses in their order, AS A PROPOSITION AND NOT A THEOREM OF THIS KERNEL: this kernel
neither proves it nor assumes it, and it is named so that one statement of this act can take it as its premise by name. Beside them two
controls: the conditions are met by something (`lastStepConditions_zero`), so that no field contradicts another; and the bound is a bound
from above (`windowBound_mono`). WHICH OF THE SEVEN IT REACHES: none at any function but the zero control; it states them. Nothing here
says the archive's argument has an error, says that the last step holds or that it fails, locates a zero of ζ or of an L-function, or
proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Filter Topology

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace LastStep

/-- **THE SEVEN CONDITIONS** on a function `g`, its transform `Φ` and a set `Z` (the archive's `PoleData` at the pin, restated). -/
structure LastStepConditions (g : ℝ → ℝ) (Φ : ℂ → ℂ) (Z : Set ℂ) : Prop where
  meas : Measurable g
  growth : ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |g u| ≤ C * Real.exp (2 * u)
  laplace : ∀ s : ℂ, 2 < s.re → Φ s = ∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-s * u)
  pos : ∀ ρ ∈ Z, 0 < ρ.re
  diff : DifferentiableOn ℂ Φ ({s : ℂ | 0 < s.re} \ Z)
  iso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z
  pole : ∀ ρ ∈ Z, ∃ c : ℂ, c ≠ 0 ∧ (ρ.im = 0 → 0 < c.re ∧ c.im = 0) ∧
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ, Φ s = c / (s - ρ) + h s

/-- **THE WINDOW BOUND** at the exponent `θ` and the width `δ` (the archive's `WindowHypU` at the pin, restated). -/
def WindowBound (g : ℝ → ℝ) (θ δ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ U₀ : ℝ, ∃ U : ℝ, U₀ ≤ U ∧ ∃ R : ℝ → ℝ,
    IntegrableOn (fun u => R u * Real.exp (-θ * u)) (Set.Icc U ((1 + δ) * U)) ∧
    (∀ u ∈ Set.Icc U ((1 + δ) * U), 0 ≤ R u ∧ g u ≤ R u) ∧
    ∫ u in Set.Icc U ((1 + δ) * U), R u * Real.exp (-θ * u) ≤ Real.exp (η * U)

/-- **THE ARCHIVE'S LAST STEP, AS A PROPOSITION**: the statement of the archive's `landau_window` at the pin, its hypotheses in their
order. Neither proved nor assumed in this kernel. -/
def ArchiveLastStep : Prop :=
  ∀ (g : ℝ → ℝ) (Φ : ℂ → ℂ) (Z : Set ℂ) (θ δ : ℝ), LastStepConditions g Φ Z → 0 < θ → θ < 1 → 0 < δ →
    WindowBound g θ δ → ∀ ρ ∈ Z, ρ.re ≤ θ

/-- **A CONTROL, [T](7)(i)**: the seven conditions are met by the zero function, the zero transform and the empty set. -/
theorem lastStepConditions_zero : LastStepConditions (fun _ => 0) (fun _ => 0) ∅ where
  meas := measurable_const
  growth := ⟨0, fun u _ => by simp⟩
  laplace := fun s _ => by simp
  pos := fun ρ h => absurd h (Set.notMem_empty ρ)
  diff := differentiableOn_const 0
  iso := fun _ _ => Eventually.of_forall (fun w => Set.notMem_empty w)
  pole := fun ρ h => absurd h (Set.notMem_empty ρ)

/-- **A CONTROL, [T](7)(ii)**: the window bound is a bound from above. -/
theorem windowBound_mono {g₁ g₂ : ℝ → ℝ} {θ δ : ℝ} (hle : ∀ u, g₁ u ≤ g₂ u) (h : WindowBound g₂ θ δ) : WindowBound g₁ θ δ := by
  intro η hη U₀
  obtain ⟨U, hU, R, hi, hR, hI⟩ := h η hη U₀
  exact ⟨U, hU, R, hi, fun u hu => ⟨(hR u hu).1, (hle u).trans (hR u hu).2⟩, hI⟩

end LastStep
end ZQ
end Schema
end SIDEExplicitFormula
