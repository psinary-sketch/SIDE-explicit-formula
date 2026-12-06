/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/PartAlone.lean
THIS PROGRAMME'S WORK (act b783, ruling (R393)(4)(c), row 8) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

A PART ALONE DOES NOT GIVE THE HYPOTHESIS, TYPED OVER CONFIGURATIONS. SIDE-lv-conservation's `residue_irreducible` says in its
docstring that "neither clause alone yields RH is the reading, not compiled". Typed over configurations of the widened class
`WideConfig` (Schema/Wide/Config.lean :28) the reading is a statement, with a witness.
PART A, in the schema: a configuration with a point off the line whose coefficients `Wide.liCoeff` (Schema/Wide/Converse.lean :32)
are at or above `0` for each `n ≤ 1` (N = 1). The witness is the four points `ρ`, its conjugate, `1 − ρ` and its conjugate for
`ρ = 3/4 + i` (closed under `Zeta23.reflect ρ = 1 − ρ̄`), multiplicity one. For `n ≤ 1` every configuration whose points have
real part at or above `0` qualifies: `liTerm 0 = 0` and `Re (liTerm 1 ρ) = Re ρ⁻¹ = Re ρ / ‖ρ‖²`.
PART B, at the control: the coefficients `rQ` of the control's lattice sum (Schema/EpsteinZQ.lean :59) are natural numbers, and
`zqZeroConfig` has a point off the line (`zq_offline_zero`, Schema/ZQ/OffZero/SP4.lean :32); the statement is the conjunction.
At the control itself the positivity of the early Li coefficients is numerical and is not stated here. Nothing here proves RH.
-/
import SIDEExplicitFormula.Schema.Wide.Converse
import SIDEExplicitFormula.Schema.ZQ.OffZero.SP4

open Complex

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace PartAlone

/-! ## Part A -- in the schema -/

/-- **Nonnegative at `n ≤ 1`:** for a configuration whose points have real part at or above `0`, `Wide.liCoeff Z n ≥ 0` for
`n = 0` (each term `liTerm 0 ρ = 0`) and `n = 1` (each term `Re ρ⁻¹ = Re ρ / ‖ρ‖² ≥ 0`). -/
theorem liCoeff_nonneg_of_re_nonneg (Z : WideConfig) (hre : ∀ ρ ∈ Z.carrier, 0 ≤ ρ.re) {n : ℕ} (hn : n ≤ 1) :
    0 ≤ Wide.liCoeff Z n := by
  unfold Wide.liCoeff
  refine mul_nonneg (by norm_num) (tsum_nonneg fun ρ => mul_nonneg (Nat.cast_nonneg _) ?_)
  rw [LiWeil.pairTerm_re]
  have h0 : 0 ≤ (ρ : ℂ).re := hre ρ ρ.2
  interval_cases n
  · simp [LiWeil.liTerm]
  · have e : LiWeil.liTerm 1 (ρ : ℂ) = (ρ : ℂ)⁻¹ := by simp [LiWeil.liTerm]
    rw [e, Complex.inv_re]
    exact mul_nonneg (by norm_num) (div_nonneg h0 (Complex.normSq_nonneg _))

/-- The four points `ρ = 3/4 + i`, `ρ̄`, `1 − ρ̄ = 1/4 + i` and `1 − ρ = 1/4 − i`. -/
def fourSet : Set ℂ := {⟨3 / 4, 1⟩, ⟨3 / 4, -1⟩, ⟨1 / 4, 1⟩, ⟨1 / 4, -1⟩}

theorem mem_fourSet {ρ : ℂ} :
    ρ ∈ fourSet ↔ ρ = ⟨3 / 4, 1⟩ ∨ ρ = ⟨3 / 4, -1⟩ ∨ ρ = ⟨1 / 4, 1⟩ ∨ ρ = ⟨1 / 4, -1⟩ :=
  Iff.rfl

/-- **The witness configuration:** the four points, multiplicity one. -/
def fourConfig : WideConfig where
  carrier := fourSet
  mult := fun _ => 1
  one_le_mult := fun _ _ => le_refl 1
  strip := by
    intro ρ hρ
    rcases mem_fourSet.mp hρ with rfl | rfl | rfl | rfl <;> norm_num
  reflect_mem := by
    intro ρ hρ
    rcases mem_fourSet.mp hρ with rfl | rfl | rfl | rfl
    · exact mem_fourSet.mpr (Or.inr (Or.inr (Or.inl
        (Complex.ext (by norm_num [Zeta23.reflect]) (by norm_num [Zeta23.reflect])))))
    · exact mem_fourSet.mpr (Or.inr (Or.inr (Or.inr
        (Complex.ext (by norm_num [Zeta23.reflect]) (by norm_num [Zeta23.reflect])))))
    · exact mem_fourSet.mpr (Or.inl
        (Complex.ext (by norm_num [Zeta23.reflect]) (by norm_num [Zeta23.reflect])))
    · exact mem_fourSet.mpr (Or.inr (Or.inl
        (Complex.ext (by norm_num [Zeta23.reflect]) (by norm_num [Zeta23.reflect]))))
  mult_reflect := fun _ _ => rfl
  finite_window := fun _ _ =>
    (Set.finite_insert.mpr (Set.finite_insert.mpr (Set.finite_insert.mpr (Set.finite_singleton _)))).subset
      Set.inter_subset_left

/-- Every point of the witness has real part `3/4` or `1/4`, so at or above `0`. -/
theorem fourConfig_re_nonneg : ∀ ρ ∈ fourConfig.carrier, 0 ≤ ρ.re := by
  intro ρ hρ
  rcases mem_fourSet.mp hρ with rfl | rfl | rfl | rfl <;> norm_num

/-- **PART A.** A configuration of the widened class with a point off the line whose Li coefficients are at or above `0` for
each `n ≤ 1`: positivity of the coefficients up to `N = 1` does not put the points on the line. -/
theorem partA_offline_liCoeff_nonneg_upTo_one :
    ∃ Z : WideConfig, (∃ ρ ∈ Z.carrier, ρ.re ≠ 1 / 2) ∧ ∀ n : ℕ, n ≤ 1 → 0 ≤ Wide.liCoeff Z n :=
  ⟨fourConfig, ⟨⟨3 / 4, 1⟩, mem_fourSet.mpr (Or.inl rfl), by norm_num⟩,
    fun _ hn => liCoeff_nonneg_of_re_nonneg fourConfig fourConfig_re_nonneg hn⟩

/-! ## Part B -- at the control -/

/-- **PART B.** The control's lattice-sum coefficients `rQ k` are natural numbers, and its zero configuration
`zqZeroConfig` has a point off the line (`zq_offline_zero`): natural-number coefficients do not put the zeros on the line. -/
theorem partB_control_natCoeff_offline :
    (∀ k : ℕ, ∃ m : ℕ, (SIDEExplicitFormula.Schema.rQ k : ℝ) = (m : ℝ)) ∧
      ∃ ρ ∈ SIDEExplicitFormula.Schema.ZQ.zqZeroConfig.carrier, ρ.re ≠ 1 / 2 :=
  ⟨fun k => ⟨SIDEExplicitFormula.Schema.rQ k, rfl⟩, SIDEExplicitFormula.Schema.ZQ.OffZero.zq_offline_zero⟩

end PartAlone
end Schema
end SIDEExplicitFormula
