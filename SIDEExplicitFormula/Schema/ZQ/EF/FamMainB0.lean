/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamMainB0.lean
THIS PROGRAMME'S WORK (act b805, ruling (R415)(4)(c), [T](3), [T](4) and [T](5), the build's act T2 of the order W-ORD-ZQ-FAMILY) -- NOT
VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

TIER 2: THE FORMS `x² + cy²`, `c ≥ 1`. In named steps:
* [T](3) `famShape_of_a_one_b_zero`: for every form `Q` of Family.lean with `a = 1` and `b = 0` the bundle `FamShape Q` (FamShape.lean :28)
  holds, the eight fields of FamLatticeB0.lean and the inversion of FamThetaB0.lean, written as Tier 1's supply at FamShape.lean :51.
* [T](4) THE ACT'S ONE TARGET STATEMENT, `familyBody_of_a_one_b_zero`: `(Q : BinForm) → Q.a = 1 → Q.b = 0 → FamilyBody Q`, by
  `familyBody_of_shape` (EF/FamMain.lean :234) at that supply, as `familyBody_of_a_one_b_one` (EF/FamMain.lean :245) is at Tier 1's.
* [T](5) A CONTROL, named a control wherever it is cited, `famThetaU_inversion_control_b0`: at the form `(1, 0, 1)`, `x² + y²`
  (`formOneZeroOne`), `D = 4` and the inversion reads `√u·θ(u) = u^(−1/2)·θ(1/u)`, read off `famThetaU_inversion_b0`. Known before it is
  compiled: `θ` is there the square of the one-variable theta function, whose inversion is classical (Jacobi); it checks that the field's
  words, written at `D = 4c − 1`, say the right thing at `D = 4c`.
No file standing at v0.57 is edited. A theorem with hypotheses on the form, proved at the forms named: it proves nothing of a form whose
leading coefficient is not 1, and `FamilyStatement` (Family.lean :152) stays a definition. Nothing here locates a zero or proves RH, GRH
or any Hypothesis for any function.
SINCE ACT b808 ((R418)(4)(a), [T](3), design (A)): the bundle's last field has left FamShape, and the supply's line for it is removed with
it; `famR_one_pos_b0` (FamLatticeB0.lean) stands, and the supply keeps its name and its words.
-/
import SIDEExplicitFormula.Schema.ZQ.EF.FamMain
import SIDEExplicitFormula.Schema.ZQ.FamThetaB0

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **[T](3) Tier 2's supply**: for every form with `a = 1` and `b = 0` the bundle holds. -/
theorem famShape_of_a_one_b_zero {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) : FamShape Q where
  famQR_nonneg := fun p => famQR_nonneg_b0 ha hb p
  fam_one_le_qR := fun hp => fam_one_le_qR_b0 ha hb hp
  famLattice_summable := fun hc => famLattice_summable_b0 ha hb hc
  famQN_cast := fun p => famQN_cast_b0 ha hb p
  famHasSum_fiber := fun φ hφ => famHasSum_fiber_b0 ha hb φ hφ
  famR_term_summable := fun hσ => famR_term_summable_b0 ha hb hσ
  fam_summable := fun s hs => fam_summable_b0 ha hb s hs
  famThetaU_inversion := fun hu => famThetaU_inversion_b0 ha hb hu

/-- **b805 [T](4) THE ACT'S ONE TARGET STATEMENT** ((R415)(4)(c)): for every form `Q` of Family.lean with `a = 1` and `b = 0`, that is
every `x² + cy²` with `c ≥ 1`, the body of the family's statement holds, by `familyBody_of_shape` at Tier 2's supply. -/
theorem familyBody_of_a_one_b_zero : (Q : BinForm) → Q.a = 1 → Q.b = 0 → FamilyBody Q :=
  fun Q ha hb => familyBody_of_shape Q (famShape_of_a_one_b_zero ha hb)

/-- The form `(1, 0, 1)`, `x² + y²`, discriminant `−4`: the form of the control of [T](5). -/
def formOneZeroOne : BinForm := ⟨1, 0, 1, by norm_num, by norm_num⟩

/-- **[T](5) A CONTROL** on the build: at `x² + y²`, `D = 4` and the inversion of [T](2) reads `√u·θ(u) = u^(−1/2)·θ(1/u)`. -/
theorem famThetaU_inversion_control_b0 {u : ℝ} (hu : 0 < u) :
    u ^ (1 / 2 : ℝ) * famThetaU formOneZeroOne u = u ^ (-(1 / 2 : ℝ)) * famThetaU formOneZeroOne u⁻¹ := by
  have h := famThetaU_inversion_b0 (Q := formOneZeroOne) rfl rfl hu
  have hD : famD formOneZeroOne = 4 := by
    rw [famD_eq_b0 (Q := formOneZeroOne) rfl rfl]
    simp [formOneZeroOne]
  have e : (4 : ℝ) / (4 * u) = u⁻¹ := by
    rw [← div_div, div_self (by norm_num : (4 : ℝ) ≠ 0), one_div]
  rw [hD, e] at h
  rw [h, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]

end ZQFamily
end Schema
end SIDEExplicitFormula
