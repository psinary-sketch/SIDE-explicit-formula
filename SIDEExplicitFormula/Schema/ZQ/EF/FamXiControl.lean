/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamXiControl.lean
THIS PROGRAMME'S WORK (act b801, ruling (R411)(4)(e), the control on the build T1-d of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

A CONTROL, AND NO TEST OF ANYTHING NEW ([T](8)). At the form `control` of Family.lean, `(1, 1, 6)`: the family's completed function
`famXi` is the control's `lamQ` of Xi.lean at every `s` that is not `0`, not `1` and not a pole of the gamma function
(`famXi_control_eq`), the two products being one product by `famBase_control` (Family.lean) and `famZqFn_control_eq`
(FamZerosControl.lean); and `3/2 = 3/2 + 0` is an edge there (FamEdgeControl.lean `famEdge_control`), so that the rectangle of [T](5) at
`n = 0` is the control's rectangle between `−1/2` and `3/2` (`famXi_control`). It is known before it is compiled; it says the family's
completed function at the control's own abscissa is the control's. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here stand at the form (1, 1, 6) through Tier 1's supply
famShape_of_a_one_b_one (FamShape.lean), handed the two proofs by rfl where the pair was handed them.
-/
import SIDEExplicitFormula.Schema.ZQ.EF.FamXi
import SIDEExplicitFormula.Schema.ZQ.FamZerosControl

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **THE CONTROL** ([T](8)): at `(1, 1, 6)` the family's completed function is the control's `lamQ` off `0`, `1` and the poles of `Γ`. -/
theorem famXi_control_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hG : Complex.Gamma s ≠ 0) :
    famXi control (famShape_of_a_one_b_one rfl rfl) s = ZQ.EF.lamQ s := by
  rw [famXi_eq_mul (famShape_of_a_one_b_one rfl rfl) h0 hG, ZQ.EF.lamQ_eq_mul h0 hG, famBase_control, famZqFn_control_eq s h1]

/-- **THE CONTROL** ([T](8)): the completed functions agree, `3/2 + 0` is an edge of the control, and the rectangle's left side at
`n = 0` is the control's `−1/2`. -/
theorem famXi_control :
    (∀ s : ℂ, s ≠ 0 → s ≠ 1 → Complex.Gamma s ≠ 0 → famXi control (famShape_of_a_one_b_one rfl rfl) s = ZQ.EF.lamQ s) ∧
      FamEdge control (3 / 2 + ((0 : ℕ) : ℝ)) ∧ (1 : ℝ) - (3 / 2 + ((0 : ℕ) : ℝ)) = -1 / 2 := by
  refine ⟨fun s h0 h1 hG => famXi_control_eq h0 h1 hG, ?_, by norm_num⟩
  rw [Nat.cast_zero, add_zero]
  exact famEdge_control

end ZQFamily
end Schema
end SIDEExplicitFormula
