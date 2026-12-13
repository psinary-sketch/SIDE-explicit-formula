/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamControl.lean
THIS PROGRAMME'S WORK (act b797, ruling (R407)(4)(e), the control on the build T1-a of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

A CONTROL, AND NO TEST OF ANYTHING NEW ([T](5)). At the form `control` of Family.lean, `(1, 1, 6)`, the family's function `famZqFn` of
FamCont.lean agrees for `Re s > 1` with the control's own function `ZQ.zqFn` of Continuation.lean :122 (`famZqFn_control`), and so does
every function with `FamContinuation control` (`famContinuation_control_agrees`): both are the one series `famZ control = ZQ` there
(Family.lean `famZ_control`). It is known before it is compiled; it says the new files and the old speak of the same object. Nothing here
locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here stand at the form (1, 1, 6) through Tier 1's supply
famShape_of_a_one_b_one (FamShape.lean), handed the two proofs by rfl where the pair was handed them.
-/
import SIDEExplicitFormula.Schema.ZQ.FamCont

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **THE CONTROL** ([T](5)): at `(1, 1, 6)` the family's function is the control's `zqFn` on `Re s > 1`. -/
theorem famZqFn_control (s : ℂ) (hs : 1 < s.re) : famZqFn control (famShape_of_a_one_b_one rfl rfl) s = ZQ.zqFn s := by
  rw [famZqFn_agrees (Q := control) (famShape_of_a_one_b_one rfl rfl) s hs, famZ_control, ZQ.zqFn_agrees s hs]

/-- **THE CONTROL, for any function the target gives** ([T](5)): a function with `FamContinuation control` is the control's `zqFn` on
`Re s > 1`. -/
theorem famContinuation_control_agrees {zq : ℂ → ℂ} (h : FamContinuation control zq) (s : ℂ) (hs : 1 < s.re) :
    zq s = ZQ.zqFn s := by
  rw [h.agrees s hs, famZ_control, ZQ.zqFn_agrees s hs]

end ZQFamily
end Schema
end SIDEExplicitFormula
