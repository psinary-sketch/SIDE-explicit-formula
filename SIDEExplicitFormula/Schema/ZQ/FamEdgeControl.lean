/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamEdgeControl.lean
THIS PROGRAMME'S WORK (act b798, ruling (R408)(4)(d), the control on the build T1-b of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

A CONTROL, AND NO TEST OF ANYTHING NEW ([T](5)). At the form `control` of Family.lean, `(1, 1, 6)`, the abscissa `3/2` is an edge in the
sense of FamBound.lean (`famEdge_control`): the tail at `3/2` is the control's series at `3/2` less `r(1) = 2` (`famTail_eq`, Family.lean
`famR_control_fun`, LogDeriv.lean `rQ_one`), and that series is less than `4` (Bound.lean :370 `zq_three_halves_tsum_lt`). So the
family's half-plane at the control's own abscissa is the control's (`famZqFn_ne_zero_control`, beside LogDeriv.lean :341). It is known
before it is compiled; it says the family's statements at `3/2` are the control's statements, and it is named a control wherever it is
cited. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here stand at the form (1, 1, 6) through Tier 1's supply
famShape_of_a_one_b_one (FamShape.lean), handed the two proofs by rfl where the pair was handed them.
SINCE ACT b808 ((R418)(4)(a), [T](6)(ii)): the leading value of the control is 1 (`famLead_control`, by `r(1) = 2`), so the tail of
FamBound.lean, now `m^σ·∑ r(k)/k^σ − r(m)`, reads at `3/2` as at v0.59 with `1^{3/2} = 1`; the statements stand as they were.
-/
import SIDEExplicitFormula.Schema.ZQ.FamBound
import SIDEExplicitFormula.Schema.ZQ.LogDeriv

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **A CONTROL** (b808 [T](6)(ii)): at `(1, 1, 6)` the leading value is 1, `r(1) = 2`. -/
theorem famLead_control : famLead control = 1 := by
  apply famLead_eq_one
  rw [famR_control_fun, ZQ.rQ_one]
  norm_num

/-- **THE CONTROL** ([T](5)): at `(1, 1, 6)` the abscissa `3/2` is an edge. -/
theorem famEdge_control : FamEdge control (3 / 2) := by
  refine ⟨by norm_num, ?_⟩
  rw [famTail_eq (Q := control) (famShape_of_a_one_b_one rfl rfl) (by norm_num), famLead_control, famR_control_fun, ZQ.rQ_one]
  have h := ZQ.zq_three_halves_tsum_lt
  simp only [Nat.cast_one, Real.one_rpow, one_mul]
  push_cast
  linarith

/-- **THE CONTROL, the half-plane** ([T](5)): at `(1, 1, 6)` the family's function has no zero on `Re s ≥ 3/2`. -/
theorem famZqFn_ne_zero_control (s : ℂ) (hs : 3 / 2 ≤ s.re) : famZqFn control (famShape_of_a_one_b_one rfl rfl) s ≠ 0 :=
  famZqFn_ne_zero_of_edge_le (famShape_of_a_one_b_one rfl rfl) famEdge_control s hs

end ZQFamily
end Schema
end SIDEExplicitFormula
