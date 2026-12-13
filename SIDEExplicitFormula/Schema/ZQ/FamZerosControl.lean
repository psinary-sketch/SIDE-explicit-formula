/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamZerosControl.lean
THIS PROGRAMME'S WORK (act b799, ruling (R409)(4)(c), the control on the build T1-c of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

A CONTROL, AND NO TEST OF ANYTHING NEW ([T](5)). At the form `control` of Family.lean, `(1, 1, 6)`: the family's function `famZqFn` is
the control's own function `ZQ.zqFn` at every `s ≠ 1` (`famZqFn_control_eq`), from their agreement on `Re s > 1` (FamControl.lean
`famZqFn_control`) by the identity theorem on the connected set `ℂ ∖ {1}`; so the two zero sets are one set
(`famZeros_control_carrier`), each zero has the same order in both (`famZeroConfig_control_mult`), and the configuration of FamZeros.lean
at the edge `3/2` that FamEdgeControl.lean `famEdge_control` allows has the carrier of Zeros.lean's `zqZeroConfig` and the control's strip
`−1/2 < Re ρ < 3/2` (`famZeroConfig_control`). It is known before it is compiled; it says the family's zeros at the control's own abscissa
are the control's zeros. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here stand at the form (1, 1, 6) through Tier 1's supply
famShape_of_a_one_b_one (FamShape.lean), handed the two proofs by rfl where the pair was handed them.
-/
import SIDEExplicitFormula.Schema.ZQ.FamZeros
import SIDEExplicitFormula.Schema.ZQ.FamEdgeControl
import SIDEExplicitFormula.Schema.ZQ.FamControl

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **THE CONTROL** ([T](5)): at `(1, 1, 6)` the family's function is the control's `zqFn` at every `s ≠ 1`. -/
theorem famZqFn_control_eq (s : ℂ) (hs : s ≠ 1) : famZqFn control (famShape_of_a_one_b_one rfl rfl) s = ZQ.zqFn s := by
  have hagree : famZqFn control (famShape_of_a_one_b_one rfl rfl) =ᶠ[nhds (2 : ℂ)] ZQ.zqFn := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact famZqFn_control z hz
  have heq := (famZq_analyticOnNhd (Q := control) (famShape_of_a_one_b_one rfl rfl)).eqOn_of_preconnected_of_eventuallyEq ZQ.zq_analyticOnNhd
    ZQ.compl_one_preconnected ZQ.two_mem_compl hagree
  exact heq (by simpa using hs)

/-- **THE CONTROL** ([T](5)): at `(1, 1, 6)` the family's zero set is the control's. -/
theorem famZeros_control_carrier : LambdaQZeros (famZqFn control (famShape_of_a_one_b_one rfl rfl)) = LambdaQZeros ZQ.zqFn := by
  ext ρ
  constructor
  · intro h
    obtain ⟨h0, h1, h2, h3⟩ := famRho_mem (Q := control) (famShape_of_a_one_b_one rfl rfl) h
    show ρ ≠ 0 ∧ ρ ≠ 1 ∧ (∀ n : ℕ, ρ ≠ -((n : ℂ) + 1)) ∧ ZQ.zqFn ρ = 0
    exact ⟨h0, h1, h2, by rw [← famZqFn_control_eq ρ h1]; exact h3⟩
  · intro h
    obtain ⟨h0, h1, h2, h3⟩ := ZQ.mem_C h
    show ρ ≠ 0 ∧ ρ ≠ 1 ∧ (∀ n : ℕ, ρ ≠ -((n : ℂ) + 1)) ∧ famZqFn control (famShape_of_a_one_b_one rfl rfl) ρ = 0
    exact ⟨h0, h1, h2, by rw [famZqFn_control_eq ρ h1]; exact h3⟩

/-- **THE CONTROL** ([T](5)): at `(1, 1, 6)` each point off `1` has the same order in the family's function and in the control's. -/
theorem famZeroConfig_control_mult (ρ : ℂ) (h : ρ ≠ 1) :
    (famZeroConfig control (famShape_of_a_one_b_one rfl rfl) famEdge_control).mult ρ = ZQ.zqZeroConfig.mult ρ := by
  have e : famZqFn control (famShape_of_a_one_b_one rfl rfl) =ᶠ[nhds ρ] ZQ.zqFn := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    exact famZqFn_control_eq z hz
  show (analyticOrderAt (famZqFn control (famShape_of_a_one_b_one rfl rfl)) ρ).toNat = (analyticOrderAt ZQ.zqFn ρ).toNat
  rw [analyticOrderAt_congr e]

/-- **THE CONTROL** ([T](5)): the configuration of FamZeros.lean at the control and its edge `3/2` has the carrier of `zqZeroConfig`,
the same order at each point of it, and the control's strip `−1/2 < Re ρ < 3/2`. -/
theorem famZeroConfig_control :
    (famZeroConfig control (famShape_of_a_one_b_one rfl rfl) famEdge_control).carrier = ZQ.zqZeroConfig.carrier ∧
    (∀ ρ ∈ ZQ.zqZeroConfig.carrier, (famZeroConfig control (famShape_of_a_one_b_one rfl rfl) famEdge_control).mult ρ = ZQ.zqZeroConfig.mult ρ) ∧
    (famZeroConfig control (famShape_of_a_one_b_one rfl rfl) famEdge_control).edge = 3 / 2 ∧
    1 - (famZeroConfig control (famShape_of_a_one_b_one rfl rfl) famEdge_control).edge = -1 / 2 := by
  refine ⟨famZeros_control_carrier, fun ρ hρ => famZeroConfig_control_mult ρ (ZQ.mem_C hρ).2.1, rfl, ?_⟩
  show (1 : ℝ) - 3 / 2 = -1 / 2
  norm_num

end ZQFamily
end Schema
end SIDEExplicitFormula
