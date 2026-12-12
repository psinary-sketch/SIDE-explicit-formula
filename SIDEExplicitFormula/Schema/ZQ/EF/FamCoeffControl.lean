/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamCoeffControl.lean
THIS PROGRAMME'S WORK (act b802, ruling (R412)(4)(a), [T](6), the build T1-e of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

A CONTROL ON THE BUILD, AND NAMED A CONTROL WHEREVER IT IS CITED: at the form `control` of Family.lean :55, `(1, 1, 6)`, the family's
coefficients are the control's, `famC control m = cQ m` at every `m` (`famC_control`), `famC` of FamLogDeriv.lean :27 and `cQ` of
Schema/ZQ/LogDeriv.lean :63. It is known before it is compiled: the two recursions are the same recursion, the family's dividing by the
count at 1, which is `rQ 1 = 2` at the control (`famR_control`, Family.lean :170; `rQ_one`, LogDeriv.lean :56); the proof is strong
induction on `m`. It tests nothing new. Nothing here locates a zero or proves RH or GRH for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamLogDeriv

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **[T](6) THE CONTROL ON THE BUILD**: at the control `(1, 1, 6)` the family's coefficients are the control's. -/
theorem famC_control (m : ℕ) : famC control m = ZQ.cQ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases (by omega : m ≤ 1 ∨ 2 ≤ m) with h | h
    · rw [famC_le_one control h, ZQ.cQ_le_one h]
    · have h1 : ((famR control 1 : ℕ) : ℝ) = 2 := by
        rw [famR_control, ZQ.rQ_one]
        norm_num
      have e1 := famC_eq (Q := control) (by rw [h1]; norm_num) h
      have e2 := ZQ.cQ_eq h
      have hs : ∑ d ∈ m.properDivisors, famC control d * ((famR control (m / d) : ℕ) : ℝ)
          = ∑ d ∈ m.properDivisors, ZQ.cQ d * ((rQ (m / d) : ℕ) : ℝ) :=
        Finset.sum_congr rfl (fun d hd => by rw [ih d (Nat.mem_properDivisors.mp hd).2, famR_control])
      rw [h1, hs, famR_control] at e1
      linarith

/-- The control on the build as an equality of functions. -/
theorem famC_control_fun : famC control = ZQ.cQ := funext famC_control

end ZQFamily
end Schema
end SIDEExplicitFormula
