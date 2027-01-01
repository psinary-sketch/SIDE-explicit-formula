/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Plane.lean
THIS PROGRAMME'S WORK (act b872, ruling (R482)(4)(a), [T](1) with the controls of [T](5)(i) to (iii)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE LINE THROUGH THE FIELD'S SEQUENCE AND THE CLASS CHARACTER'S, WITH THE CONTROL AT ONE THIRD. The field of discriminant −23 has the
two reduced forms of ClassChar.lean, the control `x² + xy + 6y²` (`ZQFamily.control`) and `2x² + xy + 3y²` (`ZQFamily.formTwoOneThree`),
with counts `r₀ = famR control` and `r₁ = famR formTwoOneThree`. In named steps:
  (i) THE FIELD'S SEQUENCE: `fieldA n = (r₀(n) + 2 r₁(n))/2`, with the values 1, 2, 2 and 4 at 1, 2, 3 and 6 (`fieldA_values`).
  (ii) THE LINE: `planeA α n = α · fieldA n + (1 − α) · psiA n` for real α, `psiA` of ClassChar.lean :40; its value at 1 is 1 at every α
      (`planeA_one`), its ends are `psiA` at α = 0 and `fieldA` at α = 1 (`planeA_zero_end`, `planeA_one_end`), and its values at 2, 3
      and 6 are `3α − 1`, `3α − 1` and `3α + 1`.
  (iii) THE CONTROL ON THE LINE: `rQ n / 2 = planeA (1/3) n` at every n (`control_on_plane`), by the definitions and `famR_control`.
  (iv) THE PLANE STATEMENT: `planeA α 6 = planeA α 2 · planeA α 3 ↔ α = 0 ∨ α = 1` (`plane_statement`), binding α and nothing else:
      the product rule at the one pair 2, 3 reads `3α + 1 = (3α − 1)²`, that is `9α(α − 1) = 0`.
  (v) IN ONE STATEMENT, with the control's failure of the rule at 2, 3 called from `rQ_six_ne` (`plane_with_control`).
  (vi) OVER THE WHOLE SPAN: of every real combination `a · fieldA + b · psiA`, those with value 1 at 1 that obey the product rule at
      2, 3 are the two sequences themselves (`plane_span`).
  [T](5) THE CONTROLS, each named a control wherever it is cited: (i) the line at one third does not obey the rule at 2, 3, which is
      `rQ_six_ne` reached a second way (`plane_control_third`); (ii) the end at 0 obeys it, which is `psiA_six_mul`
      (`plane_control_zero`); (iii) `lc fieldA` at 2, 3 and 6 is the field's weight `c23` there, 2 log 2, 2 log 3 and 0
      (`plane_control_weights`), so that the sequence defined from the two forms' counts and the weight defined from the quadratic
      character agree where both are computed.
THE CLASSICAL IDENTITIES CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke, `fieldA n` is the number of ideals of the
field of norm n, the coefficient of its Dedekind zeta function, and `psiA n` the coefficient of `L(s, ψ)` for a class character ψ of
order 3; each obeys the product rule at every coprime pair; and the two, each with its constant term, span the space of modular forms of
weight 1 and level 23 with the field's quadratic character, of dimension 2. This file proves the rule at the one pair 2, 3 alone. These
are finite facts about two counts. Nothing here locates a zero of ζ, of L(s, χ) or of L(s, ψ), and nothing here proves or refutes the
Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.ThreeWeights

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQ ZQ.MultLogDeriv ZQFamily

/-! ## (i) The field's sequence -/

/-- **[T](1)(i) THE FIELD'S SEQUENCE**: half the control's count plus the second form's count, as a real number. -/
def fieldA (n : ℕ) : ℝ := ((famR ZQFamily.control n : ℝ) + 2 * (famR formTwoOneThree n : ℝ)) / 2

theorem fieldA_one : fieldA 1 = 1 := by
  unfold fieldA
  rw [famR_control, rQ_one, famR_formTwoOneThree_one]
  norm_num

theorem fieldA_two : fieldA 2 = 2 := by
  unfold fieldA
  rw [famR_control, rQ_two, famR213_two]
  norm_num

theorem fieldA_three : fieldA 3 = 2 := by
  unfold fieldA
  rw [famR_control, rQ_three, famR213_three]
  norm_num

theorem fieldA_six : fieldA 6 = 4 := by
  unfold fieldA
  rw [famR_control, rQ_six, famR213_six]
  norm_num

/-- **[T](1)(i), THE VALUES IN ONE STATEMENT**: `fieldA` at 1, 2, 3 and 6 is 1, 2, 2 and 4. -/
theorem fieldA_values : fieldA 1 = 1 ∧ fieldA 2 = 2 ∧ fieldA 3 = 2 ∧ fieldA 6 = 4 :=
  ⟨fieldA_one, fieldA_two, fieldA_three, fieldA_six⟩

/-! ## (ii) The line -/

/-- **[T](1)(ii) THE LINE** through the class character's sequence (α = 0) and the field's (α = 1). -/
def planeA (α : ℝ) (n : ℕ) : ℝ := α * fieldA n + (1 - α) * psiA n

theorem planeA_one (α : ℝ) : planeA α 1 = 1 := by
  unfold planeA
  rw [fieldA_one, psiA_one]
  ring

theorem planeA_zero_end (n : ℕ) : planeA 0 n = psiA n := by
  unfold planeA
  ring

theorem planeA_one_end (n : ℕ) : planeA 1 n = fieldA n := by
  unfold planeA
  ring

theorem planeA_two (α : ℝ) : planeA α 2 = 3 * α - 1 := by
  unfold planeA
  rw [fieldA_two, psiA_two]
  ring

theorem planeA_three (α : ℝ) : planeA α 3 = 3 * α - 1 := by
  unfold planeA
  rw [fieldA_three, psiA_three]
  ring

theorem planeA_six (α : ℝ) : planeA α 6 = 3 * α + 1 := by
  unfold planeA
  rw [fieldA_six, psiA_six]
  ring

/-- **[T](1)(ii), IN ONE STATEMENT**: at every α the value at 1 is 1 and the values at 2, 3 and 6 are `3α − 1`, `3α − 1`, `3α + 1`. -/
theorem planeA_values (α : ℝ) :
    planeA α 1 = 1 ∧ planeA α 2 = 3 * α - 1 ∧ planeA α 3 = 3 * α - 1 ∧ planeA α 6 = 3 * α + 1 :=
  ⟨planeA_one α, planeA_two α, planeA_three α, planeA_six α⟩

/-! ## (iii) The control on the line -/

/-- **[T](1)(iii) THE CONTROL ON THE LINE**: at every index the control's halved count is the point of the line at one third. -/
theorem control_on_plane (n : ℕ) : (rQ n : ℝ) / 2 = planeA (1 / 3) n := by
  unfold planeA fieldA psiA
  rw [famR_control]
  ring

/-! ## (iv) The plane statement -/

/-- **[T](1)(iv) THE PLANE STATEMENT**: on the line, the product rule at the pair 2, 3 holds at the two ends and at no other real α. -/
theorem plane_statement (α : ℝ) : planeA α 6 = planeA α 2 * planeA α 3 ↔ α = 0 ∨ α = 1 := by
  rw [planeA_six, planeA_two, planeA_three]
  constructor
  · intro h
    have h9 : α * (α - 1) = 0 := by linear_combination (-1 / 9 : ℝ) * h
    rcases mul_eq_zero.mp h9 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- **[T](1)(v) IN ONE STATEMENT**: the plane statement at every α, the control on the line at every index, and the control's failure of
the rule at 2, 3, called from `rQ_six_ne` (Schema/ZQ/Mechanism/NoEuler.lean :94). -/
theorem plane_with_control :
    (∀ α : ℝ, planeA α 6 = planeA α 2 * planeA α 3 ↔ α = 0 ∨ α = 1) ∧
      (∀ n : ℕ, (rQ n : ℝ) / 2 = planeA (1 / 3) n) ∧
      (rQ 6 : ℝ) / 2 ≠ ((rQ 2 : ℝ) / 2) * ((rQ 3 : ℝ) / 2) :=
  ⟨plane_statement, control_on_plane, rQ_six_ne⟩

/-! ## (vi) Over the whole span -/

/-- **[T](1)(vi) OVER THE WHOLE SPAN**: of the real combinations `a · fieldA + b · psiA`, those with value 1 at 1 that obey the product
rule at the pair 2, 3 are the two sequences themselves. -/
theorem plane_span (a b : ℝ) :
    (a * fieldA 1 + b * psiA 1 = 1 ∧
        a * fieldA 6 + b * psiA 6 = (a * fieldA 2 + b * psiA 2) * (a * fieldA 3 + b * psiA 3)) ↔
      (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  rw [fieldA_one, psiA_one, fieldA_six, psiA_six, fieldA_two, psiA_two, fieldA_three, psiA_three]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = 1 - a := by linarith
    rw [hb] at h2 ⊢
    have h9 : a * (a - 1) = 0 := by linear_combination (-1 / 9 : ℝ) * h2
    rcases mul_eq_zero.mp h9 with h0 | h0
    · right
      constructor <;> linarith
    · left
      constructor <;> linarith
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb] <;> norm_num

/-! ## [T](5) The controls of group (a) -/

/-- **[T](5)(i), A CONTROL**: the line at one third does not obey the product rule at 2, 3; with `control_on_plane` this is `rQ_six_ne`
reached a second way. -/
theorem plane_control_third : ¬ (planeA (1 / 3) 6 = planeA (1 / 3) 2 * planeA (1 / 3) 3) := by
  rw [plane_statement]
  norm_num

/-- **[T](5)(ii), A CONTROL**: the end at 0 obeys the rule at 2, 3, which is the compiled `psiA_six_mul` (ClassChar.lean :210). -/
theorem plane_control_zero : planeA 0 6 = planeA 0 2 * planeA 0 3 ∧ psiA 6 = psiA 2 * psiA 3 :=
  ⟨(plane_statement 0).mpr (Or.inl rfl), psiA_six_mul⟩

theorem lc_fieldA_one : lc fieldA 1 = 0 := lc_le_one fieldA le_rfl

theorem lc_fieldA_two : lc fieldA 2 = 2 * Real.log 2 := by
  have h := lc_eq fieldA (n := 2) (by norm_num)
  rw [show Nat.properDivisors 2 = {1} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide] at h
  norm_num [lc_fieldA_one, fieldA_one, fieldA_two] at h
  linarith

theorem lc_fieldA_three : lc fieldA 3 = 2 * Real.log 3 := by
  have h := lc_eq fieldA (n := 3) (by norm_num)
  rw [show Nat.properDivisors 3 = {1} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide] at h
  norm_num [lc_fieldA_one, fieldA_one, fieldA_three] at h
  linarith

theorem lc_fieldA_six : lc fieldA 6 = 0 := by
  have h := lc_eq fieldA (n := 6) (by norm_num)
  rw [show Nat.properDivisors 6 = {1, 2, 3} by first | (simp only [Nat.properDivisors_ofNat]; done) | decide] at h
  norm_num [Finset.sum_insert, lc_fieldA_one, lc_fieldA_two, lc_fieldA_three, fieldA_one, fieldA_two, fieldA_three,
    fieldA_six] at h
  linarith [logQ_six]

/-- **[T](5)(iii), A CONTROL: ONE PROBE AT THE OTHER END**: `lc fieldA` at 2, 3 and 6 is `2 log 2`, `2 log 3` and `0`, the compiled
values of the field's weight `c23` there (ThreeWeights.lean :107, :114, :128). -/
theorem plane_control_weights :
    lc fieldA 2 = c23 2 ∧ lc fieldA 3 = c23 3 ∧ lc fieldA 6 = c23 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lc_fieldA_two, c23_two]
  · rw [lc_fieldA_three, c23_three]
  · rw [lc_fieldA_six, c23_six]

end Field23
end Schema
end SIDEExplicitFormula
