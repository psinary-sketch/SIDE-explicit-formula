/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamStatement.lean
THIS PROGRAMME'S WORK (act b808, ruling (R418)(4)(d), [T](4) and [T](6), the closing act of Tier 3 of the order W-ORD-ZQ-FAMILY)
-- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE FAMILY'S STATEMENT AS A THEOREM. In named steps:
* `famShape_all`: for every form `Q` of Family.lean the bundle `FamShape Q` (FamShape.lean, eight fields since act b808, design (A))
  holds, its fields the seven of FamLatticeAll.lean and the inversion of FamThetaAll.lean, each proved for every form.
* [T](4) THE ACT'S ONE TARGET STATEMENT, `familyStatement_holds : FamilyStatement` (Family.lean :152): the body of the family's
  statement at every positive definite binary form, by `familyBody_of_shape` (EF/FamMain.lean) at that bundle; the first three clauses
  of `FamilyBody` by the chain at every form, the fourth from its own hypothesis `famR Q 1 ≠ 0`.
* [T](6)(i) A CONTROL, named a control wherever it is cited: at the form `(2, 1, 3)`, `2x² + xy + 3y²` (`formTwoOneThree`), of
  discriminant `−23`, the form does not take the value 1 (`famR_formTwoOneThree_one`: `8·Q(x, y) = (4x + y)² + 23y²`, and
  `(4x + y)² + 23y² = 8` has no solution in whole numbers), its leading value (FamLead.lean) is 2 (`famLead_formTwoOneThree`, at the
  pair `(1, 0)`), and `FamilyBody` holds there by [T](4) (`familyBody_control_two_one_three`). It checks that the target reaches a form
  outside the forms that represent 1, and that the leading value is computed as the mathematics says.
No condition is put on the form: it need not be reduced or primitive. At a form that does not represent 1 the statement asks no
explicit formula and none is compiled there. Nothing here locates a zero or proves RH, GRH or any Hypothesis for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.EF.FamMainAll

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **The bundle at every form**: the seven fields of FamLatticeAll.lean and the inversion of FamThetaAll.lean, each proved for every
form; the supply at FamMainAll.lean :35 with no hypothesis. -/
theorem famShape_all (Q : BinForm) : FamShape Q where
  famQR_nonneg := fun p => famQR_nonneg_all Q p
  fam_one_le_qR := fun hp => fam_one_le_qR_all Q hp
  famLattice_summable := fun hc => famLattice_summable_all Q hc
  famQN_cast := fun p => famQN_cast_all Q p
  famHasSum_fiber := fun φ hφ => famHasSum_fiber_all Q φ hφ
  famR_term_summable := fun hσ => famR_term_summable_all Q hσ
  fam_summable := fun s hs => fam_summable_all Q s hs
  famThetaU_inversion := fun hu => famThetaU_inversion_all Q hu

/-- **b808 [T](4) THE ACT'S ONE TARGET STATEMENT** ((R418)(4)(d)): the family's statement, Family.lean :152, holds: for every positive
definite binary form `Q` with whole coefficients, the body of the family's statement, by `familyBody_of_shape` at `famShape_all`. -/
theorem familyStatement_holds : FamilyStatement :=
  fun Q => familyBody_of_shape Q (famShape_all Q)

/-- The form `(2, 1, 3)`, `2x² + xy + 3y²`, discriminant `−23`: the form of the control of [T](6)(i). -/
def formTwoOneThree : BinForm := ⟨2, 1, 3, by norm_num, by norm_num⟩

/-- `2x² + xy + 3y² = 1` has no solution in whole numbers: `8·Q = (4x + y)² + 23y²`, so `y = 0` and then `2x² = 1`. -/
theorem formTwoOneThree_ne_one (x y : ℤ) (h : 2 * x ^ 2 + 1 * x * y + 3 * y ^ 2 = 1) : False := by
  have h8 : (4 * x + y) ^ 2 + 23 * y ^ 2 = 8 := by linear_combination 8 * h
  by_cases hy : y = 0
  · subst hy
    have hd : (2 : ℤ) ∣ 1 := ⟨x ^ 2, by linear_combination -h⟩
    first
      | (norm_num at hd)
      | omega
  · have h1 : 1 ≤ |y| := Int.one_le_abs hy
    have h2 : (1 : ℤ) ≤ y ^ 2 := by
      rw [← sq_abs]
      nlinarith
    nlinarith [sq_nonneg (4 * x + y)]

/-- **[T](6)(i), a control**: the form `(2, 1, 3)` does not take the value 1, `r(1) = 0`. -/
theorem famR_formTwoOneThree_one : famR formTwoOneThree 1 = 0 := by
  have hE : {p : ℤ × ℤ | formTwoOneThree.eval p.1 p.2 = ((1 : ℕ) : ℤ)} = ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    simp only [BinForm.eval, formTwoOneThree, Nat.cast_one] at h
    exact formTwoOneThree_ne_one x y (by linear_combination h)
  first
    | (unfold famR; rw [if_neg one_ne_zero, hE, Set.ncard_empty])
    | (rw [famR, if_neg one_ne_zero, hE, Set.ncard_empty])
    | (simp only [famR, one_ne_zero, if_false]; rw [hE, Set.ncard_empty])

/-- The form `(2, 1, 3)` takes the value 2 at the pair `(1, 0)`. -/
theorem famR_two_formTwoOneThree : famR formTwoOneThree 2 ≠ 0 :=
  famR_ne_zero_of_eval two_ne_zero (m := 1) (n := 0) (by
    first
      | rfl
      | norm_num [BinForm.eval, formTwoOneThree]
      | (simp only [BinForm.eval, formTwoOneThree]; norm_num))

/-- **[T](6)(i), a control**: the leading value of the form `(2, 1, 3)` is 2. -/
theorem famLead_formTwoOneThree : famLead formTwoOneThree = 2 :=
  famLead_eq (by norm_num) famR_two_formTwoOneThree (fun j hj hjk => by
    have hj1 : j = 1 := by omega
    rw [hj1]
    exact famR_formTwoOneThree_one)

/-- **[T](6)(i), a control** on the build: at `2x² + xy + 3y²`, which does not take the value 1, the body of the family's statement
holds by [T](4). -/
theorem familyBody_control_two_one_three : FamilyBody formTwoOneThree :=
  familyStatement_holds formTwoOneThree

end ZQFamily
end Schema
end SIDEExplicitFormula
