/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamMainAll.lean
THIS PROGRAMME'S WORK (act b807, ruling (R417)(4)(c), [T](3), [T](4) and [T](5), the opening act of Tier 3 of the order
W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

EVERY FORM THAT REPRESENTS 1. In named steps:
* [T](3) `famShape_of_represents_one`: for every form `Q` of Family.lean with `r_Q(1) ≠ 0` the bundle `FamShape Q` (FamShape.lean :28)
  holds: the seven fields of FamLatticeAll.lean and the inversion of FamThetaAll.lean, each proved for every form, and the last field
  from the hypothesis, `r_Q(1)` being a natural number; written as the supplies at FamShape.lean :51 and EF/FamMainB0.lean :30.
* [T](4) THE ACT'S ONE TARGET STATEMENT, `familyBody_of_represents_one`: `(Q : BinForm) → famR Q 1 ≠ 0 → FamilyBody Q`, by
  `familyBody_of_shape` (EF/FamMain.lean :234) at that supply, the hypothesis in the words of the fourth clause of `FamilyBody`
  (Family.lean :146).
* [T](5) A CONTROL, named a control wherever it is cited, `familyBody_control_two_one_one`: at the form `(2, 1, 1)`, `2x² + xy + y²`
  (`formTwoOneOne`), whose leading coefficient is above 1, `D = 7` (`famD_formTwoOneOne`), the form takes the value 1 at the pair
  `(0, 1)` (`famR_one_formTwoOneOne`), and `FamilyBody` holds by [T](4). Known before it is compiled: `2x² + xy + y²` is `x² + xy + 2y²`
  with its two variables exchanged, a form of Tier 1, where the body is a theorem since v0.56; it checks that the supply reaches a form
  outside both tiers' shapes and that the hypothesis of [T](4) can be met by a pair.
No file standing at v0.58 is edited. A theorem with one hypothesis on the form, that it represents 1: it proves nothing of a form that
does not, and `FamilyStatement` (Family.lean :152) stays a definition. Nothing here locates a zero or proves RH, GRH or any Hypothesis
for any function.
SINCE ACT b808 ((R418)(4)(a), [T](3), design (A)): the bundle's last field has left FamShape, and the supply's line for it is removed with
it; the supply keeps its name and its words, its hypothesis now unused by the bundle and handed to the fourth clause by FamilyBody's own.
-/
import SIDEExplicitFormula.Schema.ZQ.EF.FamMain
import SIDEExplicitFormula.Schema.ZQ.FamThetaAll

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **[T](3) The supply at every form that represents 1**: where `r_Q(1) ≠ 0` the bundle holds. -/
theorem famShape_of_represents_one (Q : BinForm) (h : famR Q 1 ≠ 0) : FamShape Q where
  famQR_nonneg := fun p => famQR_nonneg_all Q p
  fam_one_le_qR := fun hp => fam_one_le_qR_all Q hp
  famLattice_summable := fun hc => famLattice_summable_all Q hc
  famQN_cast := fun p => famQN_cast_all Q p
  famHasSum_fiber := fun φ hφ => famHasSum_fiber_all Q φ hφ
  famR_term_summable := fun hσ => famR_term_summable_all Q hσ
  fam_summable := fun s hs => fam_summable_all Q s hs
  famThetaU_inversion := fun hu => famThetaU_inversion_all Q hu

/-- **b807 [T](4) THE ACT'S ONE TARGET STATEMENT** ((R417)(4)(c)): for every positive definite binary form `Q` of Family.lean that
represents 1, `r_Q(1) ≠ 0`, the body of the family's statement holds, by `familyBody_of_shape` at the supply of [T](3). -/
theorem familyBody_of_represents_one : (Q : BinForm) → famR Q 1 ≠ 0 → FamilyBody Q :=
  fun Q h => familyBody_of_shape Q (famShape_of_represents_one Q h)

/-- The form `(2, 1, 1)`, `2x² + xy + y²`, discriminant `−7`: the form of the control of [T](5). -/
def formTwoOneOne : BinForm := ⟨2, 1, 1, by norm_num, by norm_num⟩

/-- At the control's form `D = 7`. -/
theorem famD_formTwoOneOne : famD formTwoOneOne = 7 := by
  first
    | norm_num [famD, BinForm.disc, formTwoOneOne]
    | (simp only [famD, BinForm.disc, formTwoOneOne]; push_cast; norm_num)

/-- The control's form represents 1, at the pair `(0, 1)`: `2·0² + 0·1 + 1² = 1`. -/
theorem famR_one_formTwoOneOne : famR formTwoOneOne 1 ≠ 0 := by
  rw [famR_eq_cardA formTwoOneOne one_ne_zero]
  have hmem : ((0 : ℤ), (1 : ℤ)) ∈ famBoxA formTwoOneOne 1 := by
    first
      | norm_num [famBoxA, famSide, formTwoOneOne, BinForm.eval]
      | (simp only [famBoxA, famSide, formTwoOneOne, BinForm.eval, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc]; norm_num)
  exact (Finset.card_pos.mpr ⟨_, hmem⟩).ne'

/-- **[T](5) A CONTROL** on the build: at `2x² + xy + y²`, whose leading coefficient is 2, the body of the family's statement holds by
[T](4), the representation of 1 proved at the pair `(0, 1)`. -/
theorem familyBody_control_two_one_one : FamilyBody formTwoOneOne :=
  familyBody_of_represents_one formTwoOneOne famR_one_formTwoOneOne

end ZQFamily
end Schema
end SIDEExplicitFormula
