/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamLead.lean
THIS PROGRAMME'S WORK (act b808, ruling (R418)(4)(a), [T](1), the closing act of Tier 3 of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE LEADING VALUE OF A FORM. For every positive definite binary form `Q` of Family.lean, `famLead Q` is the least `k ≥ 1` with
`r_Q(k) ≠ 0`; it exists, since `Q` takes the value `a` at the pair `(1, 0)` and a value the form takes is counted
(`famR_ne_zero_of_eval`, by the box of FamLatticeAll.lean :186). Three statements with it ([T](1)): `r_Q(famLead Q) ≥ 1`
(`famR_famLead_pos`); `r_Q(k) = 0` for every `k < famLead Q` (`famR_eq_zero_of_lt_famLead`); and `famLead Q = 1` exactly where
`r_Q(1) ≠ 0` (`famLead_eq_one_iff`). It takes the place of 1 as the leading term of the edge and of the half-plane with no zero
(FamBound.lean). It needs `famR` and the finiteness of a fibre and no file of the chain, so it stands before FamShape.lean. Nothing here
locates a zero or proves RH, GRH or any Hypothesis for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamLatticeAll

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **A value the form takes is counted**: `Q(m, n) = k ≥ 1` gives `r_Q(k) ≠ 0`. -/
theorem famR_ne_zero_of_eval {Q : BinForm} {k : ℕ} (hk : k ≠ 0) {m n : ℤ} (h : Q.eval m n = (k : ℤ)) : famR Q k ≠ 0 := by
  rw [famR_eq_cardA Q hk]
  have hset : (m, n) ∈ {p : ℤ × ℤ | Q.eval p.1 p.2 = (k : ℤ)} := h
  rw [famSet_eq_boxA Q hk] at hset
  exact (Finset.card_pos.mpr ⟨_, hset⟩).ne'

/-- Every form takes the value `a` at `(1, 0)`. -/
theorem fam_eval_one_zero (Q : BinForm) : Q.eval 1 0 = Q.a := by
  simp [BinForm.eval]

/-- Some `k ≥ 1` is counted: `k = a`. -/
theorem exists_famR_ne_zero (Q : BinForm) : ∃ k : ℕ, 1 ≤ k ∧ famR Q k ≠ 0 := by
  have ha := Q.a_pos
  have h1 : ((Q.a.toNat : ℕ) : ℤ) = Q.a := Int.toNat_of_nonneg ha.le
  refine ⟨Q.a.toNat, by omega, famR_ne_zero_of_eval (by omega) (m := 1) (n := 0) ?_⟩
  rw [fam_eval_one_zero, h1]

/-- **[T](1) THE LEADING VALUE** of the form: the least `k ≥ 1` with `r_Q(k) ≠ 0`. -/
def famLead (Q : BinForm) : ℕ := Nat.find (exists_famR_ne_zero Q)

theorem famLead_spec (Q : BinForm) : 1 ≤ famLead Q ∧ famR Q (famLead Q) ≠ 0 :=
  Nat.find_spec (exists_famR_ne_zero Q)

theorem one_le_famLead (Q : BinForm) : 1 ≤ famLead Q :=
  (famLead_spec Q).1

theorem famLead_pos (Q : BinForm) : 0 < famLead Q :=
  one_le_famLead Q

theorem famLead_pos_real (Q : BinForm) : (0 : ℝ) < (famLead Q : ℝ) :=
  Nat.cast_pos.mpr (one_le_famLead Q)

theorem one_le_famLead_real (Q : BinForm) : (1 : ℝ) ≤ (famLead Q : ℝ) := by
  exact_mod_cast one_le_famLead Q

/-- **[T](1) The count at the leading value is at least 1.** -/
theorem famR_famLead_pos (Q : BinForm) : 1 ≤ famR Q (famLead Q) :=
  Nat.one_le_iff_ne_zero.mpr (famLead_spec Q).2

theorem famR_famLead_pos_real (Q : BinForm) : (0 : ℝ) < (famR Q (famLead Q) : ℝ) :=
  Nat.cast_pos.mpr (famR_famLead_pos Q)

/-- **[T](1) Below the leading value nothing is counted.** -/
theorem famR_eq_zero_of_lt_famLead {Q : BinForm} {k : ℕ} (hk : k < famLead Q) : famR Q k = 0 := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    exact famR_zero Q
  · have hmin := Nat.find_min (exists_famR_ne_zero Q) hk
    by_contra hne
    exact hmin ⟨h0, hne⟩

/-- The leading value is at most any `k ≥ 1` that is counted. -/
theorem famLead_le {Q : BinForm} {k : ℕ} (hk : 1 ≤ k) (h : famR Q k ≠ 0) : famLead Q ≤ k :=
  Nat.find_min' (exists_famR_ne_zero Q) ⟨hk, h⟩

/-- The leading value is `k` where `k ≥ 1` is counted and nothing in `[1, k)` is. -/
theorem famLead_eq {Q : BinForm} {k : ℕ} (hk : 1 ≤ k) (h : famR Q k ≠ 0) (hlt : ∀ j : ℕ, 1 ≤ j → j < k → famR Q j = 0) :
    famLead Q = k := by
  refine le_antisymm (famLead_le hk h) ?_
  by_contra hc
  exact (famLead_spec Q).2 (hlt _ (one_le_famLead Q) (Nat.lt_of_not_le hc))

/-- **[T](1) The leading value is 1 exactly where the form represents 1.** -/
theorem famLead_eq_one_iff (Q : BinForm) : famLead Q = 1 ↔ famR Q 1 ≠ 0 := by
  constructor
  · intro h
    have h2 := (famLead_spec Q).2
    rwa [h] at h2
  · intro h
    exact le_antisymm (famLead_le le_rfl h) (one_le_famLead Q)

theorem famLead_eq_one {Q : BinForm} (h : famR Q 1 ≠ 0) : famLead Q = 1 :=
  (famLead_eq_one_iff Q).mpr h

/-- The ratio `(m + 1)/m` of the leading value `m`, which exceeds 1: the terms after the leading one fall by it as the abscissa grows. -/
def famLeadRatio (Q : BinForm) : ℝ := ((famLead Q : ℝ) + 1) / (famLead Q : ℝ)

theorem famLeadRatio_pos (Q : BinForm) : 0 < famLeadRatio Q :=
  div_pos (by linarith [famLead_pos_real Q]) (famLead_pos_real Q)

theorem one_lt_famLeadRatio (Q : BinForm) : 1 < famLeadRatio Q := by
  unfold famLeadRatio
  rw [one_lt_div (famLead_pos_real Q)]
  linarith

end ZQFamily
end Schema
end SIDEExplicitFormula
