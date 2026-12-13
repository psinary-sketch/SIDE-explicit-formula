/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamShape.lean
THIS PROGRAMME'S WORK (act b804, ruling (R414)(4)(a), [T](1) and [T](2), the interface act of the build after Tier 1 of the order
W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE BUNDLE ON A FORM, AND TIER 1'S SUPPLY. `FamShape Q` gathers, as one proposition, the statements of FamLattice.lean and FamTheta.lean
that the files after them call, each in its own words with the pair of hypotheses `Q.a = 1`, `Q.b = 1` removed, and, last and kept apart,
that the form represents 1 (`famR_one_pos`, from FamRealAxis.lean :22). Fields (i) to (ix) hold for every positive definite binary form;
the last does not, and it stands as its own field so that a later tier sees which part of the chain asks for it. One structure is kept: a
second hypothesis from the real axis on would add a binder to every theorem after it. The count by the box of side `2k` (`famR_eq_card`)
is no field: its one caller, the positivity of `famR Q 1`, is served by the last field. `famD_pos` takes no hypothesis and is no field.

`famShape_of_a_one_b_one`: for every form with `a = 1` and `b = 1` the bundle holds, each field by the statement that stands, the two
hypotheses given; the last field by FamRealAxis.lean :22 to :27's proof, copied. After this act this is the one place of the chain where
the pair is used. Nothing here locates a zero or proves RH or GRH for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamTheta

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **The bundle** ([T](1)): the statements of FamLattice.lean and FamTheta.lean the chain calls, the pair removed, and that the form
represents 1. -/
structure FamShape (Q : BinForm) : Prop where
  /-- (i) FamLattice.lean :77. -/
  famQR_nonneg : ∀ p : ℤ × ℤ, 0 ≤ famQR Q p
  /-- (ii) FamLattice.lean :103. -/
  fam_one_le_qR : ∀ {p : ℤ × ℤ}, p ≠ 0 → 1 ≤ famQR Q p
  /-- (iii) FamLattice.lean :108. -/
  famLattice_summable : ∀ {c : ℝ}, 0 < c → Summable (fun p : ℤ × ℤ => Real.exp (-c * famQR Q p))
  /-- (iv) FamLattice.lean :122. -/
  famQN_cast : ∀ p : ℤ × ℤ, ((famQN Q p : ℕ) : ℝ) = famQR Q p
  /-- (vi) FamLattice.lean :199. -/
  famHasSum_fiber : ∀ (φ : ℕ → ℝ), (Summable fun p : ℤ × ℤ => φ (famQN Q p)) →
    HasSum (fun k : ℕ => if k = 0 then φ 0 else (famR Q k : ℝ) * φ k) (∑' p : ℤ × ℤ, φ (famQN Q p))
  /-- (vii) FamLattice.lean :275. -/
  famR_term_summable : ∀ {σ : ℝ}, 1 < σ → Summable (fun k : ℕ => (famR Q k : ℝ) / (k : ℝ) ^ σ)
  /-- (viii) FamLattice.lean :287. -/
  fam_summable : ∀ (s : ℂ), 1 < s.re → LSeriesSummable (fun k => (famR Q k : ℂ)) s
  /-- (ix) FamTheta.lean :69. -/
  famThetaU_inversion : ∀ {u : ℝ}, 0 < u →
    u ^ (1 / 2 : ℝ) * famThetaU Q u = (4 / (famD Q * u)) ^ (1 / 2 : ℝ) * famThetaU Q (4 / (famD Q * u))
  /-- (xi) THE FORM REPRESENTS 1: FamRealAxis.lean :22, kept apart; it does not hold for every positive definite form. -/
  famR_one_pos : 1 ≤ famR Q 1

/-- **Tier 1's supply** ([T](2)): for every form with `a = 1` and `b = 1` the bundle holds. -/
theorem famShape_of_a_one_b_one {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) : FamShape Q where
  famQR_nonneg := fun p => famQR_nonneg ha hb p
  fam_one_le_qR := fun hp => fam_one_le_qR ha hb hp
  famLattice_summable := fun hc => famLattice_summable ha hb hc
  famQN_cast := fun p => famQN_cast ha hb p
  famHasSum_fiber := fun φ hφ => famHasSum_fiber ha hb φ hφ
  famR_term_summable := fun hσ => famR_term_summable ha hb hσ
  fam_summable := fun s hs => fam_summable ha hb s hs
  famThetaU_inversion := fun hu => famThetaU_inversion ha hb hu
  famR_one_pos := by
    rw [famR_eq_card ha hb one_ne_zero]
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ famBoxF Q 1 := by
      norm_num [famBoxF, fam_eval ha hb]
    have h : 0 < (famBoxF Q 1).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega

end ZQFamily
end Schema
end SIDEExplicitFormula
