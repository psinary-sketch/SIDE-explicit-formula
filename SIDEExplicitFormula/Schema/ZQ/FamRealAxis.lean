/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamRealAxis.lean
THIS PROGRAMME'S WORK (act b797, ruling (R407)(4)(d), group 4 of the build T1-a of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

NO ZERO ON THE REAL AXIS BEYOND 1, FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, following RealAxis.lean (the control, `c = 6`) with `c` a
parameter. The count at 1 is not zero, `famR Q 1 ≥ 1`, since `Q(1, 0) = 1` (`famR_one_pos`; [T](6)(iv): the count is 2 for `c ≥ 2` and 6 at
`c = 1`, and no more than its being not zero is used). For real `x > 1` any function with `FamContinuation Q` is the series
`∑ famR Q n / n^x` there, each of whose terms is at least `0` and whose term at `n = 1` is at least `1`, so it is not zero
(`famContinuation_ne_zero_of_real_one_lt`); in particular the function of FamCont.lean (`famZqFn_ne_zero_of_real_one_lt`). Of the
logarithmic derivative's module nothing is used. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
-/
import SIDEExplicitFormula.Schema.ZQ.FamCont

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **The count at 1 is not zero**: `(1, 0)` is a pair with `Q = 1`. -/
theorem famR_one_pos {Q : BinForm} (hShape : FamShape Q) : 1 ≤ famR Q 1 :=
  hShape.famR_one_pos

/-- **No zero on the real axis beyond `1`**, for any function with `FamContinuation Q`. -/
theorem famContinuation_ne_zero_of_real_one_lt {Q : BinForm} (hShape : FamShape Q) {zq : ℂ → ℂ}
    (hzq : FamContinuation Q zq) (x : ℝ) (hx : 1 < x) : zq (x : ℂ) ≠ 0 := by
  have hs1 : 1 < ((x : ℂ)).re := by
    rw [Complex.ofReal_re]
    exact hx
  have h4 : zq (x : ℂ) = LSeries (fun k => (famR Q k : ℂ)) (x : ℂ) := hzq.agrees _ hs1
  have hsum : LSeries (fun k => (famR Q k : ℂ)) (x : ℂ) = ((∑' n : ℕ, (famR Q n : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ) := by
    unfold LSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr (fun n => ?_)
    by_cases hn : n = 0
    · subst hn
      rw [LSeries.term_zero, Nat.cast_zero, Real.zero_rpow (show (0 : ℝ) < x by linarith).ne', div_zero,
        Complex.ofReal_zero]
    · rw [LSeries.term_of_ne_zero hn]
      show ((famR Q n : ℕ) : ℂ) / (n : ℂ) ^ (x : ℂ) = (((famR Q n : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ)
      rw [Complex.ofReal_div (famR Q n : ℝ), Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
  have hnn : ∀ n : ℕ, 0 ≤ (famR Q n : ℝ) / (n : ℝ) ^ x := fun n =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) x)
  have h1 : (1 : ℝ) ≤ (famR Q 1 : ℝ) / ((1 : ℕ) : ℝ) ^ x := by
    rw [Nat.cast_one, Real.one_rpow, div_one]
    exact_mod_cast famR_one_pos hShape
  have hge : (1 : ℝ) ≤ ∑' n : ℕ, (famR Q n : ℝ) / (n : ℝ) ^ x :=
    h1.trans ((hShape.famR_term_summable hx).le_tsum 1 (fun j _ => hnn j))
  have hpos : (0 : ℝ) < ∑' n : ℕ, (famR Q n : ℝ) / (n : ℝ) ^ x := by linarith
  rw [h4, hsum]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- **No zero of the family's function on the real axis beyond `1`** ([T](4)): `famZqFn Q x ≠ 0` for real `x > 1`. -/
theorem famZqFn_ne_zero_of_real_one_lt {Q : BinForm} (hShape : FamShape Q) (x : ℝ) (hx : 1 < x) :
    famZqFn Q hShape (x : ℂ) ≠ 0 :=
  famContinuation_ne_zero_of_real_one_lt hShape (famZqFn_continuation hShape) x hx

end ZQFamily
end Schema
end SIDEExplicitFormula
