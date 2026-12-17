/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/FamSide.lean
THIS PROGRAMME'S WORK (act b825, ruling (R435)(4)(b), [T](2) with the control of [T](4)(ii)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE FIELD'S ARITHMETIC SIDE IN THE FAMILY'S FORM. The field of discriminant −23 has the schema's configuration `field23Config`, ζ's summed
with the quadratic character's modulo 23 (Field23.lean :67), its arithmetic side `poleTerm − primeSum + archTerm + archTerm_chi − primeSum_chi`
(Instances.lean :27, :53). The control `x² + xy + 6y²` has the family's side `poleTerm − primeTermQ (famC control) + famArch control`
(Family.lean :135). In named steps:
  (o) THE PARITY: `chi23 (−1) = −1` (Mathlib's `quadraticChar_neg_one`, 23 leaving 3 on division by 4), so `parity chi23 = 1` and the
      character's bracket is `Re ψ(3/4 + ir/2) + log(23/π)` (`gammaBracket_chi23`).
  (i) THE BRACKETS: `bracket_sum_23`, for every real r, ζ's bracket plus the character's is the control's bracket
      `2 Re ψ(1/2 + ir) − 2 log(2π/√23)`, by the duplication formula of Duplication.lean.
  (ii) THE ARCHIMEDEAN TERMS: `arch_sum_23`, `archTerm k + archTerm_chi chi23 k = famArch control k` for `k` of class C² with compact
      support, each integrand integrable by the decay of `paperFT k` against the growth of ψ (`integrable_mul_of_decay_log`).
  (iii) THE PRIME TERMS: `prime_sum_23`, `primeSum k + primeSum_chi chi23 k = primeTermQ c23 k` for `k` of the test class, with
      `c23 n = Λ(n)(1 + χ(n))`, the character real and `k` even, each series finite since `k` has compact support.
  [T](2) `field23_rhs_fam`: for every `k` of the test class, `field23Config.rhs k = poleTerm k − primeTermQ c23 k + famArch control k`;
      its corollary `field23_minus_control`, the field's side less the control's is `primeTermQ (famC control) k − primeTermQ c23 k`;
      and `field23_one_sign_fam`, `c23 n ≥ 0` at every n and `famC control 48 < 0`.
  [T](4)(ii) THE CONTROL: `c23_cast`, the cast of `c23 n` is `field23Coeff n`, so `c23_nonneg` is the compiled `field23_coeff_nonneg`
      read again and not proved a second time; `field23_rhs_archTermQ`, the same side with `archTermQ`, by `famArch_control`.
THE HYPOTHESIS ON k: membership of `B321.classK` alone; the archimedean step takes less, C² with compact support. THE CLASSICAL IDENTITIES
CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: that the schema's sum is the Dedekind zeta function of the field, ζ(s) L(s, χ),
which Mathlib does not carry. The statement is an identity between two arithmetic sides the kernel already holds; it decides no inequality
and does not say the two configurations have the same zeros. Nothing here locates a zero of any function, and nothing here proves or
refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23
import SIDEExplicitFormula.Schema.Field23.Duplication
import SIDEExplicitFormula.Schema.ZQ.EF.FamMain
import SIDEExplicitFormula.Schema.ZQ.EF.FamCoeffControl

open Complex MeasureTheory
open scoped ComplexOrder ComplexConjugate

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open B321 GRHWeil Zeta23 Zeta23.WeilEF

/-! ## (o) The parity of the character -/

/-- **The character at −1**: `chi23 (−1) = −1`, since 23 leaves 3 on division by 4. -/
theorem chi23_neg_one : chi23 (-1) = -1 := by
  have hF : ringChar (ZMod 23) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  rw [chi23_apply, quadraticChar_neg_one hF, ZMod.card, χ₄_nat_three_mod_four (by norm_num)]
  norm_num

/-- The character is not even. -/
theorem chi23_not_even : ¬ chi23.Even := by
  intro h
  have h1 : chi23 (-1) = 1 := h
  rw [chi23_neg_one] at h1
  norm_num at h1

/-- **Its parity is 1.** -/
theorem parity_chi23 : parity chi23 = 1 := by
  first
    | (unfold parity; rw [if_neg chi23_not_even])
    | (simp [parity, chi23_not_even])

/-- **The character's bracket at −23**: `gammaBracket_chi chi23 r = Re ψ(3/4 + ir/2) + log(23/π)`. -/
theorem gammaBracket_chi23 (r : ℝ) :
    gammaBracket_chi chi23 r = (digamma (3 / 4 + I * r / 2)).re + Real.log (23 / Real.pi) := by
  unfold gammaBracket_chi
  rw [parity_chi23]
  have e : (1 / 4 : ℂ) + ((1 : ℕ) : ℂ) / 2 + I * r / 2 = 3 / 4 + I * r / 2 := by
    push_cast
    ring
  rw [e]
  first
    | (push_cast; ring)
    | (norm_num; ring)
    | (simp; ring)
    | ring

/-! ## (i) The brackets -/

/-- `−disc` of the control is 23. -/
theorem control_neg_disc : -((ZQFamily.control.disc : ℤ) : ℝ) = 23 := by
  have h : ZQFamily.control.disc = -23 := by
    first
      | rfl
      | decide
      | (unfold BinForm.disc ZQFamily.control; norm_num)
      | (simp [BinForm.disc, ZQFamily.control])
  rw [h]
  push_cast
  ring

/-- **(i) THE BRACKETS**: for every real `r`, ζ's bracket plus the character's is the control's bracket. -/
theorem bracket_sum_23 (r : ℝ) :
    Zeta23.EF.gammaBracket r + gammaBracket_chi chi23 r = ZQFamily.famBracket ZQFamily.control r := by
  rw [gammaBracket_chi23]
  unfold Zeta23.EF.gammaBracket ZQFamily.famBracket
  rw [control_neg_disc]
  have h1 := digamma_re_dup r
  have h2 := log_brackets_23
  linarith

/-! ## (ii) The archimedean terms -/

/-- `paperFT k` against `Re ψ(g r) + c` is integrable when `g` runs in the strip `1/4 ≤ re ≤ 2` with `|im g r| ≤ |r|`. -/
theorem integrable_paperFT_mul_digamma_re {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {g : ℝ → ℂ}
    (hg : Continuous g) (hre1 : ∀ r, 1 / 4 ≤ (g r).re) (hre2 : ∀ r, (g r).re ≤ 2) (him : ∀ r, |(g r).im| ≤ |r|) (c : ℝ) :
    Integrable (fun r : ℝ => paperFT k r * ((((digamma (g r)).re + c : ℝ)) : ℂ)) := by
  obtain ⟨C, hC0, hC⟩ := norm_Hfn_le hk hkc
  obtain ⟨CG, hCG, hψ⟩ := GRHWeil.digamma_growth_strip_wide
  have hcont_h : Continuous (fun r : ℝ => paperFT k r) :=
    (differentiable_paperFT hk.continuous hkc).continuous.comp Complex.continuous_ofReal
  have hbh : ∀ r : ℝ, ‖paperFT k r‖ ≤ C / (1 + r ^ 2) := fun r => by
    rw [GRHWeil.paperFT_eq_Hfn_half]
    exact hC _ r (by norm_num) (by norm_num)
  have hD := ZQ.EF.continuous_digamma_comp hg (fun r => by linarith [hre1 r])
  have hcont : Continuous (fun r : ℝ => ((((digamma (g r)).re + c : ℝ)) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hD).add continuous_const)
  refine GRHWeil.integrable_mul_of_decay_log hcont_h hC0 hbh hcont (abs_nonneg c) hCG.le (fun r => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := hψ (g r) (hre1 r) (hre2 r)
  have h2 : |(digamma (g r)).re| ≤ ‖digamma (g r)‖ := Complex.abs_re_le_norm _
  have h3 : Real.log (2 + |(g r).im|) ≤ Real.log (2 + |r|) :=
    Real.log_le_log (by positivity) (by linarith [him r])
  have h4 := mul_le_mul_of_nonneg_left h3 hCG.le
  have h5 := abs_add_le ((digamma (g r)).re) c
  linarith

theorem re_quarter (a : ℝ) (r : ℝ) : (((a : ℝ) : ℂ) + I * r / 2).re = a := by
  simp

theorem im_quarter_le (a : ℝ) (r : ℝ) : |(((a : ℝ) : ℂ) + I * r / 2).im| ≤ |r| := by
  have e : (((a : ℝ) : ℂ) + I * r / 2).im = r / 2 := by simp
  rw [e, abs_div, abs_two]
  linarith [abs_nonneg r]

/-- ζ's archimedean integrand is integrable. -/
theorem integrable_paperFT_gammaBracket {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    Integrable (fun r : ℝ => paperFT k r * (Zeta23.EF.gammaBracket r : ℂ)) := by
  have h := integrable_paperFT_mul_digamma_re hk hkc (g := fun r : ℝ => (((1 / 4 : ℝ) : ℝ) : ℂ) + I * r / 2)
    (by first | fun_prop | continuity | exact continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).div_const 2))
    (fun r => (re_quarter (1 / 4) r).symm.le) (fun r => (re_quarter (1 / 4) r).le.trans (by norm_num))
    (fun r => im_quarter_le (1 / 4) r) (-Real.log Real.pi)
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  have e : (((1 / 4 : ℝ) : ℝ) : ℂ) + I * r / 2 = 1 / 4 + I * r / 2 := by push_cast; ring
  simp only [Zeta23.EF.gammaBracket, e, sub_eq_add_neg]

/-- The character's archimedean integrand is integrable. -/
theorem integrable_paperFT_gammaBracket_chi23 {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    Integrable (fun r : ℝ => paperFT k r * (gammaBracket_chi chi23 r : ℂ)) := by
  have h := integrable_paperFT_mul_digamma_re hk hkc (g := fun r : ℝ => (((3 / 4 : ℝ) : ℝ) : ℂ) + I * r / 2)
    (by first | fun_prop | continuity | exact continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).div_const 2))
    (fun r => (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num).trans (re_quarter (3 / 4) r).symm.le)
    (fun r => (re_quarter (3 / 4) r).le.trans (by norm_num)) (fun r => im_quarter_le (3 / 4) r) (Real.log (23 / Real.pi))
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  have e : (((3 / 4 : ℝ) : ℝ) : ℂ) + I * r / 2 = 3 / 4 + I * r / 2 := by push_cast; ring
  simp only [e]
  rw [gammaBracket_chi23]

/-- **(ii) THE ARCHIMEDEAN TERMS**: `archTerm k + archTerm_chi chi23 k = famArch control k`. -/
theorem arch_sum_23 {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    archTerm k + archTerm_chi chi23 k = ZQFamily.famArch ZQFamily.control k := by
  have i1 := integrable_paperFT_gammaBracket hk hkc
  have i2 := integrable_paperFT_gammaBracket_chi23 hk hkc
  have hsum : ∀ r : ℝ, paperFT k r * (ZQFamily.famBracket ZQFamily.control r : ℂ)
      = paperFT k r * (Zeta23.EF.gammaBracket r : ℂ) + paperFT k r * (gammaBracket_chi chi23 r : ℂ) := by
    intro r
    rw [← bracket_sum_23 r]
    push_cast
    ring
  unfold archTerm archTerm_chi ZQFamily.famArch
  rw [integral_congr_ae (Filter.Eventually.of_forall hsum), integral_add i1 i2]
  push_cast
  ring

/-! ## (iii) The prime terms -/

/-- **The field's prime-side coefficient as a real number**: `c23 n = Λ(n)(1 + χ(n))`, χ with its whole values. -/
def c23 (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n * (1 + ((quadraticChar (ZMod 23) (n : ZMod 23) : ℤ) : ℝ))

/-- **[T](4)(ii), A CONTROL**: the cast of `c23 n` is `field23Coeff n` (Field23.lean :94). -/
theorem c23_cast (n : ℕ) : ((c23 n : ℝ) : ℂ) = field23Coeff n := by
  unfold c23 field23Coeff
  rw [chi23_apply]
  push_cast
  ring

/-- `c23 n ≥ 0`, read from the compiled `field23_coeff_nonneg` through `c23_cast`, not proved a second time. -/
theorem c23_nonneg (n : ℕ) : 0 ≤ c23 n := by
  have h := field23_coeff_nonneg n
  rw [← c23_cast] at h
  exact Complex.zero_le_real.mp h

/-- The character is real: its conjugate is itself. -/
theorem chi23_conj (n : ℕ) : conj (chi23 (n : ZMod 23)) = chi23 (n : ZMod 23) := by
  rw [chi23_apply]
  first
    | exact Complex.conj_intCast _
    | exact map_intCast _ _
    | simp

/-- **(iii) THE PRIME TERMS**: `primeSum k + primeSum_chi chi23 k = primeTermQ c23 k` for `k` of the test class. -/
theorem prime_sum_23 {k : ℝ → ℂ} (hk : classK k) : primeSum k + primeSum_chi chi23 k = primeTermQ c23 k := by
  have heven := hk.1
  obtain ⟨B, hB⟩ := Zeta23.EF.exists_abs_le_of_hasCompactSupport hk.2.2.1
  have hs1 : Summable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (2 * k (Real.log n))) :=
    (GRHWeil.summable_mul_log_of_bounded_support (g := k) hB
      (fun n => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * 2)).congr fun n => by
        dsimp only
        ring
  have hs2 : Summable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (chi23 (n : ZMod 23) * k (Real.log n) + conj (chi23 (n : ZMod 23)) * k (-Real.log n))) :=
    (GRHWeil.summable_mul_log_of_bounded_support (g := k) hB
      (fun n => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (2 * chi23 (n : ZMod 23)))).congr fun n => by
        dsimp only
        rw [chi23_conj, heven]
        ring
  unfold primeSum primeSum_chi primeTermQ
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun n => ?_
  rw [chi23_conj, heven, chi23_apply]
  unfold c23
  push_cast
  ring

/-! ## [T](2) The field's arithmetic side in the family's form -/

/-- **[T](2) THE FIELD'S ARITHMETIC SIDE IN THE FAMILY'S FORM**: for every `k` of the test class,
`field23Config.rhs k = poleTerm k − primeTermQ c23 k + famArch control k`: the control's pole term and archimedean term, the field's
prime weights. -/
theorem field23_rhs_fam {k : ℝ → ℂ} (hk : classK k) :
    field23Config.rhs k = poleTerm k - primeTermQ c23 k + ZQFamily.famArch ZQFamily.control k := by
  have hz : zetaWeilConfig.rhs k = poleTerm k - primeSum k + archTerm k := rfl
  have hc : (chiWeilConfig chi23 chi23_isPrimitive chi23_ne_one).rhs k = archTerm_chi chi23 k - primeSum_chi chi23 k := rfl
  rw [field23_rhs, hz, hc, ← arch_sum_23 hk.2.1 hk.2.2.1, ← prime_sum_23 hk]
  ring

/-- **[T](2), ITS COROLLARY**: the field's arithmetic side less the control's, as [T](0) writes it, is the difference of the prime terms
alone: `primeTermQ (famC control) k − primeTermQ c23 k`. -/
theorem field23_minus_control {k : ℝ → ℂ} (hk : classK k) :
    field23Config.rhs k - (poleTerm k - primeTermQ (ZQFamily.famC ZQFamily.control) k + ZQFamily.famArch ZQFamily.control k)
      = primeTermQ (ZQFamily.famC ZQFamily.control) k - primeTermQ c23 k := by
  rw [field23_rhs_fam hk]
  ring

/-- **[T](2), THE ONE SIGN IN THE FAMILY'S VOCABULARY**: `c23 n ≥ 0` at every `n`, and `famC control 48 < 0`. -/
theorem field23_one_sign_fam : (∀ n : ℕ, 0 ≤ c23 n) ∧ ZQFamily.famC ZQFamily.control 48 < 0 := by
  refine ⟨c23_nonneg, ?_⟩
  rw [ZQFamily.famC_control]
  exact Window.cQ_least_negative.1

/-- **[T](4)(ii), A CONTROL**: the right side of [T](2) with the archimedean term of the control's explicit formula since b326,
`archTermQ`, by `famArch_control` (Family.lean :192). -/
theorem field23_rhs_archTermQ {k : ℝ → ℂ} (hk : classK k) :
    field23Config.rhs k = poleTerm k - primeTermQ c23 k + archTermQ k := by
  rw [field23_rhs_fam hk, ZQFamily.famArch_control]

end Field23
end Schema
end SIDEExplicitFormula
