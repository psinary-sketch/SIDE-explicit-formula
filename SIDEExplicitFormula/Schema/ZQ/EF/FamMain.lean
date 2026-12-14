/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamMain.lean
THIS PROGRAMME'S WORK (act b802, ruling (R412)(4)(d), the plan's group 10b, the build T1-e of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE EXPLICIT FORMULA FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, following Main.lean (the control, `c = 6`), assembled at the abscissa
`3/2 + n`, an edge of the form, from FamFullLine.lean (the full line), FamLines.lean (the line of the coefficients, the gamma line, the
constant's line and the bracket) and the completed function's split (`logDeriv_famXi`). In named steps:
* `famFline_split`: on `Re s = c ≥ E`, `k` even, the full-line integrand is `(H + H̃)·ψ + 2·H·Z'/Z − 2 log(famLam Q)·H`.
* `famArch_split`: the form's archimedean term is `(1/2π)(∫ h·(ψ(1/2 + ir) + ψ(1/2 − ir)) − 2 log(famLam Q)·∫ h)`.
* `famHfn_zero_eq`, `famHfn_one_eq`: the pole values `H(0) = h(i/2)`, `H(1) = h(−i/2)`.
* [T](4) `famZq_explicitFormula`: at every edge `3/2 + n`, `FamExplicitFormula Q (famZeroConfig Q hShape hE) (famC Q)`.
* [T](5) THE ACT'S ONE TARGET STATEMENT, `familyBody_of_a_one_b_one`: `(Q : BinForm) → Q.a = 1 → Q.b = 1 → FamilyBody Q`, read at
  `famZqFn Q`, the configuration of FamZeros.lean at the edge `exists_famEdge_nat` gives, the count of FamCount.lean, the coefficients
  `famC Q` with their series on `Re s ≥ 3/2 + n` (FamLogDeriv.lean) and [T](4).
The definitions of Family.lean are used as they stand. A formula of a premise, proved as it stands: nothing here locates a zero or
proves RH, GRH or any Hypothesis for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
SINCE ACT b808 ((R418)(4)(c), [T](3), [T](5), design (A)): the explicit formula (`famZq_explicitFormula`) takes `famR Q 1 ≠ 0` beside
the bundle; `familyBody_of_shape` keeps its words, the bundle now the eight fields that hold at every form, and its fourth clause takes the
hypothesis from FamilyBody's own antecedent `famR Q 1 ≠ 0 → ...` (Family.lean :146); `familyBody_of_a_one_b_one` stands word for word.
-/
import SIDEExplicitFormula.Schema.ZQ.FamCount
import SIDEExplicitFormula.Schema.ZQ.FamLogDeriv
import SIDEExplicitFormula.Schema.ZQ.EF.FamLines
import SIDEExplicitFormula.Schema.ZQ.EF.FamFullLine

open Complex Topology Filter Set MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

open Zeta23 Zeta23.WeilEF

/-- **Step 1. The split of the full-line integrand** on `Re s = c ≥ E`, `E` an edge, `k` even. -/
theorem famFline_split {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) {k : ℝ → ℂ}
    (heven : ∀ x : ℝ, k (-x) = k x) {c : ℝ} (hc : E ≤ c) (t : ℝ) :
    famFline Q hShape k c t
      = (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * Complex.digamma ((c : ℂ) + t * I)
        + 2 * (Hfn k ((c : ℂ) + t * I) * logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I))
        + Hfn k ((c : ℂ) + t * I) * (-(2 * (Real.log (famLam Q) : ℂ))) := by
  have hc1 : 1 < c := lt_of_lt_of_le hE.1 hc
  have hmir : (fun u => k (-u)) = k := funext heven
  have hrefl : Hfn k (1 - c - t * I) = Hfn k ((c : ℂ) + t * I) := by
    rw [Hfn_mirror k c t, hmir]
  have hre : ((c : ℂ) + t * I).re = c := by simp
  have hz := famZqFn_ne_zero_of_edge_le hShape hE ((c : ℂ) + t * I) (by rw [hre]; exact hc)
  simp only [famFline]
  rw [logDeriv_famXi hShape (by rw [hre]; linarith) (ZQ.EF.line_ne_one hc1 t) hz, hrefl]
  ring

/-- **Step 2. The archimedean term split** for the form: `(1/2π)(∫ h·(ψ(1/2 + ir) + ψ(1/2 − ir)) + (∫ h)·(−2 log famLam Q))`. -/
theorem famArch_split (Q : BinForm) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    famArch Q k
      = (1 / (2 * Real.pi) : ℂ) * ((∫ r : ℝ, paperFT k r
          * (Complex.digamma (1 / 2 + r * I) + Complex.digamma (1 / 2 - r * I)))
        + (∫ r : ℝ, paperFT k r) * (-(2 * (Real.log (famLam Q) : ℂ)))) := by
  obtain ⟨C, hC0, hC⟩ := norm_Hfn_le hk hkc
  obtain ⟨CG, hCG, hψ⟩ := GRHWeil.digamma_growth_strip_wide
  have hcont_h : Continuous (fun r : ℝ => paperFT k r) :=
    (differentiable_paperFT hk.continuous hkc).continuous.comp Complex.continuous_ofReal
  have hbh : ∀ r : ℝ, ‖paperFT k r‖ ≤ C / (1 + r ^ 2) := fun r => by
    rw [GRHWeil.paperFT_eq_Hfn_half]
    exact hC _ r (by norm_num) (by norm_num)
  have hcp : Continuous (fun r : ℝ => (1 / 2 : ℂ) + r * I) := by fun_prop
  have hcm : Continuous (fun r : ℝ => (1 / 2 : ℂ) - r * I) := by fun_prop
  have hPp := ZQ.EF.continuous_digamma_comp hcp (fun r => by norm_num)
  have hPm := ZQ.EF.continuous_digamma_comp hcm (fun r => by norm_num)
  have hψb : ∀ r : ℝ, ‖Complex.digamma (1 / 2 + r * I) + Complex.digamma (1 / 2 - r * I)‖
      ≤ 0 + 2 * CG * Real.log (2 + |r|) := by
    intro r
    have rp : ((1 / 2 : ℂ) + r * I).re = 1 / 2 := by norm_num
    have rm : ((1 / 2 : ℂ) - r * I).re = 1 / 2 := by norm_num
    have ip : ((1 / 2 : ℂ) + r * I).im = r := by norm_num
    have im : ((1 / 2 : ℂ) - r * I).im = -r := by norm_num
    have h1 := hψ ((1 / 2 : ℂ) + r * I) (by rw [rp]; norm_num) (by rw [rp]; norm_num)
    have h3 := hψ ((1 / 2 : ℂ) - r * I) (by rw [rm]; norm_num) (by rw [rm]; norm_num)
    rw [ip] at h1
    rw [im, abs_neg] at h3
    calc ‖Complex.digamma (1 / 2 + r * I) + Complex.digamma (1 / 2 - r * I)‖
        ≤ ‖Complex.digamma (1 / 2 + r * I)‖ + ‖Complex.digamma (1 / 2 - r * I)‖ := norm_add_le _ _
      _ ≤ CG * Real.log (2 + |r|) + CG * Real.log (2 + |r|) := add_le_add h1 h3
      _ = 0 + 2 * CG * Real.log (2 + |r|) := by ring
  have iΓh : Integrable (fun r : ℝ => paperFT k r
      * (Complex.digamma (1 / 2 + r * I) + Complex.digamma (1 / 2 - r * I))) :=
    GRHWeil.integrable_mul_of_decay_log hcont_h hC0 hbh (hPp.add hPm) le_rfl
      (by positivity : (0 : ℝ) ≤ 2 * CG) hψb
  have iNh : Integrable (fun r : ℝ => paperFT k r * (-(2 * (Real.log (famLam Q) : ℂ)))) :=
    GRHWeil.integrable_mul_of_decay_log (ψ := fun _ : ℝ => -(2 * (Real.log (famLam Q) : ℂ))) hcont_h hC0 hbh
      continuous_const (norm_nonneg (-(2 * (Real.log (famLam Q) : ℂ)))) le_rfl (fun r => by simp)
  have hbr : ∀ r : ℝ, paperFT k r * (famBracket Q r : ℂ)
      = paperFT k r * (Complex.digamma (1 / 2 + r * I) + Complex.digamma (1 / 2 - r * I))
        + paperFT k r * (-(2 * (Real.log (famLam Q) : ℂ))) := by
    intro r
    rw [← famZq_bracket Q r]
    ring
  have hcast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by simp
  unfold famArch
  rw [hcast, integral_congr_ae (Eventually.of_forall hbr), integral_add iΓh iNh, integral_mul_const]

/-- **Step 3. The pole value at 0**: `H(0) = h(i/2)`. -/
theorem famHfn_zero_eq (k : ℝ → ℂ) : Hfn k 0 = paperFT k (I / 2) := by
  unfold Hfn
  congr 1
  rw [div_eq_iff Complex.I_ne_zero, div_mul_eq_mul_div, Complex.I_mul_I]
  norm_num

/-- **Step 3. The pole value at 1**: `H(1) = h(−i/2)`. -/
theorem famHfn_one_eq (k : ℝ → ℂ) : Hfn k 1 = paperFT k (-I / 2) := by
  unfold Hfn
  congr 1
  rw [div_eq_iff Complex.I_ne_zero]
  rw [show (-I / 2) * I = -(I * I) / 2 by ring, Complex.I_mul_I]
  norm_num

/-- **[T](4) THE EXPLICIT FORMULA FOR THE FORM** at the edge `3/2 + n`: for `k ∈ C_c²` even,
`famZeroSide (famZeroConfig Q hShape hE) k = poleTerm k − primeTermQ (famC Q) k + famArch Q k`. Main.lean :25's assembly at
`c = 3/2 + n`. -/
theorem famZq_explicitFormula {Q : BinForm} (hShape : FamShape Q) (hQ1 : famR Q 1 ≠ 0) (n : ℕ) (hE : FamEdge Q (3 / 2 + n)) :
    FamExplicitFormula Q (famZeroConfig Q hShape hE) (famC Q) := by
  refine ⟨fun k hk hkc heven => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 / 2 + (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l = -(2 * (Real.log (famLam Q) : ℂ)) := ⟨_, rfl⟩
  have hc1 : 1 < c := by rw [hc]; linarith
  have hcE : 3 / 2 + (n : ℝ) ≤ c := hc.ge
  have hmir : (fun u => k (-u)) = k := funext heven
  have hrefl : ∀ t : ℝ, Hfn k (1 - c - t * I) = Hfn k ((c : ℂ) + t * I) := fun t => by
    rw [Hfn_mirror k c t, hmir]
  obtain ⟨C, hC0, hC⟩ := famHfn_decay hk hkc n
  have hb1 : ∀ t : ℝ, ‖Hfn k ((c : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2) := fun t => hC c t (by linarith) (by linarith)
  have hb2 : ∀ t : ℝ, ‖Hfn k (1 - c - t * I)‖ ≤ C / (1 + t ^ 2) := fun t => by
    rw [hrefl]
    exact hb1 t
  have hH1c : Continuous (fun t : ℝ => Hfn k ((c : ℂ) + t * I)) := continuous_Hfn_line hk hkc c
  have hH2c : Continuous (fun t : ℝ => Hfn k (1 - c - t * I)) := continuous_Hfn_reflect hk hkc c
  -- the split of the line's integrand
  have hF : ∀ t : ℝ, famFline Q hShape k c t
      = (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * Complex.digamma ((c : ℂ) + t * I)
        + 2 * (Hfn k ((c : ℂ) + t * I) * logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I))
        + Hfn k ((c : ℂ) + t * I) * l := fun t => by
    rw [hl]
    exact famFline_split hShape hE heven hcE t
  -- integrability of the parts
  obtain ⟨CG, hCG, hψ⟩ := famDigamma_growth n
  have hPc : Continuous (fun t : ℝ => Complex.digamma ((c : ℂ) + t * I)) :=
    ZQ.EF.continuous_digamma_comp (by fun_prop) (fun t => by simp; linarith)
  have hPb : ∀ t : ℝ, ‖Complex.digamma ((c : ℂ) + t * I)‖ ≤ CG * Real.log (2 + |t|) := fun t => by
    have h := hψ ((c : ℂ) + t * I) (by simp; linarith) (by simp; linarith)
    rw [show ((c : ℂ) + t * I).im = t by simp] at h
    exact h
  have iG : Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
      * Complex.digamma ((c : ℂ) + t * I)) := by
    refine GRHWeil.integrable_mul_of_decay_log (hH1c.add hH2c) (C := 2 * C) (by positivity) (fun t => ?_)
      hPc le_rfl hCG.le (fun t => by rw [zero_add]; exact hPb t)
    calc ‖Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)‖
        ≤ ‖Hfn k ((c : ℂ) + t * I)‖ + ‖Hfn k (1 - c - t * I)‖ := norm_add_le _ _
      _ ≤ C / (1 + t ^ 2) + C / (1 + t ^ 2) := add_le_add (hb1 t) (hb2 t)
      _ = 2 * C / (1 + t ^ 2) := by ring
  have hLzc : Continuous (fun t : ℝ => logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I)) := by
    have h3 : Continuous (fun t : ℝ => logDeriv (famXi Q hShape) ((c : ℂ) + t * I) + (Real.log (famLam Q) : ℂ)
        - Complex.digamma ((c : ℂ) + t * I)) :=
      ((famContinuous_logDeriv_famXi_line hShape n hE hc).add continuous_const).sub hPc
    refine h3.congr fun t => ?_
    show logDeriv (famXi Q hShape) ((c : ℂ) + t * I) + (Real.log (famLam Q) : ℂ) - Complex.digamma ((c : ℂ) + t * I)
      = logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I)
    have hre : ((c : ℂ) + t * I).re = c := by simp
    have hz := famZqFn_ne_zero_of_edge_le hShape hE ((c : ℂ) + t * I) (by rw [hre]; exact hcE)
    rw [logDeriv_famXi hShape (by rw [hre]; linarith) (ZQ.EF.line_ne_one hc1 t) hz]
    ring
  obtain ⟨M, hM0, hM⟩ := famNorm_logDeriv_zqFn_line_le hShape hQ1 hE hcE
  have iP : Integrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I)) :=
    GRHWeil.integrable_mul_of_decay_log hH1c hC0 hb1 hLzc hM0 le_rfl
      (fun t => by rw [zero_mul, add_zero]; exact hM t)
  have i2P : Integrable (fun t : ℝ => 2 * (Hfn k ((c : ℂ) + t * I) * logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I))) :=
    iP.const_mul 2
  have iL : Integrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * l) :=
    GRHWeil.integrable_mul_of_decay_log (ψ := fun _ : ℝ => l) hH1c hC0 hb1 continuous_const
      (norm_nonneg l) le_rfl (fun t => by simp)
  -- the full-line integral split
  have hsplit : ∫ t : ℝ, famFline Q hShape k c t
      = (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * Complex.digamma ((c : ℂ) + t * I))
        + 2 * (∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I))
        + ∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * l := by
    have i12 : Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * Complex.digamma ((c : ℂ) + t * I)
        + 2 * (Hfn k ((c : ℂ) + t * I) * logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I))) := iG.add i2P
    rw [integral_congr_ae (Eventually.of_forall hF), integral_add i12 iL, integral_add iG i2P,
      integral_const_mul]
  -- the Gamma part
  have eG := famGamma_line_shift hk hkc n hc1 hc.le
  -- the constant part, on the critical line
  have eN : (∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * l) = (∫ r : ℝ, paperFT k r) * l := by
    rw [integral_mul_const, ← famConductor_line_shift hk hkc n (c := c) (by linarith) (by linarith)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => (hrefl t).symm)
  -- the line of the coefficients
  have ePr := famZq_prime_side_line hShape hQ1 hE hk hkc (c := c) hcE
  have h2 : (∫ t : ℝ, Hfn k (c + t * I) * (-logDeriv (famZqFn Q hShape) (c + t * I)))
      = -∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * logDeriv (famZqFn Q hShape) ((c : ℂ) + t * I) := by
    rw [← integral_neg]
    congr 1
    funext t
    ring
  rw [h2] at ePr
  have eS : primeTermQ (famC Q) k
      = 2 * ∑' m : ℕ, famCc Q m * ((1 / Real.sqrt m : ℝ) : ℂ) * k (Real.log m) := by
    unfold primeTermQ
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    show ((famC Q m / Real.sqrt m : ℝ) : ℂ) * (2 * k (Real.log m))
      = 2 * (((famC Q m : ℝ) : ℂ) * ((1 / Real.sqrt m : ℝ) : ℂ) * k (Real.log m))
    push_cast
    ring
  -- the archimedean side
  have earch := famArch_split Q hk hkc
  rw [← hl] at earch
  -- assemble
  have hfull := famZq_full_line_identity hShape hQ1 n hE hk hkc hc
  rw [hsplit, eG, eN] at hfull
  have hzero : famZeroSide (famZeroConfig Q hShape hE) k
      = ∑' ρ : (famZeroConfig Q hShape hE).carrier, ((famZeroConfig Q hShape hE).mult ρ : ℂ) * Hfn k ρ := rfl
  rw [hzero, eS, earch]
  unfold B321.poleTerm
  rw [← famHfn_zero_eq, ← famHfn_one_eq]
  linear_combination -hfull - 2 * ePr

/-- **b804 [T](4) THE ACT'S ONE TARGET STATEMENT** ((R414)(4)(d)): for every form `Q` that meets the bundle `FamShape Q`
(FamShape.lean), the body of the family's statement holds: `famZqFn Q` with the configuration of FamZeros.lean at an edge `3/2 + n`
(`exists_famEdge_nat`), the continuation, the zeros, the count, and the coefficients `famC Q` with their series equal to `−Z'/Z` on
`Re s ≥ 3/2 + n` and the explicit formula. The proof is v0.56's proof of `familyBody_of_a_one_b_one` with the bundle in the pair's place.
A theorem with hypotheses on the form; at this act they are proved for the forms `x² + xy + cy²` alone ([T](2)). -/
theorem familyBody_of_shape : (Q : BinForm) → FamShape Q → FamilyBody Q := by
  intro Q hShape
  obtain ⟨n, hE⟩ := exists_famEdge_nat hShape
  unfold FamilyBody
  exact ⟨famZqFn Q hShape, famZeroConfig Q hShape hE, famZqFn_continuation hShape, famZeros_holds Q hShape hE,
    famCount_holds hShape n hE,
    fun hQ1 => ⟨famC Q, ⟨_, famZqFn_logDeriv_of_edge hShape hQ1 hE⟩, famZq_explicitFormula hShape hQ1 n hE⟩⟩

/-- **[T](5) of b802, THE THEOREM OF TIER 1 AGAIN** ((R414)(4)(d), b804 [T](5)): for every form `Q` of Family.lean with `a = 1` and
`b = 1`, that is every `x² + xy + cy²` with `c ≥ 1`, the body of the family's statement holds; its statement v0.56's unaltered, now by
`familyBody_of_shape` at Tier 1's supply `famShape_of_a_one_b_one`. -/
theorem familyBody_of_a_one_b_one : (Q : BinForm) → Q.a = 1 → Q.b = 1 → FamilyBody Q :=
  fun Q ha hb => familyBody_of_shape Q (famShape_of_a_one_b_one ha hb)

end ZQFamily
end Schema
end SIDEExplicitFormula
