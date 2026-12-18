/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Formula.lean
THIS PROGRAMME'S WORK (act b831, ruling (R441)(4)(c), [T](3)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE EXPLICIT FORMULA AT `psiLam`, WITH NO POLE TERM, BY THE ROUTE THAT TAKES NO PREMISE, following FamMain.lean at v0.62
(`famZq_explicitFormula`, :123) with the full line of FullLine.lean (`psi_full_line_identity`) and the line of the coefficients of Lines.lean
(`psi_prime_side_line`) in the place of the form's. [T](3) (`psi_explicitFormula`): at an edge `3/2 + n` of `psiA`, for every even `k`,
twice continuously differentiable and of compact support,
  `famZeroSide (psiConfig hE) k = −primeTermQ (lc psiA) k + famArch control k`,
the coefficients cast as the family's own statement casts its own (`primeTermQ`, real coefficients). The archimedean term is the control's,
the two forms having one discriminant and one Gamma factor (Completed.lean `psi_famBase_eq`); `famArch_split` (FamMain.lean :57) is called at
the control as it stands. The steps: `psiFline_split` (the full-line integrand split on the line, by `logDeriv_psiLam`), then the family's
Gamma line and constant's line (`famGamma_line_shift`, `famConductor_line_shift`, FamLines.lean :193, :327, column (A)) as they stand.
THE CONTROL OF [T](5)(ii), CITED AND NOT PROVED A SECOND TIME: the family's own formula at the control, `famZq_explicitFormula` (FamMain.lean
:123) at `Q = control`, reads `famZeroSide (famZeroConfig control _ hE) k = poleTerm k − primeTermQ (famC control) k + famArch control k`;
the statement here differs from it in the pole term, absent here (no term at `0` or at `1`, `psiLam` being entire), and in the
coefficients (`lc psiA` here, `famC control` there), and agrees with it in the archimedean term `famArch control k`.
In the place of the census's rows (relay data/b825_census.txt :236, :237, :240); :238 and :239 (`famHfn_zero_eq`, `famHfn_one_eq`, the pole
values) have no counterpart.
No theorem here takes a hypothesis that is a statement about the function. The hypotheses bound are the variables, an edge
(`SignedEdge`, Edge.lean :45) and the test function with its class.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann
Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.FullLine
import SIDEExplicitFormula.Schema.ZQ.EF.FamMain

open Complex Topology Filter Set MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily ZQ.MultLogDeriv Zeta23 Zeta23.WeilEF

/-- **The split of the full-line integrand** on `Re s = c ≥ E`, `E` an edge, `k` even. -/
theorem psiFline_split {E : ℝ} (hE : SignedEdge psiA E) {k : ℝ → ℂ}
    (heven : ∀ x : ℝ, k (-x) = k x) {c : ℝ} (hc : E ≤ c) (t : ℝ) :
    psiFline k c t
      = (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * Complex.digamma ((c : ℂ) + t * I)
        + 2 * (Hfn k ((c : ℂ) + t * I) * logDeriv psiFn ((c : ℂ) + t * I))
        + Hfn k ((c : ℂ) + t * I) * (-(2 * (Real.log (famLam ZQFamily.control) : ℂ))) := by
  have hc1 : 1 < c := lt_of_lt_of_le hE.1 hc
  have hmir : (fun u => k (-u)) = k := funext heven
  have hrefl : Hfn k (1 - c - t * I) = Hfn k ((c : ℂ) + t * I) := by
    rw [Hfn_mirror k c t, hmir]
  have hre : ((c : ℂ) + t * I).re = c := by simp
  have hz := psiFn_ne_zero_of_edge_le hE (s := (c : ℂ) + t * I) (by rw [hre]; exact hc)
  simp only [psiFline]
  rw [logDeriv_psiLam (by rw [hre]; linarith) hz, hrefl]
  ring

/-- **[T](3) THE EXPLICIT FORMULA AT `psiLam`, NO POLE TERM**, at the edge `3/2 + n`: for `k ∈ C_c²` even,
`famZeroSide (psiConfig hE) k = −primeTermQ (lc psiA) k + famArch control k`. -/
theorem psi_explicitFormula (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) :
    ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k → (∀ x : ℝ, k (-x) = k x) →
      famZeroSide (psiConfig hE) k = -primeTermQ (lc psiA) k + famArch ZQFamily.control k := by
  intro k hk hkc heven
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 / 2 + (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l = -(2 * (Real.log (famLam ZQFamily.control) : ℂ)) := ⟨_, rfl⟩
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
  have hF : ∀ t : ℝ, psiFline k c t
      = (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * Complex.digamma ((c : ℂ) + t * I)
        + 2 * (Hfn k ((c : ℂ) + t * I) * logDeriv psiFn ((c : ℂ) + t * I))
        + Hfn k ((c : ℂ) + t * I) * l := fun t => by
    rw [hl]
    exact psiFline_split hE heven hcE t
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
  have hLzc : Continuous (fun t : ℝ => logDeriv psiFn ((c : ℂ) + t * I)) := by
    have h3 : Continuous (fun t : ℝ => logDeriv psiLam ((c : ℂ) + t * I) + (Real.log (famLam ZQFamily.control) : ℂ)
        - Complex.digamma ((c : ℂ) + t * I)) :=
      ((psi_continuous_logDeriv_psiLam_line n hE hc).add continuous_const).sub hPc
    refine h3.congr fun t => ?_
    show logDeriv psiLam ((c : ℂ) + t * I) + (Real.log (famLam ZQFamily.control) : ℂ) - Complex.digamma ((c : ℂ) + t * I)
      = logDeriv psiFn ((c : ℂ) + t * I)
    have hre : ((c : ℂ) + t * I).re = c := by simp
    have hz := psiFn_ne_zero_of_edge_le hE (s := (c : ℂ) + t * I) (by rw [hre]; exact hcE)
    rw [logDeriv_psiLam (by rw [hre]; linarith) hz]
    ring
  obtain ⟨M, hM0, hM⟩ := psi_norm_logDeriv_psiFn_line_le hE hcE
  have iP : Integrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * logDeriv psiFn ((c : ℂ) + t * I)) :=
    GRHWeil.integrable_mul_of_decay_log hH1c hC0 hb1 hLzc hM0 le_rfl
      (fun t => by rw [zero_mul, add_zero]; exact hM t)
  have i2P : Integrable (fun t : ℝ => 2 * (Hfn k ((c : ℂ) + t * I) * logDeriv psiFn ((c : ℂ) + t * I))) :=
    iP.const_mul 2
  have iL : Integrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * l) :=
    GRHWeil.integrable_mul_of_decay_log (ψ := fun _ : ℝ => l) hH1c hC0 hb1 continuous_const
      (norm_nonneg l) le_rfl (fun t => by simp)
  -- the full-line integral split
  have hsplit : ∫ t : ℝ, psiFline k c t
      = (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * Complex.digamma ((c : ℂ) + t * I))
        + 2 * (∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * logDeriv psiFn ((c : ℂ) + t * I))
        + ∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * l := by
    have i12 : Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * Complex.digamma ((c : ℂ) + t * I)
        + 2 * (Hfn k ((c : ℂ) + t * I) * logDeriv psiFn ((c : ℂ) + t * I))) := iG.add i2P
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
  have ePr := psi_prime_side_line hE hk hkc (c := c) hcE
  have h2 : (∫ t : ℝ, Hfn k (c + t * I) * (-logDeriv psiFn (c + t * I)))
      = -∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * logDeriv psiFn ((c : ℂ) + t * I) := by
    rw [← integral_neg]
    congr 1
    funext t
    ring
  rw [h2] at ePr
  have eS : primeTermQ (lc psiA) k
      = 2 * ∑' m : ℕ, psiCc m * ((1 / Real.sqrt m : ℝ) : ℂ) * k (Real.log m) := by
    unfold primeTermQ
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    show ((lc psiA m / Real.sqrt m : ℝ) : ℂ) * (2 * k (Real.log m))
      = 2 * (((lc psiA m : ℝ) : ℂ) * ((1 / Real.sqrt m : ℝ) : ℂ) * k (Real.log m))
    push_cast
    ring
  -- the archimedean side
  have earch := famArch_split ZQFamily.control hk hkc
  rw [← hl] at earch
  -- assemble
  have hfull := psi_full_line_identity n hE hk hkc hc
  rw [hsplit, eG, eN] at hfull
  have hzero : famZeroSide (psiConfig hE) k
      = ∑' ρ : (psiConfig hE).carrier, ((psiConfig hE).mult ρ : ℂ) * Hfn k ρ := rfl
  rw [hzero, eS, earch]
  linear_combination -hfull - 2 * ePr

end Field23
end Schema
end SIDEExplicitFormula
