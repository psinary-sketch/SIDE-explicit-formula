/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Growth.lean
THIS PROGRAMME'S WORK (act b830, ruling (R440)(4)(a), [T](1)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE GROWTH IN VERTICAL STRIPS OF `psiFn` (Completed.lean :48), BY THE ROUTE THAT TAKES NO PREMISE, following FamGrowth.lean at v0.62
with the function of the series in the place of the family's entire multiple. `psiFn` is entire as it stands, so no factor `1 − s` is
put in (the leads of [T](6)(i)), and the exponent is `2n + 2`, one less than the family's `2n + 3`.
  (i) THE FUNCTIONAL EQUATION OF `psiFn` in the form of the family's `famFE` (FamGrowth.lean :63): `B^{−z} Γ(z) psiFn(z) =
      B^{−(1−z)} Γ(1−z) psiFn(1−z)` wherever `Γ(z)` and `Γ(1 − z)` are not `0` (`psiFn_FE`), from `psiLam_one_sub`.
  (ii) THE LEFT LINE `Re s = −1/2 − n`, from the right line `Re s = 3/2 + n` (`psiFn_norm_bounds`, Edge.lean :180) through (i) and
      the family's gamma statements as they stand (`psiFn_left`, `psiFn_right`).
  (iii) THE ORDER IN THE STRIP, `exp(π|t|)` times a polynomial, from each form's `Λ₀` bounded on vertical strips (`famLam0_bounded`,
      FamGrowth.lean :85), `psiLam` being linear in the pair (`psiLam_bounded`, `psiFn_strip_bound`).
  (iv) THE STATEMENT, by Phragmén–Lindelöf between the two lines (`psiFn_growth`, `psi_exists_growth`): at every edge `3/2 + n` of
      `psiA` there is `M ≥ 0` with `|psiFn(s)| ≤ M |s + famShift n|^{2n+2}` on `Re s ≥ −1/2 − n`.
  THE CONTROL OF [T](5)(i): every bound is stated of `psiFn` of Completed.lean, and of no function defined anew.
No theorem here takes a hypothesis that is a statement about the function: no Euler product, no multiplicativity, no value or
nonvanishing at `0` or at `1`, nothing on the real axis. The hypotheses bound are the variables, an edge (`SignedEdge`, Edge.lean :45)
and, where the family's own gamma statement binds one, a bound `1 ≤ |Im s|`.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann
Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Edge
import SIDEExplicitFormula.Schema.ZQ.FamGrowth

open scoped ComplexConjugate

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily

/-! ## (i) The functional equation of `psiFn` -/

/-- The base to a complex power is never `0`. -/
theorem psi_cpow_ne_zero (s : ℂ) : famBase ZQFamily.control ^ s ≠ 0 := fun h =>
  famBase_ne ZQFamily.control ((Complex.cpow_eq_zero_iff _ _).mp h).1

/-- `B^{−s} Γ(s) psiFn(s) = psiLam(s)` wherever `Γ(s)` is not `0`. -/
theorem psi_cpow_mul_psiFn {s : ℂ} (hG : Complex.Gamma s ≠ 0) :
    famBase ZQFamily.control ^ (-s) * Complex.Gamma s * psiFn s = psiLam s := by
  have e : famBase ZQFamily.control ^ (-s) * famBase ZQFamily.control ^ s = 1 := by
    rw [Complex.cpow_neg]
    exact inv_mul_cancel₀ (psi_cpow_ne_zero s)
  unfold psiFn
  calc famBase ZQFamily.control ^ (-s) * Complex.Gamma s
        * (famBase ZQFamily.control ^ s * ((Complex.Gamma s)⁻¹ * psiLam s))
      = (famBase ZQFamily.control ^ (-s) * famBase ZQFamily.control ^ s)
        * (Complex.Gamma s * (Complex.Gamma s)⁻¹) * psiLam s := by ring
    _ = psiLam s := by
        rw [e, mul_inv_cancel₀ hG]
        ring

/-- **(i) THE FUNCTIONAL EQUATION OF `psiFn`**, in the form of the family's `famFE`, wherever `Γ(z)` and `Γ(1 − z)` are not `0`. -/
theorem psiFn_FE {z : ℂ} (hG : Complex.Gamma z ≠ 0) (hG' : Complex.Gamma (1 - z) ≠ 0) :
    famBase ZQFamily.control ^ (-z) * Complex.Gamma z * psiFn z
      = famBase ZQFamily.control ^ (-(1 - z)) * Complex.Gamma (1 - z) * psiFn (1 - z) := by
  rw [psi_cpow_mul_psiFn hG, psi_cpow_mul_psiFn hG', psiLam_one_sub]

/-! ## (ii) The two lines -/

theorem psi_absTail_nonneg (σ : ℝ) : 0 ≤ absTail psiA σ :=
  tsum_nonneg (fun k => absTailTerm_nonneg psiA σ k)

/-- **(ii)** The right line: `|psiFn(s)| ≤ (1 + absTail psiA E) |s + 2n + 2|^{2n+2}` on `Re s ≥ E = 3/2 + n`. -/
theorem psiFn_right (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) {s : ℂ} (hs : 3 / 2 + (n : ℝ) ≤ s.re) :
    ‖psiFn s‖ ≤ (1 + absTail psiA (3 / 2 + n)) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : -1 / 2 - (n : ℝ) ≤ s.re := by linarith
  have hP : 1 ≤ ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) := one_le_pow₀ (one_le_norm_famShift n h1)
  have hb := (psiFn_norm_bounds hE s hs).2.1
  have hT := psi_absTail_nonneg (3 / 2 + (n : ℝ))
  calc ‖psiFn s‖ ≤ 1 + absTail psiA (3 / 2 + n) := hb
    _ = (1 + absTail psiA (3 / 2 + n)) * 1 := (mul_one _).symm
    _ ≤ (1 + absTail psiA (3 / 2 + n)) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) :=
        mul_le_mul_of_nonneg_left hP (by linarith)

/-- **(ii)** The left line `Re s = −1/2 − n`, read off the right line by (i): `1 − s = s̄ + (2n + 2)`. -/
theorem psiFn_left (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) {s : ℂ} (hs : s.re = -1 / 2 - (n : ℝ)) :
    ‖psiFn s‖ ≤ famLam ZQFamily.control ^ (-(2 + 2 * (n : ℝ))) * (1 + absTail psiA (3 / 2 + n))
      * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero (fun m e => by
    have h2 : s.re = -(m : ℝ) := by
      rw [e]
      simp
    have h3 : (2 : ℝ) * (m : ℝ) = 2 * (n : ℝ) + 1 := by linarith
    have h4 : 2 * m = 2 * n + 1 := by exact_mod_cast h3
    omega)
  have hre1 : (1 - s).re = 3 / 2 + (n : ℝ) := by
    rw [Complex.sub_re, Complex.one_re, hs]
    ring
  have hG' : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [hre1]
    linarith)
  have hfe := psiFn_FE hG hG'
  have hc : 1 - s = conj s + ((2 * n + 2 : ℕ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.conj_re, Complex.natCast_re, hs]
      push_cast
      ring
    · rw [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.conj_im, Complex.natCast_im]
      ring
  have hne' : ∀ j : ℕ, j < 2 * n + 2 → conj s + (j : ℂ) ≠ 0 := fun j _ h => by
    have h2 := congrArg Complex.re h
    rw [Complex.add_re, Complex.conj_re, Complex.natCast_re, hs, Complex.zero_re] at h2
    have h3 : (2 : ℝ) * (j : ℝ) = 2 * (n : ℝ) + 1 := by linarith
    have h4 : 2 * j = 2 * n + 1 := by exact_mod_cast h3
    omega
  have hle' : ∀ j : ℕ, j < 2 * n + 2 → ‖conj s + (j : ℂ)‖ ≤ ‖s + (famShift n : ℂ)‖ := fun j hj => by
    have e : conj s + (j : ℂ) = conj (s + (j : ℂ)) := by rw [map_add, map_natCast]
    rw [e, Complex.norm_conj]
    exact norm_add_nat_le_famShift n hs hj
  have hg := famGamma_add_nat_le (norm_nonneg (s + (famShift n : ℂ))) (2 * n + 2) hne' hle'
  rw [Complex.Gamma_conj, Complex.norm_conj] at hg
  have hGam : ‖Complex.Gamma (1 - s)‖ ≤ ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) * ‖Complex.Gamma s‖ := by
    rw [hc]
    exact hg
  have hqs : ‖famBase ZQFamily.control ^ (-s)‖ = famLam ZQFamily.control ^ (1 / 2 + (n : ℝ)) := by
    rw [famBase_cpow_norm, Complex.neg_re, hs]
    congr 1
    ring
  have hq1 : ‖famBase ZQFamily.control ^ (-(1 - s))‖ = famLam ZQFamily.control ^ (-(3 / 2 + (n : ℝ))) := by
    rw [famBase_cpow_norm, Complex.neg_re, hre1]
  have hAB : famLam ZQFamily.control ^ (-(3 / 2 + (n : ℝ)))
      = famLam ZQFamily.control ^ (1 / 2 + (n : ℝ)) * famLam ZQFamily.control ^ (-(2 + 2 * (n : ℝ))) := by
    rw [← Real.rpow_add (famLam_pos ZQFamily.control)]
    congr 1
    ring
  have hN := congrArg norm hfe
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hqs, hq1, hAB] at hN
  have hApos : 0 < famLam ZQFamily.control ^ (1 / 2 + (n : ℝ)) := Real.rpow_pos_of_pos (famLam_pos ZQFamily.control) _
  have hGpos : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr hG
  have hXL : 0 ≤ famLam ZQFamily.control ^ (1 / 2 + (n : ℝ)) * famLam ZQFamily.control ^ (-(2 + 2 * (n : ℝ))) :=
    mul_nonneg hApos.le (Real.rpow_nonneg (famLam_pos ZQFamily.control).le _)
  have hZ1 : ‖psiFn (1 - s)‖ ≤ 1 + absTail psiA (3 / 2 + n) := (psiFn_norm_bounds hE (1 - s) hre1.ge).2.1
  refine le_of_mul_le_mul_left ?_ (mul_pos hApos hGpos)
  rw [hN]
  calc famLam ZQFamily.control ^ (1 / 2 + (n : ℝ)) * famLam ZQFamily.control ^ (-(2 + 2 * (n : ℝ)))
        * ‖Complex.Gamma (1 - s)‖ * ‖psiFn (1 - s)‖
      ≤ famLam ZQFamily.control ^ (1 / 2 + (n : ℝ)) * famLam ZQFamily.control ^ (-(2 + 2 * (n : ℝ)))
          * (‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) * ‖Complex.Gamma s‖) * (1 + absTail psiA (3 / 2 + n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hGam hXL) hZ1 (norm_nonneg _)
          (mul_nonneg hXL (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)))
    _ = famLam ZQFamily.control ^ (1 / 2 + (n : ℝ)) * ‖Complex.Gamma s‖ * (famLam ZQFamily.control ^ (-(2 + 2 * (n : ℝ)))
          * (1 + absTail psiA (3 / 2 + n)) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2)) := by ring

/-! ## (iii) The strip -/

/-- **(iii)** `psiLam` is bounded on every vertical strip, each form's `Λ₀` being bounded there. -/
theorem psiLam_bounded (a b : ℝ) (hab : a ≤ b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖psiLam s‖ ≤ L := by
  obtain ⟨L1, hL1⟩ := famLam0_bounded (famShape_all ZQFamily.control) a b
  obtain ⟨L2, hL2⟩ := famLam0_bounded (famShape_all formTwoOneThree) a b
  have h2 : ‖(2 : ℂ)‖ = 2 := by
    first
      | exact Complex.norm_two
      | norm_num
      | simp
  have hP : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖psiLam s‖ ≤ (L1 + L2) / 2 := by
    intro s ha hb
    have hn : ‖psiLam s‖ = ‖(famPair ZQFamily.control (famShape_all ZQFamily.control)).Λ₀ s -
        (famPair formTwoOneThree (famShape_all formTwoOneThree)).Λ₀ s‖ / 2 := by
      unfold psiLam
      rw [norm_div, h2]
    rw [hn]
    have e1 := norm_sub_le ((famPair ZQFamily.control (famShape_all ZQFamily.control)).Λ₀ s)
      ((famPair formTwoOneThree (famShape_all formTwoOneThree)).Λ₀ s)
    have e2 := hL1 s ha hb
    have e3 := hL2 s ha hb
    linarith
  have ha : a ≤ ((a : ℂ)).re := (Complex.ofReal_re a).ge
  have hb : ((a : ℂ)).re ≤ b := (Complex.ofReal_re a).le.trans hab
  exact ⟨(L1 + L2) / 2, (norm_nonneg _).trans (hP (a : ℂ) ha hb), hP⟩

/-- **(iii)** `psiFn` on the strip `−1/2 − n ≤ Re s ≤ 3/2 + n`, off the real axis: `exp(π|t|)` times a polynomial. -/
theorem psiFn_strip_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ,
    -1 / 2 - (n : ℝ) ≤ s.re → s.re ≤ 3 / 2 + (n : ℝ) → 1 ≤ |s.im| →
    ‖psiFn s‖ ≤ C * Real.exp (Real.pi * |s.im|) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨K, hK0, hK⟩ := famInvGamma_strip n
  obtain ⟨L, hL0, hL⟩ := psiLam_bounded (-1 / 2 - (n : ℝ)) (3 / 2 + (n : ℝ)) (by linarith)
  have hq0 : 0 ≤ famLam ZQFamily.control ^ (-1 / 2 - (n : ℝ)) + famLam ZQFamily.control ^ (3 / 2 + (n : ℝ)) :=
    add_nonneg (Real.rpow_nonneg (famLam_pos ZQFamily.control).le _) (Real.rpow_nonneg (famLam_pos ZQFamily.control).le _)
  have hC0 : 0 ≤ (famLam ZQFamily.control ^ (-1 / 2 - (n : ℝ)) + famLam ZQFamily.control ^ (3 / 2 + (n : ℝ))) * (K * L) :=
    mul_nonneg hq0 (mul_nonneg hK0 hL0)
  refine ⟨_, hC0, fun s h1 h2 h3 => ?_⟩
  have hQ := famBase_cpow_le ZQFamily.control h1 h2
  have hP : 1 ≤ ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) := one_le_pow₀ (one_le_norm_famShift n h1)
  have hEx := Real.exp_pos (Real.pi * |s.im|)
  unfold psiFn
  rw [norm_mul, norm_mul]
  calc ‖famBase ZQFamily.control ^ s‖ * (‖(Complex.Gamma s)⁻¹‖ * ‖psiLam s‖)
      ≤ (famLam ZQFamily.control ^ (-1 / 2 - (n : ℝ)) + famLam ZQFamily.control ^ (3 / 2 + (n : ℝ)))
          * ((K * Real.exp (Real.pi * |s.im|)) * L) :=
        mul_le_mul hQ (mul_le_mul (hK s h1 h2 h3) (hL s h1 h2) (norm_nonneg _) (mul_nonneg hK0 hEx.le))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hq0
    _ = (famLam ZQFamily.control ^ (-1 / 2 - (n : ℝ)) + famLam ZQFamily.control ^ (3 / 2 + (n : ℝ))) * (K * L)
          * Real.exp (Real.pi * |s.im|) * 1 := by ring
    _ ≤ (famLam ZQFamily.control ^ (-1 / 2 - (n : ℝ)) + famLam ZQFamily.control ^ (3 / 2 + (n : ℝ))) * (K * L)
          * Real.exp (Real.pi * |s.im|) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) :=
        mul_le_mul_of_nonneg_left hP (mul_nonneg hC0 hEx.le)

/-! ## (iv) Phragmén–Lindelöf -/

/-- **[T](1), THE GROWTH IN VERTICAL STRIPS AT AN EDGE `3/2 + n`**: `|psiFn(s)| ≤ M |s + 2n + 2|^{2n+2}` on `Re s ≥ −1/2 − n`, by
Phragmén–Lindelöf between the two lines for `psiFn(s)/(s + 2n + 2)^{2n+2}` on the strip of width `2n + 2`, whose a-priori order
`exp(π|t|)` is below the `exp(exp(|t|/(n + 1)))` the strip allows, `1/(n + 1) < π/(2n + 2)`. -/
theorem psiFn_growth (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -1 / 2 - (n : ℝ) ≤ s.re →
      ‖psiFn s‖ ≤ M * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) := by
  obtain ⟨C, hC0, hC⟩ := psiFn_strip_bound n
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hpos : ∀ z : ℂ, -1 / 2 - (n : ℝ) ≤ z.re → 0 < ‖z + (famShift n : ℂ)‖ ^ (2 * n + 2) := fun z hz =>
    pow_pos (lt_of_lt_of_le zero_lt_one (one_le_norm_famShift n hz)) _
  have hne : ∀ z : ℂ, -1 / 2 - (n : ℝ) ≤ z.re → z + (famShift n : ℂ) ≠ 0 := fun z hz h => by
    have h1 := one_le_norm_famShift n hz
    rw [h, norm_zero] at h1
    linarith
  have hd : DifferentiableOn ℂ (fun z : ℂ => psiFn z / (z + (famShift n : ℂ)) ^ (2 * n + 2))
      {z : ℂ | -1 / 2 - (n : ℝ) ≤ z.re} := by
    intro z hz
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (z + (famShift n : ℂ)) ^ (2 * n + 2)) z := by fun_prop
    have h3 : DifferentiableAt ℂ (fun z : ℂ => psiFn z / (z + (famShift n : ℂ)) ^ (2 * n + 2)) z :=
      DifferentiableAt.div (psiFn_differentiable z) h2 (pow_ne_zero _ (hne z hz))
    exact h3.differentiableWithinAt
  have hcl : closure (Complex.re ⁻¹' Set.Ioo (-1 / 2 - (n : ℝ)) (3 / 2 + (n : ℝ)))
      ⊆ {z : ℂ | -1 / 2 - (n : ℝ) ≤ z.re} :=
    closure_minimal (fun z hz => hz.1.le) (isClosed_le continuous_const Complex.continuous_re)
  have hfd : DiffContOnCl ℂ (fun z : ℂ => psiFn z / (z + (famShift n : ℂ)) ^ (2 * n + 2))
      (Complex.re ⁻¹' Set.Ioo (-1 / 2 - (n : ℝ)) (3 / 2 + (n : ℝ))) :=
    (hd.mono hcl).diffContOnCl
  have hinv1 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := mul_one_div_cancel hn1.ne'
  have hO : Asymptotics.IsBigO
      (Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop
        ⊓ Filter.principal (Complex.re ⁻¹' Set.Ioo (-1 / 2 - (n : ℝ)) (3 / 2 + (n : ℝ))))
      (fun z : ℂ => psiFn z / (z + (famShift n : ℂ)) ^ (2 * n + 2))
      (fun z : ℂ => Real.exp (Real.pi * ((n : ℝ) + 1) * Real.exp (1 / ((n : ℝ) + 1) * |z.im|))) := by
    refine Asymptotics.IsBigO.of_bound C (Filter.eventually_inf_principal.mpr ?_)
    have h1 : ∀ᶠ z in Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop, (1 : ℝ) ≤ (_root_.abs ∘ Complex.im) z :=
      Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop 1)
    filter_upwards [h1] with z hz1 hz2
    have hz3 : -1 / 2 - (n : ℝ) < z.re ∧ z.re < 3 / 2 + (n : ℝ) := hz2
    have hz4 : 1 ≤ |z.im| := hz1
    rw [norm_div, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le, div_le_iff₀ (hpos z hz3.1.le)]
    have hbd := hC z hz3.1.le hz3.2.le hz4
    have h6 := Real.add_one_le_exp (1 / ((n : ℝ) + 1) * |z.im|)
    have h5 : |z.im| ≤ ((n : ℝ) + 1) * Real.exp (1 / ((n : ℝ) + 1) * |z.im|) := by
      calc |z.im| = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) * |z.im| := by rw [hinv1, one_mul]
        _ = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * |z.im|) := by ring
        _ ≤ ((n : ℝ) + 1) * Real.exp (1 / ((n : ℝ) + 1) * |z.im|) :=
            mul_le_mul_of_nonneg_left (by linarith) hn1.le
    have h7 : Real.exp (Real.pi * |z.im|)
        ≤ Real.exp (Real.pi * ((n : ℝ) + 1) * Real.exp (1 / ((n : ℝ) + 1) * |z.im|)) := by
      rw [Real.exp_le_exp, mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
    exact hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hC0) (hpos z hz3.1.le).le)
  have hc1 : 1 / ((n : ℝ) + 1) < Real.pi / ((3 / 2 + (n : ℝ)) - (-1 / 2 - (n : ℝ))) := by
    have hw : (3 / 2 + (n : ℝ)) - (-1 / 2 - (n : ℝ)) = 2 * ((n : ℝ) + 1) := by ring
    rw [hw, lt_div_iff₀ (by linarith)]
    have e : 1 / ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)) = 2 := by
      calc 1 / ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)) = 2 * (((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))) := by ring
        _ = 2 := by rw [hinv1, mul_one]
    rw [e]
    linarith [Real.pi_gt_three]
  have hR0 : 0 ≤ 1 + absTail psiA (3 / 2 + n) := by
    have := psi_absTail_nonneg (3 / 2 + (n : ℝ))
    linarith
  have hLR : 0 ≤ famLam ZQFamily.control ^ (-(2 + 2 * (n : ℝ))) * (1 + absTail psiA (3 / 2 + n)) :=
    mul_nonneg (Real.rpow_nonneg (famLam_pos ZQFamily.control).le _) hR0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + absTail psiA (3 / 2 + n)
      + famLam ZQFamily.control ^ (-(2 + 2 * (n : ℝ))) * (1 + absTail psiA (3 / 2 + n)) := ⟨_, rfl⟩
  have hl : ∀ z : ℂ, z.re = -1 / 2 - (n : ℝ) →
      ‖psiFn z / (z + (famShift n : ℂ)) ^ (2 * n + 2)‖ ≤ M := fun z hz => by
    rw [norm_div, norm_pow, div_le_iff₀ (hpos z hz.ge)]
    refine (psiFn_left n hE hz).trans (mul_le_mul_of_nonneg_right ?_ (hpos z hz.ge).le)
    linarith
  have hr : ∀ z : ℂ, z.re = 3 / 2 + (n : ℝ) →
      ‖psiFn z / (z + (famShift n : ℂ)) ^ (2 * n + 2)‖ ≤ M := fun z hz => by
    have hz1 : -1 / 2 - (n : ℝ) ≤ z.re := by linarith
    rw [norm_div, norm_pow, div_le_iff₀ (hpos z hz1)]
    refine (psiFn_right n hE hz.ge).trans (mul_le_mul_of_nonneg_right ?_ (hpos z hz1).le)
    linarith
  refine ⟨M, by linarith, fun s hs => ?_⟩
  rcases le_total s.re (3 / 2 + (n : ℝ)) with h | h
  · have h2 := PhragmenLindelof.vertical_strip (a := -1 / 2 - (n : ℝ)) (b := 3 / 2 + (n : ℝ)) (C := M)
      (f := fun z : ℂ => psiFn z / (z + (famShift n : ℂ)) ^ (2 * n + 2)) hfd
      ⟨1 / ((n : ℝ) + 1), hc1, Real.pi * ((n : ℝ) + 1), hO⟩ hl hr hs h
    have h3 : ‖psiFn s / (s + (famShift n : ℂ)) ^ (2 * n + 2)‖ ≤ M := h2
    rwa [norm_div, norm_pow, div_le_iff₀ (hpos s hs)] at h3
  · refine (psiFn_right n hE h).trans (mul_le_mul_of_nonneg_right ?_ (hpos s hs).le)
    linarith

/-- **[T](1), THE STATEMENT WITH ITS EDGE**: an edge `3/2 + n` of `psiA` exists, and at every such edge there are `M ≥ 0` and a whole
number `N` with `|psiFn(s)| ≤ M |s + famShift n|^N` on `Re s ≥ −1/2 − n`; the exponent named is `2n + 2`. -/
theorem psi_exists_growth : (∃ n : ℕ, SignedEdge psiA (3 / 2 + n)) ∧
    ∀ n : ℕ, SignedEdge psiA (3 / 2 + n) → ∃ M : ℝ, ∃ N : ℕ, 0 ≤ M ∧
      ∀ s : ℂ, -1 / 2 - (n : ℝ) ≤ s.re → ‖psiFn s‖ ≤ M * ‖s + (famShift n : ℂ)‖ ^ N := by
  refine ⟨psi_exists_edge_nat, fun n hE => ?_⟩
  obtain ⟨M, hM0, hM⟩ := psiFn_growth n hE
  exact ⟨M, 2 * n + 2, hM0, hM⟩

end Field23
end Schema
end SIDEExplicitFormula
