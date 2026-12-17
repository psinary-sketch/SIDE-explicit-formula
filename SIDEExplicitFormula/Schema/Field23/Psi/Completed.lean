/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Completed.lean
THIS PROGRAMME'S WORK (act b829, ruling (R439)(4)(a), [T](1)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE COMPLETED FUNCTION OF THE HALF-DIFFERENCE OF THE TWO FORMS' COUNTS AT DISCRIMINANT −23, BY THE ROUTE THAT TAKES NO PREMISE.
The control `x² + xy + 6y²` (`ZQFamily.control`) and the second form `2x² + xy + 3y²` (`ZQFamily.formTwoOneThree`) have one
discriminant, so one gamma base `famBase`; each has its bundle (`famShape_all`) and its pair (`famPair`, FamFEPair.lean :167), whose
`Λ₀` is entire. `psiLam s` is half the difference of the two pairs' `Λ₀` at `s`, and `psiFn s = famBase^s · Γ(s)⁻¹ · psiLam s`, with
`Γ⁻¹` the entire function.
  (i) `psiLam` and `psiFn` are differentiable at every complex `s` (`psiLam_differentiable`, `psiFn_differentiable`).
  (ii) `psiLam (1 − s) = psiLam s` at every `s` (`psiLam_one_sub`), from each pair's own functional equation (`famPair_Lambda_one_sub`).
  (iii) for `Re s > 1` the series `Σ psiA(n) n^(−s)` converges absolutely and `psiFn s` is its sum (`psiFn_LSeries`), the two
       forms' series subtracted term by term (`psiA_hasSum`).
  (iv) `psiLam` is real at every real `s` (`psiLam_real`, `psiLam_real_im`) and `psiLam (conj s) = conj (psiLam s)` (`psiLam_conj`),
       the second by the identity theorem from the first (`psi_conj_of_real`).
  THE CONTROL OF [T](5)(i): at every `s` other than `0` and `1`, `psiLam s` is half the difference of the two forms' `Λ` at `s`
  (`psiLam_eq_half_sub_Lambda`); at every `s` other than `1`, `psiFn s` is half the difference of `famZqFn` of the control and of the
  second form (`psiFn_eq_half_sub_famZqFn`); so the new functions are read back as the compiled ones wherever those are defined, and
  the poles cancel in the difference and are not defined away.
No theorem here takes a hypothesis that is a statement about the function: no Euler product, no multiplicativity, no value or
nonvanishing at `0` or at `1`, nothing on the real axis.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann
Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.ClassChar

open scoped ComplexConjugate

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily

/-! ## The definitions -/

/-- **The completed function**: half the difference of the two forms' `Λ₀` at `s`. -/
def psiLam (s : ℂ) : ℂ :=
  ((famPair ZQFamily.control (famShape_all ZQFamily.control)).Λ₀ s -
    (famPair formTwoOneThree (famShape_all formTwoOneThree)).Λ₀ s) / 2

/-- **The function of the series**: `famBase^s · Γ(s)⁻¹ · psiLam s`. -/
def psiFn (s : ℂ) : ℂ := famBase ZQFamily.control ^ s * ((Complex.Gamma s)⁻¹ * psiLam s)

/-! ## One base at the two forms -/

/-- The two forms have one discriminant, and so one gamma base. -/
theorem psi_famBase_eq : famBase formTwoOneThree = famBase ZQFamily.control := by
  have h : formTwoOneThree.disc = ZQFamily.control.disc := by
    first
      | rfl
      | decide
      | (unfold BinForm.disc formTwoOneThree ZQFamily.control; norm_num)
      | (simp [BinForm.disc, formTwoOneThree, ZQFamily.control])
  unfold famBase
  rw [h]

/-! ## (i) Entire -/

/-- **(i)** `psiLam` is differentiable at every complex `s`. -/
theorem psiLam_differentiable : Differentiable ℂ psiLam := fun s =>
  (((famPair ZQFamily.control (famShape_all ZQFamily.control)).differentiable_Λ₀ s).sub
    ((famPair formTwoOneThree (famShape_all formTwoOneThree)).differentiable_Λ₀ s)).div_const 2

/-- **(i)** `psiFn` is differentiable at every complex `s`. -/
theorem psiFn_differentiable : Differentiable ℂ psiFn := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => famBase ZQFamily.control ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (famBase_ne ZQFamily.control))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) s := Complex.differentiable_one_div_Gamma s
  exact h1.mul (h2.mul (psiLam_differentiable s))

/-! ## (ii) The functional equation -/

/-- Each form's `Λ₀` is symmetric under `s ↦ 1 − s` at every `s`: the polar part `1/s + 1/(1 − s)` is unchanged by it. -/
theorem psi_Lambda0_one_sub {Q : BinForm} (hShape : FamShape Q) (s : ℂ) :
    (famPair Q hShape).Λ₀ (1 - s) = (famPair Q hShape).Λ₀ s := by
  have h := famPair_Lambda_one_sub hShape s
  have e : (1 : ℂ) - (1 - s) = s := by ring
  rw [famPair_Lambda_eq hShape, famPair_Lambda_eq hShape, e] at h
  linear_combination h

/-- **(ii)** `psiLam (1 − s) = psiLam s` at every `s`. -/
theorem psiLam_one_sub (s : ℂ) : psiLam (1 - s) = psiLam s := by
  unfold psiLam
  rw [psi_Lambda0_one_sub, psi_Lambda0_one_sub]

/-! ## The control of [T](5)(i) -/

/-- **THE CONTROL OF [T](5)(i)**: off `0` and `1`, `psiLam s` is half the difference of the two forms' `Λ` at `s`. -/
theorem psiLam_eq_half_sub_Lambda {s : ℂ} (_h0 : s ≠ 0) (_h1 : s ≠ 1) :
    psiLam s = ((famPair ZQFamily.control (famShape_all ZQFamily.control)).Λ s -
      (famPair formTwoOneThree (famShape_all formTwoOneThree)).Λ s) / 2 := by
  rw [famPair_Lambda_eq, famPair_Lambda_eq]
  unfold psiLam
  ring

/-- **THE CONTROL OF [T](5)(i)**: off `1`, `psiFn s` is half the difference of `famZqFn` of the control and of the second form. -/
theorem psiFn_eq_half_sub_famZqFn {s : ℂ} (_h1 : s ≠ 1) :
    psiFn s = (famZqFn ZQFamily.control (famShape_all ZQFamily.control) s -
      famZqFn formTwoOneThree (famShape_all formTwoOneThree) s) / 2 := by
  unfold psiFn psiLam famZqFn
  rw [psi_famBase_eq]
  ring

/-! ## (iii) The series -/

/-- The term of the series of `psiA` is half the difference of the two forms' terms. -/
theorem psiA_term (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (psiA n : ℂ)) s n =
      (LSeries.term (fun k => (famR ZQFamily.control k : ℂ)) s n -
        LSeries.term (fun k => (famR formTwoOneThree k : ℂ)) s n) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, sub_self, zero_div]
  · simp only [LSeries.term_of_ne_zero hn]
    unfold psiA
    push_cast
    ring

/-- For `Re s > 1` the terms of the series of `psiA` sum to half the difference of the two forms' series. -/
theorem psiA_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n => (psiA n : ℂ)) s) ((famZ ZQFamily.control s - famZ formTwoOneThree s) / 2) := by
  have hc := Summable.hasSum ((famShape_all ZQFamily.control).fam_summable s hs)
  have hf := Summable.hasSum ((famShape_all formTwoOneThree).fam_summable s hs)
  have h := (hc.sub hf).div_const 2
  have e : LSeries.term (fun n => (psiA n : ℂ)) s = fun n =>
      (LSeries.term (fun k => (famR ZQFamily.control k : ℂ)) s n -
        LSeries.term (fun k => (famR formTwoOneThree k : ℂ)) s n) / 2 :=
    funext (psiA_term s)
  rw [e]
  exact h

/-- **(iii)** For `Re s > 1` the series `Σ psiA(n) n^(−s)` converges absolutely and `psiFn s` is its sum. -/
theorem psiFn_LSeries {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖LSeries.term (fun n => (psiA n : ℂ)) s n‖) ∧
      psiFn s = LSeries (fun n => (psiA n : ℂ)) s := by
  have h := psiA_hasSum hs
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  refine ⟨?_, ?_⟩
  · first
      | exact summable_norm_iff.mpr h.summable
      | exact (summable_norm_iff (E := ℂ)).mpr h.summable
      | exact h.summable.norm
  · rw [psiFn_eq_half_sub_famZqFn hs1, famZqFn_agrees _ s hs, famZqFn_agrees _ s hs]
    exact h.tsum_eq.symm

/-! ## (iv) Real on the real line, and the reflection in it -/

/-- **(iv)** `psiLam` is real at every real `s`. -/
theorem psiLam_real (x : ℝ) : ∃ L : ℝ, psiLam (x : ℂ) = (L : ℂ) := by
  obtain ⟨L1, h1⟩ := famPair_Lambda0_real (famShape_all ZQFamily.control) x
  obtain ⟨L2, h2⟩ := famPair_Lambda0_real (famShape_all formTwoOneThree) x
  refine ⟨(L1 - L2) / 2, ?_⟩
  unfold psiLam
  rw [h1, h2]
  push_cast
  try ring

theorem psiLam_real_im (x : ℝ) : (psiLam (x : ℂ)).im = 0 := by
  obtain ⟨L, hL⟩ := psiLam_real x
  rw [hL]
  exact Complex.ofReal_im L

/-- An entire function real on the real line commutes with conjugation (the identity theorem from the real points near `0`). -/
theorem psi_conj_of_real {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hR : ∀ x : ℝ, (F (x : ℂ)).im = 0) (s : ℂ) :
    F (conj s) = conj (F s) := by
  have hreal : ∀ x : ℝ, conj (F (conj (x : ℂ))) - F (x : ℂ) = 0 := by
    intro x
    rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hR x), sub_self]
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, conj (F (conj z)) - F z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hε2 : (0 : ℝ) < ε / 2 := by linarith
    have hn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
      first
        | (rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε2])
        | (rw [Complex.norm_of_nonneg hε2.le])
        | (simp [abs_of_pos hε2])
        | (simp [abs_of_pos hε])
    refine ⟨((ε / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hreal (ε / 2)⟩
    · rw [Metric.mem_ball, dist_zero_right, hn]
      linarith
    · rw [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      exact hε2.ne'
  have hD : Differentiable ℂ (fun z => conj (F (conj z)) - F z) := by
    intro z
    have h3 := (hF (conj z)).conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.sub (hF z)
  have han : AnalyticOnNhd ℂ (fun z => conj (F (conj z)) - F z) Set.univ := fun z _ => hD.analyticAt z
  have h0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) hfreq
  have h1 : conj (F (conj s)) - F s = 0 := h0 (Set.mem_univ s)
  have h2 : conj (F (conj s)) = F s := sub_eq_zero.mp h1
  calc F (conj s) = conj (conj (F (conj s))) := (Complex.conj_conj _).symm
    _ = conj (F s) := by rw [h2]

/-- **(iv)** `psiLam` at the conjugate of `s` is the conjugate of `psiLam s`. -/
theorem psiLam_conj (s : ℂ) : psiLam (conj s) = conj (psiLam s) :=
  psi_conj_of_real psiLam_differentiable psiLam_real_im s

end Field23
end Schema
end SIDEExplicitFormula
