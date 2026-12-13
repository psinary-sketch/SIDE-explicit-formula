/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamCont.lean
THIS PROGRAMME'S WORK (act b797, ruling (R407)(4)(c), group 3 of the build T1-a of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE CONTINUATION OF THE ZETA FUNCTION OF EACH FORM `x² + xy + cy²`, `c ≥ 1`, following Continuation.lean (the control, `c = 6`) with `c` a
parameter. For `Re s > 1` the Mellin transform of `famThetaC Q − 1` is `Γ(s) famBase^{−s} famZ Q s` by Mathlib's Mellin-equals-Dirichlet
lemma, and it is `(famPair Q).Λ s` by the FE-pair (`famPair_Lambda_eq_of_re`); `famBase Q`, Family.lean's `2π/√|D|`, is `2π/√(4c − 1)`.
`famZqFn Q` is `famBase^s (Γ(s)⁻¹ (Λ₀(s) − 1/(1−s)) − Γ(s+1)⁻¹)`: the pole of `Λ` at `0` is absorbed by `Γ(s+1)⁻¹`, so `famZqFn Q` is
holomorphic off `1`. The five fields of Family.lean's `FamContinuation Q` are read off (`famZqFn_continuation`), and THE ACT'S ONE TARGET
STATEMENT, [T](3): for every form with `a = 1` and `b = 1` there is a function with `FamContinuation` (`exists_famContinuation`). The
definitions of Family.lean are used as they stand. It proves the continuation and the functional equation and nothing of the zeros, the
count or the explicit formula of any form but the control's, which stand in the files of v0.49; nothing here locates a zero or proves RH or
GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
-/
import SIDEExplicitFormula.Schema.ZQ.FamFEPair

noncomputable section

open MeasureTheory

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- The base of the gamma factor, as a real number: `2π/√D`. -/
def famLam (Q : BinForm) : ℝ := 2 * Real.pi / Real.sqrt (famD Q)

theorem famLam_pos (Q : BinForm) : 0 < famLam Q := div_pos (mul_pos two_pos Real.pi_pos) (famSqrtD_pos Q)

theorem fam_pi_mul_cc (Q : BinForm) : Real.pi * famCC Q = famLam Q := by
  unfold famLam famCC
  ring

/-- Family.lean's `famBase` is `famLam`, read in `ℂ`. -/
theorem famBase_eq (Q : BinForm) : famBase Q = (famLam Q : ℂ) := rfl

theorem famBase_ne (Q : BinForm) : famBase Q ≠ 0 := Complex.ofReal_ne_zero.mpr (famLam_pos Q).ne'

theorem famBase_cpow_ne (Q : BinForm) (s : ℂ) : famBase Q ^ s ≠ 0 := fun h =>
  famBase_ne Q ((Complex.cpow_eq_zero_iff _ _).mp h).1

/-- **The theta as a Dirichlet series of exponentials.** -/
theorem famHasSum_theta_sub_one {Q : BinForm} (hShape : FamShape Q) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => (famR Q k : ℂ) * ((Real.exp (-(famLam Q * (k : ℝ)) * t) : ℝ) : ℂ)) (famThetaC Q t - 1) := by
  have hc : 0 < Real.pi * (famCC Q * t) := mul_pos Real.pi_pos (mul_pos (famCC_pos Q) ht)
  have h := hShape.famHasSum_fiber (fun k : ℕ => Real.exp (-(Real.pi * (famCC Q * t)) * (k : ℝ)))
    ((hShape.famLattice_summable hc).congr (fun p => by simp only [hShape.famQN_cast]))
  have e : ∑' p : ℤ × ℤ, Real.exp (-(Real.pi * (famCC Q * t)) * ((famQN Q p : ℕ) : ℝ)) = famThetaU Q (famCC Q * t) := by
    unfold famThetaU
    exact tsum_congr (fun p => by simp only [hShape.famQN_cast])
  rw [e] at h
  have h0 : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have h3 : HasSum (fun k : ℕ => (famR Q k : ℝ) * Real.exp (-(Real.pi * (famCC Q * t)) * (k : ℝ)))
      (famThetaU Q (famCC Q * t) - 1) := by
    have e2 : (fun k : ℕ => (famR Q k : ℝ) * Real.exp (-(Real.pi * (famCC Q * t)) * (k : ℝ)))
        = fun k : ℕ => (if k = 0 then Real.exp (-(Real.pi * (famCC Q * t)) * ((0 : ℕ) : ℝ))
            else (famR Q k : ℝ) * Real.exp (-(Real.pi * (famCC Q * t)) * (k : ℝ))) - (if k = 0 then (1 : ℝ) else 0) := by
      funext k
      by_cases hk : k = 0
      · subst hk
        simp [famR_zero]
      · simp [hk]
    rw [e2]
    exact h.sub h0
  have h4 := Complex.hasSum_ofReal.mpr h3
  have e4 : ((famThetaU Q (famCC Q * t) - 1 : ℝ) : ℂ) = famThetaC Q t - 1 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    rfl
  rw [e4] at h4
  have e5 : (fun k : ℕ => (famR Q k : ℂ) * ((Real.exp (-(famLam Q * (k : ℝ)) * t) : ℝ) : ℂ))
      = fun k : ℕ => (((famR Q k : ℝ) * Real.exp (-(Real.pi * (famCC Q * t)) * (k : ℝ)) : ℝ) : ℂ) := by
    funext k
    have hx : -(famLam Q * (k : ℝ)) * t = -(Real.pi * (famCC Q * t)) * (k : ℝ) := by
      rw [← fam_pi_mul_cc Q]
      ring
    rw [hx, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [e5]
  exact h4

/-- **The Mellin transform of the theta is the gamma factor times `famZ Q`.** -/
theorem famPair_Lambda_eq_of_re {Q : BinForm} (hShape : FamShape Q) {s : ℂ} (hs : 1 < s.re) :
    (famPair Q hShape).Λ s = Complex.Gamma s * famBase Q ^ (-s) * famZ Q s := by
  have hs0 : 0 < s.re := by linarith
  have hp : ∀ k : ℕ, (famR Q k : ℂ) = 0 ∨ 0 < famLam Q * (k : ℝ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · left
      subst hk
      simp [famR_zero]
    · right
      exact mul_pos (famLam_pos Q) (by exact_mod_cast hk)
  have hsum : Summable fun k : ℕ => ‖(famR Q k : ℂ)‖ / (famLam Q * (k : ℝ)) ^ s.re := by
    have h := (hShape.famR_term_summable hs).mul_left ((famLam Q ^ s.re)⁻¹)
    refine h.congr (fun k => ?_)
    rw [Complex.norm_natCast, Real.mul_rpow (famLam_pos Q).le (Nat.cast_nonneg k)]
    ring
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum (fun k : ℕ => (famR Q k : ℂ) * ((Real.exp (-(famLam Q * (k : ℝ)) * t) : ℝ) : ℂ))
      ((fun x : ℝ => (famPair Q hShape).f x - (famPair Q hShape).f₀) t) :=
    fun _ ht => famHasSum_theta_sub_one hShape (Set.mem_Ioi.mp ht)
  have h : HasSum (fun k : ℕ => Complex.Gamma s * (famR Q k : ℂ) / ((famLam Q * (k : ℝ) : ℝ) : ℂ) ^ s)
      (mellin (fun x : ℝ => (famPair Q hShape).f x - (famPair Q hShape).f₀) s) :=
    hasSum_mellin (a := fun k : ℕ => (famR Q k : ℂ)) (p := fun k : ℕ => famLam Q * (k : ℝ))
      (F := fun x : ℝ => (famPair Q hShape).f x - (famPair Q hShape).f₀) hp hs0 hF hsum
  have hΛ : mellin (fun x : ℝ => (famPair Q hShape).f x - (famPair Q hShape).f₀) s = (famPair Q hShape).Λ s :=
    ((famPair Q hShape).hasMellin (show (famPair Q hShape).k < s.re from hs)).2
  have hterm : ∀ k : ℕ, Complex.Gamma s * (famR Q k : ℂ) / ((famLam Q * (k : ℝ) : ℝ) : ℂ) ^ s
      = Complex.Gamma s * famBase Q ^ (-s) * LSeries.term (fun k => (famR Q k : ℂ)) s k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [LSeries.term_zero, famR_zero]
      simp
    · rw [LSeries.term_of_ne_zero hk, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (famLam_pos Q).le (Nat.cast_nonneg k), Complex.ofReal_natCast, famBase_eq,
        Complex.cpow_neg]
      try beta_reduce
      ring
  rw [hΛ, funext hterm] at h
  exact h.unique ((Summable.hasSum (hShape.fam_summable s hs)).mul_left _)

/-- `Λ` written out for the pair. -/
theorem famPair_Lambda_eq {Q : BinForm} (hShape : FamShape Q) (s : ℂ) :
    (famPair Q hShape).Λ s = (famPair Q hShape).Λ₀ s - 1 / s - 1 / (1 - s) := by
  show (famPair Q hShape).Λ₀ s - (1 / s) • (1 : ℂ) - ((1 : ℂ) / (((1 : ℝ) : ℂ) - s)) • (1 : ℂ) = _
  rw [Complex.ofReal_one]
  simp only [smul_eq_mul, mul_one]

/-- **The continuation.** The pole of `Λ` at `0` is absorbed by `Γ(s + 1)⁻¹`. -/
def famZqFn (Q : BinForm) (hShape : FamShape Q) (s : ℂ) : ℂ :=
  famBase Q ^ s * ((Complex.Gamma s)⁻¹ * ((famPair Q hShape).Λ₀ s - 1 / (1 - s)) - (Complex.Gamma (s + 1))⁻¹)

/-- `famZqFn` with its gamma factor is `Λ`, off the zeros of `Γ⁻¹` and off `0`. -/
theorem mul_famZqFn_eq {Q : BinForm} (hShape : FamShape Q) {s : ℂ} (hs : s ≠ 0) (hG : Complex.Gamma s ≠ 0) :
    famBase Q ^ (-s) * Complex.Gamma s * famZqFn Q hShape s = (famPair Q hShape).Λ s := by
  unfold famZqFn
  rw [Complex.Gamma_add_one s hs, Complex.cpow_neg, ZQ.zqFn_aux _ _ _ _ (famBase_cpow_ne Q s) hG, famPair_Lambda_eq hShape]
  ring

theorem famZqFn_agrees {Q : BinForm} (hShape : FamShape Q) (s : ℂ) (hs : 1 < s.re) : famZqFn Q hShape s = famZ Q s := by
  have hs0 : 0 < s.re := by linarith
  have hG := Complex.Gamma_ne_zero_of_re_pos hs0
  have h := mul_famZqFn_eq hShape (Complex.ne_zero_of_re_pos hs0) hG
  rw [famPair_Lambda_eq_of_re hShape hs] at h
  apply mul_left_cancel₀ (mul_ne_zero (famBase_cpow_ne Q (-s)) hG)
  rw [h]
  ring

theorem famZqFn_holomorphic {Q : BinForm} (hShape : FamShape Q) :
    DifferentiableOn ℂ (famZqFn Q hShape) {s : ℂ | s ≠ 1} := by
  intro s hs
  have hs' : s ≠ 1 := hs
  have h1 : DifferentiableAt ℂ (fun s : ℂ => famBase Q ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (famBase_ne Q))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) s := Complex.differentiable_one_div_Gamma s
  have h3 : DifferentiableAt ℂ (famPair Q hShape).Λ₀ s := (famPair Q hShape).differentiable_Λ₀ s
  have h4 : DifferentiableAt ℂ (fun s : ℂ => 1 / (1 - s)) s := by
    have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs'.symm
    have h40 : DifferentiableAt ℂ (fun s : ℂ => 1 - s) s := by fun_prop
    simp only [one_div]
    exact h40.inv hne
  have hd : Differentiable ℂ (fun s : ℂ => s + 1) := by fun_prop
  have h5 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp hd) s
  have h6 := h1.mul ((h2.mul (h3.sub h4)).sub h5)
  exact DifferentiableAt.differentiableWithinAt (f := famZqFn Q hShape) h6

theorem famZqFn_functional_equation {Q : BinForm} (hShape : FamShape Q) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    famBase Q ^ (-s) * Complex.Gamma s * famZqFn Q hShape s
      = famBase Q ^ (-(1 - s)) * Complex.Gamma (1 - s) * famZqFn Q hShape (1 - s) := by
  have h0' : 0 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  rw [mul_famZqFn_eq hShape (Complex.ne_zero_of_re_pos h0) (Complex.Gamma_ne_zero_of_re_pos h0),
    mul_famZqFn_eq hShape (Complex.ne_zero_of_re_pos h0') (Complex.Gamma_ne_zero_of_re_pos h0'), famPair_Lambda_one_sub hShape]

/-- The modified theta of the pair, as a real function. -/
def famThetaFr (Q : BinForm) (t : ℝ) : ℝ :=
  (Set.Ioi (1 : ℝ)).indicator (fun x => famThetaU Q (famCC Q * x) - 1) t +
    (Set.Ioo (0 : ℝ) 1).indicator (fun x => famThetaU Q (famCC Q * x) - x ^ (-(1 : ℝ))) t

theorem famF_modif_real {Q : BinForm} (hShape : FamShape Q) (t : ℝ) :
    (famPair Q hShape).f_modif t = ((famThetaFr Q t : ℝ) : ℂ) := by
  rw [WeakFEPair.f_modif, Pi.add_apply]
  unfold famThetaFr
  rw [Complex.ofReal_add]
  congr 1
  · by_cases h : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Complex.ofReal_sub, Complex.ofReal_one]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Complex.ofReal_zero]
  · by_cases h : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Complex.ofReal_sub]
      show famThetaC Q t - ((1 : ℂ) * ((t ^ (-(1 : ℝ)) : ℝ) : ℂ)) • (1 : ℂ) = _
      rw [smul_eq_mul, one_mul, mul_one]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Complex.ofReal_zero]

/-- **`Λ₀` is real on the real line.** -/
theorem famPair_Lambda0_real {Q : BinForm} (hShape : FamShape Q) (x : ℝ) :
    ∃ L : ℝ, (famPair Q hShape).Λ₀ (x : ℂ) = (L : ℂ) := by
  refine ⟨∫ t in Set.Ioi (0 : ℝ), t ^ (x - 1) * famThetaFr Q t, ?_⟩
  show mellin (famPair Q hShape).f_modif (x : ℂ) = _
  rw [mellin]
  refine Eq.trans (b := ∫ t in Set.Ioi (0 : ℝ), ((t ^ (x - 1) * famThetaFr Q t : ℝ) : ℂ))
    (setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)) integral_complex_ofReal
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  show (t : ℂ) ^ ((x : ℂ) - 1) • (famPair Q hShape).f_modif t = ((t ^ (x - 1) * famThetaFr Q t : ℝ) : ℂ)
  rw [famF_modif_real hShape, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow ht0, Complex.ofReal_sub,
    Complex.ofReal_one]

theorem famZqFn_real {Q : BinForm} (hShape : FamShape Q) (x : ℝ) (_ : x ≠ 1) : (famZqFn Q hShape (x : ℂ)).im = 0 := by
  obtain ⟨L, hL⟩ := famPair_Lambda0_real hShape x
  have a1 : (famLam Q : ℂ) ^ (x : ℂ) = ((famLam Q ^ x : ℝ) : ℂ) := (Complex.ofReal_cpow (famLam_pos Q).le x).symm
  have a2 : Complex.Gamma (x : ℂ) = ((Real.Gamma x : ℝ) : ℂ) := Complex.Gamma_ofReal x
  have a3 : Complex.Gamma ((x : ℂ) + 1) = ((Real.Gamma (x + 1) : ℝ) : ℂ) := by
    have h := Complex.Gamma_ofReal (x + 1)
    rwa [Complex.ofReal_add, Complex.ofReal_one] at h
  have e : famZqFn Q hShape (x : ℂ)
      = ((famLam Q ^ x * ((Real.Gamma x)⁻¹ * (L - 1 / (1 - x)) - (Real.Gamma (x + 1))⁻¹) : ℝ) : ℂ) := by
    unfold famZqFn
    rw [famBase_eq, a1, a2, a3, hL]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one]
  rw [e]
  exact Complex.ofReal_im _

/-- **`FamContinuation` DISCHARGED FOR `famZqFn Q`**, at every form with `a = 1` and `b = 1`. -/
theorem famZqFn_continuation {Q : BinForm} (hShape : FamShape Q) : FamContinuation Q (famZqFn Q hShape) where
  summable := hShape.fam_summable
  agrees := famZqFn_agrees hShape
  holomorphic := famZqFn_holomorphic hShape
  functional_equation := famZqFn_functional_equation hShape
  real_on_real := famZqFn_real hShape

/-- **THE ACT'S ONE TARGET STATEMENT** ((R407)(4)(c), [T](3)): for every form `Q` of Family.lean with `a = 1` and `b = 1`, that is every
`x² + xy + cy²` with `c ≥ 1`, there is a function `zq` with `FamContinuation Q zq`: its series converges for `Re s > 1`; it has a
continuation holomorphic at every `s ≠ 1` agreeing with the series there; the continuation satisfies the functional equation with the
base `2π/√(4c − 1)` and the gamma function at each `s` with `0 < Re s < 1`; and it is real at each real `s ≠ 1`. -/
theorem exists_famContinuation : (Q : BinForm) → FamShape Q → ∃ zq : ℂ → ℂ, FamContinuation Q zq :=
  fun Q hShape => ⟨famZqFn Q hShape, famZqFn_continuation hShape⟩

end ZQFamily
end Schema
end SIDEExplicitFormula
