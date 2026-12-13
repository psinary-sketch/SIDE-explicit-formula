/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamXi.lean
THIS PROGRAMME'S WORK (act b801, ruling (R411)(4)(a), the plan's group 10a, the build T1-d of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE COMPLETED FUNCTION OF THE FAMILY'S ZETA FUNCTION, FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, following Xi.lean (the control, `c = 6`)
with the form's base `famBase Q = 2π/√|D|` in the place of the control's and the form's edge `E` in the place of `3/2`. [T](1):
`famXi Q` is `(famPair Q).Λ`, the product `famBase Q^(−s) Γ(s) famZqFn Q s` off the poles of `Γ` (`famXi_eq_mul`);
* (i) `famXi Q (1 − s) = famXi Q s` at every `s`, and `famXi Q` analytic off `0` and `1` (`famXi_fe_analytic`);
* (ii) on `0 < Re s`, `s ≠ 1`, `Z(s) ≠ 0`: `Λ'/Λ = −log(famLam Q) + ψ + Z'/Z` (`logDeriv_famXi`);
* (iii) `Λ'/Λ(1 − s) = −Λ'/Λ(s)` off `0` and `1` (`logDeriv_famXi_one_sub`);
* (iv) off `0` and `1`, with no condition on `Re s`: `famXi Q s = 0` exactly when `s` lies in the zero set (`famXi_eq_zero_iff`); at a
  negative whole number `−k` the value is `famXi Q (1 + k) ≠ 0` by the reflection and the real axis beyond `1` (`famXi_neg_nat_ne_zero`),
  and a negative whole number is not in the zero set by its definition; the order of `famXi Q` at a point of the zero set is the
  configuration's multiplicity (`analyticOrderNatAt_famXi`, `analyticOrderNatAt_famXi_config`);
* (v) for every edge `E` of the form, no zero of `famXi Q` on `Re s ≥ E` or on `Re s ≤ 1 − E` (`famXi_ne_zero_of_edge_le`,
  `famXi_ne_zero_of_re_le`);
* (vi) where `Z` has no zero on the horizontals `Im s = ±R` with `1/2 ≤ Re s ≤ E`, `famXi Q` has none on them with `1 − E ≤ Re s ≤ E`
  (`famXi_ne_zero_on_horizontals`).
The definitions of Family.lean are used as they stand. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
-/
import SIDEExplicitFormula.Schema.ZQ.FamZeros
import SIDEExplicitFormula.Schema.ZQ.EF.Xi

open Complex Filter Topology

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **`Λ_Q` for the family**, `(famPair Q).Λ`. -/
def famXi (Q : BinForm) (hShape : FamShape Q) : ℂ → ℂ := (famPair Q hShape).Λ

theorem famXi_eq_mul {Q : BinForm} (hShape : FamShape Q) {s : ℂ} (h0 : s ≠ 0) (hG : Complex.Gamma s ≠ 0) :
    famXi Q hShape s = famBase Q ^ (-s) * Complex.Gamma s * famZqFn Q hShape s :=
  (mul_famZqFn_eq hShape h0 hG).symm

theorem famXi_eq {Q : BinForm} (hShape : FamShape Q) (s : ℂ) :
    famXi Q hShape s = (famPair Q hShape).Λ₀ s - 1 / s - 1 / (1 - s) :=
  famPair_Lambda_eq hShape s

theorem famXi_one_sub {Q : BinForm} (hShape : FamShape Q) (s : ℂ) :
    famXi Q hShape (1 - s) = famXi Q hShape s :=
  famPair_Lambda_one_sub hShape s

theorem famXi_analyticAt {Q : BinForm} (hShape : FamShape Q) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    AnalyticAt ℂ (famXi Q hShape) z :=
  famPairLam_analyticAt hShape h0 h1

theorem famXi_differentiableAt {Q : BinForm} (hShape : FamShape Q) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    DifferentiableAt ℂ (famXi Q hShape) z :=
  (famXi_analyticAt hShape h0 h1).differentiableAt

/-- **[T](1)(i)**: the functional equation of the completed function at every `s`, and its analyticity off `0` and `1`. -/
theorem famXi_fe_analytic {Q : BinForm} (hShape : FamShape Q) :
    (∀ s : ℂ, famXi Q hShape (1 - s) = famXi Q hShape s) ∧
      ∀ z : ℂ, z ≠ 0 → z ≠ 1 → AnalyticAt ℂ (famXi Q hShape) z :=
  ⟨famXi_one_sub hShape, fun _ h0 h1 => famXi_analyticAt hShape h0 h1⟩

/-! ### [T](1)(ii): the logarithmic derivative -/

/-- On the right half-plane `famXi Q` is the product, as germs. -/
theorem famXi_eventuallyEq_mul {Q : BinForm} (hShape : FamShape Q) {s : ℂ} (hs : 0 < s.re) :
    famXi Q hShape =ᶠ[𝓝 s] fun u => famBase Q ^ (-u) * Complex.Gamma u * famZqFn Q hShape u := by
  have hopen : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds hs] with u hu
  exact famXi_eq_mul hShape (Complex.ne_zero_of_re_pos hu) (Complex.Gamma_ne_zero_of_re_pos hu)

theorem famQpow_neg_hasDerivAt (Q : BinForm) (s : ℂ) :
    HasDerivAt (fun u : ℂ => famBase Q ^ (-u)) (famBase Q ^ (-s) * Complex.log (famBase Q) * (-1)) s :=
  (hasDerivAt_neg' s).const_cpow (Or.inl (famBase_ne Q))

theorem log_famBase (Q : BinForm) : Complex.log (famBase Q) = (Real.log (famLam Q) : ℂ) := by
  rw [famBase_eq, Complex.ofReal_log (famLam_pos Q).le]

theorem logDeriv_famQpow_neg (Q : BinForm) (s : ℂ) :
    logDeriv (fun u : ℂ => famBase Q ^ (-u)) s = -(Real.log (famLam Q) : ℂ) := by
  have hq := famBase_cpow_ne Q (-s)
  rw [logDeriv_apply, (famQpow_neg_hasDerivAt Q s).deriv, log_famBase,
    show famBase Q ^ (-s) * (Real.log (famLam Q) : ℂ) * (-1) = famBase Q ^ (-s) * (-(Real.log (famLam Q) : ℂ)) by ring,
    mul_div_cancel_left₀ _ hq]

/-- **[T](1)(ii)** `Λ'/Λ = −log(2π/√|D|) + ψ + Z'/Z` on the right half-plane, off `1` and the zeros. -/
theorem logDeriv_famXi {Q : BinForm} (hShape : FamShape Q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (hz : famZqFn Q hShape s ≠ 0) :
    logDeriv (famXi Q hShape) s = -(Real.log (famLam Q) : ℂ) + Complex.digamma s + logDeriv (famZqFn Q hShape) s := by
  have hev := famXi_eventuallyEq_mul hShape hs
  have heq : logDeriv (famXi Q hShape) s
      = logDeriv (fun u => famBase Q ^ (-u) * Complex.Gamma u * famZqFn Q hShape u) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hq : DifferentiableAt ℂ (fun u : ℂ => famBase Q ^ (-u)) s := (famQpow_neg_hasDerivAt Q s).differentiableAt
  have hG := ZQ.EF.Gamma_differentiableAt hs
  have hG0 := Complex.Gamma_ne_zero_of_re_pos hs
  have e1 : logDeriv (fun u : ℂ => famBase Q ^ (-u) * Complex.Gamma u) s
      = logDeriv (fun u : ℂ => famBase Q ^ (-u)) s + logDeriv Complex.Gamma s :=
    logDeriv_mul s (famBase_cpow_ne Q _) hG0 hq hG
  have e2 : logDeriv (fun u : ℂ => famBase Q ^ (-u) * Complex.Gamma u * famZqFn Q hShape u) s
      = logDeriv (fun u : ℂ => famBase Q ^ (-u) * Complex.Gamma u) s + logDeriv (famZqFn Q hShape) s :=
    logDeriv_mul s (mul_ne_zero (famBase_cpow_ne Q _) hG0) hz (hq.mul hG) (famZq_differentiableAt hShape h1)
  rw [heq, e2, e1, logDeriv_famQpow_neg, Complex.digamma_def]

/-! ### [T](1)(iii): the reflection -/

/-- **[T](1)(iii)** `Λ'/Λ(1 − s) = −Λ'/Λ(s)` off `0` and `1`. -/
theorem logDeriv_famXi_one_sub {Q : BinForm} (hShape : FamShape Q) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv (famXi Q hShape) (1 - s) = -logDeriv (famXi Q hShape) s := by
  have hcomp : famXi Q hShape = famXi Q hShape ∘ (fun u : ℂ => 1 - u) := by
    funext u
    exact (famXi_one_sub hShape u).symm
  have hd : DifferentiableAt ℂ (famXi Q hShape) (1 - s) :=
    famXi_differentiableAt hShape (sub_ne_zero.mpr (Ne.symm hs1)) (by
      intro h
      apply hs0
      linear_combination -h)
  have hg : DifferentiableAt ℂ (fun u : ℂ => 1 - u) s := (differentiableAt_const _).sub differentiableAt_id
  have key := logDeriv_comp (x := s) hd hg
  rw [← hcomp] at key
  have hderiv : deriv (fun u : ℂ => 1 - u) s = -1 := by
    rw [deriv_const_sub, deriv_id'']
  rw [key, hderiv]
  ring

/-! ### [T](1)(iv): the zeros, with no condition on the real part -/

/-- On the real axis beyond `1` the completed function has no zero: each factor of the product is not zero there. -/
theorem famXi_ne_zero_of_real_one_lt {Q : BinForm} (hShape : FamShape Q) (x : ℝ) (hx : 1 < x) :
    famXi Q hShape (x : ℂ) ≠ 0 := by
  have hs0 : 0 < (x : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  rw [famXi_eq_mul hShape (Complex.ne_zero_of_re_pos hs0) (Complex.Gamma_ne_zero_of_re_pos hs0)]
  exact mul_ne_zero (mul_ne_zero (famBase_cpow_ne Q _) (Complex.Gamma_ne_zero_of_re_pos hs0))
    (famZqFn_ne_zero_of_real_one_lt hShape x hx)

/-- **The negative whole numbers** ([T](9)(iii)): `famXi Q (−(n + 1)) = famXi Q (n + 2) ≠ 0` by the reflection. -/
theorem famXi_neg_nat_ne_zero {Q : BinForm} (hShape : FamShape Q) (n : ℕ) :
    famXi Q hShape (-((n : ℂ) + 1)) ≠ 0 := by
  have e : (1 : ℂ) - -((n : ℂ) + 1) = (((n : ℝ) + 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← famXi_one_sub hShape, e]
  exact famXi_ne_zero_of_real_one_lt hShape _ (by linarith)

/-- **[T](1)(iv)** Off `0` and `1` the zeros of the completed function are the zero set, with no condition on `Re s`. -/
theorem famXi_eq_zero_iff {Q : BinForm} (hShape : FamShape Q) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    famXi Q hShape s = 0 ↔ s ∈ LambdaQZeros (famZqFn Q hShape) := by
  by_cases hn : ∃ n : ℕ, s = -((n : ℂ) + 1)
  · obtain ⟨n, rfl⟩ := hn
    exact ⟨fun h => absurd h (famXi_neg_nat_ne_zero hShape n), fun h => absurd rfl ((famRho_mem hShape h).2.2.1 n)⟩
  · have hn' : ∀ n : ℕ, s ≠ -((n : ℂ) + 1) := fun n e => hn ⟨n, e⟩
    have hG : Complex.Gamma s ≠ 0 := by
      refine Complex.Gamma_ne_zero (fun m => ?_)
      rcases m with _ | n
      · simpa using h0
      · simpa using hn' n
    rw [famXi_eq_mul hShape h0 hG]
    constructor
    · intro h
      have hz := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (famBase_cpow_ne Q _) hG)
      show s ≠ 0 ∧ s ≠ 1 ∧ (∀ n : ℕ, s ≠ -((n : ℂ) + 1)) ∧ famZqFn Q hShape s = 0
      exact ⟨h0, h1, hn', hz⟩
    · intro h
      rw [(famRho_mem hShape h).2.2.2, mul_zero]

/-- **[T](1)(iv)** The order of the completed function at a point of the zero set is the order of `Z` there. -/
theorem analyticOrderNatAt_famXi {Q : BinForm} (hShape : FamShape Q) {ρ : ℂ}
    (h : ρ ∈ LambdaQZeros (famZqFn Q hShape)) :
    analyticOrderNatAt (famXi Q hShape) ρ = analyticOrderNatAt (famZqFn Q hShape) ρ := by
  obtain ⟨h0, h1, _, _⟩ := famRho_mem hShape h
  show (analyticOrderAt (famPair Q hShape).Λ ρ).toNat = (analyticOrderAt (famZqFn Q hShape) ρ).toNat
  rw [famZq_order_eq_Lam hShape h0 h1 (famRho_gamma_ne hShape h)]

/-- **[T](1)(iv)** at an edge: the order of the completed function at a point of the configuration is its multiplicity. -/
theorem analyticOrderNatAt_famXi_config {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) {ρ : ℂ}
    (h : ρ ∈ (famZeroConfig Q hShape hE).carrier) :
    analyticOrderNatAt (famXi Q hShape) ρ = (famZeroConfig Q hShape hE).mult ρ :=
  analyticOrderNatAt_famXi hShape h

/-! ### [T](1)(v), (vi): no zero outside the strip, and the horizontals -/

/-- **[T](1)(v)** No zero of the completed function on or right of an edge. -/
theorem famXi_ne_zero_of_edge_le {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) {s : ℂ}
    (hs : E ≤ s.re) : famXi Q hShape s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith [hE.1]
  rw [famXi_eq_mul hShape (Complex.ne_zero_of_re_pos hs0) (Complex.Gamma_ne_zero_of_re_pos hs0)]
  exact mul_ne_zero (mul_ne_zero (famBase_cpow_ne Q _) (Complex.Gamma_ne_zero_of_re_pos hs0))
    (famZqFn_ne_zero_of_edge_le hShape hE s hs)

/-- **[T](1)(v)** No zero of the completed function on or left of `1 − E`, by the reflection. -/
theorem famXi_ne_zero_of_re_le {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) {s : ℂ}
    (hs : s.re ≤ 1 - E) : famXi Q hShape s ≠ 0 := by
  have h : E ≤ (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  rw [← famXi_one_sub hShape]
  exact famXi_ne_zero_of_edge_le hShape hE h

/-- **[T](1)(vi)** The completed function is free of zeros on a pair of horizontals where `Z` is free of them on `1/2 ≤ Re s ≤ E`. -/
theorem famXi_ne_zero_on_horizontals {Q : BinForm} (hShape : FamShape Q) {E R : ℝ}
    (hL : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ E → famZqFn Q hShape s ≠ 0) :
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - E ≤ s.re → s.re ≤ E → famXi Q hShape s ≠ 0 := by
  have hright : ∀ w : ℂ, (w.im = R ∨ w.im = -R) → 1 / 2 ≤ w.re → w.re ≤ E → famXi Q hShape w ≠ 0 := by
    intro w him h1 h2
    have hw0 : 0 < w.re := by linarith
    rw [famXi_eq_mul hShape (Complex.ne_zero_of_re_pos hw0) (Complex.Gamma_ne_zero_of_re_pos hw0)]
    exact mul_ne_zero (mul_ne_zero (famBase_cpow_ne Q _) (Complex.Gamma_ne_zero_of_re_pos hw0)) (hL w him h1 h2)
  intro s him hr1 hr2
  rcases le_or_gt (1 / 2 : ℝ) s.re with hre | hre
  · exact hright s him hre hr2
  · rw [← famXi_one_sub hShape]
    refine hright (1 - s) ?_ ?_ ?_
    · rw [Complex.sub_im, Complex.one_im, zero_sub]
      rcases him with h | h
      · right
        rw [h]
      · left
        rw [h, neg_neg]
    · rw [Complex.sub_re, Complex.one_re]
      linarith
    · rw [Complex.sub_re, Complex.one_re]
      linarith

end ZQFamily
end Schema
end SIDEExplicitFormula
