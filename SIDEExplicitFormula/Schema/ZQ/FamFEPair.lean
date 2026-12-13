/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamFEPair.lean
THIS PROGRAMME'S WORK (act b797, ruling (R407)(4)(c), group 3 of the build T1-a of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE FE-PAIR OF THE FORMS `x² + xy + cy²`, `c ≥ 1`, following FEPair.lean (the control, `c = 6`) with `c` a parameter. With
`famCC Q = 2/√D`, `D = 4c − 1`, whose square times `D` is `4` (`famCC_sq`, [T](6)(v)), and `famThetaC Q t = famThetaU Q (famCC Q · t)`:
`famThetaC Q (1/t) = t · famThetaC Q t` (`famThetaC_feq`, from `famThetaU_inversion`); `famThetaC Q` is continuous on `(0, ∞)` and tends to
`1` faster than any power. Mathlib's `WeakFEPair` with `f = g = famThetaC Q`, `k = 1`, `ε = 1`, `f₀ = g₀ = 1` (`famPair`), its own dual, so
`Λ(1 − s) = Λ(s)` (`famPair_Lambda_one_sub`). Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
-/
import SIDEExplicitFormula.Schema.ZQ.FamShape

noncomputable section

open Filter Topology Asymptotics

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- `2/√D`. -/
def famCC (Q : BinForm) : ℝ := 2 / Real.sqrt (famD Q)

theorem famSqrtD_pos (Q : BinForm) : 0 < Real.sqrt (famD Q) := Real.sqrt_pos.mpr (famD_pos Q)

theorem famCC_pos (Q : BinForm) : 0 < famCC Q := div_pos two_pos (famSqrtD_pos Q)

/-- `famCC² · D = 4`: FEPair.lean :28 with `23` become `D`. -/
theorem famCC_sq (Q : BinForm) : famCC Q * famCC Q * famD Q = 4 := by
  unfold famCC
  have h : Real.sqrt (famD Q) * Real.sqrt (famD Q) = famD Q := Real.mul_self_sqrt (famD_pos Q).le
  have h1 : 2 / Real.sqrt (famD Q) * (2 / Real.sqrt (famD Q)) * famD Q
      = 4 * famD Q / (Real.sqrt (famD Q) * Real.sqrt (famD Q)) := by
    ring
  rw [h1, h, mul_div_assoc, div_self (famD_pos Q).ne', mul_one]

/-- The theta in the variable of the functional equation, as a complex number. -/
def famThetaC (Q : BinForm) (t : ℝ) : ℂ := ((famThetaU Q (famCC Q * t) : ℝ) : ℂ)

theorem famThetaU_continuousOn {Q : BinForm} (hShape : FamShape Q) : ContinuousOn (famThetaU Q) (Set.Ioi 0) := by
  refine continuousOn_of_forall_continuousAt (fun x hx => ?_)
  have hx0 : 0 < x := hx
  have hπ := Real.pi_pos
  have hc : ContinuousOn (famThetaU Q) (Set.Ioi (x / 2)) := by
    show ContinuousOn (fun u : ℝ => ∑' p : ℤ × ℤ, Real.exp (-(Real.pi * u) * famQR Q p)) _
    refine continuousOn_tsum (u := fun p : ℤ × ℤ => Real.exp (-(Real.pi * (x / 2)) * famQR Q p)) (fun p => ?_)
      (hShape.famLattice_summable (mul_pos hπ (by linarith))) (fun p u hu => ?_)
    · exact Continuous.continuousOn (by fun_prop)
    · have hu' : x / 2 < u := hu
      have hQ := hShape.famQR_nonneg p
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg hπ.le (sub_nonneg.mpr hu'.le)) hQ]
  exact hc.continuousAt (Ioi_mem_nhds (by linarith))

theorem famThetaC_continuousOn {Q : BinForm} (hShape : FamShape Q) : ContinuousOn (famThetaC Q) (Set.Ioi 0) := by
  have h : ContinuousOn (fun t : ℝ => famThetaU Q (famCC Q * t)) (Set.Ioi 0) :=
    (famThetaU_continuousOn hShape).comp (by fun_prop : Continuous fun t : ℝ => famCC Q * t).continuousOn
      (fun t ht => mul_pos (famCC_pos Q) ht)
  exact Complex.continuous_ofReal.comp_continuousOn h

/-- `famThetaU Q` less its constant term, on both sides. -/
theorem famThetaU_sub_one {Q : BinForm} (hShape : FamShape Q) {u v : ℝ} (hv : 0 < v) (h : v ≤ u) :
    0 ≤ famThetaU Q u - 1 ∧ famThetaU Q u - 1 ≤ Real.exp (-Real.pi * (u - v)) * famThetaU Q v := by
  have hπ := Real.pi_pos
  have hu : 0 < u := lt_of_lt_of_le hv h
  set f : ℤ × ℤ → ℝ := fun p => Real.exp (-(Real.pi * u) * famQR Q p) with hf
  have hfs : Summable f := hShape.famLattice_summable (mul_pos hπ hu)
  have hgs : Summable (fun p : ℤ × ℤ => Real.exp (-Real.pi * (u - v)) * Real.exp (-(Real.pi * v) * famQR Q p)) :=
    (hShape.famLattice_summable (mul_pos hπ hv)).mul_left _
  have hsplit := hfs.tsum_eq_add_tsum_ite (0 : ℤ × ℤ)
  have hf0 : f 0 = 1 := by simp [hf, famQR_zero]
  have hd0 : ∀ p : ℤ × ℤ, 0 ≤ (if p = 0 then 0 else f p) := by
    intro p
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hds : Summable (fun p : ℤ × ℤ => if p = 0 then 0 else f p) := by
    refine Summable.of_nonneg_of_le hd0 (fun p => ?_) hfs
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hle : ∀ p : ℤ × ℤ, (if p = 0 then 0 else f p)
      ≤ Real.exp (-Real.pi * (u - v)) * Real.exp (-(Real.pi * v) * famQR Q p) := by
    intro p
    split_ifs with hp
    · positivity
    · have hQ := hShape.fam_one_le_qR hp
      show Real.exp (-(Real.pi * u) * famQR Q p) ≤ _
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg hπ.le (sub_nonneg.mpr h)) (sub_nonneg.mpr hQ)]
  have heq : famThetaU Q u - 1 = ∑' p : ℤ × ℤ, if p = 0 then 0 else f p := by
    have : famThetaU Q u = ∑' p, f p := rfl
    rw [this, hsplit, hf0]
    ring
  constructor
  · rw [heq]
    exact tsum_nonneg hd0
  · rw [heq]
    calc ∑' p : ℤ × ℤ, (if p = 0 then 0 else f p)
        ≤ ∑' p : ℤ × ℤ, Real.exp (-Real.pi * (u - v)) * Real.exp (-(Real.pi * v) * famQR Q p) :=
          Summable.tsum_le_tsum hle hds hgs
      _ = Real.exp (-Real.pi * (u - v)) * famThetaU Q v := tsum_mul_left

theorem famThetaC_decay {Q : BinForm} (hShape : FamShape Q) (r : ℝ) :
    (fun x : ℝ => famThetaC Q x - 1) =O[atTop] (fun x : ℝ => x ^ r) := by
  have hπ := Real.pi_pos
  have hcc := famCC_pos Q
  have hlo := (isLittleO_exp_neg_mul_rpow_atTop (a := Real.pi * famCC Q) (mul_pos hπ hcc) r).isBigO
  refine IsBigO.trans ?_ hlo
  refine IsBigO.of_bound (famThetaU Q (famCC Q) * Real.exp (Real.pi * famCC Q)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hle : famCC Q ≤ famCC Q * x := by nlinarith
  obtain ⟨h0, h1⟩ := famThetaU_sub_one hShape hcc hle
  have e : famThetaC Q x - 1 = ((famThetaU Q (famCC Q * x) - 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    rfl
  rw [e, Complex.norm_real, Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-Real.pi * (famCC Q * x - famCC Q))
      = Real.exp (Real.pi * famCC Q) * Real.exp (-(Real.pi * famCC Q) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at h1
  calc famThetaU Q (famCC Q * x) - 1
      ≤ Real.exp (Real.pi * famCC Q) * Real.exp (-(Real.pi * famCC Q) * x) * famThetaU Q (famCC Q) := h1
    _ = famThetaU Q (famCC Q) * Real.exp (Real.pi * famCC Q) * Real.exp (-(Real.pi * famCC Q) * x) := by ring

/-- **The functional equation of the theta.** -/
theorem famThetaC_feq {Q : BinForm} (hShape : FamShape Q) {x : ℝ} (hx : 0 < x) :
    famThetaC Q (1 / x) = (1 * ((x ^ (1 : ℝ) : ℝ) : ℂ)) • famThetaC Q x := by
  have hcc := famCC_pos Q
  have hD := famD_pos Q
  have hA : 0 < famCC Q * x := mul_pos hcc hx
  have hB : 0 < famCC Q * (1 / x) := mul_pos hcc (one_div_pos.mpr hx)
  have e : 4 / (famD Q * (famCC Q * x)) = famCC Q * (1 / x) := by
    have hx0 := hx.ne'
    rw [div_eq_iff (mul_ne_zero hD.ne' hA.ne')]
    have h6 : famCC Q * (1 / x) * (famD Q * (famCC Q * x)) = famCC Q * famCC Q * famD Q := by
      field_simp
      try ring
    rw [h6, famCC_sq]
  have hinv := hShape.famThetaU_inversion hA
  rw [e] at hinv
  have e3 : (famCC Q * x) ^ (1 / 2 : ℝ) = (famCC Q * (1 / x)) ^ (1 / 2 : ℝ) * x := by
    have h5 : famCC Q * x = (famCC Q * (1 / x)) * x ^ 2 := by
      have hx0 := hx.ne'
      field_simp
      try ring
    rw [h5, Real.mul_rpow hB.le (sq_nonneg x)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le]
  rw [e3] at hinv
  have hB0 : (famCC Q * (1 / x)) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hθ : famThetaU Q (famCC Q * (1 / x)) = x * famThetaU Q (famCC Q * x) := by
    apply mul_left_cancel₀ hB0
    rw [← hinv]
    ring
  unfold famThetaC
  rw [Real.rpow_one, one_mul, smul_eq_mul, hθ, Complex.ofReal_mul]

/-- **The FE-pair of the form.** -/
def famPair (Q : BinForm) (hShape : FamShape Q) : WeakFEPair ℂ where
  f := famThetaC Q
  g := famThetaC Q
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (famThetaC_continuousOn hShape).locallyIntegrableOn measurableSet_Ioi
  hg_int := (famThetaC_continuousOn hShape).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun _ hx => famThetaC_feq hShape hx
  hf_top := famThetaC_decay hShape
  hg_top := famThetaC_decay hShape

/-- The pair is its own dual, so `Λ(1 − s) = Λ(s)`. -/
theorem famPair_symm_f_modif {Q : BinForm} (hShape : FamShape Q) :
    (famPair Q hShape).symm.f_modif = (famPair Q hShape).f_modif := by
  funext x
  have key : ∀ e : ℂ, e = 1 →
      (Set.Ioi (1 : ℝ)).indicator (fun y => famThetaC Q y - 1) x
          + (Set.Ioo (0 : ℝ) 1).indicator (fun y => famThetaC Q y - (e * ((y ^ (-(1 : ℝ)) : ℝ) : ℂ)) • (1 : ℂ)) x
        = (Set.Ioi (1 : ℝ)).indicator (fun y => famThetaC Q y - 1) x
          + (Set.Ioo (0 : ℝ) 1).indicator (fun y => famThetaC Q y - ((1 : ℂ) * ((y ^ (-(1 : ℝ)) : ℝ) : ℂ)) • (1 : ℂ)) x := by
    rintro e rfl
    rfl
  exact key ((1 : ℂ)⁻¹) inv_one

theorem famPair_symm_Lambda {Q : BinForm} (hShape : FamShape Q) (s : ℂ) :
    (famPair Q hShape).symm.Λ s = (famPair Q hShape).Λ s := by
  have h0 : (famPair Q hShape).symm.Λ₀ s = (famPair Q hShape).Λ₀ s := by
    show mellin (famPair Q hShape).symm.f_modif s = mellin (famPair Q hShape).f_modif s
    rw [famPair_symm_f_modif hShape]
  show (famPair Q hShape).symm.Λ₀ s - (1 / s) • (1 : ℂ) - (((1 : ℂ)⁻¹) / (((1 : ℝ) : ℂ) - s)) • (1 : ℂ)
    = (famPair Q hShape).Λ₀ s - (1 / s) • (1 : ℂ) - ((1 : ℂ) / (((1 : ℝ) : ℂ) - s)) • (1 : ℂ)
  rw [h0, inv_one]

theorem famPair_Lambda_one_sub {Q : BinForm} (hShape : FamShape Q) (s : ℂ) :
    (famPair Q hShape).Λ (1 - s) = (famPair Q hShape).Λ s := by
  have h := (famPair Q hShape).functional_equation s
  rw [famPair_symm_Lambda hShape] at h
  have hk : (((famPair Q hShape).k : ℝ) : ℂ) = 1 := Complex.ofReal_one
  have he : (famPair Q hShape).ε = 1 := rfl
  rw [hk, he, one_smul] at h
  exact h

end ZQFamily
end Schema
end SIDEExplicitFormula
