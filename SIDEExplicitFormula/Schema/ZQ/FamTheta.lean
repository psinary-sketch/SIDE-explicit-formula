/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamTheta.lean
THIS PROGRAMME'S WORK (act b797, ruling (R407)(4)(b), group 2 of the build T1-a of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE THETA OF THE FORMS `x² + xy + cy²`, `c ≥ 1`, AND ITS INVERSION, following Theta.lean (the control, `c = 6`) with `c` a parameter.
`famThetaU Q u = Σ exp(−π u Q)`. Summing in `m` first and applying Mathlib's even kernel equation gives
`famThetaU Q a = a^{−1/2} D(a·D/4, 1/a)` (`famThetaU_eq`), with `D = 4c − 1` (FamLattice.lean `famD`) in place of the control's `23` and the
double sum `ZQ.dbl` of Theta.lean, which takes no `23` and is symmetric by one exchange (`ZQ.dbl_comm`); so
`√u · Θ_Q(u) = √(4/(Du)) · Θ_Q(4/(Du))` (`famThetaU_inversion`). Of the number `D` the proof uses its being positive alone. Nothing here
locates a zero or proves RH or GRH for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamLattice

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **The theta of the form.** -/
def famThetaU (Q : BinForm) (u : ℝ) : ℝ := ∑' p : ℤ × ℤ, Real.exp (-(Real.pi * u) * famQR Q p)

/-- **The step**: `famThetaU Q a = a^{−1/2} D(a·D/4, 1/a)`. -/
theorem famThetaU_eq {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {a : ℝ} (hu : 0 < a) :
    ((famThetaU Q a : ℝ) : ℂ) = ((1 / a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ZQ.dbl (a * (famD Q / 4)) (1 / a) := by
  have hπ := Real.pi_pos
  have hs := famLattice_summable ha hb (c := Real.pi * a) (mul_pos hπ hu)
  have h1 : famThetaU Q a = ∑' n : ℤ, ZQ.eG (a * (famD Q / 4)) n *
      HurwitzZeta.evenKernel (((n : ℝ) / 2 : ℝ) : UnitAddCircle) a := by
    unfold famThetaU
    have h0 := ((Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ × ℤ => Real.exp (-(Real.pi * a) * famQR Q p))).symm
    rw [h0]
    have hs' : Summable (fun p : ℤ × ℤ => Real.exp (-(Real.pi * a) * famQR Q ((Equiv.prodComm ℤ ℤ) p))) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr hs
    rw [hs'.tsum_prod]
    refine tsum_congr (fun n => ?_)
    have hk := (HurwitzZeta.hasSum_int_evenKernel ((n : ℝ) / 2) hu).tsum_eq
    rw [← hk, ← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    show Real.exp (-(Real.pi * a) * famQR Q (m, n))
      = ZQ.eG (a * (famD Q / 4)) n * Real.exp (-Real.pi * ((m : ℝ) + (n : ℝ) / 2) ^ 2 * a)
    rw [famQR_eq ha hb]
    unfold ZQ.eG
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : ∀ n : ℤ, ((HurwitzZeta.evenKernel (((n : ℝ) / 2 : ℝ) : UnitAddCircle) a : ℝ) : ℂ)
      = ((1 / a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' k : ℤ, ZQ.cTerm n k * ((ZQ.eG (1 / a) k : ℝ) : ℂ) := by
    intro n
    have hk : ∑' k : ℤ, ZQ.cTerm n k * ((ZQ.eG (1 / a) k : ℝ) : ℂ)
        = ((HurwitzZeta.cosKernel (((n : ℝ) / 2 : ℝ) : UnitAddCircle) (1 / a) : ℝ) : ℂ) :=
      (HurwitzZeta.hasSum_int_cosKernel ((n : ℝ) / 2) (t := 1 / a) (one_div_pos.mpr hu)).tsum_eq
    rw [hk, HurwitzZeta.evenKernel_functional_equation, Complex.ofReal_mul]
  rw [h1, Complex.ofReal_tsum]
  unfold ZQ.dbl
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [Complex.ofReal_mul, hc n]
  have he : ∑' k : ℤ, ZQ.dblTerm (a * (famD Q / 4)) (1 / a) n k
      = ((ZQ.eG (a * (famD Q / 4)) n : ℝ) : ℂ) * ∑' k : ℤ, ZQ.cTerm n k * ((ZQ.eG (1 / a) k : ℝ) : ℂ) := by
    rw [← tsum_mul_left]
    rfl
  rw [he]
  ring

/-- **The inversion of the theta of the form** ([T](2)): `√u · Θ_Q(u) = √(4/((4c − 1)u)) · Θ_Q(4/((4c − 1)u))`, with `famD Q = 4c − 1`
(`famD_eq`). -/
theorem famThetaU_inversion {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {u : ℝ} (hu : 0 < u) :
    u ^ (1 / 2 : ℝ) * famThetaU Q u = (4 / (famD Q * u)) ^ (1 / 2 : ℝ) * famThetaU Q (4 / (famD Q * u)) := by
  have hD := famD_pos Q
  have hD0 : famD Q ≠ 0 := hD.ne'
  have hu0 : u ≠ 0 := hu.ne'
  have hv : 0 < 4 / (famD Q * u) := div_pos (by norm_num) (mul_pos hD hu)
  have e1 : 4 / (famD Q * u) * (famD Q / 4) = 1 / u := by
    field_simp
    try ring
  have e2 : 1 / (4 / (famD Q * u)) = u * (famD Q / 4) := by
    field_simp
    try ring
  have hx : 0 < u * (famD Q / 4) := mul_pos hu (div_pos hD (by norm_num))
  have hy : 0 < 1 / u := one_div_pos.mpr hu
  have h1 := famThetaU_eq ha hb hu
  have h2 := famThetaU_eq ha hb hv
  rw [e1, e2, ZQ.dbl_comm hy hx] at h2
  have hA : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu _
  have hB : 0 < (4 / (famD Q * u)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hv _
  have hA1 : u ^ (1 / 2 : ℝ) * (1 / u ^ (1 / 2 : ℝ)) = 1 := mul_one_div_cancel hA.ne'
  have hB1 : (4 / (famD Q * u)) ^ (1 / 2 : ℝ) * (1 / (4 / (famD Q * u)) ^ (1 / 2 : ℝ)) = 1 := mul_one_div_cancel hB.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, h1, h2, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, hA1, hB1]

/-- **The inversion in the order's words** ([T](2)), the number `4c − 1` written out. -/
theorem famThetaU_inversion_c {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {u : ℝ} (hu : 0 < u) :
    u ^ (1 / 2 : ℝ) * famThetaU Q u
      = (4 / ((4 * (Q.c : ℝ) - 1) * u)) ^ (1 / 2 : ℝ) * famThetaU Q (4 / ((4 * (Q.c : ℝ) - 1) * u)) := by
  rw [← famD_eq ha hb]
  exact famThetaU_inversion ha hb hu

end ZQFamily
end Schema
end SIDEExplicitFormula
