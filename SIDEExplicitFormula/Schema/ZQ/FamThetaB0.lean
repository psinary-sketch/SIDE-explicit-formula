/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamThetaB0.lean
THIS PROGRAMME'S WORK (act b805, ruling (R415)(4)(b), [T](2), the build's act T2 of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE INVERSION OF THE THETA OF THE FORMS `x² + cy²`, `c ≥ 1`: the field (ix) of the bundle `FamShape` (FamShape.lean :28) for every form
`Q` of Family.lean with `a = 1` and `b = 0`, in the field's own words with `famD Q` (`famThetaU_inversion_b0`), the statement of Tier 1 at
FamTheta.lean :69. The route is the navigator's lead (A) of (R415)[T](6)(iii), not Tier 1's: at `b = 0` the form splits, so the theta of
the form is the product `θ(u) = ϑ(u)·ϑ(cu)` of two one-variable theta functions, `ϑ(t) = Σ_{m ∈ ℤ} exp(−π m² t)`, Mathlib's even kernel at
the shift 0 (`famThetaU_eq_b0`); the one-variable inversion `ϑ(t) = t^(−1/2)·ϑ(1/t)` is stated here again under its own name
(`evenKernel_zero_inv_b0`), its proof that of `zK_feq` (Schema/ZetaBox/Split.lean :81), which this file does not import; and since
`D = 4c` (`famD_eq_b0`), `4/(Du) = 1/(cu)` and `c·(4/(Du)) = 1/u`, so both sides are `ϑ(1/u)·ϑ(cu)`. The definition `famThetaU`
(FamTheta.lean :22) is used as it stands; no file standing at v0.57 is edited. Nothing here locates a zero or proves RH, GRH or any
Hypothesis for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamTheta
import SIDEExplicitFormula.Schema.ZQ.FamLatticeB0

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- `c > 0` as a real number where `a = 1` and `b = 0`. -/
theorem fam_cR_pos_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) : (0 : ℝ) < (Q.c : ℝ) := by
  have h := fam_c_pos_b0 ha hb
  have h' : (0 : ℤ) < Q.c := by omega
  exact_mod_cast h'

/-- **The one-variable inversion** `ϑ(t) = t^(−1/2)·ϑ(1/t)`, `ϑ = evenKernel 0`, for `t > 0`: `zK_feq` (Schema/ZetaBox/Split.lean :81)
stated again with the shift written as the real `0`, as `HurwitzZeta.hasSum_int_evenKernel` writes it. -/
theorem evenKernel_zero_inv_b0 {t : ℝ} (ht : 0 < t) :
    HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t
      = t ^ (-(1 / 2 : ℝ)) * HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t⁻¹ := by
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by
    first
    | rfl
    | simp
  rw [h0, HurwitzZeta.evenKernel_functional_equation 0 t, ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero, Real.rpow_neg ht.le]
  simp only [one_div]

/-- **The theta of the form splits**: `θ(u) = ϑ(u)·ϑ(cu)` for `u > 0`, the sum over the lattice taken as a double sum and each factor
Mathlib's even kernel at the shift 0. -/
theorem famThetaU_eq_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {u : ℝ} (hu : 0 < u) :
    famThetaU Q u = HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) u
      * HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) ((Q.c : ℝ) * u) := by
  have hπ := Real.pi_pos
  have hcu : 0 < (Q.c : ℝ) * u := mul_pos (fam_cR_pos_b0 ha hb) hu
  have hs := famLattice_summable_b0 ha hb (c := Real.pi * u) (mul_pos hπ hu)
  have hA := (HurwitzZeta.hasSum_int_evenKernel (0 : ℝ) hu).tsum_eq
  have hB := (HurwitzZeta.hasSum_int_evenKernel (0 : ℝ) hcu).tsum_eq
  unfold famThetaU
  rw [hs.tsum_prod, ← hA, ← hB, ← tsum_mul_right]
  refine tsum_congr (fun m => ?_)
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  show Real.exp (-(Real.pi * u) * famQR Q (m, n))
    = Real.exp (-Real.pi * ((m : ℝ) + 0) ^ 2 * u) * Real.exp (-Real.pi * ((n : ℝ) + 0) ^ 2 * ((Q.c : ℝ) * u))
  rw [famQR_eq_b0 ha hb, famD_eq_b0 ha hb, ← Real.exp_add]
  congr 1
  ring

/-- **The inversion of the theta of the form at `b = 0`** ([T](2), the field (ix) of `FamShape`):
`√u · Θ_Q(u) = √(4/(Du)) · Θ_Q(4/(Du))`, with `famD Q = 4c` (`famD_eq_b0`); in ordinary mathematics `√u·θ(u) = (cu)^(−1/2)·θ(1/(cu))`. -/
theorem famThetaU_inversion_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {u : ℝ} (hu : 0 < u) :
    u ^ (1 / 2 : ℝ) * famThetaU Q u = (4 / (famD Q * u)) ^ (1 / 2 : ℝ) * famThetaU Q (4 / (famD Q * u)) := by
  have hc := fam_cR_pos_b0 ha hb
  have hc0 : (Q.c : ℝ) ≠ 0 := hc.ne'
  have hu0 : u ≠ 0 := hu.ne'
  have hv : 0 < 4 / (famD Q * u) := div_pos (by norm_num) (mul_pos (famD_pos Q) hu)
  have hcv : (Q.c : ℝ) * (4 / (famD Q * u)) = u⁻¹ := by
    rw [famD_eq_b0 ha hb]
    field_simp
    try ring
  have hvi : (4 / (famD Q * u))⁻¹ = (Q.c : ℝ) * u := by
    rw [famD_eq_b0 ha hb]
    field_simp
    try ring
  have h1 : ∀ X : ℝ, u ^ (1 / 2 : ℝ) * (u ^ (-(1 / 2 : ℝ)) * X) = X := by
    intro X
    rw [← mul_assoc, ← Real.rpow_add hu]
    norm_num
  have h2 : ∀ X : ℝ, (4 / (famD Q * u)) ^ (1 / 2 : ℝ) * ((4 / (famD Q * u)) ^ (-(1 / 2 : ℝ)) * X) = X := by
    intro X
    rw [← mul_assoc, ← Real.rpow_add hv]
    norm_num
  rw [famThetaU_eq_b0 ha hb hu, famThetaU_eq_b0 ha hb hv, hcv, evenKernel_zero_inv_b0 hu, evenKernel_zero_inv_b0 hv, hvi,
    mul_assoc (u ^ (-(1 / 2 : ℝ))), mul_assoc ((4 / (famD Q * u)) ^ (-(1 / 2 : ℝ))), h1, h2]
  all_goals ring

end ZQFamily
end Schema
end SIDEExplicitFormula
