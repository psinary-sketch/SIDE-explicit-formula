/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamThetaAll.lean
THIS PROGRAMME'S WORK (act b807, ruling (R417)(4)(b), [T](2), the opening act of Tier 3 of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE INVERSION OF THE THETA OF EVERY POSITIVE DEFINITE BINARY FORM, field (ix) of the bundle `FamShape` (FamShape.lean :28) with no
hypothesis on the form, by Tier 1's route (FamTheta.lean) with a general character. The form completed in `m`,
`Q(m, n) = a·(m + n·b/(2a))² + (D/(4a))·n²` (`famQR_eq_all`), the shift `b/(2a)` being `famShiftA`; summing in `m` at fixed `n` is
Mathlib's even kernel at the shift `n·b/(2a)` and the argument `u·a`, and its functional equation with the cosine kernel turns the inner
sum into `(ua)^{−1/2}` times the sum over `k` of `e(k·n·b/(2a))·exp(−πk²/(ua))`. So `θ(u) = (ua)^{−1/2}·G(u·D/(4a), 1/(ua))`
(`famThetaU_eq_all`), where `G(x, y)` is the double sum over `n` and `k` of `exp(−πn²x)·e(nkb/(2a))·exp(−πk²y)` (`famDblA`); the character
is unchanged when `n` and `k` are exchanged, so `G(x, y) = G(y, x)` by one exchange of an absolutely convergent double sum
(`famDblA_comm`), as `ZQ.dbl_comm` (Theta.lean :70) for the character of :23, the case `b/(2a) = 1/2`. The map `u ↦ 4/(Du)` exchanges
`x = uD/(4a)` and `y = 1/(ua)`, so `(ua)^{1/2}·θ(u) = (a·4/(Du))^{1/2}·θ(4/(Du))`, and dividing by `√a` gives the field
(`famThetaU_inversion_all`). `ZQ.cTerm` and `ZQ.dbl`, fixed at the shift 1/2, are not edited: the character and the double sum with the
form's `b/(2a)` are defined here; `ZQ.eG` and its summability are used as they stand. No file standing at v0.58 is edited. Nothing here
locates a zero or proves RH, GRH or any Hypothesis for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamLatticeAll
import SIDEExplicitFormula.Schema.ZQ.FamTheta

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- The shift of the form, `b/(2a)`. -/
def famShiftA (Q : BinForm) : ℝ := (Q.b : ℝ) / (2 * (Q.a : ℝ))

/-- The form completed in `m`: `Q(m, n) = a·(m + n·b/(2a))² + (D/(4a))·n²`. -/
theorem famQR_eq_all (Q : BinForm) (m n : ℤ) :
    famQR Q (m, n) = (Q.a : ℝ) * ((m : ℝ) + (n : ℝ) * famShiftA Q) ^ 2 + famD Q / (4 * (Q.a : ℝ)) * (n : ℝ) ^ 2 := by
  have hA : (Q.a : ℝ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  simp only [famQR, famD, famShiftA, BinForm.eval, BinForm.disc]
  push_cast
  first
    | (field_simp; ring)
    | field_simp

/-- The character `e(n·r·k) = exp(2πi (n r) k)`, the shift `r` a real number; at `r = 1/2` it is `ZQ.cTerm` (Theta.lean :23). -/
def famCTermA (r : ℝ) (n k : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((n : ℝ) * r : ℝ)) : ℂ) * (k : ℂ))

theorem famCTermA_comm (r : ℝ) (n k : ℤ) : famCTermA r n k = famCTermA r k n := by
  unfold famCTermA
  congr 1
  push_cast
  ring

theorem norm_famCTermA (r : ℝ) (n k : ℤ) : ‖famCTermA r n k‖ = 1 := by
  unfold famCTermA
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((((n : ℝ) * r : ℝ)) : ℂ) * (k : ℂ)
      = ((2 * Real.pi * ((n : ℝ) * r) * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **The double sum with the form's character.** -/
def famDblTermA (r x y : ℝ) (n k : ℤ) : ℂ := ((ZQ.eG x n : ℝ) : ℂ) * (famCTermA r n k * ((ZQ.eG y k : ℝ) : ℂ))

def famDblA (r x y : ℝ) : ℂ := ∑' n : ℤ, ∑' k : ℤ, famDblTermA r x y n k

theorem famDblA_summable (r : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Summable (Function.uncurry (famDblTermA r x y)) := by
  refine Summable.of_norm ?_
  have h := (ZQ.eG_summable hx).mul_of_nonneg (ZQ.eG_summable hy) (fun n => ZQ.eG_nonneg x n) (fun k => ZQ.eG_nonneg y k)
  refine h.congr (fun p => ?_)
  obtain ⟨n, k⟩ := p
  show ZQ.eG x n * ZQ.eG y k = ‖famDblTermA r x y n k‖
  unfold famDblTermA
  rw [norm_mul, norm_mul, norm_famCTermA, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (ZQ.eG_nonneg x n), Real.norm_of_nonneg (ZQ.eG_nonneg y k)]

/-- **The exchange**: `G(x, y) = G(y, x)`, the character being symmetric in `n` and `k`. -/
theorem famDblA_comm (r : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : famDblA r x y = famDblA r y x := by
  unfold famDblA
  calc ∑' n : ℤ, ∑' k : ℤ, famDblTermA r x y n k
      = ∑' k : ℤ, ∑' n : ℤ, famDblTermA r x y n k := ((famDblA_summable r hx hy).tsum_comm).symm
    _ = ∑' n : ℤ, ∑' k : ℤ, famDblTermA r y x n k := by
        refine tsum_congr (fun k => tsum_congr (fun n => ?_))
        unfold famDblTermA
        rw [famCTermA_comm r n k]
        ring

/-- **The step** for every form: `θ(a) = (a·Q.a)^{−1/2}·G(a·D/(4·Q.a), 1/(a·Q.a))`. -/
theorem famThetaU_eq_all (Q : BinForm) {a : ℝ} (hu : 0 < a) :
    ((famThetaU Q a : ℝ) : ℂ) = ((1 / (a * (Q.a : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      famDblA (famShiftA Q) (a * (famD Q / (4 * (Q.a : ℝ)))) (1 / (a * (Q.a : ℝ))) := by
  have hπ := Real.pi_pos
  have hA : (0 : ℝ) < (Q.a : ℝ) := by exact_mod_cast Q.a_pos
  have hpos : 0 < a * (Q.a : ℝ) := mul_pos hu hA
  have hs := famLattice_summable_all Q (c := Real.pi * a) (mul_pos hπ hu)
  have h1 : famThetaU Q a = ∑' n : ℤ, ZQ.eG (a * (famD Q / (4 * (Q.a : ℝ)))) n *
      HurwitzZeta.evenKernel ((((n : ℝ) * famShiftA Q : ℝ)) : UnitAddCircle) (a * (Q.a : ℝ)) := by
    unfold famThetaU
    have h0 := ((Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ × ℤ => Real.exp (-(Real.pi * a) * famQR Q p))).symm
    rw [h0]
    have hs' : Summable (fun p : ℤ × ℤ => Real.exp (-(Real.pi * a) * famQR Q ((Equiv.prodComm ℤ ℤ) p))) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr hs
    rw [hs'.tsum_prod]
    refine tsum_congr (fun n => ?_)
    have hk := (HurwitzZeta.hasSum_int_evenKernel ((n : ℝ) * famShiftA Q) hpos).tsum_eq
    rw [← hk, ← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    show Real.exp (-(Real.pi * a) * famQR Q (m, n))
      = ZQ.eG (a * (famD Q / (4 * (Q.a : ℝ)))) n * Real.exp (-Real.pi * ((m : ℝ) + (n : ℝ) * famShiftA Q) ^ 2 * (a * (Q.a : ℝ)))
    rw [famQR_eq_all Q]
    unfold ZQ.eG
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : ∀ n : ℤ, ((HurwitzZeta.evenKernel ((((n : ℝ) * famShiftA Q : ℝ)) : UnitAddCircle) (a * (Q.a : ℝ)) : ℝ) : ℂ)
      = ((1 / (a * (Q.a : ℝ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ∑' k : ℤ, famCTermA (famShiftA Q) n k * ((ZQ.eG (1 / (a * (Q.a : ℝ))) k : ℝ) : ℂ) := by
    intro n
    have hk : ∑' k : ℤ, famCTermA (famShiftA Q) n k * ((ZQ.eG (1 / (a * (Q.a : ℝ))) k : ℝ) : ℂ)
        = ((HurwitzZeta.cosKernel ((((n : ℝ) * famShiftA Q : ℝ)) : UnitAddCircle) (1 / (a * (Q.a : ℝ))) : ℝ) : ℂ) :=
      (HurwitzZeta.hasSum_int_cosKernel ((n : ℝ) * famShiftA Q) (t := 1 / (a * (Q.a : ℝ))) (one_div_pos.mpr hpos)).tsum_eq
    rw [hk, HurwitzZeta.evenKernel_functional_equation, Complex.ofReal_mul]
  rw [h1, Complex.ofReal_tsum]
  unfold famDblA
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [Complex.ofReal_mul, hc n]
  have he : ∑' k : ℤ, famDblTermA (famShiftA Q) (a * (famD Q / (4 * (Q.a : ℝ)))) (1 / (a * (Q.a : ℝ))) n k
      = ((ZQ.eG (a * (famD Q / (4 * (Q.a : ℝ)))) n : ℝ) : ℂ) *
        ∑' k : ℤ, famCTermA (famShiftA Q) n k * ((ZQ.eG (1 / (a * (Q.a : ℝ))) k : ℝ) : ℂ) := by
    rw [← tsum_mul_left]
    rfl
  rw [he]
  ring

/-- **Field (ix) for every form, the inversion of the theta of the form** ([T](2)):
`√u · Θ_Q(u) = √(4/(Du)) · Θ_Q(4/(Du))`, in the field's own words with `famD Q`. -/
theorem famThetaU_inversion_all (Q : BinForm) {u : ℝ} (hu : 0 < u) :
    u ^ (1 / 2 : ℝ) * famThetaU Q u = (4 / (famD Q * u)) ^ (1 / 2 : ℝ) * famThetaU Q (4 / (famD Q * u)) := by
  have hD := famD_pos Q
  have hD0 : famD Q ≠ 0 := hD.ne'
  have hu0 : u ≠ 0 := hu.ne'
  have hApos : (0 : ℝ) < (Q.a : ℝ) := by exact_mod_cast Q.a_pos
  have hA0 : (Q.a : ℝ) ≠ 0 := hApos.ne'
  have hv : 0 < 4 / (famD Q * u) := div_pos (by norm_num) (mul_pos hD hu)
  have e1 : 4 / (famD Q * u) * (famD Q / (4 * (Q.a : ℝ))) = 1 / (u * (Q.a : ℝ)) := by
    field_simp
    try ring
  have e2 : 1 / (4 / (famD Q * u) * (Q.a : ℝ)) = u * (famD Q / (4 * (Q.a : ℝ))) := by
    field_simp
    try ring
  have hx : 0 < u * (famD Q / (4 * (Q.a : ℝ))) := mul_pos hu (div_pos hD (by linarith))
  have hy : 0 < 1 / (u * (Q.a : ℝ)) := one_div_pos.mpr (mul_pos hu hApos)
  have h1 := famThetaU_eq_all Q hu
  have h2 := famThetaU_eq_all Q hv
  rw [e1, e2, famDblA_comm (famShiftA Q) hy hx] at h2
  have hpu : 0 < u * (Q.a : ℝ) := mul_pos hu hApos
  have hpv : 0 < 4 / (famD Q * u) * (Q.a : ℝ) := mul_pos hv hApos
  have hA' : 0 < (u * (Q.a : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpu _
  have hB' : 0 < (4 / (famD Q * u) * (Q.a : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpv _
  have hA1 : (u * (Q.a : ℝ)) ^ (1 / 2 : ℝ) * (1 / (u * (Q.a : ℝ)) ^ (1 / 2 : ℝ)) = 1 := mul_one_div_cancel hA'.ne'
  have hB1 : (4 / (famD Q * u) * (Q.a : ℝ)) ^ (1 / 2 : ℝ) * (1 / (4 / (famD Q * u) * (Q.a : ℝ)) ^ (1 / 2 : ℝ)) = 1 :=
    mul_one_div_cancel hB'.ne'
  have key : (u * (Q.a : ℝ)) ^ (1 / 2 : ℝ) * famThetaU Q u
      = (4 / (famD Q * u) * (Q.a : ℝ)) ^ (1 / 2 : ℝ) * famThetaU Q (4 / (famD Q * u)) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_mul, h1, h2, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, hA1, hB1]
  have hmu : (u * (Q.a : ℝ)) ^ (1 / 2 : ℝ) = u ^ (1 / 2 : ℝ) * (Q.a : ℝ) ^ (1 / 2 : ℝ) := Real.mul_rpow hu.le hApos.le
  have hmv : (4 / (famD Q * u) * (Q.a : ℝ)) ^ (1 / 2 : ℝ) = (4 / (famD Q * u)) ^ (1 / 2 : ℝ) * (Q.a : ℝ) ^ (1 / 2 : ℝ) :=
    Real.mul_rpow hv.le hApos.le
  rw [hmu, hmv] at key
  have hAh : 0 < (Q.a : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hApos _
  exact mul_left_cancel₀ hAh.ne' (by linear_combination key)

end ZQFamily
end Schema
end SIDEExplicitFormula
