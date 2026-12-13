/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamGrowth.lean
THIS PROGRAMME'S WORK (act b798, ruling (R408)(4)(c), the plan's group 5 of the build T1-b of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE GROWTH BOUND OF THE ENTIRE MULTIPLE, FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, following Growth.lean (the control, `c = 6`) with the
edge a parameter. `famA Q = famBase^s (Γ(s)⁻¹ ((1 − s) Λ₀(s) − 1) − (1 − s) Γ(s + 1)⁻¹)` is built from the pair of FamFEPair.lean; it is
entire (`famA_differentiable`) and equal to `(1 − s) Z(s)` off `1` (`famA_eq`). [T](4), at an edge `E = 3/2 + n` (FamBound.lean
`exists_famEdge_nat` gives one): `|famA(s)| ≤ M |s + 2n + 2|^{2n+3}` on `Re s ≥ 1 − E = −1/2 − n` (`famA_growth`, `exists_famGrowth`).
The right line `Re s = E` by the half-plane bound of FamBound.lean; the left line `Re s = −1/2 − n` by the functional equation, where
`1 − s = s̄ + (2n + 2)` and the gamma quotient is a product of `2n + 2` linear factors, each at most `|s + 2n + 2|`; between them
Phragmén–Lindelöf on the strip of width `2n + 2`, the order in the strip from `|1/Γ|` by the reflection formula `n + 1` units to the left
and from `Λ₀` bounded by its Mellin integral. At `n = 0` the shift is the control's `2` and the exponent its cube. Growth.lean's
form-free gamma bounds are called as they stand; the control's entire function `aE` is not used. The definitions of Family.lean are used as
they stand. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
SINCE ACT b808 ((R418)(4)(b), [T](3), [T](7)(v)): the upper bound of FamBound.lean is `r(m) + tail(E)` with `m = famLead Q` the leading
value (FamLead.lean) in the place of 1, and the bounds here read `r(m)` where they read `r(1)`, with no factor; the bundle is the eight
fields, so the statements hold at every form.
-/
import SIDEExplicitFormula.Schema.ZQ.FamBound
import SIDEExplicitFormula.Schema.ZQ.Growth

open scoped ComplexConjugate

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-! ### The entire multiple -/

/-- `(1 − s) Z(s)`, extended over the pole, from the pair of the form. -/
def famA (Q : BinForm) (hShape : FamShape Q) (s : ℂ) : ℂ :=
  famBase Q ^ s * ((Complex.Gamma s)⁻¹ * ((1 - s) * (famPair Q hShape).Λ₀ s - 1) - (1 - s) * (Complex.Gamma (s + 1))⁻¹)

theorem famA_differentiable {Q : BinForm} (hShape : FamShape Q) : Differentiable ℂ (famA Q hShape) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => famBase Q ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (famBase_ne Q))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) s := Complex.differentiable_one_div_Gamma s
  have h3 : DifferentiableAt ℂ (famPair Q hShape).Λ₀ s := (famPair Q hShape).differentiable_Λ₀ s
  have h4 : DifferentiableAt ℂ (fun s : ℂ => 1 - s) s := by fun_prop
  have hd : Differentiable ℂ (fun s : ℂ => s + 1) := by fun_prop
  have h5 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp hd) s
  have h6 := h1.mul ((h2.mul ((h4.mul h3).sub_const 1)).sub (h4.mul h5))
  exact h6

theorem famA_aux (B G H L u : ℂ) (hu : u ≠ 0) :
    B * (G * (u * L - 1) - u * H) = u * (B * (G * (L - 1 / u) - H)) := by
  have e : u * (B * (G * (L - 1 / u) - H)) = B * (G * (u * L - u * (1 / u)) - u * H) := by ring
  rw [e, mul_one_div_cancel hu]

theorem famA_eq {Q : BinForm} (hShape : FamShape Q) {s : ℂ} (hs : s ≠ 1) :
    famA Q hShape s = (1 - s) * famZqFn Q hShape s := by
  unfold famA famZqFn
  exact famA_aux _ _ _ _ _ (sub_ne_zero.mpr hs.symm)

/-- `Λ(s) = Λ(1 − s)` read through `famZqFn`, off the poles of the gamma factors. -/
theorem famFE {Q : BinForm} (hShape : FamShape Q) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1)
    (hG : Complex.Gamma z ≠ 0) (hG' : Complex.Gamma (1 - z) ≠ 0) :
    famBase Q ^ (-z) * Complex.Gamma z * famZqFn Q hShape z
      = famBase Q ^ (-(1 - z)) * Complex.Gamma (1 - z) * famZqFn Q hShape (1 - z) := by
  rw [mul_famZqFn_eq hShape h0 hG, mul_famZqFn_eq hShape (sub_ne_zero.mpr h1.symm) hG', famPair_Lambda_one_sub hShape]

/-! ### The base, `Λ₀` and the gamma function on a strip -/

theorem famBase_cpow_norm (Q : BinForm) (s : ℂ) : ‖famBase Q ^ s‖ = famLam Q ^ s.re := by
  rw [famBase_eq, Complex.norm_cpow_eq_rpow_re_of_pos (famLam_pos Q)]

theorem famBase_cpow_le (Q : BinForm) {p q : ℝ} {s : ℂ} (h1 : p ≤ s.re) (h2 : s.re ≤ q) :
    ‖famBase Q ^ s‖ ≤ famLam Q ^ p + famLam Q ^ q := by
  rw [famBase_cpow_norm]
  rcases le_total 1 (famLam Q) with h | h
  · exact (Real.rpow_le_rpow_of_exponent_le h h2).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (famLam_pos Q).le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge (famLam_pos Q) h h1).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (famLam_pos Q).le _))

/-- **`Λ₀` of the pair is bounded on vertical strips**: its Mellin integrand is dominated by the two edges', as Growth.lean's
`Lam0_bounded` at the control. -/
theorem famLam0_bounded {Q : BinForm} (hShape : FamShape Q) (a b : ℝ) :
    ∃ L : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖(famPair Q hShape).Λ₀ s‖ ≤ L := by
  have hc : ∀ x : ℝ, MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ ((x : ℂ) - 1) • (famPair Q hShape).f_modif t) (Set.Ioi 0) :=
    fun x => ((famPair Q hShape).isStrongFEPair_toStrongFEPair.hasMellin (x : ℂ)).1
  have hg : MeasureTheory.Integrable
      (fun t : ℝ => ‖(t : ℂ) ^ ((a : ℂ) - 1) • (famPair Q hShape).f_modif t‖
        + ‖(t : ℂ) ^ ((b : ℂ) - 1) • (famPair Q hShape).f_modif t‖)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    (MeasureTheory.Integrable.norm (hc a)).add (MeasureTheory.Integrable.norm (hc b))
  refine ⟨∫ t in Set.Ioi (0 : ℝ), (‖(t : ℂ) ^ ((a : ℂ) - 1) • (famPair Q hShape).f_modif t‖
    + ‖(t : ℂ) ^ ((b : ℂ) - 1) • (famPair Q hShape).f_modif t‖), fun s ha' hb' => ?_⟩
  show ‖∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • (famPair Q hShape).f_modif t‖ ≤ _
  refine MeasureTheory.norm_integral_le_of_norm_le hg ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have key : ∀ z : ℂ, ‖(t : ℂ) ^ (z - 1)‖ = t ^ (z.re - 1) := fun z => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
  rw [norm_smul, norm_smul, norm_smul, key s, key a, key b, Complex.ofReal_re, Complex.ofReal_re]
  have hr : t ^ (s.re - 1) ≤ t ^ (a - 1) + t ^ (b - 1) := by
    rcases le_total 1 t with h | h
    · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ht0.le _))
    · exact (Real.rpow_le_rpow_of_exponent_ge ht0 h (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg ht0.le _))
  calc t ^ (s.re - 1) * ‖(famPair Q hShape).f_modif t‖
      ≤ (t ^ (a - 1) + t ^ (b - 1)) * ‖(famPair Q hShape).f_modif t‖ :=
        mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    _ = t ^ (a - 1) * ‖(famPair Q hShape).f_modif t‖ + t ^ (b - 1) * ‖(famPair Q hShape).f_modif t‖ := add_mul _ _ _

/-- The real gamma function is bounded on `[1/2, B]`. -/
theorem famGamma_Icc_bound (B : ℝ) (hB : 1 ≤ B) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x ∈ Set.Icc (1 / 2 : ℝ) B, Real.Gamma x ≤ G := by
  have hc : ContinuousOn Real.Gamma (Set.Icc (1 / 2 : ℝ) B) := fun x hx => by
    have hx0 : 0 < x := by
      have h := hx.1
      linarith
    have hd : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma (fun m e => by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨G, hG⟩ := isCompact_Icc.bddAbove_image hc
  have h1 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) B, Real.Gamma x ≤ G := fun x hx => hG (Set.mem_image_of_mem _ hx)
  have h2 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) B := ⟨by norm_num, hB⟩
  exact ⟨G, (Real.Gamma_pos_of_pos one_pos).le.trans (h1 1 h2), h1⟩

/-- Off the real axis by at least `1`, each step of the recurrence makes `|1/Γ|` no larger. -/
theorem famInvGamma_add_nat {w : ℂ} (hw : 1 ≤ |w.im|) (m : ℕ) :
    ‖(Complex.Gamma (w + m))⁻¹‖ ≤ ‖(Complex.Gamma w)⁻¹‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    have him : (w + k).im = w.im := by simp
    have hn : 1 ≤ ‖w + k‖ := by
      have h := Complex.abs_im_le_norm (w + k)
      rw [him] at h
      linarith
    have hne : w + k ≠ 0 := fun h => by
      rw [h, norm_zero] at hn
      linarith
    have e : Complex.Gamma (w + ((k + 1 : ℕ) : ℂ)) = (w + k) * Complex.Gamma (w + k) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact Complex.Gamma_add_one (w + k) hne
    rw [e, mul_inv, norm_mul, norm_inv]
    calc ‖w + k‖⁻¹ * ‖(Complex.Gamma (w + k))⁻¹‖ ≤ 1 * ‖(Complex.Gamma (w + k))⁻¹‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn) (norm_nonneg _)
      _ = ‖(Complex.Gamma (w + k))⁻¹‖ := one_mul _
      _ ≤ ‖(Complex.Gamma w)⁻¹‖ := ih

/-- `1/Γ` on the strip `−1/2 − n ≤ Re s ≤ 3/2 + n`, off the real axis: the reflection formula `n + 1` units to the left. -/
theorem famInvGamma_strip (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, -1 / 2 - (n : ℝ) ≤ s.re → s.re ≤ 3 / 2 + (n : ℝ) →
    1 ≤ |s.im| → ‖(Complex.Gamma s)⁻¹‖ ≤ K * Real.exp (Real.pi * |s.im|) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨G, hG0, hG⟩ := famGamma_Icc_bound (5 / 2 + 2 * (n : ℝ)) (by linarith)
  refine ⟨G / Real.pi, div_nonneg hG0 Real.pi_pos.le, fun s h1 h2 h3 => ?_⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = s - ((n + 1 : ℕ) : ℂ) := ⟨_, rfl⟩
  have hws : s = w + ((n + 1 : ℕ) : ℂ) := by rw [hwdef, sub_add_cancel]
  have hwre : w.re = s.re - ((n : ℝ) + 1) := by
    rw [hwdef, Complex.sub_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
  have hwim : w.im = s.im := by
    rw [hwdef, Complex.sub_im, Complex.natCast_im, sub_zero]
  have hw1 : w.re < 1 := by
    rw [hwre]
    linarith
  have h4 := ZQ.norm_inv_Gamma_le hw1
  rw [hwim] at h4
  have h5 : Real.Gamma (1 - w.re) ≤ G := by
    rw [hwre]
    exact hG _ ⟨by linarith, by linarith⟩
  have h6 : ‖(Complex.Gamma w)⁻¹‖ ≤ G * Real.exp (Real.pi * |s.im|) / Real.pi :=
    h4.trans (by gcongr)
  have hw3 : 1 ≤ |w.im| := by
    rw [hwim]
    exact h3
  have h7 : ‖(Complex.Gamma s)⁻¹‖ ≤ ‖(Complex.Gamma w)⁻¹‖ := by
    rw [hws]
    exact famInvGamma_add_nat hw3 (n + 1)
  calc ‖(Complex.Gamma s)⁻¹‖ ≤ G * Real.exp (Real.pi * |s.im|) / Real.pi := h7.trans h6
    _ = G / Real.pi * Real.exp (Real.pi * |s.im|) := by ring

/-- `|Γ(w + k)| ≤ B^k |Γ(w)|` where each of the `k` linear factors is at most `B` and none is `0`. -/
theorem famGamma_add_nat_le {w : ℂ} {B : ℝ} (hB : 0 ≤ B) (k : ℕ) (hne : ∀ j : ℕ, j < k → w + (j : ℂ) ≠ 0)
    (hle : ∀ j : ℕ, j < k → ‖w + (j : ℂ)‖ ≤ B) : ‖Complex.Gamma (w + (k : ℂ))‖ ≤ B ^ k * ‖Complex.Gamma w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k < k + 1 := Nat.lt_succ_self k
    have e : Complex.Gamma (w + ((k + 1 : ℕ) : ℂ)) = (w + k) * Complex.Gamma (w + k) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact Complex.Gamma_add_one (w + k) (hne k hk)
    have ih' := ih (fun j hj => hne j (Nat.lt_succ_of_lt hj)) (fun j hj => hle j (Nat.lt_succ_of_lt hj))
    rw [e, norm_mul, pow_succ]
    calc ‖w + k‖ * ‖Complex.Gamma (w + k)‖ ≤ B * (B ^ k * ‖Complex.Gamma w‖) :=
          mul_le_mul (hle k hk) ih' (norm_nonneg _) hB
      _ = B ^ k * B * ‖Complex.Gamma w‖ := by ring

/-! ### The shift -/

/-- The shift of the bound at the edge `3/2 + n`: `2n + 2`. -/
def famShift (n : ℕ) : ℝ := 2 * (n : ℝ) + 2

theorem famShift_zero : famShift 0 = 2 := by
  unfold famShift
  norm_num

theorem famShift_re (n : ℕ) (s : ℂ) : (s + (famShift n : ℂ)).re = s.re + famShift n := by
  rw [Complex.add_re, Complex.ofReal_re]

theorem famShift_im (n : ℕ) (s : ℂ) : (s + (famShift n : ℂ)).im = s.im := by
  rw [Complex.add_im, Complex.ofReal_im, add_zero]

theorem one_le_norm_famShift (n : ℕ) {s : ℂ} (h : -1 / 2 - (n : ℝ) ≤ s.re) : 1 ≤ ‖s + (famShift n : ℂ)‖ := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (s + (famShift n : ℂ)).re = s.re + famShift n := famShift_re n s
  have h2 := Complex.abs_re_le_norm (s + (famShift n : ℂ))
  have h3 := le_abs_self (s + (famShift n : ℂ)).re
  have h4 : famShift n = 2 * (n : ℝ) + 2 := rfl
  linarith

theorem norm_one_sub_le_famShift (n : ℕ) {s : ℂ} (h : -1 / 2 - (n : ℝ) ≤ s.re) : ‖1 - s‖ ≤ ‖s + (famShift n : ℂ)‖ := by
  refine ZQ.norm_le_of_sq ?_
  rw [famShift_re, famShift_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  unfold famShift
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * s.re + 2 * (n : ℝ) + 1) (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ) + 3)]

theorem norm_add_nat_le_famShift (n : ℕ) {s : ℂ} (h : s.re = -1 / 2 - (n : ℝ)) {j : ℕ} (hj : j < 2 * n + 2) :
    ‖s + (j : ℂ)‖ ≤ ‖s + (famShift n : ℂ)‖ := by
  refine ZQ.norm_le_of_sq ?_
  rw [famShift_re, famShift_im, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, h]
  unfold famShift
  have hj2 : j + 1 ≤ 2 * n + 2 := hj
  have hj' : (j : ℝ) + 1 ≤ 2 * (n : ℝ) + 2 := by exact_mod_cast hj2
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ) + 2 - j) (by linarith : (0 : ℝ) ≤ (j : ℝ) + 1)]

/-! ### The two edges -/

/-- The right line: `|famA(s)| ≤ (r(1) + tail(E)) |s + 2n + 2|^{2n+3}` on `Re s ≥ E = 3/2 + n`. -/
theorem famA_right {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n)) {s : ℂ}
    (hs : 3 / 2 + (n : ℝ) ≤ s.re) :
    ‖famA Q hShape s‖ ≤ ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n)) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 3) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs1 : s ≠ 1 := fun h => by
    rw [h, Complex.one_re] at hs
    linarith
  have h1 : -1 / 2 - (n : ℝ) ≤ s.re := by linarith
  have hN1 := one_le_norm_famShift n h1
  have hN3 : ‖s + (famShift n : ℂ)‖ ≤ ‖s + (famShift n : ℂ)‖ ^ (2 * n + 3) := le_self_pow₀ hN1 (by omega)
  have hR0 : 0 ≤ (famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n) := add_nonneg (Nat.cast_nonneg _) (famTail_nonneg Q _)
  rw [famA_eq hShape hs1, norm_mul]
  calc ‖1 - s‖ * ‖famZqFn Q hShape s‖ ≤ ‖s + (famShift n : ℂ)‖ * ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n)) :=
        mul_le_mul (norm_one_sub_le_famShift n h1) (famZqFn_norm_le hShape hE.1 s hs) (norm_nonneg _) (norm_nonneg _)
    _ = ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n)) * ‖s + (famShift n : ℂ)‖ := mul_comm _ _
    _ ≤ ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n)) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 3) :=
        mul_le_mul_of_nonneg_left hN3 hR0

/-- The left line `Re s = −1/2 − n`, read off the right line by the functional equation: `1 − s = s̄ + (2n + 2)`. -/
theorem famA_left {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n)) {s : ℂ}
    (hs : s.re = -1 / 2 - (n : ℝ)) :
    ‖famA Q hShape s‖ ≤ famLam Q ^ (-(2 + 2 * (n : ℝ))) * ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n))
      * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 3) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs1 : s ≠ 1 := fun h => by
    rw [h, Complex.one_re] at hs
    linarith
  have hs0 : s ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hs
    linarith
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
  have hfe := famFE hShape hs0 hs1 hG hG'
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
  have hqs : ‖famBase Q ^ (-s)‖ = famLam Q ^ (1 / 2 + (n : ℝ)) := by
    rw [famBase_cpow_norm, Complex.neg_re, hs]
    congr 1
    ring
  have hq1 : ‖famBase Q ^ (-(1 - s))‖ = famLam Q ^ (-(3 / 2 + (n : ℝ))) := by
    rw [famBase_cpow_norm, Complex.neg_re, hre1]
  have hAB : famLam Q ^ (-(3 / 2 + (n : ℝ))) = famLam Q ^ (1 / 2 + (n : ℝ)) * famLam Q ^ (-(2 + 2 * (n : ℝ))) := by
    rw [← Real.rpow_add (famLam_pos Q)]
    congr 1
    ring
  have hN := congrArg norm hfe
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hqs, hq1, hAB] at hN
  have hApos : 0 < famLam Q ^ (1 / 2 + (n : ℝ)) := Real.rpow_pos_of_pos (famLam_pos Q) _
  have hGpos : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr hG
  have hXL : 0 ≤ famLam Q ^ (1 / 2 + (n : ℝ)) * famLam Q ^ (-(2 + 2 * (n : ℝ))) :=
    mul_nonneg hApos.le (Real.rpow_nonneg (famLam_pos Q).le _)
  have hZ1 : ‖famZqFn Q hShape (1 - s)‖ ≤ (famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n) :=
    famZqFn_norm_le hShape hE.1 (1 - s) hre1.ge
  have hZ : ‖famZqFn Q hShape s‖ ≤ famLam Q ^ (-(2 + 2 * (n : ℝ))) * ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n))
      * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hApos hGpos)
    rw [hN]
    calc famLam Q ^ (1 / 2 + (n : ℝ)) * famLam Q ^ (-(2 + 2 * (n : ℝ))) * ‖Complex.Gamma (1 - s)‖
          * ‖famZqFn Q hShape (1 - s)‖
        ≤ famLam Q ^ (1 / 2 + (n : ℝ)) * famLam Q ^ (-(2 + 2 * (n : ℝ)))
            * (‖s + (famShift n : ℂ)‖ ^ (2 * n + 2) * ‖Complex.Gamma s‖) * ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGam hXL) hZ1 (norm_nonneg _)
            (mul_nonneg hXL (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)))
      _ = famLam Q ^ (1 / 2 + (n : ℝ)) * ‖Complex.Gamma s‖ * (famLam Q ^ (-(2 + 2 * (n : ℝ)))
            * ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n)) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2)) := by ring
  rw [famA_eq hShape hs1, norm_mul]
  calc ‖1 - s‖ * ‖famZqFn Q hShape s‖
      ≤ ‖s + (famShift n : ℂ)‖ * (famLam Q ^ (-(2 + 2 * (n : ℝ))) * ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n))
          * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 2)) :=
        mul_le_mul (norm_one_sub_le_famShift n hs.ge) hZ (norm_nonneg _) (norm_nonneg _)
    _ = famLam Q ^ (-(2 + 2 * (n : ℝ))) * ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n))
          * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 3) := by ring

/-! ### The strip -/

/-- `famA` on the strip `−1/2 − n ≤ Re s ≤ 3/2 + n`, off the real axis: `exp(π|t|)` times a polynomial. -/
theorem famA_strip_bound {Q : BinForm} (hShape : FamShape Q) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ,
    -1 / 2 - (n : ℝ) ≤ s.re → s.re ≤ 3 / 2 + (n : ℝ) → 1 ≤ |s.im| →
    ‖famA Q hShape s‖ ≤ C * Real.exp (Real.pi * |s.im|) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 3) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨K, hK0, hK⟩ := famInvGamma_strip n
  obtain ⟨L, hL⟩ := famLam0_bounded hShape (-1 / 2 - (n : ℝ)) (3 / 2 + (n : ℝ))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans
    (hL 1 (by rw [Complex.one_re]; linarith) (by rw [Complex.one_re]; linarith))
  have hq0 : 0 ≤ famLam Q ^ (-1 / 2 - (n : ℝ)) + famLam Q ^ (3 / 2 + (n : ℝ)) :=
    add_nonneg (Real.rpow_nonneg (famLam_pos Q).le _) (Real.rpow_nonneg (famLam_pos Q).le _)
  have hC0 : 0 ≤ (famLam Q ^ (-1 / 2 - (n : ℝ)) + famLam Q ^ (3 / 2 + (n : ℝ))) * (K * (L + 2)) :=
    mul_nonneg hq0 (mul_nonneg hK0 (by linarith))
  refine ⟨_, hC0, fun s h1 h2 h3 => ?_⟩
  have hQ := famBase_cpow_le Q h1 h2
  have hn : 1 ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s
    linarith
  have hs0 : s ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    linarith
  have hN1 := one_le_norm_famShift n h1
  have hN0 : 0 ≤ ‖s + (famShift n : ℂ)‖ := norm_nonneg _
  have hone := norm_one_sub_le_famShift n h1
  have e : famA Q hShape s = famBase Q ^ s * ((Complex.Gamma s)⁻¹ * ((1 - s) * (famPair Q hShape).Λ₀ s - 1)
      - (1 - s) * (s⁻¹ * (Complex.Gamma s)⁻¹)) := by
    unfold famA
    rw [Complex.Gamma_add_one s hs0, mul_inv]
  have hb1 : ‖(1 - s) * (famPair Q hShape).Λ₀ s - 1‖ ≤ ‖s + (famShift n : ℂ)‖ * L + 1 := (norm_sub_le _ _).trans (by
    rw [norm_mul, norm_one]
    exact add_le_add (mul_le_mul hone (hL s h1 h2) (norm_nonneg _) hN0) le_rfl)
  have hinv : ‖s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hb2 : ‖(1 - s) * (s⁻¹ * (Complex.Gamma s)⁻¹)‖ ≤ ‖s + (famShift n : ℂ)‖ * (1 * ‖(Complex.Gamma s)⁻¹‖) := by
    rw [norm_mul, norm_mul, norm_inv]
    exact mul_le_mul hone (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hN0
  have hbd : ‖(Complex.Gamma s)⁻¹ * ((1 - s) * (famPair Q hShape).Λ₀ s - 1) - (1 - s) * (s⁻¹ * (Complex.Gamma s)⁻¹)‖
      ≤ ‖(Complex.Gamma s)⁻¹‖ * (‖s + (famShift n : ℂ)‖ * (L + 2)) := by
    calc _ ≤ ‖(Complex.Gamma s)⁻¹ * ((1 - s) * (famPair Q hShape).Λ₀ s - 1)‖
          + ‖(1 - s) * (s⁻¹ * (Complex.Gamma s)⁻¹)‖ := norm_sub_le _ _
      _ ≤ ‖(Complex.Gamma s)⁻¹‖ * (‖s + (famShift n : ℂ)‖ * L + 1)
          + ‖s + (famShift n : ℂ)‖ * (1 * ‖(Complex.Gamma s)⁻¹‖) :=
          add_le_add (by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left hb1 (norm_nonneg _)) hb2
      _ ≤ ‖(Complex.Gamma s)⁻¹‖ * (‖s + (famShift n : ℂ)‖ * (L + 2)) := by
          nlinarith [mul_nonneg (norm_nonneg (Complex.Gamma s)⁻¹) (sub_nonneg.mpr hN1)]
  have hpos : 0 ≤ ‖s + (famShift n : ℂ)‖ * (L + 2) := mul_nonneg hN0 (by linarith)
  have hN3 : ‖s + (famShift n : ℂ)‖ ≤ ‖s + (famShift n : ℂ)‖ ^ (2 * n + 3) := le_self_pow₀ hN1 (by omega)
  have hEx : 0 ≤ (famLam Q ^ (-1 / 2 - (n : ℝ)) + famLam Q ^ (3 / 2 + (n : ℝ))) * (K * (L + 2))
      * Real.exp (Real.pi * |s.im|) := mul_nonneg hC0 (Real.exp_pos _).le
  rw [e, norm_mul]
  calc ‖famBase Q ^ s‖ * _
      ≤ (famLam Q ^ (-1 / 2 - (n : ℝ)) + famLam Q ^ (3 / 2 + (n : ℝ)))
          * (K * Real.exp (Real.pi * |s.im|) * (‖s + (famShift n : ℂ)‖ * (L + 2))) :=
        mul_le_mul hQ (hbd.trans (mul_le_mul_of_nonneg_right (hK s h1 h2 h3) hpos)) (norm_nonneg _) hq0
    _ = (famLam Q ^ (-1 / 2 - (n : ℝ)) + famLam Q ^ (3 / 2 + (n : ℝ))) * (K * (L + 2))
          * Real.exp (Real.pi * |s.im|) * ‖s + (famShift n : ℂ)‖ := by ring
    _ ≤ (famLam Q ^ (-1 / 2 - (n : ℝ)) + famLam Q ^ (3 / 2 + (n : ℝ))) * (K * (L + 2))
          * Real.exp (Real.pi * |s.im|) * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 3) :=
        mul_le_mul_of_nonneg_left hN3 hEx

/-! ### Phragmén–Lindelöf -/

/-- **THE GROWTH BOUND AT AN EDGE `3/2 + n`**: `|famA(s)| ≤ M |s + 2n + 2|^{2n+3}` on `Re s ≥ −1/2 − n`, by Phragmén–Lindelöf between
the two edges for `famA(s)/(s + 2n + 2)^{2n+3}` on the strip of width `2n + 2`, whose a-priori order `exp(π|t|)` is below the
`exp(exp(|t|/(n + 1)))` the strip allows, `1/(n + 1) < π/(2n + 2)`. -/
theorem famA_growth {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -1 / 2 - (n : ℝ) ≤ s.re →
      ‖famA Q hShape s‖ ≤ M * ‖s + (famShift n : ℂ)‖ ^ (2 * n + 3) := by
  obtain ⟨C, hC0, hC⟩ := famA_strip_bound hShape n
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hpos : ∀ z : ℂ, -1 / 2 - (n : ℝ) ≤ z.re → 0 < ‖z + (famShift n : ℂ)‖ ^ (2 * n + 3) := fun z hz =>
    pow_pos (lt_of_lt_of_le zero_lt_one (one_le_norm_famShift n hz)) _
  have hne : ∀ z : ℂ, -1 / 2 - (n : ℝ) ≤ z.re → z + (famShift n : ℂ) ≠ 0 := fun z hz h => by
    have h1 := one_le_norm_famShift n hz
    rw [h, norm_zero] at h1
    linarith
  have hd : DifferentiableOn ℂ (fun z : ℂ => famA Q hShape z / (z + (famShift n : ℂ)) ^ (2 * n + 3))
      {z : ℂ | -1 / 2 - (n : ℝ) ≤ z.re} := by
    intro z hz
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (z + (famShift n : ℂ)) ^ (2 * n + 3)) z := by fun_prop
    have h3 : DifferentiableAt ℂ (fun z : ℂ => famA Q hShape z / (z + (famShift n : ℂ)) ^ (2 * n + 3)) z :=
      DifferentiableAt.div (famA_differentiable hShape z) h2 (pow_ne_zero _ (hne z hz))
    exact h3.differentiableWithinAt
  have hcl : closure (Complex.re ⁻¹' Set.Ioo (-1 / 2 - (n : ℝ)) (3 / 2 + (n : ℝ)))
      ⊆ {z : ℂ | -1 / 2 - (n : ℝ) ≤ z.re} :=
    closure_minimal (fun z hz => hz.1.le) (isClosed_le continuous_const Complex.continuous_re)
  have hfd : DiffContOnCl ℂ (fun z : ℂ => famA Q hShape z / (z + (famShift n : ℂ)) ^ (2 * n + 3))
      (Complex.re ⁻¹' Set.Ioo (-1 / 2 - (n : ℝ)) (3 / 2 + (n : ℝ))) :=
    (hd.mono hcl).diffContOnCl
  have hinv1 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := mul_one_div_cancel hn1.ne'
  have hO : Asymptotics.IsBigO
      (Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop
        ⊓ Filter.principal (Complex.re ⁻¹' Set.Ioo (-1 / 2 - (n : ℝ)) (3 / 2 + (n : ℝ))))
      (fun z : ℂ => famA Q hShape z / (z + (famShift n : ℂ)) ^ (2 * n + 3))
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
  have hR0 : 0 ≤ (famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n) := add_nonneg (Nat.cast_nonneg _) (famTail_nonneg Q _)
  have hLR : 0 ≤ famLam Q ^ (-(2 + 2 * (n : ℝ))) * ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n)) :=
    mul_nonneg (Real.rpow_nonneg (famLam_pos Q).le _) hR0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n)
      + famLam Q ^ (-(2 + 2 * (n : ℝ))) * ((famR Q (famLead Q) : ℝ) + famTail Q (3 / 2 + n)) := ⟨_, rfl⟩
  have hl : ∀ z : ℂ, z.re = -1 / 2 - (n : ℝ) →
      ‖famA Q hShape z / (z + (famShift n : ℂ)) ^ (2 * n + 3)‖ ≤ M := fun z hz => by
    rw [norm_div, norm_pow, div_le_iff₀ (hpos z hz.ge)]
    refine (famA_left hShape n hE hz).trans (mul_le_mul_of_nonneg_right ?_ (hpos z hz.ge).le)
    linarith
  have hr : ∀ z : ℂ, z.re = 3 / 2 + (n : ℝ) →
      ‖famA Q hShape z / (z + (famShift n : ℂ)) ^ (2 * n + 3)‖ ≤ M := fun z hz => by
    have hz1 : -1 / 2 - (n : ℝ) ≤ z.re := by linarith
    rw [norm_div, norm_pow, div_le_iff₀ (hpos z hz1)]
    refine (famA_right hShape n hE hz.ge).trans (mul_le_mul_of_nonneg_right ?_ (hpos z hz1).le)
    linarith
  refine ⟨M, by linarith, fun s hs => ?_⟩
  rcases le_total s.re (3 / 2 + (n : ℝ)) with h | h
  · have h2 := PhragmenLindelof.vertical_strip (a := -1 / 2 - (n : ℝ)) (b := 3 / 2 + (n : ℝ)) (C := M)
      (f := fun z : ℂ => famA Q hShape z / (z + (famShift n : ℂ)) ^ (2 * n + 3)) hfd
      ⟨1 / ((n : ℝ) + 1), hc1, Real.pi * ((n : ℝ) + 1), hO⟩ hl hr hs h
    have h3 : ‖famA Q hShape s / (s + (famShift n : ℂ)) ^ (2 * n + 3)‖ ≤ M := h2
    rwa [norm_div, norm_pow, div_le_iff₀ (hpos s hs)] at h3
  · refine (famA_right hShape n hE h).trans (mul_le_mul_of_nonneg_right ?_ (hpos s hs).le)
    linarith

/-- **[T](4), THE GROWTH BOUND FOR EVERY FORM**: an entire function equal to `(1 − s) Z(s)` off `1`; an edge `3/2 + n` exists; and at
every such edge `|A(s)| ≤ M |s + a|^N` on `Re s ≥ 1 − E`, with `a = 2n + 2` and `N = 2n + 3`. -/
theorem exists_famGrowth : (Q : BinForm) → (hShape : FamShape Q) → ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
    (∀ s : ℂ, s ≠ 1 → A s = (1 - s) * famZqFn Q hShape s) ∧ (∃ n : ℕ, FamEdge Q (3 / 2 + n)) ∧
    ∀ n : ℕ, FamEdge Q (3 / 2 + n) → ∃ M : ℝ, ∃ a : ℝ, ∃ N : ℕ, 0 ≤ M ∧
      ∀ s : ℂ, 1 - (3 / 2 + (n : ℝ)) ≤ s.re → ‖A s‖ ≤ M * ‖s + (a : ℂ)‖ ^ N := by
  intro Q hShape
  refine ⟨famA Q hShape, famA_differentiable hShape, fun s hs => famA_eq hShape hs, exists_famEdge_nat hShape,
    fun n hE => ?_⟩
  obtain ⟨M, hM0, hM⟩ := famA_growth hShape n hE
  refine ⟨M, famShift n, 2 * n + 3, hM0, fun s hs => hM s ?_⟩
  linarith

end ZQFamily
end Schema
end SIDEExplicitFormula
