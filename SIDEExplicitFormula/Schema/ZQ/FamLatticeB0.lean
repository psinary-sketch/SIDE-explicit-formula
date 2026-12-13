/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamLatticeB0.lean
THIS PROGRAMME'S WORK (act b805, ruling (R415)(4)(a), [T](1), the build's act T2 of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE LATTICE OF THE FORMS `x² + cy²`, `c ≥ 1`, AND ITS CONVERGENCE: the eight fields of the bundle `FamShape` (FamShape.lean :28) other
than the inversion, for every form `Q` of Family.lean with `a = 1` and `b = 0`. Following FamLattice.lean (the forms `x² + xy + cy²`) with
the middle coefficient 0: the structure's condition on the discriminant gives `c ≥ 1` (`fam_c_pos_b0`); `D = −disc` is `4c`
(`famD_eq_b0`); the form needs no completing, `Q(m, n) = m² + (D/4)n²` (`famQR_eq_b0`); `m² + n² ≤ Q(m, n)` (`fam_eval_ge_b0`), so the lower
bound `(m² + n²)/2` of FamLattice.lean holds (`fam_half_le_qR_b0`) and each fibre over `k ≥ 1` lies in the box `famBoxF` of side `2k`, which
names no shape. Each statement of FamLattice.lean that the bundle reads is stated here again under a new name with the suffix `_b0`, its
proof FamLattice.lean's with the pair `Q.a = 1`, `Q.b = 0` in the place of `Q.a = 1`, `Q.b = 1`; and the last field, that the form
represents 1 (`famR_one_pos_b0`), by the pair `(1, 0)` as at FamShape.lean :60 to :65. The definitions that name no shape (`famD`, `famQR`,
`famQN`, `famBoxF`, `famR`) are used as they stand; no file standing at v0.57 is edited. Nothing here locates a zero or proves RH, GRH or
any Hypothesis for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamLattice

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

theorem fam_c_pos_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) : 1 ≤ Q.c := by
  have h := Q.disc_neg
  rw [ha, hb] at h
  norm_num at h
  omega

/-- `D = −disc = 4c` where `a = 1` and `b = 0`. -/
theorem famD_eq_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) : famD Q = 4 * (Q.c : ℝ) := by
  unfold famD BinForm.disc
  rw [ha, hb]
  push_cast
  ring

theorem fam_eval_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (m n : ℤ) : Q.eval m n = m ^ 2 + Q.c * n ^ 2 := by
  unfold BinForm.eval
  rw [ha, hb]
  ring

/-- The form as it stands: `Q(m, n) = m² + (D/4)·n²`, no completing needed. -/
theorem famQR_eq_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (m n : ℤ) :
    famQR Q (m, n) = (m : ℝ) ^ 2 + (famD Q / 4) * (n : ℝ) ^ 2 := by
  rw [famD_eq_b0 ha hb]
  simp only [famQR, fam_eval_b0 ha hb]
  push_cast
  ring

/-- `Q ≥ m² + n²`: `Q − m² − n² = (c − 1)n²`. -/
theorem fam_eval_ge_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (m n : ℤ) : m ^ 2 + n ^ 2 ≤ Q.eval m n := by
  rw [fam_eval_b0 ha hb]
  have hc := fam_c_pos_b0 ha hb
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg n)]

/-- `2Q ≥ m² + n²`, FamLattice.lean :59's statement at `b = 0`. -/
theorem fam_two_mul_eval_ge_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (m n : ℤ) : m ^ 2 + n ^ 2 ≤ 2 * Q.eval m n := by
  have h := fam_eval_ge_b0 ha hb m n
  nlinarith [sq_nonneg m, sq_nonneg n]

/-- `Q ≥ (m² + n²)/2`. -/
theorem fam_half_le_qR_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (p : ℤ × ℤ) :
    ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2 ≤ famQR Q p := by
  have h := fam_two_mul_eval_ge_b0 ha hb p.1 p.2
  have h' : ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) ≤ ((2 * Q.eval p.1 p.2 : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  unfold famQR
  linarith

theorem fam_eval_nonneg_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (m n : ℤ) : 0 ≤ Q.eval m n := by
  have h := fam_two_mul_eval_ge_b0 ha hb m n
  nlinarith [sq_nonneg m, sq_nonneg n]

/-- **Field (i)** at `b = 0` (FamLattice.lean :77). -/
theorem famQR_nonneg_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (p : ℤ × ℤ) : 0 ≤ famQR Q p := by
  unfold famQR
  exact_mod_cast fam_eval_nonneg_b0 ha hb p.1 p.2

/-- The form is at least 1 off the origin. -/
theorem fam_one_le_eval_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {p : ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ Q.eval p.1 p.2 := by
  obtain ⟨m, n⟩ := p
  show 1 ≤ Q.eval m n
  have h2 := fam_two_mul_eval_ge_b0 ha hb m n
  by_contra h
  have hQ : Q.eval m n ≤ 0 := by omega
  have hn : n = 0 := by
    by_contra hn
    have hpos : 0 < n ^ 2 := by positivity
    nlinarith [sq_nonneg m]
  subst hn
  have hm : m = 0 := by
    by_contra hm
    have hpos : 0 < m ^ 2 := by positivity
    nlinarith
  subst hm
  exact hp rfl

/-- **Field (ii)** at `b = 0` (FamLattice.lean :103). -/
theorem fam_one_le_qR_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {p : ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ famQR Q p := by
  unfold famQR
  exact_mod_cast fam_one_le_eval_b0 ha hb hp

/-- **Field (iii)** at `b = 0`, the Gaussian sum over the lattice (FamLattice.lean :108). -/
theorem famLattice_summable_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ => Real.exp (-c * famQR Q p)) := by
  have h1 := ZQ.gauss_summable (c := c / 2) (by positivity)
  have h2 := h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) h2
  show Real.exp (-c * famQR Q p) ≤ Real.exp (-(c / 2) * (p.1 : ℝ) ^ 2) * Real.exp (-(c / 2) * (p.2 : ℝ) ^ 2)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := fam_half_le_qR_b0 ha hb p
  nlinarith [mul_le_mul_of_nonneg_left this hc.le]

/-- **Field (iv)** at `b = 0` (FamLattice.lean :122). -/
theorem famQN_cast_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (p : ℤ × ℤ) : ((famQN Q p : ℕ) : ℝ) = famQR Q p := by
  have h0 := fam_eval_nonneg_b0 ha hb p.1 p.2
  have h : ((famQN Q p : ℕ) : ℤ) = Q.eval p.1 p.2 := by
    unfold famQN
    omega
  unfold famQR
  rw [← h]
  simp

/-- A point of the form's fibre over `k ≥ 1` lies in the box, by `m² + n² ≤ 2k ≤ (2k)²`. -/
theorem fam_mem_box_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {k : ℕ} (hk : k ≠ 0) {m n : ℤ} (h : Q.eval m n = (k : ℤ)) :
    (-(2 * (k : ℤ)) ≤ m ∧ m ≤ 2 * (k : ℤ)) ∧ (-(2 * (k : ℤ)) ≤ n ∧ n ≤ 2 * (k : ℤ)) := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have h2 := fam_two_mul_eval_ge_b0 ha hb m n
  rw [h] at h2
  have hk2 : 2 * (k : ℤ) ≤ (2 * (k : ℤ)) ^ 2 := by nlinarith
  have hm : m ^ 2 ≤ (2 * (k : ℤ)) ^ 2 := by nlinarith [sq_nonneg n]
  have hn : n ^ 2 ≤ (2 * (k : ℤ)) ^ 2 := by nlinarith [sq_nonneg m]
  exact ⟨abs_le_of_sq_le_sq' hm (by omega), abs_le_of_sq_le_sq' hn (by omega)⟩

/-- The fibre over `k ≥ 1` is the box's filter. -/
theorem famSet_eq_boxF_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {k : ℕ} (hk : k ≠ 0) :
    {p : ℤ × ℤ | Q.eval p.1 p.2 = (k : ℤ)} = ↑(famBoxF Q k) := by
  ext p
  rw [Set.mem_setOf_eq, Finset.mem_coe, famBoxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨fun h => ⟨fam_mem_box_b0 ha hb hk h, h⟩, fun h => h.2⟩

/-- **`famR Q k` is the number of pairs with `Q = k`**, the box's count. -/
theorem famR_eq_card_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {k : ℕ} (hk : k ≠ 0) : famR Q k = (famBoxF Q k).card := by
  rw [famR, if_neg hk, famSet_eq_boxF_b0 ha hb hk, Set.ncard_coe_finset]

/-- The fibre over `k ≥ 1`, as a preimage of `famQN`, is the box's filter. -/
theorem famPreimage_boxF_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {k : ℕ} (hk : k ≠ 0) :
    (famQN Q ⁻¹' {k} : Set (ℤ × ℤ)) = ↑(famBoxF Q k) := by
  ext p
  have h0 := fam_eval_nonneg_b0 ha hb p.1 p.2
  have hiff : famQN Q p = k ↔ Q.eval p.1 p.2 = (k : ℤ) := by
    unfold famQN
    omega
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff, famBoxF, Finset.mem_coe, Finset.mem_filter, Finset.coe_filter,
    Finset.mem_product, Finset.mem_Icc, Set.mem_setOf_eq]
  constructor
  · intro h
    exact ⟨fam_mem_box_b0 ha hb hk h, h⟩
  · intro h
    exact h.2

/-- The fibre over `0` is the origin. -/
theorem famPreimage_zero_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) :
    (famQN Q ⁻¹' {0} : Set (ℤ × ℤ)) = ↑({0} : Finset (ℤ × ℤ)) := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_singleton]
  constructor
  · intro h
    by_contra hp
    have h1 := fam_one_le_eval_b0 ha hb hp
    unfold famQN at h
    omega
  · rintro rfl
    simp [famQN, BinForm.eval]

/-- **Field (vi)** at `b = 0`, the sum over the lattice grouped by the form's value (FamLattice.lean :199). -/
theorem famHasSum_fiber_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (φ : ℕ → ℝ) (hφ : Summable fun p : ℤ × ℤ => φ (famQN Q p)) :
    HasSum (fun k : ℕ => if k = 0 then φ 0 else (famR Q k : ℝ) * φ k) (∑' p : ℤ × ℤ, φ (famQN Q p)) := by
  have h := hφ.hasSum.tsum_fiberwise (famQN Q)
  have e : (fun k : ℕ => if k = 0 then φ 0 else (famR Q k : ℝ) * φ k)
      = fun c : ℕ => ∑' b : (famQN Q ⁻¹' {c} : Set (ℤ × ℤ)), φ (famQN Q b) := by
    funext k
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, famPreimage_zero_b0 ha hb, Finset.tsum_subtype' ({0} : Finset (ℤ × ℤ)) (fun p => φ (famQN Q p)),
        Finset.sum_singleton]
      simp [famQN, BinForm.eval]
    · rw [if_neg hk, famPreimage_boxF_b0 ha hb hk, Finset.tsum_subtype' (famBoxF Q k) (fun p => φ (famQN Q p))]
      have hc : ∀ p ∈ famBoxF Q k, φ (famQN Q p) = φ k := by
        intro p hp
        have hp' : p ∈ (↑(famBoxF Q k) : Set (ℤ × ℤ)) := hp
        rw [← famPreimage_boxF_b0 ha hb hk] at hp'
        have : famQN Q p = k := hp'
        rw [this]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, famR_eq_card_b0 ha hb hk]
  rw [e]
  exact h

/-- The sum of `Q^{−σ}` over the lattice, by comparison with the sup norm on `ℤ²`. -/
theorem famLattice_rpow_summable_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : ℤ × ℤ => ((famQN Q p : ℕ) : ℝ) ^ (-σ)) := by
  have hσ0 : 0 < σ := by linarith
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)
  have h' := ((finTwoArrowEquiv ℤ).symm.summable_iff).mpr h
  have hG := h'.mul_left ((2 : ℝ) ^ σ)
  refine Summable.of_nonneg_of_le (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun p => ?_) hG
  simp only [Function.comp_apply]
  by_cases hp : p = 0
  · subst hp
    have h0 : ((famQN Q 0 : ℕ) : ℝ) = 0 := by simp [famQN, BinForm.eval]
    rw [h0, Real.zero_rpow (neg_ne_zero.mpr hσ0.ne')]
    positivity
  · set x : Fin 2 → ℤ := (finTwoArrowEquiv ℤ).symm p with hx
    have hQ := fam_one_le_qR_b0 ha hb hp
    have hbound := fam_half_le_qR_b0 ha hb p
    have hx0 : x 0 = p.1 := by simp [hx, finTwoArrowEquiv]
    have hx1 : x 1 = p.2 := by simp [hx, finTwoArrowEquiv]
    have key : ∀ i : Fin 2, ((x i : ℤ) : ℝ) ^ 2 ≤ 2 * famQR Q p := by
      rw [Fin.forall_fin_two, hx0, hx1]
      constructor
      · nlinarith [sq_nonneg (p.2 : ℝ)]
      · nlinarith [sq_nonneg (p.1 : ℝ)]
    have hr0 : ‖x‖ ≤ Real.sqrt (2 * famQR Q p) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun i => ?_)
      rw [Int.norm_eq_abs]
      exact Real.abs_le_sqrt (key i)
    have hxne : x ≠ 0 := by
      intro h0
      apply hp
      apply Prod.ext
      · have h2 := congrFun h0 0
        rw [hx0] at h2
        simpa using h2
      · have h2 := congrFun h0 1
        rw [hx1] at h2
        simpa using h2
    have hrpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hr2 : ‖x‖ ^ 2 / 2 ≤ famQR Q p := by
      have h1 : ‖x‖ ^ 2 ≤ 2 * famQR Q p := by
        have := pow_le_pow_left₀ hrpos.le hr0 2
        rwa [Real.sq_sqrt (by linarith)] at this
      linarith
    rw [famQN_cast_b0 ha hb]
    have hmono := Real.rpow_le_rpow_of_nonpos (x := ‖x‖ ^ 2 / 2) (y := famQR Q p) (z := -σ)
      (by have := pow_pos hrpos 2; linarith) hr2 (by linarith)
    refine hmono.trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_two ‖x‖, ← Real.rpow_mul hrpos.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) σ, div_inv_eq_mul, mul_comm]
    have : (2 : ℝ) * -σ = -(2 * σ) := by ring
    rw [this]

/-- **Field (vii)** at `b = 0`, the real Dirichlet sum of the coefficients (FamLattice.lean :275). -/
theorem famR_term_summable_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ => (famR Q k : ℝ) / (k : ℝ) ^ σ) := by
  have h := (famHasSum_fiber_b0 ha hb (fun k : ℕ => (k : ℝ) ^ (-σ)) (famLattice_rpow_summable_b0 ha hb hσ)).summable
  have hσ0 : σ ≠ 0 := by linarith
  refine h.congr (fun k => ?_)
  show (if k = 0 then ((0 : ℕ) : ℝ) ^ (-σ) else (famR Q k : ℝ) * (k : ℝ) ^ (-σ)) = (famR Q k : ℝ) / (k : ℝ) ^ σ
  by_cases hk : k = 0
  · subst hk
    simp [famR_zero, Real.zero_rpow (neg_ne_zero.mpr hσ0)]
  · rw [if_neg hk, Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]

/-- **Field (viii)** at `b = 0`: the series of `famR Q k / k^s` converges absolutely for `Re s > 1` (FamLattice.lean :287). -/
theorem fam_summable_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun k => (famR Q k : ℂ)) s := by
  show Summable (LSeries.term (fun k => (famR Q k : ℂ)) s)
  refine Summable.of_norm ?_
  refine (famR_term_summable_b0 ha hb hs).congr (fun k => ?_)
  rw [LSeries.norm_term_eq]
  by_cases hk : k = 0
  · subst hk
    simp [famR_zero]
  · rw [if_neg hk]
    simp

/-- **Field (xi)** at `b = 0`, THE FORM REPRESENTS 1: the pair `(1, 0)` lies in the box of side 2 and `Q(1, 0) = 1`; FamShape.lean :60
to :65's proof with the evaluation at `b = 0`. -/
theorem famR_one_pos_b0 {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 0) : 1 ≤ famR Q 1 := by
  rw [famR_eq_card_b0 ha hb one_ne_zero]
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ famBoxF Q 1 := by
    norm_num [famBoxF, fam_eval_b0 ha hb]
  have h : 0 < (famBoxF Q 1).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

end ZQFamily
end Schema
end SIDEExplicitFormula
