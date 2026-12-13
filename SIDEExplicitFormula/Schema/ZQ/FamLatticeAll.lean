/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamLatticeAll.lean
THIS PROGRAMME'S WORK (act b807, ruling (R417)(4)(a), [T](1), the opening act of Tier 3 of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE LATTICE OF EVERY POSITIVE DEFINITE BINARY FORM AND ITS CONVERGENCE: the seven fields of the bundle `FamShape` (FamShape.lean :28)
that are not the inversion and not the representation of 1, fields (i) to (iv) and (vi) to (viii), for every form `Q` of Family.lean
with no hypothesis beyond the structure's own (`a > 0`, `b² − 4ac < 0`). The two completed squares, identities of whole numbers,
`4a·Q(m, n) = (2am + bn)² + D·n²` and `4c·Q(m, n) = (2cn + bm)² + D·m²` with `D = −disc ≥ 1` (`fam_four_a_eval`, `fam_four_c_eval`),
give `Q ≥ 0` and `m² + n² ≤ 4(a + c)·Q(m, n)` (`fam_sq_le_eval`), which stands in the place of the tiers' `m² + n² ≤ 2·Q`
(FamLattice.lean :59, FamLatticeB0.lean :58), the constant `4(a + c)` (`famK`) where they have 2. The box `famBoxF` (FamLattice.lean
:132) does not hold every fibre of a form that is not reduced, so this file defines its own, `famBoxA`, of side `2(a + c)k`, and proves
each fibre over `k ≥ 1` finite and counted by it. Each statement is FamLatticeB0.lean's with the pair `Q.a = 1`, `Q.b = 0` removed and
the new bound and box in place, under a new name with the suffix `_all`. The definitions that name no shape (`famD`, `famQR`, `famQN`,
`famR`) are used as they stand; no file standing at v0.58 is edited. Nothing here locates a zero or proves RH, GRH or any Hypothesis
for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamLattice

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- `c > 0` for every form: `4ac > b² ≥ 0` and `a > 0`. -/
theorem fam_c_pos_all (Q : BinForm) : 0 < Q.c := by
  have h := Q.disc_neg
  have ha := Q.a_pos
  nlinarith [sq_nonneg Q.b]

/-- `D = −disc ≥ 1`, as a whole number. -/
theorem fam_negdisc_pos (Q : BinForm) : 1 ≤ -Q.disc := by
  unfold BinForm.disc
  have h := Q.disc_neg
  first
    | linarith
    | omega

/-- The square completed in `m`: `4a·Q(m, n) = (2am + bn)² + D·n²`. -/
theorem fam_four_a_eval (Q : BinForm) (m n : ℤ) :
    4 * Q.a * Q.eval m n = (2 * Q.a * m + Q.b * n) ^ 2 + (-Q.disc) * n ^ 2 := by
  unfold BinForm.eval BinForm.disc
  ring

/-- The square completed in `n`: `4c·Q(m, n) = (2cn + bm)² + D·m²`. -/
theorem fam_four_c_eval (Q : BinForm) (m n : ℤ) :
    4 * Q.c * Q.eval m n = (2 * Q.c * n + Q.b * m) ^ 2 + (-Q.disc) * m ^ 2 := by
  unfold BinForm.eval BinForm.disc
  ring

theorem fam_eval_nonneg_all (Q : BinForm) (m n : ℤ) : 0 ≤ Q.eval m n := by
  have h4 := fam_four_a_eval Q m n
  have hD := fam_negdisc_pos Q
  have ha := Q.a_pos
  have hDn : 0 ≤ (-Q.disc) * n ^ 2 := mul_nonneg (by linarith) (sq_nonneg n)
  have h0 : 0 ≤ 4 * Q.a * Q.eval m n := by
    rw [h4]
    nlinarith [sq_nonneg (2 * Q.a * m + Q.b * n)]
  nlinarith

/-- The side of the box, `a + c`. -/
def famSide (Q : BinForm) : ℤ := Q.a + Q.c

theorem famSide_pos (Q : BinForm) : 0 < famSide Q := by
  unfold famSide
  have ha := Q.a_pos
  have hc := fam_c_pos_all Q
  linarith

/-- **The bound of the lattice**: `m² + n² ≤ 4(a + c)·Q(m, n)`, from the two completed squares and `D ≥ 1`. -/
theorem fam_sq_le_eval (Q : BinForm) (m n : ℤ) : m ^ 2 + n ^ 2 ≤ 4 * famSide Q * Q.eval m n := by
  have h4a := fam_four_a_eval Q m n
  have h4c := fam_four_c_eval Q m n
  have hD := fam_negdisc_pos Q
  have hn := mul_le_mul_of_nonneg_right hD (sq_nonneg n)
  have hm := mul_le_mul_of_nonneg_right hD (sq_nonneg m)
  unfold famSide
  nlinarith [sq_nonneg (2 * Q.a * m + Q.b * n), sq_nonneg (2 * Q.c * n + Q.b * m)]

/-- The constant of the bound, `4(a + c)`, as a real number. -/
def famK (Q : BinForm) : ℝ := 4 * (famSide Q : ℝ)

theorem famK_pos (Q : BinForm) : 0 < famK Q := by
  unfold famK
  have h : (0 : ℝ) < (famSide Q : ℝ) := by exact_mod_cast famSide_pos Q
  linarith

/-- `m² + n² ≤ 4(a + c)·Q` on pairs, as real numbers. -/
theorem fam_sq_le_qR_all (Q : BinForm) (p : ℤ × ℤ) : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ famK Q * famQR Q p := by
  have h := fam_sq_le_eval Q p.1 p.2
  have h' : ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) ≤ ((4 * famSide Q * Q.eval p.1 p.2 : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  unfold famK famQR
  linarith

/-- **Field (i)** for every form (FamLattice.lean :77). -/
theorem famQR_nonneg_all (Q : BinForm) (p : ℤ × ℤ) : 0 ≤ famQR Q p := by
  unfold famQR
  exact_mod_cast fam_eval_nonneg_all Q p.1 p.2

/-- The form is at least 1 off the origin: where `Q(m, n) ≤ 0`, the bound gives `m² + n² ≤ 0`. -/
theorem fam_one_le_eval_all (Q : BinForm) {p : ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ Q.eval p.1 p.2 := by
  obtain ⟨m, n⟩ := p
  show 1 ≤ Q.eval m n
  have hb := fam_sq_le_eval Q m n
  have hS := famSide_pos Q
  by_contra h
  have hQ : Q.eval m n ≤ 0 := by omega
  have h0 : m ^ 2 + n ^ 2 ≤ 0 := by nlinarith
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

/-- **Field (ii)** for every form (FamLattice.lean :103). -/
theorem fam_one_le_qR_all (Q : BinForm) {p : ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ famQR Q p := by
  unfold famQR
  exact_mod_cast fam_one_le_eval_all Q hp

/-- **Field (iii)** for every form, the Gaussian sum over the lattice (FamLattice.lean :108), by the bound with the constant `famK`. -/
theorem famLattice_summable_all (Q : BinForm) {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ => Real.exp (-c * famQR Q p)) := by
  have hK := famK_pos Q
  have h1 := ZQ.gauss_summable (c := c / famK Q) (div_pos hc hK)
  have h2 := h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) h2
  show Real.exp (-c * famQR Q p) ≤ Real.exp (-(c / famK Q) * (p.1 : ℝ) ^ 2) * Real.exp (-(c / famK Q) * (p.2 : ℝ) ^ 2)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hb := fam_sq_le_qR_all Q p
  have h3 : c / famK Q * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ c * famQR Q p := by
    have h4 := mul_le_mul_of_nonneg_left hb (div_nonneg hc.le hK.le)
    have h5 : c / famK Q * (famK Q * famQR Q p) = c * famQR Q p := by
      rw [← mul_assoc, div_mul_cancel₀ c hK.ne']
    linarith
  linarith

/-- **Field (iv)** for every form (FamLattice.lean :122). -/
theorem famQN_cast_all (Q : BinForm) (p : ℤ × ℤ) : ((famQN Q p : ℕ) : ℝ) = famQR Q p := by
  have h0 := fam_eval_nonneg_all Q p.1 p.2
  have h : ((famQN Q p : ℕ) : ℤ) = Q.eval p.1 p.2 := by
    unfold famQN
    omega
  unfold famQR
  rw [← h]
  simp

/-- **The box of every form**: `|m|, |n| ≤ 2(a + c)k`. -/
def famBoxA (Q : BinForm) (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * famSide Q * (k : ℤ))) (2 * famSide Q * (k : ℤ)) ×ˢ
      Finset.Icc (-(2 * famSide Q * (k : ℤ))) (2 * famSide Q * (k : ℤ))).filter
    (fun p : ℤ × ℤ => Q.eval p.1 p.2 = (k : ℤ))

/-- A point of the form's fibre over `k ≥ 1` lies in the box, by `m² + n² ≤ 4(a + c)k ≤ (2(a + c)k)²`. -/
theorem fam_mem_boxA (Q : BinForm) {k : ℕ} (hk : k ≠ 0) {m n : ℤ} (h : Q.eval m n = (k : ℤ)) :
    (-(2 * famSide Q * (k : ℤ)) ≤ m ∧ m ≤ 2 * famSide Q * (k : ℤ)) ∧
      (-(2 * famSide Q * (k : ℤ)) ≤ n ∧ n ≤ 2 * famSide Q * (k : ℤ)) := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hS := famSide_pos Q
  have hb := fam_sq_le_eval Q m n
  rw [h] at hb
  have hSk : 1 ≤ famSide Q * (k : ℤ) := by nlinarith
  have h4 : 4 * famSide Q * (k : ℤ) ≤ (2 * famSide Q * (k : ℤ)) ^ 2 := by nlinarith
  have hm : m ^ 2 ≤ (2 * famSide Q * (k : ℤ)) ^ 2 := by nlinarith [sq_nonneg n]
  have hn : n ^ 2 ≤ (2 * famSide Q * (k : ℤ)) ^ 2 := by nlinarith [sq_nonneg m]
  have h0 : 0 ≤ 2 * famSide Q * (k : ℤ) := by nlinarith
  exact ⟨abs_le_of_sq_le_sq' hm h0, abs_le_of_sq_le_sq' hn h0⟩

/-- The fibre over `k ≥ 1` is the box's filter. -/
theorem famSet_eq_boxA (Q : BinForm) {k : ℕ} (hk : k ≠ 0) :
    {p : ℤ × ℤ | Q.eval p.1 p.2 = (k : ℤ)} = ↑(famBoxA Q k) := by
  ext p
  rw [Set.mem_setOf_eq, Finset.mem_coe, famBoxA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨fun h => ⟨fam_mem_boxA Q hk h, h⟩, fun h => h.2⟩

/-- **`famR Q k` is the number of pairs with `Q = k`**, the box's count, for every form. -/
theorem famR_eq_cardA (Q : BinForm) {k : ℕ} (hk : k ≠ 0) : famR Q k = (famBoxA Q k).card := by
  rw [famR, if_neg hk, famSet_eq_boxA Q hk, Set.ncard_coe_finset]

/-- The fibre over `k ≥ 1`, as a preimage of `famQN`, is the box's filter. -/
theorem famPreimage_boxA (Q : BinForm) {k : ℕ} (hk : k ≠ 0) :
    (famQN Q ⁻¹' {k} : Set (ℤ × ℤ)) = ↑(famBoxA Q k) := by
  ext p
  have h0 := fam_eval_nonneg_all Q p.1 p.2
  have hiff : famQN Q p = k ↔ Q.eval p.1 p.2 = (k : ℤ) := by
    unfold famQN
    omega
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff, famBoxA, Finset.mem_coe, Finset.mem_filter, Finset.coe_filter,
    Finset.mem_product, Finset.mem_Icc, Set.mem_setOf_eq]
  constructor
  · intro h
    exact ⟨fam_mem_boxA Q hk h, h⟩
  · intro h
    exact h.2

/-- The fibre over `0` is the origin, for every form. -/
theorem famPreimage_zero_all (Q : BinForm) :
    (famQN Q ⁻¹' {0} : Set (ℤ × ℤ)) = ↑({0} : Finset (ℤ × ℤ)) := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_singleton]
  constructor
  · intro h
    by_contra hp
    have h1 := fam_one_le_eval_all Q hp
    unfold famQN at h
    omega
  · rintro rfl
    simp [famQN, BinForm.eval]

/-- **Field (vi)** for every form, the sum over the lattice grouped by the form's value (FamLattice.lean :199). -/
theorem famHasSum_fiber_all (Q : BinForm) (φ : ℕ → ℝ) (hφ : Summable fun p : ℤ × ℤ => φ (famQN Q p)) :
    HasSum (fun k : ℕ => if k = 0 then φ 0 else (famR Q k : ℝ) * φ k) (∑' p : ℤ × ℤ, φ (famQN Q p)) := by
  have h := hφ.hasSum.tsum_fiberwise (famQN Q)
  have e : (fun k : ℕ => if k = 0 then φ 0 else (famR Q k : ℝ) * φ k)
      = fun c : ℕ => ∑' b : (famQN Q ⁻¹' {c} : Set (ℤ × ℤ)), φ (famQN Q b) := by
    funext k
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, famPreimage_zero_all Q, Finset.tsum_subtype' ({0} : Finset (ℤ × ℤ)) (fun p => φ (famQN Q p)),
        Finset.sum_singleton]
      simp [famQN, BinForm.eval]
    · rw [if_neg hk, famPreimage_boxA Q hk, Finset.tsum_subtype' (famBoxA Q k) (fun p => φ (famQN Q p))]
      have hc : ∀ p ∈ famBoxA Q k, φ (famQN Q p) = φ k := by
        intro p hp
        have hp' : p ∈ (↑(famBoxA Q k) : Set (ℤ × ℤ)) := hp
        rw [← famPreimage_boxA Q hk] at hp'
        have : famQN Q p = k := hp'
        rw [this]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, famR_eq_cardA Q hk]
  rw [e]
  exact h

/-- The sum of `Q^{−σ}` over the lattice, by comparison with the sup norm on `ℤ²`, the constant `famK` in the place of 2. -/
theorem famLattice_rpow_summable_all (Q : BinForm) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : ℤ × ℤ => ((famQN Q p : ℕ) : ℝ) ^ (-σ)) := by
  have hσ0 : 0 < σ := by linarith
  have hK := famK_pos Q
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)
  have h' := ((finTwoArrowEquiv ℤ).symm.summable_iff).mpr h
  have hG := h'.mul_left ((famK Q) ^ σ)
  refine Summable.of_nonneg_of_le (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun p => ?_) hG
  simp only [Function.comp_apply]
  by_cases hp : p = 0
  · subst hp
    have h0 : ((famQN Q 0 : ℕ) : ℝ) = 0 := by simp [famQN, BinForm.eval]
    rw [h0, Real.zero_rpow (neg_ne_zero.mpr hσ0.ne')]
    first
      | exact mul_nonneg (Real.rpow_nonneg hK.le σ) (by positivity)
      | positivity
  · set x : Fin 2 → ℤ := (finTwoArrowEquiv ℤ).symm p with hx
    have hQ := fam_one_le_qR_all Q hp
    have hbound := fam_sq_le_qR_all Q p
    have hx0 : x 0 = p.1 := by simp [hx, finTwoArrowEquiv]
    have hx1 : x 1 = p.2 := by simp [hx, finTwoArrowEquiv]
    have hKQ : 0 ≤ famK Q * famQR Q p := mul_nonneg hK.le (by linarith)
    have key : ∀ i : Fin 2, ((x i : ℤ) : ℝ) ^ 2 ≤ famK Q * famQR Q p := by
      rw [Fin.forall_fin_two, hx0, hx1]
      constructor
      · nlinarith [sq_nonneg (p.2 : ℝ)]
      · nlinarith [sq_nonneg (p.1 : ℝ)]
    have hr0 : ‖x‖ ≤ Real.sqrt (famK Q * famQR Q p) := by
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
    have hr2 : ‖x‖ ^ 2 / famK Q ≤ famQR Q p := by
      have h1 : ‖x‖ ^ 2 ≤ famK Q * famQR Q p := by
        have := pow_le_pow_left₀ hrpos.le hr0 2
        rwa [Real.sq_sqrt hKQ] at this
      rw [div_le_iff₀ hK]
      linarith
    rw [famQN_cast_all Q]
    have hmono := Real.rpow_le_rpow_of_nonpos (x := ‖x‖ ^ 2 / famK Q) (y := famQR Q p) (z := -σ)
      (div_pos (pow_pos hrpos 2) hK) hr2 (by linarith)
    refine hmono.trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) hK.le, ← Real.rpow_two ‖x‖, ← Real.rpow_mul hrpos.le,
      Real.rpow_neg hK.le σ, div_inv_eq_mul, mul_comm]
    have : (2 : ℝ) * -σ = -(2 * σ) := by ring
    rw [this]

/-- **Field (vii)** for every form, the real Dirichlet sum of the coefficients (FamLattice.lean :275). -/
theorem famR_term_summable_all (Q : BinForm) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ => (famR Q k : ℝ) / (k : ℝ) ^ σ) := by
  have h := (famHasSum_fiber_all Q (fun k : ℕ => (k : ℝ) ^ (-σ)) (famLattice_rpow_summable_all Q hσ)).summable
  have hσ0 : σ ≠ 0 := by linarith
  refine h.congr (fun k => ?_)
  show (if k = 0 then ((0 : ℕ) : ℝ) ^ (-σ) else (famR Q k : ℝ) * (k : ℝ) ^ (-σ)) = (famR Q k : ℝ) / (k : ℝ) ^ σ
  by_cases hk : k = 0
  · subst hk
    simp [famR_zero, Real.zero_rpow (neg_ne_zero.mpr hσ0)]
  · rw [if_neg hk, Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]

/-- **Field (viii)** for every form: the series of `famR Q k / k^s` converges absolutely for `Re s > 1` (FamLattice.lean :287). -/
theorem fam_summable_all (Q : BinForm) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun k => (famR Q k : ℂ)) s := by
  show Summable (LSeries.term (fun k => (famR Q k : ℂ)) s)
  refine Summable.of_norm ?_
  refine (famR_term_summable_all Q hs).congr (fun k => ?_)
  rw [LSeries.norm_term_eq]
  by_cases hk : k = 0
  · subst hk
    simp [famR_zero]
  · rw [if_neg hk]
    simp

end ZQFamily
end Schema
end SIDEExplicitFormula
