/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamHeights.lean
THIS PROGRAMME'S WORK (act b801, ruling (R411)(4)(c), the plan's group 10a, the build T1-d of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE GOOD HEIGHTS OF EACH FORM `x² + xy + cy²`, `c ≥ 1`, AT AN EDGE `3/2 + n` ([T](4)), Heights.lean's proof (the control) with the
configuration `famZeroConfig` of FamZeros.lean in the place of `zqZeroConfig`, the count `famCount_holds` (FamCount.lean) read as a local
count over `FamConfig` (`famLocalCount`, the proof of Schema/Wide/Config.lean :64 over the family's window), Landau's partial fraction of
FamLandau.lean in the place of E5, the right side `Re s ≤ 2 + n` in the place of `Re s ≤ 2`, the windows `(j − K, j + K]` and
`(−j − K − 1, −j + K − 1]` with `K = 2n + 3`, `2K = 4n + 6` unit windows each in the place of six (`famSum_mult_windows`), and the least
height `j ≥ 6n + 7` in the place of `7`. In the consumed shape `j + J ≤ R_j ≤ j + J + 1` with `J = 6n + 7` (`famZq_good_heights`). A zero
in Landau's disc is in the zero set with no condition on its real part (`famLandau_zero_mem`). The proof is cut into named steps
(`famLocalCount`, `famSum_mult_windows`, `famCard_le_sum_mult`, `famIm_mem_of_ball`, `famHeights_ball`, `famLogDeriv_le_of_sep`).
Zeta23's generic lemmas (`exists_far_point`, `abs_im_sub_le_norm_sub`, `Tail`'s window sums) are used unchanged. Nothing here locates
a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
-/
import SIDEExplicitFormula.Schema.ZQ.EF.FamLandau
import SIDEExplicitFormula.Schema.ZQ.EF.Heights
import SIDEExplicitFormula.Schema.ZQ.FamCount

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

open Complex Set Filter Finset Zeta23 Zeta23.WeilEF

/-- From the two-sided local count over `FamConfig` to the finite-sub-family form `Tail.LocalCount` (Schema/Wide/Config.lean :64's
proof over the family's window). -/
theorem famLocalCount (Y : FamConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (famN Y t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    Tail.LocalCount (fun ρ : Y.carrier => (ρ : ℂ).im) (fun ρ : Y.carrier => Y.mult ρ) A₀ where
  one_le := hA₀
  window t s hs := by
    classical
    refine le_trans ?_ (hloc t)
    have hfin : (famWindow Y t (t + 1)).Finite := Y.finite_window t (t + 1)
    unfold famN
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      rw [Set.Finite.mem_toFinset]
      exact ⟨ρ.2, hs ρ hρ⟩
    have h := Finset.sum_le_sum_of_subset (f := Y.mult) hsub
    rw [Finset.sum_map] at h
    exact_mod_cast h

/-- A finite set of points of the configuration with ordinates in `(a, a + W]` has total multiplicity at most
`W A₀ log(|a| + W + 3)` (`W` unit windows of the local count; Heights.lean :47 at `W = 6`). -/
theorem famSum_mult_windows (Y : FamConfig) {A₀ : ℝ}
    (hLC : Tail.LocalCount (fun ρ : Y.carrier => (ρ : ℂ).im) (fun ρ : Y.carrier => Y.mult ρ) A₀)
    {a : ℤ} (W : ℕ) (F : Finset Y.carrier)
    (hF : ∀ ρ ∈ F, (a : ℝ) < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ (a : ℝ) + W) :
    ∑ ρ ∈ F, (Y.mult ρ : ℝ) ≤ W * (A₀ * Real.log (|(a : ℝ)| + W + 3)) := by
  classical
  have hA₀ := hLC.A₀_pos.le
  set key : Y.carrier → ℕ := fun ρ => (⌈(ρ : ℂ).im⌉ - a - 1).toNat with hkey
  have hkey_spec : ∀ ρ ∈ F, ((a : ℝ) + key ρ < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ (a : ℝ) + key ρ + 1) ∧ key ρ < W := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hF ρ hρ
    have hc1 := Int.le_ceil (ρ : ℂ).im
    have hc2 := Int.ceil_lt_add_one (ρ : ℂ).im
    have hlo : a + 1 ≤ ⌈(ρ : ℂ).im⌉ := by
      have : (a : ℝ) < ⌈(ρ : ℂ).im⌉ := lt_of_lt_of_le h1 hc1
      have : a < ⌈(ρ : ℂ).im⌉ := by exact_mod_cast this
      omega
    have hhi : ⌈(ρ : ℂ).im⌉ ≤ a + W := by
      have : (⌈(ρ : ℂ).im⌉ : ℝ) < (a : ℝ) + W + 1 := by linarith
      have : ⌈(ρ : ℂ).im⌉ < a + W + 1 := by exact_mod_cast this
      omega
    have hk : ((key ρ : ℕ) : ℤ) = ⌈(ρ : ℂ).im⌉ - a - 1 := by
      simp only [hkey]
      rw [Int.toNat_of_nonneg (by omega)]
    have hkR : ((key ρ : ℕ) : ℝ) = (⌈(ρ : ℂ).im⌉ : ℝ) - a - 1 := by exact_mod_cast hk
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have : ((key ρ : ℕ) : ℤ) < W := by omega
    exact_mod_cast this
  have h := Tail.sum_mult_le_of_windows F (fun ρ => Y.mult ρ) key W
    (C := A₀ * Real.log (|(a : ℝ)| + W + 3)) (fun ρ hρ => (hkey_spec ρ hρ).2) (fun k hk => by
      have hw := hLC.window ((a : ℝ) + k) (F.filter fun ρ => key ρ = k) (fun ρ hρ => by
        simp only [Finset.mem_filter] at hρ
        have := (hkey_spec ρ hρ.1).1
        rw [hρ.2] at this
        exact this)
      refine hw.trans (mul_le_mul_of_nonneg_left ?_ hA₀)
      apply Real.log_le_log (by positivity)
      have : |(a : ℝ) + k| ≤ |(a : ℝ)| + k := by
        calc |(a : ℝ) + k| ≤ |(a : ℝ)| + |(k : ℝ)| := abs_add_le _ _
          _ = |(a : ℝ)| + k := by rw [Nat.abs_cast]
      have hkW : (k : ℝ) < W := by exact_mod_cast hk
      linarith)
  simpa using h

/-- The count of a finite set of points is at most its total multiplicity, each multiplicity being at least one. -/
theorem famCard_le_sum_mult (Y : FamConfig) (F : Finset Y.carrier) :
    (F.card : ℝ) ≤ ∑ ρ ∈ F, (Y.mult ρ : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun ρ _ => ?_
  exact_mod_cast Y.one_le_mult ρ ρ.2

/-- A point of the closed disc of radius `r` about `(2 + n) + it` has its ordinate within `r` of `t`. -/
theorem famIm_mem_of_ball {n : ℕ} {t r : ℝ} {ρ : ℂ} (hρ : ρ ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) r) :
    |ρ.im - t| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hρ
  have h := Complex.abs_im_le_norm (ρ - (((2 + (n : ℝ) : ℝ) : ℂ) + t * I))
  have him : (ρ - (((2 + (n : ℝ) : ℝ) : ℂ) + t * I)).im = ρ.im - t := by simp
  rw [him] at h
  linarith

/-- A point with `1/2 ≤ Re s ≤ 2 + n` lies in the closed disc of radius `3/2 + n` about `(2 + n) + i Im s`, the disc on which Landau's
partial fraction of FamLandau.lean holds. -/
theorem famHeights_ball {n : ℕ} {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2 + (n : ℝ)) :
    s ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + s.im * I) (3 / 2 + (n : ℝ)) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have e : s - (((2 + (n : ℝ) : ℝ) : ℂ) + s.im * I) = ((s.re - (2 + (n : ℝ)) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- The partial fraction with its sum separated from `s` by `δ`: `‖f'/f(s)‖ ≤ C X + C X / δ` (Heights.lean :236 to :258). -/
theorem famLogDeriv_le_of_sep {f : ℂ → ℂ} {Z : Finset ℂ} {s : ℂ} {C X δ : ℝ} (hδ : 0 < δ)
    (hpf : ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤ C * X)
    (hsum : ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) ≤ C * X)
    (hsep : ∀ ρ ∈ Z, δ ≤ ‖s - ρ‖) :
    ‖logDeriv f s‖ ≤ C * X + C * X * (1 / δ) := by
  have hsumZ : ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤ C * X * (1 / δ) := by
    calc ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (1 / δ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hd := hsep ρ hρ
          rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact one_div_le_one_div_of_le hδ hd
      _ = (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) * (1 / δ) := by rw [Finset.sum_mul]
      _ ≤ C * X * (1 / δ) := mul_le_mul_of_nonneg_right hsum (le_of_lt (one_div_pos.mpr hδ))
  have h1 : ‖logDeriv f s‖ ≤ ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖
      + ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
  linarith

/-! ### The good heights -/

/-- **Good heights at an edge `3/2 + n`**: for every `j ≥ 6n + 7` there is `R ∈ [j, j + 1]` such that on both horizontals `Im s = ±R`,
`1/2 ≤ Re s ≤ 2 + n`, `Z(s) ≠ 0` and `‖Z'/Z(s)‖ ≤ C log²(j + 3)`. -/
theorem famZq_good_heights_at {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 6 * n + 7 ≤ j →
    ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 + (n : ℝ) →
      famZqFn Q hShape s ≠ 0 ∧ ‖logDeriv (famZqFn Q hShape) s‖ ≤ C * (Real.log ((j : ℝ) + 3)) ^ 2 := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨C, hC, hpf⟩ := famZq_logDeriv_partial_fraction hShape n hE
  obtain ⟨A₀, hA₀, hloc⟩ := famCount_holds hShape n hE
  have hLC := famLocalCount (famZeroConfig Q hShape hE) hA₀ hloc
  have hA₀0 : 0 < A₀ := hLC.A₀_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * n + 3 := ⟨_, rfl⟩
  have hKR : (K : ℝ) = 2 * (n : ℝ) + 3 := by
    rw [hK]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨2 * C * (16 * (K : ℝ) * A₀ + 3), by positivity, fun j hj => ?_⟩
  have hj7 : 6 * (n : ℝ) + 7 ≤ j := by exact_mod_cast hj
  have hjK : (K : ℝ) ≤ j := by
    rw [hKR]
    linarith
  set Lg : ℝ := Real.log ((j : ℝ) + 3) with hLg
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have hlog2 : Real.log 2 ≤ Lg := by
    rw [hLg]
    exact Real.log_le_log (by norm_num) (by linarith)
  -- the two finite families of zeros near height ±j
  set Wp : Set ℂ := famWindow (famZeroConfig Q hShape hE) ((j : ℝ) - K) ((j : ℝ) + K) with hWp
  set Wm : Set ℂ := famWindow (famZeroConfig Q hShape hE) (-(j : ℝ) - K - 1) (-(j : ℝ) + K - 1) with hWm
  have hWpfin : ((fun ρ : (famZeroConfig Q hShape hE).carrier => (ρ : ℂ)) ⁻¹' Wp).Finite :=
    ((famZeroConfig Q hShape hE).finite_window _ _).preimage Subtype.val_injective.injOn
  have hWmfin : ((fun ρ : (famZeroConfig Q hShape hE).carrier => (ρ : ℂ)) ⁻¹' Wm).Finite :=
    ((famZeroConfig Q hShape hE).finite_window _ _).preimage Subtype.val_injective.injOn
  set Fp : Finset (famZeroConfig Q hShape hE).carrier := hWpfin.toFinset with hFp
  set Fm : Finset (famZeroConfig Q hShape hE).carrier := hWmfin.toFinset with hFm
  have hFp_mem : ∀ ρ : (famZeroConfig Q hShape hE).carrier, ρ ∈ Fp ↔ (ρ : ℂ) ∈ Wp := fun ρ => by
    rw [hFp, Set.Finite.mem_toFinset]
    rfl
  have hFm_mem : ∀ ρ : (famZeroConfig Q hShape hE).carrier, ρ ∈ Fm ↔ (ρ : ℂ) ∈ Wm := fun ρ => by
    rw [hFm, Set.Finite.mem_toFinset]
    rfl
  set S : Finset ℝ := Fp.image (fun ρ : (famZeroConfig Q hShape hE).carrier => (ρ : ℂ).im)
    ∪ Fm.image (fun ρ : (famZeroConfig Q hShape hE).carrier => -(ρ : ℂ).im) with hS
  have e2K : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
  -- the count: |S| ≤ 8 K A₀ Lg
  have hcountp : ∑ ρ ∈ Fp, ((famZeroConfig Q hShape hE).mult ρ : ℝ) ≤ 2 * (K : ℝ) * (A₀ * (2 * Lg)) := by
    have h := famSum_mult_windows (famZeroConfig Q hShape hE) hLC (a := (j : ℤ) - K) (2 * K) Fp (fun ρ hρ => by
      have := ((hFp_mem ρ).mp hρ).2
      push_cast
      constructor <;> linarith [this.1, this.2])
    rw [e2K] at h
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA₀0.le) (by linarith))
    have hnn : (0 : ℝ) ≤ (((j : ℤ) - K : ℤ) : ℝ) := by
      push_cast
      linarith
    have habs : |(((j : ℤ) - K : ℤ) : ℝ)| = (j : ℝ) - K := by
      rw [abs_of_nonneg hnn]
      push_cast
      ring
    rw [habs]
    calc Real.log ((j : ℝ) - K + 2 * K + 3) ≤ Real.log (((j : ℝ) + 3) ^ 2) := by
          apply Real.log_le_log (by linarith)
          nlinarith
      _ = 2 * Lg := by
          rw [Real.log_pow]
          push_cast
          ring
  have hcountm : ∑ ρ ∈ Fm, ((famZeroConfig Q hShape hE).mult ρ : ℝ) ≤ 2 * (K : ℝ) * (A₀ * (2 * Lg)) := by
    have h := famSum_mult_windows (famZeroConfig Q hShape hE) hLC (a := -(j : ℤ) - K - 1) (2 * K) Fm (fun ρ hρ => by
      have := ((hFm_mem ρ).mp hρ).2
      push_cast
      constructor <;> linarith [this.1, this.2])
    rw [e2K] at h
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA₀0.le) (by linarith))
    have hnp : (((-(j : ℤ) - K - 1 : ℤ)) : ℝ) ≤ 0 := by
      push_cast
      linarith
    have habs : |((-(j : ℤ) - K - 1 : ℤ) : ℝ)| = (j : ℝ) + K + 1 := by
      rw [abs_of_nonpos hnp]
      push_cast
      ring
    rw [habs]
    calc Real.log ((j : ℝ) + K + 1 + 2 * K + 3) ≤ Real.log (((j : ℝ) + 3) ^ 2) := by
          apply Real.log_le_log (by linarith)
          nlinarith
      _ = 2 * Lg := by
          rw [Real.log_pow]
          push_cast
          ring
  have hcard : (S.card : ℝ) ≤ 8 * (K : ℝ) * A₀ * Lg := by
    have h1 : S.card ≤ Fp.card + Fm.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have h1' : (S.card : ℝ) ≤ Fp.card + Fm.card := by exact_mod_cast h1
    have h2 := famCard_le_sum_mult (famZeroConfig Q hShape hE) Fp
    have h3 := famCard_le_sum_mult (famZeroConfig Q hShape hE) Fm
    nlinarith [hcountp, hcountm]
  -- the good height
  obtain ⟨R, hR1, hR2, hfar⟩ := exists_far_point S j
  set δ : ℝ := 1 / (2 * ((S.card : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hδinv : 1 / δ = 2 * ((S.card : ℝ) + 1) := by rw [hδ, one_div_one_div]
  refine ⟨R, hR1, hR2, fun s hs hσ1 hσ2 => ?_⟩
  have hR6 : 6 * (1 + (n : ℝ)) ≤ |R| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hR6' : 6 * (1 + (n : ℝ)) ≤ |-R| := by rwa [abs_neg]
  have ht6 : 6 * (1 + (n : ℝ)) ≤ |s.im| := by
    rcases hs with h | h <;> rw [h] <;> assumption
  have hlogR : Real.log (|R| + 3) ≤ 2 * Lg := by
    rw [abs_of_nonneg (by linarith)]
    calc Real.log (R + 3) ≤ Real.log (2 * ((j : ℝ) + 3)) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Lg := by rw [Real.log_mul (by norm_num) (by linarith)]
      _ ≤ 2 * Lg := by linarith
  -- s in the conclusion disc of the partial fraction at t = s.im
  have hsball := famHeights_ball (n := n) hσ1 hσ2
  -- every zero in the zeros' disc at height s.im = ±R has its (signed) ordinate in S
  have hordS : ∀ ρ : ℂ, ρ ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + s.im * I) (22 / 25 * (91 / 50 * (1 + (n : ℝ)))) →
      famZqFn Q hShape ρ = 0 → δ ≤ ‖s - ρ‖ := by
    intro ρ hρ hz
    have him := famIm_mem_of_ball hρ
    rw [abs_le] at him
    have hρc : ρ ∈ (famZeroConfig Q hShape hE).carrier := famLandau_zero_mem hShape ht6 hρ hz
    refine le_trans ?_ (abs_im_sub_le_norm_sub s ρ)
    rcases hs with hsR | hsR
    · -- Im ρ ∈ S via Fp
      have hmem : (⟨ρ, hρc⟩ : (famZeroConfig Q hShape hE).carrier) ∈ Fp := by
        rw [hFp_mem]
        refine ⟨hρc, ?_, ?_⟩ <;> rw [hsR] at him <;> linarith [him.1, him.2]
      have : ρ.im ∈ S := by
        rw [hS, Finset.mem_union]
        left
        exact Finset.mem_image.mpr ⟨(⟨ρ, hρc⟩ : (famZeroConfig Q hShape hE).carrier), hmem, rfl⟩
      have := hfar _ this
      rwa [hsR]
    · have hmem : (⟨ρ, hρc⟩ : (famZeroConfig Q hShape hE).carrier) ∈ Fm := by
        rw [hFm_mem]
        refine ⟨hρc, ?_, ?_⟩ <;> rw [hsR] at him <;> linarith [him.1, him.2]
      have : -ρ.im ∈ S := by
        rw [hS, Finset.mem_union]
        right
        exact Finset.mem_image.mpr ⟨(⟨ρ, hρc⟩ : (famZeroConfig Q hShape hE).carrier), hmem, rfl⟩
      have := hfar _ this
      rw [hsR, show |(-R) - ρ.im| = |R - (-ρ.im)| by rw [← abs_neg]; ring_nf]
      exact this
  -- Z(s) ≠ 0: s itself would be a zero in the disc at distance 0
  have hζ : famZqFn Q hShape s ≠ 0 := by
    intro hz
    have h0 := hordS s (Metric.closedBall_subset_closedBall (by linarith) hsball) hz
    simp at h0
    linarith
  refine ⟨hζ, ?_⟩
  -- the partial fraction at t := s.im
  obtain ⟨Zf, hZ, hZsum, hZpf⟩ := hpf s.im ht6
  have hZpf' := hZpf s hsball hζ
  have hlogt : Real.log (|s.im| + 3) ≤ 2 * Lg := by
    rcases hs with h | h
    · rw [h]
      exact hlogR
    · rw [h, abs_neg]
      exact hlogR
  have hZmem : ∀ ρ ∈ Zf, ρ ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + s.im * I) (22 / 25 * (91 / 50 * (1 + (n : ℝ))))
      ∧ famZqFn Q hShape ρ = 0 := by
    intro ρ hρ
    have : ρ ∈ (↑Zf : Set ℂ) := hρ
    rw [hZ] at this
    exact this
  have hsep : ∀ ρ ∈ Zf, δ ≤ ‖s - ρ‖ := fun ρ hρ => hordS ρ (hZmem ρ hρ).1 (hZmem ρ hρ).2
  have hmain : ‖logDeriv (famZqFn Q hShape) s‖ ≤ C * (2 * Lg) + C * (2 * Lg) * (1 / δ) :=
    famLogDeriv_le_of_sep hδpos (hZpf'.trans (mul_le_mul_of_nonneg_left hlogt hC.le))
      (hZsum.trans (mul_le_mul_of_nonneg_left hlogt hC.le)) hsep
  refine hmain.trans ?_
  rw [hδinv]
  have e : C * (2 * Lg) + C * (2 * Lg) * (2 * ((S.card : ℝ) + 1)) = 2 * C * Lg * (2 * (S.card : ℝ) + 3) := by ring
  rw [e]
  have hn : 2 * (S.card : ℝ) + 3 ≤ (16 * (K : ℝ) * A₀ + 3) * Lg := by nlinarith
  calc 2 * C * Lg * (2 * (S.card : ℝ) + 3) ≤ 2 * C * Lg * ((16 * (K : ℝ) * A₀ + 3) * Lg) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
    _ = 2 * C * (16 * (K : ℝ) * A₀ + 3) * Real.log ((j : ℝ) + 3) ^ 2 := by
        rw [hLg]
        ring

/-- **[T](4) THE GOOD HEIGHTS** at an edge `3/2 + n`, in the consumed shape: a height function with `j + J ≤ R_j ≤ j + J + 1`,
`J = 6n + 7`, for every `j : ℕ`, with `Z ≠ 0` and `‖Z'/Z‖ ≤ C_g log²(j + J + 3)` on both horizontals `Im s = ±R_j`,
`1/2 ≤ Re s ≤ 2 + n` (`famZq_good_heights_at` re-indexed by `j ↦ j + J` and a choice function). -/
theorem famZq_good_heights {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n)) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ R : ℕ → ℝ, ∀ j : ℕ,
    (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) ≤ R j ∧ R j ≤ (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1 / 2 ≤ s.re → s.re ≤ 2 + (n : ℝ) →
      famZqFn Q hShape s ≠ 0 ∧
        ‖logDeriv (famZqFn Q hShape) s‖ ≤ Cg * (Real.log ((j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 3)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := famZq_good_heights_at hShape n hE
  have hex : ∀ j : ℕ, ∃ R : ℝ, ((j + (6 * n + 7) : ℕ) : ℝ) ≤ R ∧ R ≤ ((j + (6 * n + 7) : ℕ) : ℝ) + 1 ∧
      ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 + (n : ℝ) →
        famZqFn Q hShape s ≠ 0 ∧
          ‖logDeriv (famZqFn Q hShape) s‖ ≤ C * (Real.log (((j + (6 * n + 7) : ℕ) : ℝ) + 3)) ^ 2 :=
    fun j => h (j + (6 * n + 7)) (by omega)
  refine ⟨C, hC, fun j => (hex j).choose, fun j => ?_⟩
  dsimp only
  obtain ⟨hs1, hs2, hs3⟩ := (hex j).choose_spec
  have e : ((j + (6 * n + 7) : ℕ) : ℝ) = (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) := by push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← e]
    exact hs1
  · rw [← e]
    exact hs2
  · intro s him h1 h2
    obtain ⟨h3, h4⟩ := hs3 s him h1 h2
    rw [← e]
    exact ⟨h3, h4⟩

end ZQFamily
end Schema
end SIDEExplicitFormula
