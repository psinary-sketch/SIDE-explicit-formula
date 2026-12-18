/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Heights.lean
THIS PROGRAMME'S WORK (act b830, ruling (R440)(4)(d), [T](4)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE GOOD HEIGHTS AT AN EDGE `3/2 + n` OF `psiA`, BY THE ROUTE THAT TAKES NO PREMISE, following FamHeights.lean at v0.62
(`famZq_good_heights_at`, :150, and `famZq_good_heights`, :341) with `psiFn` in the place of the family's function, the configuration
`psiConfig hE` (Config.lean) in the place of `famZeroConfig`, the count `psiCount_holds` (Count.lean) in the place of `famCount_holds`, and
Landau's partial fraction `psiFn_logDeriv_partial_fraction` (Landau.lean) in the place of FamLandau.lean's. The combinatorial steps
`famLocalCount`, `famSum_mult_windows`, `famCard_le_sum_mult`, `famIm_mem_of_ball`, `famHeights_ball` and `famLogDeriv_le_of_sep`
(FamHeights.lean :33-:126) are called as they stand, and Zeta23's `exists_far_point` and `abs_im_sub_le_norm_sub` unchanged.
A zero of `psiFn` in Landau's disc is a zero of `psiLam`, so a point of the configuration (`psiLandau_zero_mem`, from Landau.lean's
`psi_zero_of_im`), with no condition on its real part.
  `psi_good_heights_at`: for every `j ≥ 6n + 7` there is `R ∈ [j, j + 1]` with, on both horizontals `Im s = ±R`, `1/2 ≤ Re s ≤ 2 + n`,
      `psiFn(s) ≠ 0` and `‖psiFn'/psiFn(s)‖ ≤ C log²(j + 3)`.
  `psi_good_heights`: the same in the consumed shape, `j + J ≤ R_j ≤ j + J + 1`, `J = 6n + 7`, for every `j`.
  `psi_good_heights_psiLam`: on the same horizontals `psiLam(s) ≠ 0` as well.
No theorem here takes a hypothesis that is a statement about the function: no Euler product, no multiplicativity, no value or
nonvanishing at `0` or at `1`, nothing on the real axis. The hypotheses bound are the variables and an edge (`SignedEdge`).
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function: a good height is a height kept apart from the zeros,
wherever they lie; and nothing here proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Landau
import SIDEExplicitFormula.Schema.ZQ.EF.FamHeights

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open Complex Set Filter Finset Zeta23 Zeta23.WeilEF ZQFamily

/-- A zero of `psiFn` in Landau's zeros' disc, radius `(22/25)(91/50)(1 + n)` about `(2 + n) + it` with `|t| ≥ 6(1 + n)`, is a point
of the configuration `psiConfig hE`. -/
theorem psiLandau_zero_mem {n : ℕ} (hE : SignedEdge psiA (3 / 2 + n)) {t : ℝ} (ht : 6 * (1 + (n : ℝ)) ≤ |t|) {ρ : ℂ}
    (hρ : ρ ∈ Metric.closedBall (((2 + (n : ℝ) : ℝ) : ℂ) + t * I) (22 / 25 * (91 / 50 * (1 + (n : ℝ)))))
    (hz : psiFn ρ = 0) : ρ ∈ (psiConfig hE).carrier :=
  (psiConfig_mem_iff hE ρ).mpr (psi_zero_of_im
    (famLandau_im_ge ht (Metric.closedBall_subset_closedBall (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hρ)) hz)

/-- **[T](4) THE GOOD HEIGHTS AT `psiFn`** at an edge `3/2 + n`: for every `j ≥ 6n + 7` there is `R ∈ [j, j + 1]` such that on both
horizontals `Im s = ±R`, `1/2 ≤ Re s ≤ 2 + n`, `psiFn(s) ≠ 0` and `‖psiFn'/psiFn(s)‖ ≤ C log²(j + 3)`. -/
theorem psi_good_heights_at (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 6 * n + 7 ≤ j →
    ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 + (n : ℝ) →
      psiFn s ≠ 0 ∧ ‖logDeriv psiFn s‖ ≤ C * (Real.log ((j : ℝ) + 3)) ^ 2 := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨C, hC, hpf⟩ := psiFn_logDeriv_partial_fraction n hE
  obtain ⟨A₀, hA₀, hloc⟩ := psiCount_holds n hE
  have hLC := famLocalCount (psiConfig hE) hA₀ hloc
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
  set Wp : Set ℂ := famWindow (psiConfig hE) ((j : ℝ) - K) ((j : ℝ) + K) with hWp
  set Wm : Set ℂ := famWindow (psiConfig hE) (-(j : ℝ) - K - 1) (-(j : ℝ) + K - 1) with hWm
  have hWpfin : ((fun ρ : (psiConfig hE).carrier => (ρ : ℂ)) ⁻¹' Wp).Finite :=
    ((psiConfig hE).finite_window _ _).preimage Subtype.val_injective.injOn
  have hWmfin : ((fun ρ : (psiConfig hE).carrier => (ρ : ℂ)) ⁻¹' Wm).Finite :=
    ((psiConfig hE).finite_window _ _).preimage Subtype.val_injective.injOn
  set Fp : Finset (psiConfig hE).carrier := hWpfin.toFinset with hFp
  set Fm : Finset (psiConfig hE).carrier := hWmfin.toFinset with hFm
  have hFp_mem : ∀ ρ : (psiConfig hE).carrier, ρ ∈ Fp ↔ (ρ : ℂ) ∈ Wp := fun ρ => by
    rw [hFp, Set.Finite.mem_toFinset]
    rfl
  have hFm_mem : ∀ ρ : (psiConfig hE).carrier, ρ ∈ Fm ↔ (ρ : ℂ) ∈ Wm := fun ρ => by
    rw [hFm, Set.Finite.mem_toFinset]
    rfl
  set S : Finset ℝ := Fp.image (fun ρ : (psiConfig hE).carrier => (ρ : ℂ).im)
    ∪ Fm.image (fun ρ : (psiConfig hE).carrier => -(ρ : ℂ).im) with hS
  have e2K : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
  -- the count: |S| ≤ 8 K A₀ Lg
  have hcountp : ∑ ρ ∈ Fp, ((psiConfig hE).mult ρ : ℝ) ≤ 2 * (K : ℝ) * (A₀ * (2 * Lg)) := by
    have h := famSum_mult_windows (psiConfig hE) hLC (a := (j : ℤ) - K) (2 * K) Fp (fun ρ hρ => by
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
  have hcountm : ∑ ρ ∈ Fm, ((psiConfig hE).mult ρ : ℝ) ≤ 2 * (K : ℝ) * (A₀ * (2 * Lg)) := by
    have h := famSum_mult_windows (psiConfig hE) hLC (a := -(j : ℤ) - K - 1) (2 * K) Fm (fun ρ hρ => by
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
    have h2 := famCard_le_sum_mult (psiConfig hE) Fp
    have h3 := famCard_le_sum_mult (psiConfig hE) Fm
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
      psiFn ρ = 0 → δ ≤ ‖s - ρ‖ := by
    intro ρ hρ hz
    have him := famIm_mem_of_ball hρ
    rw [abs_le] at him
    have hρc : ρ ∈ (psiConfig hE).carrier := psiLandau_zero_mem hE ht6 hρ hz
    refine le_trans ?_ (abs_im_sub_le_norm_sub s ρ)
    rcases hs with hsR | hsR
    · -- Im ρ ∈ S via Fp
      have hmem : (⟨ρ, hρc⟩ : (psiConfig hE).carrier) ∈ Fp := by
        rw [hFp_mem]
        refine ⟨hρc, ?_, ?_⟩ <;> rw [hsR] at him <;> linarith [him.1, him.2]
      have : ρ.im ∈ S := by
        rw [hS, Finset.mem_union]
        left
        exact Finset.mem_image.mpr ⟨(⟨ρ, hρc⟩ : (psiConfig hE).carrier), hmem, rfl⟩
      have := hfar _ this
      rwa [hsR]
    · have hmem : (⟨ρ, hρc⟩ : (psiConfig hE).carrier) ∈ Fm := by
        rw [hFm_mem]
        refine ⟨hρc, ?_, ?_⟩ <;> rw [hsR] at him <;> linarith [him.1, him.2]
      have : -ρ.im ∈ S := by
        rw [hS, Finset.mem_union]
        right
        exact Finset.mem_image.mpr ⟨(⟨ρ, hρc⟩ : (psiConfig hE).carrier), hmem, rfl⟩
      have := hfar _ this
      rw [hsR, show |(-R) - ρ.im| = |R - (-ρ.im)| by rw [← abs_neg]; ring_nf]
      exact this
  -- psiFn(s) ≠ 0: s itself would be a zero in the disc at distance 0
  have hζ : psiFn s ≠ 0 := by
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
      ∧ psiFn ρ = 0 := by
    intro ρ hρ
    have : ρ ∈ (↑Zf : Set ℂ) := hρ
    rw [hZ] at this
    exact this
  have hsep : ∀ ρ ∈ Zf, δ ≤ ‖s - ρ‖ := fun ρ hρ => hordS ρ (hZmem ρ hρ).1 (hZmem ρ hρ).2
  have hmain : ‖logDeriv psiFn s‖ ≤ C * (2 * Lg) + C * (2 * Lg) * (1 / δ) :=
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
`J = 6n + 7`, for every `j : ℕ`, with `psiFn ≠ 0` and `‖psiFn'/psiFn‖ ≤ C_g log²(j + J + 3)` on both horizontals `Im s = ±R_j`,
`1/2 ≤ Re s ≤ 2 + n` (`psi_good_heights_at` re-indexed by `j ↦ j + J` and a choice function). -/
theorem psi_good_heights (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ R : ℕ → ℝ, ∀ j : ℕ,
    (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) ≤ R j ∧ R j ≤ (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1 / 2 ≤ s.re → s.re ≤ 2 + (n : ℝ) →
      psiFn s ≠ 0 ∧ ‖logDeriv psiFn s‖ ≤ Cg * (Real.log ((j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 3)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := psi_good_heights_at n hE
  have hex : ∀ j : ℕ, ∃ R : ℝ, ((j + (6 * n + 7) : ℕ) : ℝ) ≤ R ∧ R ≤ ((j + (6 * n + 7) : ℕ) : ℝ) + 1 ∧
      ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 + (n : ℝ) →
        psiFn s ≠ 0 ∧ ‖logDeriv psiFn s‖ ≤ C * (Real.log (((j + (6 * n + 7) : ℕ) : ℝ) + 3)) ^ 2 :=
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

/-- **[T](4), AT `psiLam`**: on the horizontals of the good heights `psiLam(s) ≠ 0` as well, a zero of `psiLam` being a zero of
`psiFn` (Count.lean's `psiFn_zero_of_psiLam`). -/
theorem psi_good_heights_psiLam (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ R : ℕ → ℝ, ∀ j : ℕ,
    (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) ≤ R j ∧ R j ≤ (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1 / 2 ≤ s.re → s.re ≤ 2 + (n : ℝ) →
      psiLam s ≠ 0 ∧ ‖logDeriv psiFn s‖ ≤ Cg * (Real.log ((j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 3)) ^ 2 := by
  obtain ⟨Cg, hCg, R, h⟩ := psi_good_heights n hE
  refine ⟨Cg, hCg, R, fun j => ⟨(h j).1, (h j).2.1, fun s hs h1 h2 => ?_⟩⟩
  obtain ⟨h3, h4⟩ := (h j).2.2 s hs h1 h2
  exact ⟨fun hz => h3 (psiFn_zero_of_psiLam hz), h4⟩

end Field23
end Schema
end SIDEExplicitFormula
