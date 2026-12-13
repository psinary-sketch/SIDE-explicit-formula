/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/EF/FamContour.lean
THIS PROGRAMME'S WORK (act b801, ruling (R411)(4)(d), the plan's group 10a, the build T1-d of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE RECTANGLE AND ITS HORIZONTALS FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, AT AN EDGE `E = 3/2 + n`, Contour.lean's proofs (the control).
* [T](5) THE RECTANGLE (`famZq_rectangle_identity`): `(1/2πi)∮ H·Λ'/Λ = Σ_{|γ_ρ| < R} m_ρ H(ρ) − H(0) − H(1)` over `[1 − E, E] × [−R, R]`,
  at a height free of zeros of `Λ = famXi Q` on the horizontal sides; the poles of `Λ` at `0` and `1` simple with residues `−1` and `1`
  read from `famXi_eq` (`famXi_residue_zero`, `famXi_residue_one`); the vertical sides free of zeros by `famXi_ne_zero_of_re_le` and
  `famXi_ne_zero_of_edge_le`; the zeros inside are the configuration's, by `famXi_eq_zero_iff`, with no condition on the real part, so
  the step of Contour.lean :165 to :167 falls away and the negative whole numbers inside the rectangle add no term (FamXi.lean,
  `famXi_neg_nat_ne_zero`); the orders are the configuration's multiplicities by `analyticOrderNatAt_famXi_config`.
* [T](6) THE HORIZONTALS VANISH (`famZq_horizontal_vanish`) along the good heights of FamHeights.lean, Contour.lean :202's majorant with
  the decay of `H` and the digamma bound on the form's strip (FamWide.lean), the right half `1/2 ≤ Re s ≤ E` by `logDeriv_famXi` and the
  good heights, the left half by `logDeriv_famXi_one_sub`, the width `|E − (1 − E)| = 2 + 2n`.
* [T](7) THE ACT'S ONE TARGET STATEMENT (`exists_famContour`): for every form with `a = b = 1` there are an edge `3/2 + n` and heights
  `R_j`, `j + 6n + 7 ≤ R_j ≤ j + 6n + 8`, at which the rectangle's identity holds for every test function and every `j`, the sum over the
  zero set `LambdaQZeros (famZqFn Q)` with the multiplicity `analyticOrderNatAt (famZqFn Q)` (the carrier and multiplicity of
  `famZeroConfig`), and along which the two horizontal sides tend to `0`.
It proves nothing about the explicit formula of any form but the control. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
-/
import SIDEExplicitFormula.Schema.ZQ.EF.FamHeights
import SIDEExplicitFormula.Schema.ZQ.EF.FamWide
import SIDEExplicitFormula.Schema.ZQ.EF.Contour

open Complex Topology Filter Set

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

open Zeta23 Zeta23.WeilEF

/-- The residue of the completed function at `0`. -/
theorem famXi_residue_zero {Q : BinForm} (hShape : FamShape Q) :
    Tendsto (fun s : ℂ => (s - 0) ^ (1 : ℕ) * famXi Q hShape s) (nhdsWithin 0 {0}ᶜ) (𝓝 (-1)) := by
  have hc : ContinuousAt (fun s : ℂ => s * (famPair Q hShape).Λ₀ s - 1 - s / (1 - s)) 0 := by
    have h1 : ContinuousAt (famPair Q hShape).Λ₀ 0 := (famPair Q hShape).differentiable_Λ₀.continuous.continuousAt
    exact ((continuousAt_id.mul h1).sub continuousAt_const).sub
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp))
  have h0 : (0 : ℂ) * (famPair Q hShape).Λ₀ 0 - 1 - 0 / (1 - 0) = -1 := by simp
  have ht := hc.tendsto
  rw [h0] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  have e : s * (1 / s) = 1 := mul_one_div_cancel hs0
  rw [famXi_eq hShape, sub_zero, pow_one]
  linear_combination e

/-- The residue of the completed function at `1`. -/
theorem famXi_residue_one {Q : BinForm} (hShape : FamShape Q) :
    Tendsto (fun s : ℂ => (s - 1) ^ (1 : ℕ) * famXi Q hShape s) (nhdsWithin 1 {1}ᶜ) (𝓝 1) := by
  have hc : ContinuousAt (fun s : ℂ => (s - 1) * (famPair Q hShape).Λ₀ s - (s - 1) / s + 1) 1 := by
    have h1 : ContinuousAt (famPair Q hShape).Λ₀ 1 := (famPair Q hShape).differentiable_Λ₀.continuous.continuousAt
    have h2 : ContinuousAt (fun s : ℂ => s - 1) 1 := continuousAt_id.sub continuousAt_const
    exact ((h2.mul h1).sub (h2.div continuousAt_id (by simp))).add continuousAt_const
  have h0 : ((1 : ℂ) - 1) * (famPair Q hShape).Λ₀ 1 - (1 - 1) / 1 + 1 = 1 := by simp
  have ht := hc.tendsto
  rw [h0] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := hs
  have e : (1 - s) * (1 / (1 - s)) = 1 := mul_one_div_cancel (sub_ne_zero.mpr hs1.symm)
  rw [famXi_eq hShape, pow_one]
  linear_combination -e

/-- A point of the configuration is neither `0` nor `1`. -/
theorem famMem_C {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) {ρ : ℂ}
    (h : ρ ∈ (famZeroConfig Q hShape hE).carrier) : ρ ≠ 0 ∧ ρ ≠ 1 :=
  ⟨(famRho_mem hShape h).1, (famRho_mem hShape h).2.1⟩

/-- **[T](5) THE RECTANGLE** for the completed function of the form, at `c = 3/2 + n`, at a height free of its zeros on the horizontal
sides. -/
theorem famZq_rectangle_identity {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) {R : ℝ} (hR : 0 < R)
    (hgood : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c → famXi Q hShape s ≠ 0) :
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | ρ ∈ (famZeroConfig Q hShape hE).carrier ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun s => Hfn k s * logDeriv (famXi Q hShape) s)
          ((1 - c : ℝ) - R * I) ((c : ℝ) + R * I)
        = (∑ ρ ∈ Z, ((famZeroConfig Q hShape hE).mult ρ : ℂ) * Hfn k ρ) - Hfn k 0 - Hfn k 1 := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set z : ℂ := (1 - c : ℝ) - R * I with hzdef
  set w : ℂ := (c : ℝ) + R * I with hwdef
  have hzre : z.re = 1 - c := by simp [hzdef]
  have hzim : z.im = -R := by simp [hzdef]
  have hwre : w.re = c := by simp [hwdef]
  have hwim : w.im = R := by simp [hwdef]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; linarith
  have him : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  have hmem : ∀ s : ℂ, s ∈ Rectangle z w ↔
      (1 - c ≤ s.re ∧ s.re ≤ c) ∧ (-R ≤ s.im ∧ s.im ≤ R) := by
    intro s
    simp only [Rectangle, Complex.mem_reProdIm, hzre, hzim, hwre, hwim,
      Set.uIcc_of_le (show (1 - c : ℝ) ≤ c by linarith),
      Set.uIcc_of_le (show (-R : ℝ) ≤ R by linarith), Set.mem_Icc]
  set P : Finset ℂ := {0, 1} with hPdef
  have hfin := (famZeroConfig Q hShape hE).finite_window (-R) R
  set Z : Finset ℂ := hfin.toFinset with hZdef
  have hZmemiff : ∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ (famZeroConfig Q hShape hE).carrier ∧ -R < ρ.im ∧ ρ.im ≤ R) := by
    intro ρ
    rw [hZdef, Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hstrip : ∀ ρ ∈ (famZeroConfig Q hShape hE).carrier, 1 - c < ρ.re ∧ ρ.re < c := fun ρ h => by
    rw [hc]
    exact (famZeroConfig Q hShape hE).strip ρ h
  have hzero : ∀ ρ ∈ (famZeroConfig Q hShape hE).carrier, famXi Q hShape ρ = 0 := fun ρ h =>
    (famXi_eq_zero_iff hShape (famMem_C hShape hE h).1 (famMem_C hShape hE h).2).mpr h
  have hZcoe : (Z : Set ℂ) = {ρ : ℂ | ρ ∈ (famZeroConfig Q hShape hE).carrier ∧ -R < ρ.im ∧ ρ.im < R} := by
    ext ρ
    rw [Finset.mem_coe, hZmemiff]
    show _ ↔ (ρ ∈ (famZeroConfig Q hShape hE).carrier ∧ -R < ρ.im ∧ ρ.im < R)
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, lt_of_le_of_ne h3 ?_⟩
      intro h
      exact hgood ρ (Or.inl h) (by linarith [(hstrip ρ h1).1]) (by linarith [(hstrip ρ h1).2]) (hzero ρ h1)
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3.le⟩
  refine ⟨Z, hZcoe, ?_⟩
  have hZP : Disjoint Z P := by
    rw [Finset.disjoint_left]
    intro ρ hρ hρP
    have h1 := ((hZmemiff ρ).mp hρ).1
    rw [hPdef] at hρP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hρP
    rcases hρP with rfl | rfl
    · exact (famMem_C hShape hE h1).1 rfl
    · exact (famMem_C hShape hE h1).2 rfl
  have hPint : ∀ p ∈ P, Rectangle z w ∈ 𝓝 p := by
    intro p hp
    rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_le hre, Set.uIoo_of_le him,
      hzre, hzim, hwre, hwim]
    rw [hPdef] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · constructor
      · simp only [Complex.zero_re, Set.mem_Ioo]
        constructor <;> linarith
      · simp only [Complex.zero_im, Set.mem_Ioo]
        constructor <;> linarith
    · constructor
      · simp only [Complex.one_re, Set.mem_Ioo]
        constructor <;> linarith
      · simp only [Complex.one_im, Set.mem_Ioo]
        constructor <;> linarith
  have hf : AnalyticOnNhd ℂ (famXi Q hShape) (Rectangle z w \ (P : Set ℂ)) := by
    rintro s ⟨_, hsP⟩
    rw [hPdef] at hsP
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hsP
    exact famXi_analyticAt hShape hsP.1 hsP.2
  have hg : AnalyticOnNhd ℂ (Hfn k) (Rectangle z w) := fun s _ => (ZQ.EF.Hfn_differentiable hk hkc).analyticAt s
  have hborder : ∀ s ∈ RectangleBorder z w, famXi Q hShape s ≠ 0 := by
    intro s hs h0
    have hsrect := rectangleBorder_subset_rectangle z w hs
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp hsrect
    simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
    · exact hgood s (Or.inr h') hr1 hr2 h0
    · exact famXi_ne_zero_of_re_le hShape hE (by rw [h']; linarith) h0
    · exact hgood s (Or.inl h') hr1 hr2 h0
    · exact famXi_ne_zero_of_edge_le hShape hE (by rw [h']; linarith) h0
  have hZchar : ∀ s ∈ Rectangle z w \ (P : Set ℂ), (famXi Q hShape s = 0 ↔ s ∈ Z) := by
    rintro s ⟨hsrect, hsP⟩
    rw [hPdef] at hsP
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hsP
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp hsrect
    rw [hZmemiff]
    constructor
    · intro h0
      have hnz : s ∈ (famZeroConfig Q hShape hE).carrier := (famXi_eq_zero_iff hShape hsP.1 hsP.2).mp h0
      refine ⟨hnz, ?_, hi2⟩
      rcases lt_or_eq_of_le hi1 with h | h
      · exact h
      · exact absurd h0 (hgood s (Or.inr h.symm) hr1 hr2)
    · rintro ⟨h1, _, _⟩
      exact hzero s h1
  have hZsub : (Z : Set ℂ) ⊆ Rectangle z w := by
    intro ρ hρ
    rw [Finset.mem_coe, hZmemiff] at hρ
    obtain ⟨h1, h2, h3⟩ := hρ
    exact (hmem ρ).mpr ⟨⟨by linarith [(hstrip ρ h1).1], by linarith [(hstrip ρ h1).2]⟩, h2.le, h3⟩
  have hpole : ∀ p ∈ P, ∃ cp : ℂ, cp ≠ 0 ∧
      Filter.Tendsto (fun s => (s - p) ^ (1 : ℕ) * famXi Q hShape s)
        (nhdsWithin p {p}ᶜ) (nhds cp) := by
    intro p hp
    rw [hPdef] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨-1, by norm_num, famXi_residue_zero hShape⟩
    · exact ⟨1, one_ne_zero, famXi_residue_one hShape⟩
  have key := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv_of_poles hre him Z P hZP hPint hf hg
    hborder hZchar hZsub (fun _ => 1) hpole
  rw [key]
  have hord : ∀ ρ ∈ Z, (analyticOrderNatAt (famXi Q hShape) ρ : ℂ) = ((famZeroConfig Q hShape hE).mult ρ : ℂ) := by
    intro ρ hρ
    rw [analyticOrderNatAt_famXi_config hShape hE ((hZmemiff ρ).mp hρ).1]
  have hPsum : ∑ p ∈ P, ((1 : ℕ) : ℂ) * Hfn k p = Hfn k 0 + Hfn k 1 := by
    rw [hPdef, Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  rw [Finset.sum_congr rfl (fun ρ hρ => by rw [hord ρ hρ]), hPsum]
  ring

/-- **[T](6) THE HORIZONTALS VANISH** along the good heights of the form, `J = 6n + 7`. -/
theorem famZq_horizontal_vanish {Q : BinForm} (hShape : FamShape Q) (n : ℕ)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) {Cg : ℝ} (hCg : 0 < Cg) {R : ℕ → ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) ≤ R j ∧ R j ≤ (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 1 ∧
      ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1 / 2 ≤ s.re → s.re ≤ 2 + (n : ℝ) →
        famZqFn Q hShape s ≠ 0 ∧
          ‖logDeriv (famZqFn Q hShape) s‖ ≤ Cg * (Real.log ((j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 3)) ^ 2) :
    Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv (famXi Q hShape) s) (1 - c) c (R j)) atTop (𝓝 0)
    ∧ Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv (famXi Q hShape) s) (1 - c) c (-(R j))) atTop (𝓝 0) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ((6 * n + 7 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hJ] at hR
  have hJ7 : 7 ≤ J := by
    rw [hJ]
    push_cast
    linarith
  have hc1 : 3 / 2 ≤ c := by linarith
  obtain ⟨CH, hCH0, hH⟩ := famHfn_decay hk hkc n
  obtain ⟨CG, hCG, hψ⟩ := famDigamma_growth n
  set Lg : ℕ → ℝ := fun j => Real.log ((j : ℝ) + J + 3) with hLgdef
  have hLg1 : ∀ j : ℕ, 1 ≤ Lg j := fun j => by
    rw [hLgdef, ← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have := Real.exp_one_lt_d9
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  set CL : ℝ := ‖(Real.log (famLam Q) : ℂ)‖ with hCL
  have hCL0 : 0 ≤ CL := norm_nonneg _
  set K : ℝ := CL + CG + Cg with hKdef
  have hK0 : 0 < K := by linarith
  -- the good horizontals, |im| ∈ [j + J, j + J + 1]
  have him8 : ∀ (j : ℕ) (s : ℂ), (s.im = R j ∨ s.im = -R j) → Real.log (2 + |s.im|) ≤ Lg j := by
    intro j s hsim
    obtain ⟨hR1, hR2, -⟩ := hR j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hRj0 : 0 ≤ R j := by linarith
    have h8 : |s.im| ≤ (j : ℝ) + J + 1 := by
      rcases hsim with h | h
      · rw [h, abs_of_nonneg hRj0]
        exact hR2
      · rw [h, abs_neg, abs_of_nonneg hRj0]
        exact hR2
    rw [hLgdef]
    exact Real.log_le_log (by positivity) (by linarith)
  -- the right half
  have hright : ∀ (j : ℕ) (s : ℂ), (s.im = R j ∨ s.im = -R j) → 1 / 2 ≤ s.re → s.re ≤ c →
      ‖logDeriv (famXi Q hShape) s‖ ≤ K * (Lg j) ^ 2 := by
    intro j s hsim hre1 hre2
    obtain ⟨hL, hLb⟩ := (hR j).2.2 s hsim hre1 (by linarith)
    have hRpos : 0 < R j := by linarith [(hR j).1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hs1 : s ≠ 1 := fun e => by
      rw [e, Complex.one_im] at hsim
      rcases hsim with h | h <;> linarith
    rw [logDeriv_famXi hShape (by linarith) hs1 hL]
    have hLg := hLg1 j
    have hone : (1 : ℝ) ≤ Lg j ^ 2 := by nlinarith
    have hLg2 : Lg j ≤ Lg j ^ 2 := by nlinarith
    have hpsi : ‖Complex.digamma s‖ ≤ CG * Lg j ^ 2 :=
      calc ‖Complex.digamma s‖ ≤ CG * Real.log (2 + |s.im|) := hψ s (by linarith) (by linarith)
        _ ≤ CG * Lg j ^ 2 := mul_le_mul_of_nonneg_left ((him8 j s hsim).trans hLg2) hCG.le
    calc ‖-(Real.log (famLam Q) : ℂ) + Complex.digamma s + logDeriv (famZqFn Q hShape) s‖
        ≤ ‖-(Real.log (famLam Q) : ℂ)‖ + ‖Complex.digamma s‖ + ‖logDeriv (famZqFn Q hShape) s‖ := norm_add₃_le
      _ ≤ CL * Lg j ^ 2 + CG * Lg j ^ 2 + Cg * Lg j ^ 2 := by
          refine add_le_add (add_le_add ?_ hpsi) hLb
          rw [norm_neg]
          exact le_mul_of_one_le_right hCL0 hone
      _ = K * Lg j ^ 2 := by rw [hKdef]; ring
  -- the same bound on the whole horizontal segment x ∈ [1 - c, c], by the reflection for x < 1/2
  have hall : ∀ (j : ℕ) (x y : ℝ), (y = R j ∨ y = -R j) → 1 - c ≤ x → x ≤ c →
      ‖logDeriv (famXi Q hShape) ((x : ℂ) + y * I)‖ ≤ K * (Lg j) ^ 2 := by
    intro j x y hy hx1 hx2
    rcases le_or_gt (1 / 2 : ℝ) x with hx | hx
    · exact hright j _ (by rcases hy with h | h <;> simp [h]) (by simpa using hx) (by simp; linarith)
    · -- reflect: s = 1 − s', s' := (1 − x) − y i on the opposite good horizontal
      set s' : ℂ := ((1 - x : ℝ) : ℂ) + (-y) * I with hs'def
      have him' : s'.im = -y := by simp [hs'def]
      have hre' : s'.re = 1 - x := by simp [hs'def]
      have hs'h : s'.im = R j ∨ s'.im = -R j := by
        rw [him']
        rcases hy with h | h
        · right
          rw [h]
        · left
          rw [h, neg_neg]
      have hb' := hright j s' hs'h (by rw [hre']; linarith) (by rw [hre']; linarith)
      have hRpos : 0 < R j := by linarith [(hR j).1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hne : s' ≠ 0 := fun e => by
        have h0 : s'.re = 0 := by rw [e, Complex.zero_re]
        linarith
      have hne1 : s' ≠ 1 := fun e => by
        rw [e, Complex.one_im] at hs'h
        rcases hs'h with h | h <;> linarith
      have e : ((x : ℂ) + y * I) = 1 - s' := by
        simp only [hs'def]
        push_cast
        ring
      rw [e, logDeriv_famXi_one_sub hShape hne hne1, norm_neg]
      exact hb'
  -- integral bound along either horizontal
  have hint : ∀ (j : ℕ) (y : ℝ), (y = R j ∨ y = -R j) →
      ‖HIntegral (fun s => Hfn k s * logDeriv (famXi Q hShape) s) (1 - c) c y‖
        ≤ CH / (1 + (R j) ^ 2) * (K * Lg j ^ 2) * |c - (1 - c)| := by
    intro j y hy
    unfold HIntegral
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hy2 : y ^ 2 = (R j) ^ 2 := by rcases hy with h | h <;> simp [h]
    dsimp only
    rw [norm_mul, ← hy2]
    exact mul_le_mul (hH x y (by linarith [hx.1]) (by linarith [hx.2]))
      (hall j x y hy hx.1.le hx.2) (norm_nonneg _) (by positivity)
  -- the majorant tends to 0
  set b : ℕ → ℝ := fun j => CH / (1 + (R j) ^ 2) * (K * Lg j ^ 2) * |c - (1 - c)| with hbdef
  have hLg_sq : ∀ j : ℕ, Lg j ^ 2 ≤ 4 * ((j : ℝ) + J + 3) := fun j => by
    have hy0 : (0 : ℝ) ≤ (j : ℝ) + J + 3 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h := Real.log_le_rpow_div hy0 (by norm_num : (0 : ℝ) < 1 / 2)
    have hsq : (((j : ℝ) + J + 3) ^ (1 / 2 : ℝ)) ^ 2 = (j : ℝ) + J + 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
      norm_num
    have h0 : 0 ≤ Lg j := (zero_le_one.trans (hLg1 j))
    calc Lg j ^ 2 ≤ (((j : ℝ) + J + 3) ^ (1 / 2 : ℝ) / (1 / 2)) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 4 * ((j : ℝ) + J + 3) := by rw [div_pow, hsq]; ring
  have hb_le : ∀ j : ℕ, b j ≤ (8 * CH * K * |c - (1 - c)|) / ((j : ℝ) + J) := fun j => by
    obtain ⟨hR1, hR2, -⟩ := hR j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjJ : (0 : ℝ) < (j : ℝ) + J := by linarith
    have h1' : Lg j ^ 2 / (1 + R j ^ 2) ≤ 8 / ((j : ℝ) + J) := by
      rw [div_le_div_iff₀ (by positivity) hjJ]
      have hR7 : ((j : ℝ) + J) ^ 2 ≤ R j ^ 2 := pow_le_pow_left₀ hjJ.le hR1 2
      nlinarith [hLg_sq j, hR7, mul_le_mul_of_nonneg_right (hLg_sq j) hjJ.le,
        mul_nonneg hjJ.le (show (0 : ℝ) ≤ (j : ℝ) + J - 3 by linarith), sq_nonneg ((j : ℝ) + J)]
    have e : b j = CH * K * |c - (1 - c)| * (Lg j ^ 2 / (1 + R j ^ 2)) := by
      rw [hbdef]
      ring
    rw [e]
    calc CH * K * |c - (1 - c)| * (Lg j ^ 2 / (1 + R j ^ 2))
        ≤ CH * K * |c - (1 - c)| * (8 / ((j : ℝ) + J)) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = 8 * CH * K * |c - (1 - c)| / ((j : ℝ) + J) := by ring
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    rw [hbdef]
    positivity
  have hb : Tendsto b atTop (𝓝 0) := by
    have hlim : Tendsto (fun j : ℕ => (8 * CH * K * |c - (1 - c)|) / ((j : ℝ) + J)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact squeeze_zero hb0 hb_le hlim
  exact ⟨squeeze_zero_norm (fun j => hint j (R j) (Or.inl rfl)) hb,
    squeeze_zero_norm (fun j => hint j (-(R j)) (Or.inr rfl)) hb⟩

/-- **[T](7), THE ACT'S ONE TARGET STATEMENT**: for every form `x² + xy + cy²` (`a = b = 1`) an edge `E = 3/2 + n` and heights `R_j`,
`j + 6n + 7 ≤ R_j ≤ j + 6n + 8`, such that for every test function `k` and every `j` the integral of `H · Λ'/Λ` around the rectangle
`1 − E ≤ Re s ≤ E`, `|Im s| ≤ R_j`, in `RectangleIntegral'` (with its factor `1/2πi`), equals `Σ m_ρ H(ρ)` over the points of the zero
set with `|Im ρ| < R_j`, less `H(0)` and `H(1)`; and the integrals over the two horizontal sides at `±R_j` tend to `0`. -/
theorem exists_famContour : (Q : BinForm) → (hShape : FamShape Q) →
    ∃ n : ℕ, FamEdge Q (3 / 2 + n) ∧ ∃ R : ℕ → ℝ,
      (∀ j : ℕ, (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) ≤ R j ∧ R j ≤ (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 1) ∧
      (∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k → ∀ j : ℕ,
        ∃ Z : Finset ℂ,
          ((Z : Set ℂ) = {ρ : ℂ | ρ ∈ LambdaQZeros (famZqFn Q hShape) ∧ -R j < ρ.im ∧ ρ.im < R j}) ∧
          RectangleIntegral' (fun s => Hfn k s * logDeriv (famXi Q hShape) s)
              ((1 - (3 / 2 + (n : ℝ)) : ℝ) - R j * I) (((3 / 2 + (n : ℝ)) : ℝ) + R j * I)
            = (∑ ρ ∈ Z, (analyticOrderNatAt (famZqFn Q hShape) ρ : ℂ) * Hfn k ρ) - Hfn k 0 - Hfn k 1) ∧
      (∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
        Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv (famXi Q hShape) s)
          (1 - (3 / 2 + (n : ℝ))) (3 / 2 + (n : ℝ)) (R j)) atTop (𝓝 0) ∧
        Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv (famXi Q hShape) s)
          (1 - (3 / 2 + (n : ℝ))) (3 / 2 + (n : ℝ)) (-(R j))) atTop (𝓝 0)) := by
  intro Q hShape
  obtain ⟨n, hE⟩ := exists_famEdge_nat hShape
  obtain ⟨Cg, hCg, R, hR⟩ := famZq_good_heights hShape n hE
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hJ7 : (7 : ℝ) ≤ ((6 * n + 7 : ℕ) : ℝ) := by
    push_cast
    linarith
  refine ⟨n, hE, R, fun j => ⟨(hR j).1, (hR j).2.1⟩, fun k hk hkc j => ?_,
    fun k hk hkc => famZq_horizontal_vanish hShape n hk hkc rfl hCg hR⟩
  have hRpos : 0 < R j := by
    have h1 := (hR j).1
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hgood : ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1 - (3 / 2 + (n : ℝ)) ≤ s.re → s.re ≤ 3 / 2 + (n : ℝ) →
      famXi Q hShape s ≠ 0 :=
    famXi_ne_zero_on_horizontals (E := 3 / 2 + (n : ℝ)) (R := R j) hShape
      (fun s hs h1 h2 => ((hR j).2.2 s hs h1 (by linarith)).1)
  obtain ⟨Z, hZ, hid⟩ := famZq_rectangle_identity hShape n hE hk hkc rfl hRpos hgood
  exact ⟨Z, hZ, hid⟩

end ZQFamily
end Schema
end SIDEExplicitFormula
