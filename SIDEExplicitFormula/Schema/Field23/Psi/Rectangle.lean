/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Rectangle.lean
THIS PROGRAMME'S WORK (act b831, ruling (R441)(4)(a), [T](1)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE RECTANGLE AND ITS HORIZONTALS AT `psiLam`, BY THE ROUTE THAT TAKES NO PREMISE, following FamContour.lean at v0.62
(`famZq_rectangle_identity`, :79, and `famZq_horizontal_vanish`, :215) with the entire function `psiLam` (Completed.lean :43) in the place
of the family's completed function, and Chi/Contour.lean's `rectangle_identity_chi`, the rectangle at an entire function, for the form of the
residue sum. `psiLam` has no pole: the function integrated, `H · psiLam′/psiLam`, has residues at the zeros of `psiLam` alone, each its
order, so the sum is over the configuration `psiConfig hE` (Config.lean :133) with no point taken out of it, and NO TERM AT `0` OR AT `1`
stands in any statement here (the control of [T](5)(i)).
  THE LOGARITHMIC DERIVATIVE (`logDeriv_psiLam`): on `Re s > 0`, wherever `psiFn(s) ≠ 0`,
      `psiLam′/psiLam(s) = −log(famLam control) + Γ′/Γ(s) + psiFn′/psiFn(s)`, from `psiLam = B^{−s} Γ(s) psiFn(s)` (Growth.lean :46); the
      lead of [T](6)(ii) and of b830's price bank (relay data/b830_remaining_price.txt :26), checked (relay data/b831_route_read.txt).
  THE REFLECTION (`logDeriv_psiLam_one_sub`): `psiLam′/psiLam(1 − s) = −psiLam′/psiLam(s)` at every `s`, by `psiLam_one_sub`; no condition
      `s ≠ 0, 1`, `psiLam` being entire.
  [T](1)(i) THE RECTANGLE (`psi_rectangle_identity`): at an edge `E`, `c ≥ E` and `R ≥ 0` with `psiLam ≠ 0` on the two horizontals
      `Im s = ±R`, `1 − c ≤ Re s ≤ c`, the normalised integral of `H · psiLam′/psiLam` around the rectangle is `Σ m_ρ H(ρ)` over the points
      of `psiConfig hE` with `|Im ρ| < R`. The vertical sides carry no zero by `psiLam_ne_zero_of_edge_le` and `psiLam_ne_zero_of_re_le`.
  [T](1)(ii) AND (iii) THE HORIZONTALS (`psi_horizontals`): at an edge `3/2 + n` and `c = 3/2 + n` there are heights
      `j + 6n + 7 ≤ R_j ≤ j + 6n + 8` (Heights.lean's `psi_good_heights`) on whose two horizontals, the whole of `1 − c ≤ Re s ≤ c`,
      `psiLam` has no zero, the left part by the functional equation; and for every test function the integrals of `H · psiLam′/psiLam`
      along them tend to `0`, the bound on the right half by `logDeriv_psiLam`, on the left half by the reflection (`famHfn_decay`,
      `famDigamma_growth`, FamWide.lean, called as they stand).
  THE CONTOUR (`psi_contour`): the two together, the rectangle at every good height and the horizontals, in one statement.
In the place of the census's rows (relay data/b825_census.txt :199 to :204): `famXi_residue_zero`, `famXi_residue_one` and `famMem_C` have
no counterpart (no pole; a zero at `0` or `1`, were there one, is counted); `famZq_rectangle_identity` is `psi_rectangle_identity` with no
`−H(0) − H(1)`; `famZq_horizontal_vanish` is `psi_horizontals`; `exists_famContour` is `psi_contour`.
No theorem here takes a hypothesis that is a statement about the function: no Euler product, no multiplicativity, no value or
nonvanishing at `0` or at `1`, nothing on the real axis. The hypotheses bound are the variables, an edge (`SignedEdge`, Edge.lean :45), the
test function with its class, and, at the rectangle of [T](1)(i) as [T](1)(i) states it, a height on whose horizontals `psiLam` has no
zero; `psi_horizontals` and `psi_contour` supply such heights and take no such hypothesis.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann
Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Heights
import SIDEExplicitFormula.Schema.ZQ.EF.FamContour
import Zeta23.Analytic.RectangleLogDeriv

open Complex Topology Filter Set

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily Zeta23 Zeta23.WeilEF

/-! ## The logarithmic derivative of `psiLam` -/

/-- A zero of `psiLam` is a zero of `psiFn`. -/
theorem psiLam_ne_zero_of_psiFn {s : ℂ} (h : psiFn s ≠ 0) : psiLam s ≠ 0 := fun h0 => h (by
  show famBase ZQFamily.control ^ s * ((Complex.Gamma s)⁻¹ * psiLam s) = 0
  rw [h0, mul_zero, mul_zero])

/-- On the right half-plane `psiLam` is the product `B^{−u} Γ(u) psiFn(u)`, as germs. -/
theorem psiLam_eventuallyEq_mul {s : ℂ} (hs : 0 < s.re) :
    psiLam =ᶠ[𝓝 s] fun u => famBase ZQFamily.control ^ (-u) * Complex.Gamma u * psiFn u := by
  have hopen : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds hs] with u hu
  exact (psi_cpow_mul_psiFn (Complex.Gamma_ne_zero_of_re_pos hu)).symm

/-- **THE LOGARITHMIC DERIVATIVE**: `psiLam′/psiLam = −log(famLam control) + Γ′/Γ + psiFn′/psiFn` on `Re s > 0` where `psiFn(s) ≠ 0`. -/
theorem logDeriv_psiLam {s : ℂ} (hs : 0 < s.re) (hz : psiFn s ≠ 0) :
    logDeriv psiLam s = -(Real.log (famLam ZQFamily.control) : ℂ) + Complex.digamma s + logDeriv psiFn s := by
  have hev := psiLam_eventuallyEq_mul hs
  have heq : logDeriv psiLam s
      = logDeriv (fun u => famBase ZQFamily.control ^ (-u) * Complex.Gamma u * psiFn u) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hq : DifferentiableAt ℂ (fun u : ℂ => famBase ZQFamily.control ^ (-u)) s :=
    (famQpow_neg_hasDerivAt ZQFamily.control s).differentiableAt
  have hG := ZQ.EF.Gamma_differentiableAt hs
  have hG0 := Complex.Gamma_ne_zero_of_re_pos hs
  have e1 : logDeriv (fun u : ℂ => famBase ZQFamily.control ^ (-u) * Complex.Gamma u) s
      = logDeriv (fun u : ℂ => famBase ZQFamily.control ^ (-u)) s + logDeriv Complex.Gamma s :=
    logDeriv_mul s (famBase_cpow_ne ZQFamily.control _) hG0 hq hG
  have e2 : logDeriv (fun u : ℂ => famBase ZQFamily.control ^ (-u) * Complex.Gamma u * psiFn u) s
      = logDeriv (fun u : ℂ => famBase ZQFamily.control ^ (-u) * Complex.Gamma u) s + logDeriv psiFn s :=
    logDeriv_mul s (mul_ne_zero (famBase_cpow_ne ZQFamily.control _) hG0) hz (hq.mul hG) (psiFn_differentiable s)
  rw [heq, e2, e1, logDeriv_famQpow_neg, Complex.digamma_def]

/-- **THE REFLECTION**: `psiLam′/psiLam(1 − s) = −psiLam′/psiLam(s)` at every `s`. -/
theorem logDeriv_psiLam_one_sub (s : ℂ) : logDeriv psiLam (1 - s) = -logDeriv psiLam s := by
  have hcomp : psiLam = psiLam ∘ (fun u : ℂ => 1 - u) := by
    funext u
    exact (psiLam_one_sub u).symm
  have hd : DifferentiableAt ℂ psiLam (1 - s) := psiLam_differentiable _
  have hg : DifferentiableAt ℂ (fun u : ℂ => 1 - u) s := (differentiableAt_const _).sub differentiableAt_id
  have key := logDeriv_comp (x := s) hd hg
  rw [← hcomp] at key
  have hderiv : deriv (fun u : ℂ => 1 - u) s = -1 := by
    rw [deriv_const_sub, deriv_id'']
  rw [key, hderiv]
  ring

/-! ## [T](1)(i) The rectangle -/

/-- **[T](1)(i) THE RECTANGLE AT `psiLam`**, NO TERM AT `0` OR AT `1`: at an edge `E`, `c ≥ E` and `R ≥ 0` with `psiLam ≠ 0` on the
horizontals, the normalised integral of `H · psiLam′/psiLam` around `1 − c ≤ Re s ≤ c`, `|Im s| ≤ R`, is `Σ m_ρ H(ρ)` over the points of
`psiConfig hE` with `|Im ρ| < R`. -/
theorem psi_rectangle_identity {E : ℝ} (hE : SignedEdge psiA E) {k : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc : E ≤ c) {R : ℝ} (hR : 0 ≤ R)
    (hgood : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c → psiLam s ≠ 0) :
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | ρ ∈ (psiConfig hE).carrier ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun s => Hfn k s * logDeriv psiLam s)
          ((1 - c : ℝ) - R * I) ((c : ℝ) + R * I)
        = ∑ ρ ∈ Z, ((psiConfig hE).mult ρ : ℂ) * Hfn k ρ := by
  classical
  have hE1 : 1 < E := hE.1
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
  have hfin := psi_finite_window hE (-R) R
  set Z : Finset ℂ := hfin.toFinset with hZdef
  have hZmemiff : ∀ ρ : ℂ, ρ ∈ Z ↔ (psiLam ρ = 0 ∧ -R < ρ.im ∧ ρ.im ≤ R) := by
    intro ρ
    rw [hZdef, Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hZcoe : (Z : Set ℂ) = {ρ : ℂ | ρ ∈ (psiConfig hE).carrier ∧ -R < ρ.im ∧ ρ.im < R} := by
    ext ρ
    rw [Finset.mem_coe, hZmemiff]
    show (psiLam ρ = 0 ∧ -R < ρ.im ∧ ρ.im ≤ R) ↔ (psiLam ρ = 0 ∧ -R < ρ.im ∧ ρ.im < R)
    constructor
    · rintro ⟨h1', h2, h3⟩
      refine ⟨h1', h2, lt_of_le_of_ne h3 ?_⟩
      intro h
      have hs := psi_zero_strip hE h1'
      exact hgood ρ (Or.inl h) (by linarith [hs.1]) (by linarith [hs.2]) h1'
    · rintro ⟨h1', h2, h3⟩
      exact ⟨h1', h2, h3.le⟩
  refine ⟨Z, hZcoe, ?_⟩
  have hf : AnalyticOnNhd ℂ psiLam (Rectangle z w) := fun s _ => psiLam_analyticAt s
  have hg : AnalyticOnNhd ℂ (Hfn k) (Rectangle z w) := fun s _ => (ZQ.EF.Hfn_differentiable hk hkc).analyticAt s
  have hborder : ∀ s ∈ RectangleBorder z w, psiLam s ≠ 0 := by
    intro s hs h0
    have hsrect := rectangleBorder_subset_rectangle z w hs
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp hsrect
    simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
    · exact hgood s (Or.inr h') hr1 hr2 h0
    · exact psiLam_ne_zero_of_re_le hE (by rw [h']; linarith) h0
    · exact hgood s (Or.inl h') hr1 hr2 h0
    · exact psiLam_ne_zero_of_edge_le hE (by rw [h']; linarith) h0
  have hZchar : ∀ s ∈ Rectangle z w, (psiLam s = 0 ↔ s ∈ Z) := by
    intro s hsrect
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp hsrect
    rw [hZmemiff]
    constructor
    · intro h0
      refine ⟨h0, ?_, hi2⟩
      rcases lt_or_eq_of_le hi1 with h | h
      · exact h
      · exact absurd h0 (hgood s (Or.inr h.symm) hr1 hr2)
    · rintro ⟨h1', _, _⟩
      exact h1'
  have hZsub : (Z : Set ℂ) ⊆ Rectangle z w := by
    intro ρ hρ
    rw [Finset.mem_coe, hZmemiff] at hρ
    obtain ⟨h1', h2, h3⟩ := hρ
    have hs := psi_zero_strip hE h1'
    exact (hmem ρ).mpr ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, h2.le, h3⟩
  exact (Zeta23.Analytic.rectangleIntegral'_mul_logDeriv hre him hf hg hborder Z hZchar hZsub).trans rfl

/-! ## [T](1)(ii) and (iii) The horizontals -/

/-- **[T](1)(ii) AND (iii) THE HORIZONTALS AT `psiLam`** at an edge `3/2 + n`, `c = 3/2 + n`: heights `j + 6n + 7 ≤ R_j ≤ j + 6n + 8` on
whose two horizontals, the whole of `1 − c ≤ Re s ≤ c`, `psiLam` has no zero; and for every test function the integrals of
`H · psiLam′/psiLam` along them tend to `0`. -/
theorem psi_horizontals (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) :
    ∃ R : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) ≤ R j ∧ R j ≤ (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 1 ∧
      ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1 - c ≤ s.re → s.re ≤ c → psiLam s ≠ 0) ∧
    ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
      Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv psiLam s) (1 - c) c (R j)) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv psiLam s) (1 - c) c (-(R j))) atTop (𝓝 0) := by
  obtain ⟨Cg, hCg, R, hR⟩ := psi_good_heights n hE
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨R, fun j => ⟨(hR j).1, (hR j).2.1, fun s hsim hre1 hre2 => ?_⟩, fun k hk hkc => ?_⟩
  · -- (iii): the right part from the good heights, the left part by the functional equation
    rcases le_or_gt (1 / 2 : ℝ) s.re with hs | hs
    · exact psiLam_ne_zero_of_psiFn ((hR j).2.2 s hsim hs (by linarith)).1
    · have ere : (1 - s).re = 1 - s.re := by simp
      have eim : (1 - s).im = -s.im := by simp
      have h1 : (1 - s).im = R j ∨ (1 - s).im = -R j := by
        rw [eim]
        rcases hsim with h | h
        · right
          rw [h]
        · left
          rw [h, neg_neg]
      have h2 : 1 / 2 ≤ (1 - s).re := by
        rw [ere]
        linarith
      have h3 : (1 - s).re ≤ 2 + (n : ℝ) := by
        rw [ere]
        linarith
      have h4 := psiLam_ne_zero_of_psiFn ((hR j).2.2 (1 - s) h1 h2 h3).1
      rwa [psiLam_one_sub] at h4
  · -- (ii): the family's proof (FamContour.lean :215) at psiLam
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
    set CL : ℝ := ‖(Real.log (famLam ZQFamily.control) : ℂ)‖ with hCL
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
        ‖logDeriv psiLam s‖ ≤ K * (Lg j) ^ 2 := by
      intro j s hsim hre1 hre2
      obtain ⟨hL, hLb⟩ := (hR j).2.2 s hsim hre1 (by linarith)
      rw [logDeriv_psiLam (by linarith) hL]
      have hLg := hLg1 j
      have hone : (1 : ℝ) ≤ Lg j ^ 2 := by nlinarith
      have hLg2 : Lg j ≤ Lg j ^ 2 := by nlinarith
      have hpsi : ‖Complex.digamma s‖ ≤ CG * Lg j ^ 2 :=
        calc ‖Complex.digamma s‖ ≤ CG * Real.log (2 + |s.im|) := hψ s (by linarith) (by linarith)
          _ ≤ CG * Lg j ^ 2 := mul_le_mul_of_nonneg_left ((him8 j s hsim).trans hLg2) hCG.le
      calc ‖-(Real.log (famLam ZQFamily.control) : ℂ) + Complex.digamma s + logDeriv psiFn s‖
          ≤ ‖-(Real.log (famLam ZQFamily.control) : ℂ)‖ + ‖Complex.digamma s‖ + ‖logDeriv psiFn s‖ := norm_add₃_le
        _ ≤ CL * Lg j ^ 2 + CG * Lg j ^ 2 + Cg * Lg j ^ 2 := by
            refine add_le_add (add_le_add ?_ hpsi) hLb
            rw [norm_neg]
            exact le_mul_of_one_le_right hCL0 hone
        _ = K * Lg j ^ 2 := by rw [hKdef]; ring
    -- the same bound on the whole horizontal segment x ∈ [1 - c, c], by the reflection for x < 1/2
    have hall : ∀ (j : ℕ) (x y : ℝ), (y = R j ∨ y = -R j) → 1 - c ≤ x → x ≤ c →
        ‖logDeriv psiLam ((x : ℂ) + y * I)‖ ≤ K * (Lg j) ^ 2 := by
      intro j x y hy hx1 hx2
      rcases le_or_gt (1 / 2 : ℝ) x with hx | hx
      · exact hright j _ (by rcases hy with h | h <;> simp [h]) (by simpa using hx) (by simp; linarith)
      · set s' : ℂ := ((1 - x : ℝ) : ℂ) + (-y) * I with hs'def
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
        have e : ((x : ℂ) + y * I) = 1 - s' := by
          simp only [hs'def]
          push_cast
          ring
        rw [e, logDeriv_psiLam_one_sub, norm_neg]
        exact hb'
    -- integral bound along either horizontal
    have hint : ∀ (j : ℕ) (y : ℝ), (y = R j ∨ y = -R j) →
        ‖HIntegral (fun s => Hfn k s * logDeriv psiLam s) (1 - c) c y‖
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

/-! ## The contour -/

/-- **THE CONTOUR AT `psiLam`** at an edge `3/2 + n`, `c = 3/2 + n`: heights `j + 6n + 7 ≤ R_j ≤ j + 6n + 8` such that for every test
function `k` and every `j` the normalised integral of `H · psiLam′/psiLam` around `1 − c ≤ Re s ≤ c`, `|Im s| ≤ R_j`, is `Σ m_ρ H(ρ)` over
the points of `psiConfig hE` with `|Im ρ| < R_j`, with no term at `0` or at `1`; and the integrals over the two horizontal sides tend
to `0`. -/
theorem psi_contour (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) {c : ℝ} (hc : c = 3 / 2 + (n : ℝ)) :
    ∃ R : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) ≤ R j ∧ R j ≤ (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 1) ∧
    ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
      (∀ j : ℕ, ∃ Z : Finset ℂ,
        ((Z : Set ℂ) = {ρ : ℂ | ρ ∈ (psiConfig hE).carrier ∧ -R j < ρ.im ∧ ρ.im < R j}) ∧
        RectangleIntegral' (fun s => Hfn k s * logDeriv psiLam s) ((1 - c : ℝ) - R j * I) ((c : ℝ) + R j * I)
          = ∑ ρ ∈ Z, ((psiConfig hE).mult ρ : ℂ) * Hfn k ρ) ∧
      Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv psiLam s) (1 - c) c (R j)) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv psiLam s) (1 - c) c (-(R j))) atTop (𝓝 0) := by
  obtain ⟨R, hR, hT⟩ := psi_horizontals n hE hc
  refine ⟨R, fun j => ⟨(hR j).1, (hR j).2.1⟩, fun k hk hkc => ⟨fun j => ?_, (hT k hk hkc).1, (hT k hk hkc).2⟩⟩
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hJ0 : (0 : ℝ) ≤ ((6 * n + 7 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact psi_rectangle_identity hE hk hkc (c := c) (le_of_eq hc.symm) (R := R j)
    (by linarith [(hR j).1]) (hR j).2.2

end Field23
end Schema
end SIDEExplicitFormula
