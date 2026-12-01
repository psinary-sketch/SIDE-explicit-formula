/-
SIDE-explicit-formula -- SIDEExplicitFormula/CrossingStability.lean
THIS PROGRAMME'S WORK (act b774, ruling (R384)(4), clause (L)(d)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

ROW 3: Parts 5 and 5b of the navigator's crossing draft (26 November 2026, not compiled there), read as a proposal, in a
file of their own beside SIDEExplicitFormula/Crossing.lean (row 2), whose `LineSymmetric`, `linePt`, `linePt_re` and
`conj_linePt` they use.

Part 5: zeros of a function with both symmetries come in mirror pairs, and a zero alone in a mirror-symmetric region is
on the line; Hurwitz's theorem, in the form used, is the definition `HurwitzLocal`, a NAMED PREMISE, with
`simple_zero_stays_on_line` on it. Part 5b: the same stability for a simple zero from Mathlib's implicit function theorem on
a product domain (Mathlib/Analysis/Calculus/ImplicitContDiff.lean :55-:90), with no named premise, at the cost of a
hypothesis on the family: jointly continuously differentiable near the point, in the real sense. For the control the
kernel holds its zero set closed under conjugation and under `s ↦ 1 - s` (`C_conj`, `C_one_sub`, Schema/ZQ/Zeros.lean).

NOTHING HERE PROVES THE LOCATION OR THE ORDER OF ANY ZERO OF ZETA: each statement is for a family given with its
hypotheses.
-/
import SIDEExplicitFormula.Crossing
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section

namespace SIDEExplicitFormula
namespace Crossing

open Complex
open scoped ComplexConjugate

variable {f : ℂ → ℂ}

/-! ## Part 5. When a zero can leave the line -/

/-- Reflection across the critical line. -/
def reflectLine (s : ℂ) : ℂ := 1 - conj s

theorem reflectLine_involutive : Function.Involutive reflectLine := by
  intro s
  simp [reflectLine]

/-- The fixed points of the reflection are the points of the critical line. -/
theorem reflectLine_eq_self_iff (s : ℂ) : reflectLine s = s ↔ s.re = 1 / 2 := by
  unfold reflectLine
  rw [Complex.ext_iff]
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.sub_im, Complex.one_im,
    Complex.conj_im]
  constructor
  · rintro ⟨h1, -⟩
    linarith
  · intro h
    exact ⟨by linarith, by ring⟩

/-- The reflection is an isometry fixing each point of the line, so a disc centred on the line is carried to itself. -/
theorem reflectLine_mem_ball (t : ℝ) {r : ℝ} {s : ℂ} (hs : s ∈ Metric.ball (linePt t) r) :
    reflectLine s ∈ Metric.ball (linePt t) r := by
  rw [Metric.mem_ball, Complex.dist_eq] at hs ⊢
  have e : reflectLine s - linePt t = -conj (s - linePt t) := by
    rw [map_sub, conj_linePt]
    unfold reflectLine
    ring
  rw [e, norm_neg, Complex.norm_conj]
  exact hs

/-- A function with both symmetries takes conjugate values at mirror points. -/
theorem LineSymmetric.apply_reflect (h : LineSymmetric f) (s : ℂ) : f (reflectLine s) = conj (f s) := by
  unfold reflectLine
  rw [h.one_sub, h.conj]

/-- **Zeros come in mirror pairs.** -/
theorem LineSymmetric.zero_reflect (h : LineSymmetric f) {s : ℂ} (hs : f s = 0) : f (reflectLine s) = 0 := by
  rw [h.apply_reflect, hs]; simp

/-- **A zero off the line has a partner distinct from it.** Zeros off the line come two at a time. -/
theorem LineSymmetric.off_line_pair (h : LineSymmetric f) {s : ℂ} (hs : f s = 0) (hoff : s.re ≠ 1 / 2) :
    reflectLine s ≠ s ∧ f (reflectLine s) = 0 :=
  ⟨fun he => hoff ((reflectLine_eq_self_iff s).mp he), h.zero_reflect hs⟩

/-- **A zero alone in a mirror-symmetric region is on the line.** -/
theorem LineSymmetric.unique_zero_on_line (h : LineSymmetric f) {D : Set ℂ}
    (hD : ∀ s ∈ D, reflectLine s ∈ D) {ρ : ℂ} (hρ : ρ ∈ D) (h0 : f ρ = 0)
    (huniq : ∀ w ∈ D, f w = 0 → w = ρ) : ρ.re = 1 / 2 :=
  (reflectLine_eq_self_iff ρ).mp (huniq _ (hD ρ hρ) (h.zero_reflect h0))

/-- **The family form.** If each member of a family has both symmetries and, on a set of parameters, exactly one
zero in a mirror-symmetric region, then that zero is on the line for each such parameter. -/
theorem stable_on_line {F : ℝ → ℂ → ℂ} (hF : ∀ lam, LineSymmetric (F lam)) {D : Set ℂ}
    (hD : ∀ s ∈ D, reflectLine s ∈ D) {I : Set ℝ} {ρ : ℝ → ℂ}
    (hρ : ∀ lam ∈ I, ρ lam ∈ D ∧ F lam (ρ lam) = 0 ∧ ∀ w ∈ D, F lam w = 0 → w = ρ lam) :
    ∀ lam ∈ I, (ρ lam).re = 1 / 2 :=
  fun lam hl => by
    obtain ⟨hmem, hz, huniq⟩ := hρ lam hl
    exact (hF lam).unique_zero_on_line hD hmem hz huniq

/-- **NAMED PREMISE (Hurwitz, 1889), in the form used here**: near a simple zero of a member, each nearby member has
exactly one zero in a small disc about it. NOT DISCHARGED here. With it, `stable_on_line` gives: a simple zero on the
line stays on the line under a small change of the parameter. With multiplicity counted, the same theorem gives the
exit: two zeros can leave the line as a mirror pair only by first meeting on it, as a double zero. The pencil of
SIDEExplicitFormula/DerivativeWall.lean locates those meetings as the zeros of one Wronskian. -/
def HurwitzLocal (F : ℝ → ℂ → ℂ) : Prop :=
  ∀ lam0 t, F lam0 (linePt t) = 0 → deriv (F lam0) (linePt t) ≠ 0 →
    ∃ r > 0, ∃ δ > 0, ∀ lam, |lam - lam0| < δ →
      ∃ ρ ∈ Metric.ball (linePt t) r, F lam ρ = 0 ∧ ∀ w ∈ Metric.ball (linePt t) r, F lam w = 0 → w = ρ

/-- **Stability of a simple zero on the line**, on the named premise. -/
theorem simple_zero_stays_on_line {F : ℝ → ℂ → ℂ} (hF : ∀ lam, LineSymmetric (F lam)) (hH : HurwitzLocal F)
    {lam0 t : ℝ} (h0 : F lam0 (linePt t) = 0) (hs : deriv (F lam0) (linePt t) ≠ 0) :
    ∃ r > 0, ∃ δ > 0, ∀ lam, |lam - lam0| < δ →
      ∃ ρ ∈ Metric.ball (linePt t) r, F lam ρ = 0 ∧ ρ.re = 1 / 2 := by
  obtain ⟨r, hr, δ, hδ, hH'⟩ := hH lam0 t h0 hs
  refine ⟨r, hr, δ, hδ, fun lam hlam => ?_⟩
  obtain ⟨ρ, hρ, hz, huniq⟩ := hH' lam hlam
  exact ⟨ρ, hρ, hz,
    (hF lam).unique_zero_on_line (fun s hs' => reflectLine_mem_ball t hs') hρ hz huniq⟩

/-! ## Part 5b. The same stability from the implicit function theorem, with no named premise

For a SIMPLE zero the implicit function theorem does the work of `HurwitzLocal`: near the zero, the zeros of the nearby
members are exactly the graph of one function of the parameter. The mirror of a nearby zero is a nearby zero of the same
member, so it is the same point, so it is on the line. `HurwitzLocal` stays named for the statement with multiplicity
(the exit through a double zero), which the implicit function theorem does not reach. -/

section ImplicitRoute
open Filter Topology

/-- The hypothesis of the implicit function theorem, from a nonzero complex derivative of the member. -/
theorem inr_invertible_of_hasDerivAt {G : ℝ × ℂ → ℂ} {u : ℝ × ℂ} {c : ℂ} (hG : DifferentiableAt ℝ G u)
    (hc : HasDerivAt (fun s => G (u.1, s)) c u.2) (hc0 : c ≠ 0) :
    (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
  have hinr : HasFDerivAt (fun s : ℂ => (u.1, s)) (ContinuousLinearMap.inr ℝ ℝ ℂ) u.2 :=
    (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2)
  have hG' : HasFDerivAt G (fderiv ℝ G u) ((fun s : ℂ => (u.1, s)) u.2) := hG.hasFDerivAt
  have h1 : HasFDerivAt (fun s : ℂ => G (u.1, s))
      (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) u.2 :=
    hG'.comp u.2 hinr
  have h2 : HasFDerivAt (fun s : ℂ => G (u.1, s))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ) u.2 :=
    hc.hasFDerivAt.restrictScalars ℝ
  rw [h1.unique h2]
  refine ⟨(ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc0)).restrictScalars ℝ, ?_⟩
  ext w
  simp [ContinuousLinearEquiv.unitsEquivAut_apply]

/-- **Near a simple zero on the line, each zero of each nearby member is on the line.** No named premise. -/
theorem zeros_near_simple_zero_on_line {G : ℝ × ℂ → ℂ}
    (hsym : ∀ lam, LineSymmetric (fun s => G (lam, s))) {lam0 t : ℝ}
    (hG : ContDiffAt ℝ 1 G (lam0, linePt t)) (hzero : G (lam0, linePt t) = 0)
    (hinv : (fderiv ℝ G (lam0, linePt t) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible) :
    ∀ᶠ v in 𝓝 (lam0, linePt t), G v = 0 → v.2.re = 1 / 2 := by
  have hiff := hG.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  have hcont : Continuous (fun v : ℝ × ℂ => (v.1, reflectLine v.2)) := by
    unfold reflectLine
    exact continuous_fst.prodMk (continuous_const.sub (Complex.continuous_conj.comp continuous_snd))
  have hfix : (fun v : ℝ × ℂ => (v.1, reflectLine v.2)) (lam0, linePt t) = (lam0, linePt t) := by
    simp [(reflectLine_eq_self_iff (linePt t)).mpr (linePt_re t)]
  have hmirror : Tendsto (fun v : ℝ × ℂ => (v.1, reflectLine v.2))
      (𝓝 (lam0, linePt t)) (𝓝 (lam0, linePt t)) := by
    have h3 := hcont.tendsto (lam0, linePt t)
    rwa [hfix] at h3
  filter_upwards [hiff, hmirror.eventually hiff] with v hv hv' h0
  have h1 : hG.implicitFunction one_ne_zero hinv v.1 = v.2 := hv.mp (by rw [h0, hzero])
  have h2 : hG.implicitFunction one_ne_zero hinv v.1 = reflectLine v.2 :=
    hv'.mp (by rw [hzero]; exact (hsym v.1).zero_reflect h0)
  exact (reflectLine_eq_self_iff v.2).mp (h2.symm.trans h1)

/-- **And each nearby member has such a zero**: the implicit function's value, which is therefore on the line. -/
theorem simple_zero_stays_on_line_of_contDiff {G : ℝ × ℂ → ℂ}
    (hsym : ∀ lam, LineSymmetric (fun s => G (lam, s))) {lam0 t : ℝ}
    (hG : ContDiffAt ℝ 1 G (lam0, linePt t)) (hzero : G (lam0, linePt t) = 0)
    (hinv : (fderiv ℝ G (lam0, linePt t) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible) :
    ∀ᶠ lam in 𝓝 lam0, ∃ ρ : ℂ, G (lam, ρ) = 0 ∧ ρ.re = 1 / 2 := by
  have hz : ∀ᶠ lam in 𝓝 lam0, G (lam, hG.implicitFunction one_ne_zero hinv lam) = 0 := by
    have h1 := hG.eventually_apply_implicitFunction one_ne_zero hinv
    simpa [hzero] using h1
  have hψ0 : hG.implicitFunction one_ne_zero hinv lam0 = linePt t :=
    hG.implicitFunction_apply_self one_ne_zero hinv
  have hcont : ContinuousAt (hG.implicitFunction one_ne_zero hinv) lam0 :=
    (hG.contDiffAt_implicitFunction one_ne_zero hinv).continuousAt
  have hpair : Tendsto (fun lam : ℝ => (lam, hG.implicitFunction one_ne_zero hinv lam))
      (𝓝 lam0) (𝓝 (lam0, linePt t)) := by
    have h2 := (continuousAt_id.prodMk hcont).tendsto
    simpa [hψ0] using h2
  have hnear := hpair.eventually (zeros_near_simple_zero_on_line hsym hG hzero hinv)
  filter_upwards [hz, hnear] with lam h1 h2
  exact ⟨hG.implicitFunction one_ne_zero hinv lam, h1, h2 h1⟩

end ImplicitRoute

end Crossing
end SIDEExplicitFormula
