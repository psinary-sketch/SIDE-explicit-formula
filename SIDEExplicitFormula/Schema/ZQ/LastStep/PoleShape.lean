/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/LastStep/PoleShape.lean
THIS PROGRAMME'S WORK (act b874, ruling (R484)(4)(b), [T](2)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE POLE SHAPE OF AN ENTIRE FUNCTION THAT IS NOT ZERO AT 1. For every entire `E` with `E 1 ≠ 0` and every complex `k`, the function
`−[E′/E(s) − s·E′/E(1) + k(1 − s)]/(s(s − 1))` continues over `1` (`polePhi`, the library's divided slope of the numerator at `1`, which
is `0` there, divided by `−s`); it is analytic at each point other than `0` where `E` is not `0`; at each zero `ρ ≠ 0` of `E` it has a simple
pole with coefficient `−m/(ρ(ρ − 1))`, `m ≥ 1` the order of the zero, and an analytic remainder; and the zeros of `E` are isolated
(`entire_pole_shape`). Its statement is that of the archive's `poleData_abstract` (the file LandauTheorems/poleData.lean of the Alpöge
archive's folder of Dedekind L-functions at the commit 3c2640f of its public mirror, relay data/b874_archive_statements.txt); the proof is
this kernel's own, from the library's theory of the order of an analytic function, the removable singularity of a divided slope and the
identity theorem, and no line of the archive's proof is read for it. The file imports the library alone and names no object of the
control. WHICH OF THE SEVEN CONDITIONS IT REACHES: none by itself; it is the shape the conditions `diff`, `iso` and `pole` take at a
transform of this form. Nothing here says the archive's argument has an error, locates a zero of ζ or of an L-function, or proves or
refutes the Riemann Hypothesis or its counterpart for any function.
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Order

open Filter Topology Set

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQ
namespace LastStep

/-- The numerator `E′/E(s) − s·E′/E(1) + k(1 − s)`. -/
def poleNum (E : ℂ → ℂ) (k : ℂ) (s : ℂ) : ℂ :=
  deriv E s / E s - s * (deriv E 1 / E 1) + k * (1 - s)

/-- **The transform of the pole shape**: the divided slope of the numerator at `1`, divided by `−s`. -/
def polePhi (E : ℂ → ℂ) (k : ℂ) (s : ℂ) : ℂ :=
  -(dslope (poleNum E k) 1 s) / s

/-- An entire function not `0` at `1` is not eventually `0` near any point (the identity theorem on the plane). -/
theorem entire_not_eventually_zero {E : ℂ → ℂ} (hE : Differentiable ℂ E) (h1 : E 1 ≠ 0) (z : ℂ) :
    ¬ ∀ᶠ w in 𝓝 z, E w = 0 := by
  intro h
  have han : AnalyticOnNhd ℂ E Set.univ := fun w _ => hE.analyticAt w
  have e := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) h
  exact h1 (e (Set.mem_univ 1))

/-- **The zeros are isolated.** -/
theorem entire_zeros_isolated {E : ℂ → ℂ} (hE : Differentiable ℂ E) (h1 : E 1 ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, E w ≠ 0 :=
  (hE.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left (entire_not_eventually_zero hE h1 z)

theorem nonzero_isOpen {E : ℂ → ℂ} (hE : Differentiable ℂ E) : IsOpen {s : ℂ | E s ≠ 0} :=
  isOpen_ne_fun hE.continuous continuous_const

theorem poleNum_differentiableOn {E : ℂ → ℂ} (hE : Differentiable ℂ E) (k : ℂ) :
    DifferentiableOn ℂ (poleNum E k) {s : ℂ | E s ≠ 0} := by
  intro s hs
  have hd : DifferentiableAt ℂ (deriv E) s := (hE.analyticAt s).deriv.differentiableAt
  have h : DifferentiableAt ℂ (fun z : ℂ => deriv E z / E z - z * (deriv E 1 / E 1) + k * (1 - z)) s :=
    ((hd.div (hE s) hs).sub (differentiableAt_id.mul_const _)).add
      ((differentiableAt_const k).mul ((differentiableAt_const 1).sub differentiableAt_id))
  exact h.differentiableWithinAt

theorem poleNum_one {E : ℂ → ℂ} (k : ℂ) : poleNum E k 1 = 0 := by
  unfold poleNum
  ring

theorem dslope_differentiableOn {E : ℂ → ℂ} (hE : Differentiable ℂ E) (h1 : E 1 ≠ 0) (k : ℂ) :
    DifferentiableOn ℂ (dslope (poleNum E k) 1) {s : ℂ | E s ≠ 0} :=
  (Complex.differentiableOn_dslope ((nonzero_isOpen hE).mem_nhds h1)).mpr (poleNum_differentiableOn hE k)

/-- **Off `1`, `polePhi` is the quotient.** -/
theorem polePhi_eq {E : ℂ → ℂ} (k : ℂ) {s : ℂ} (hs : s ≠ 1) :
    polePhi E k s = -(deriv E s / E s - s * (deriv E 1 / E 1) + k * (1 - s)) / (s * (s - 1)) := by
  unfold polePhi
  rw [dslope_of_ne _ hs, slope_def_field, poleNum_one, sub_zero]
  unfold poleNum
  rw [neg_div, neg_div, div_div, mul_comm (s - 1) s]

/-- **`polePhi` is analytic at each point other than `0` where `E` is not `0`.** -/
theorem polePhi_analyticAt {E : ℂ → ℂ} (hE : Differentiable ℂ E) (h1 : E 1 ≠ 0) (k : ℂ) {ρ : ℂ} (h0 : ρ ≠ 0)
    (hρ : E ρ ≠ 0) : AnalyticAt ℂ (polePhi E k) ρ := by
  have hU : IsOpen ({s : ℂ | E s ≠ 0} ∩ {s : ℂ | s ≠ 0}) := (nonzero_isOpen hE).inter isOpen_ne
  have hd : DifferentiableOn ℂ (polePhi E k) ({s : ℂ | E s ≠ 0} ∩ {s : ℂ | s ≠ 0}) := by
    intro s hs
    have h2 : DifferentiableWithinAt ℂ (dslope (poleNum E k) 1) ({s : ℂ | E s ≠ 0} ∩ {s : ℂ | s ≠ 0}) s :=
      (dslope_differentiableOn hE h1 k).mono inter_subset_left s hs
    exact h2.neg.div differentiableWithinAt_id hs.2
  exact hd.analyticAt (hU.mem_nhds ⟨hρ, h0⟩)

/-- The remainder's algebra at a zero of order `n`, off the zero. -/
theorem pole_algebra (n : ℕ) (hn : n ≠ 0) (ρ s G G' L k : ℂ) (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hsρ : s ≠ ρ) (hG : G ≠ 0) :
    -(((n : ℂ) * (s - ρ) ^ (n - 1) * 1 * G + (s - ρ) ^ n * G') / ((s - ρ) ^ n * G) - s * L + k * (1 - s)) / (s * (s - 1))
      = (n : ℂ) * (-1 / (ρ * (ρ - 1))) / (s - ρ)
        + ((n : ℂ) * (s + ρ - 1) / (ρ * (ρ - 1) * (s * (s - 1))) - (G' / G - s * L + k * (1 - s)) / (s * (s - 1))) := by
  have ha : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  have hP : (s - ρ) ^ (n - 1) ≠ 0 := pow_ne_zero _ ha
  have e : (s - ρ) ^ n = (s - ρ) ^ (n - 1) * (s - ρ) := (pow_sub_one_mul hn (s - ρ)).symm
  have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [e]
  field_simp
  ring

/-- **At a zero `ρ ≠ 0` of `E`, a simple pole with coefficient `−m/(ρ(ρ − 1))`, `m ≥ 1`.** -/
theorem polePhi_pole {E : ℂ → ℂ} (hE : Differentiable ℂ E) (h1 : E 1 ≠ 0) (k : ℂ) {ρ : ℂ} (h0 : ρ ≠ 0) (hρ : E ρ = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, polePhi E k s = (m : ℂ) * (-1 / (ρ * (ρ - 1))) / (s - ρ) + h s := by
  have hρ1 : ρ ≠ 1 := fun e => h1 (e ▸ hρ)
  have ha : AnalyticAt ℂ E ρ := hE.analyticAt ρ
  have htop : analyticOrderAt E ρ ≠ ⊤ := fun ht => entire_not_eventually_zero hE h1 ρ (analyticOrderAt_eq_top.mp ht)
  have hcast : ((analyticOrderNatAt E ρ : ℕ) : ℕ∞) = analyticOrderAt E ρ := Nat.cast_analyticOrderNatAt htop
  obtain ⟨g, hg, hg0, hev⟩ := ha.analyticOrderAt_eq_natCast.mp hcast.symm
  set n := analyticOrderNatAt E ρ with hn
  have hn0 : n ≠ 0 := by
    intro e
    have h0' : analyticOrderAt E ρ = 0 := by rw [← hcast, e, Nat.cast_zero]
    exact (ha.analyticOrderAt_eq_zero.mp h0') hρ
  set L := deriv E 1 / E 1 with hL
  have hq0 : ρ * (ρ - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr hρ1)
  have hq : AnalyticAt ℂ (fun s : ℂ => s * (s - 1)) ρ := analyticAt_id.mul (analyticAt_id.sub analyticAt_const)
  have hgd : AnalyticAt ℂ (deriv g) ρ := hg.deriv
  have hG : AnalyticAt ℂ (fun s : ℂ => deriv g s / g s - s * L + k * (1 - s)) ρ :=
    ((hgd.div hg hg0).sub (analyticAt_id.mul analyticAt_const)).add (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
  have hh : AnalyticAt ℂ (fun s : ℂ => (n : ℂ) * (s + ρ - 1) / (ρ * (ρ - 1) * (s * (s - 1)))
      - (deriv g s / g s - s * L + k * (1 - s)) / (s * (s - 1))) ρ := by
    refine AnalyticAt.sub ?_ (hG.div hq hq0)
    exact (analyticAt_const.mul ((analyticAt_id.add analyticAt_const).sub analyticAt_const)).div
      (analyticAt_const.mul hq) (mul_ne_zero hq0 hq0)
  refine ⟨n, hn0, _, hh, ?_⟩
  have hevm : E =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ n * g z := hev.mono (fun z hz => hz.trans (smul_eq_mul _ _))
  have hnb : ∀ᶠ s in 𝓝 ρ, E =ᶠ[𝓝 s] fun z => (z - ρ) ^ n * g z := hevm.eventuallyEq_nhds
  have hgan : ∀ᶠ s in 𝓝 ρ, AnalyticAt ℂ g s := hg.eventually_analyticAt
  have hgne : ∀ᶠ s in 𝓝 ρ, g s ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hne0 : ∀ᶠ s in 𝓝 ρ, s ≠ 0 := isOpen_ne.mem_nhds h0
  have hne1 : ∀ᶠ s in 𝓝 ρ, s ≠ 1 := isOpen_ne.mem_nhds hρ1
  filter_upwards [nhdsWithin_le_nhds hnb, nhdsWithin_le_nhds hgan, nhdsWithin_le_nhds hgne, nhdsWithin_le_nhds hne0,
    nhdsWithin_le_nhds hne1, self_mem_nhdsWithin] with s hsE hsg hsg0 hs0 hs1 hsρ
  have hF : HasDerivAt (fun z => (z - ρ) ^ n * g z) ((n : ℂ) * (s - ρ) ^ (n - 1) * 1 * g s + (s - ρ) ^ n * deriv g s) s :=
    (((hasDerivAt_id' s).sub_const ρ).pow n).mul hsg.differentiableAt.hasDerivAt
  rw [polePhi_eq k hs1, hsE.deriv_eq, hsE.eq_of_nhds, hF.deriv]
  exact pole_algebra n hn0 ρ s (g s) (deriv g s) L k h0 hρ1 hs0 hs1 hsρ hsg0

/-- **THE POLE SHAPE OF AN ENTIRE FUNCTION THAT IS NOT ZERO AT 1** ([T](2), the statement of the archive's `poleData_abstract`). -/
theorem entire_pole_shape (E : ℂ → ℂ) (hE : Differentiable ℂ E) (h1 : E 1 ≠ 0) (k : ℂ) :
    ∃ Φ : ℂ → ℂ,
      (∀ s, s ≠ 1 → Φ s =
        -(deriv E s / E s - s * (deriv E 1 / E 1) + k * (1 - s)) / (s * (s - 1))) ∧
      (∀ ρ, ρ ≠ 0 → E ρ ≠ 0 → AnalyticAt ℂ Φ ρ) ∧
      (∀ ρ, ρ ≠ 0 → ∃ m : ℕ, (m = 0 ↔ E ρ ≠ 0) ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧
        ∀ᶠ s in 𝓝[≠] ρ, Φ s = (m : ℂ) * (-1 / (ρ * (ρ - 1))) / (s - ρ) + h s) ∧
      (∀ z, ∀ᶠ w in 𝓝[≠] z, E w ≠ 0) := by
  refine ⟨polePhi E k, fun s hs => polePhi_eq k hs, fun ρ h0 hρ => polePhi_analyticAt hE h1 k h0 hρ, fun ρ h0 => ?_,
    fun z => entire_zeros_isolated hE h1 z⟩
  by_cases hρ : E ρ = 0
  · obtain ⟨m, hm, h, hh, hev⟩ := polePhi_pole hE h1 k h0 hρ
    exact ⟨m, ⟨fun e => absurd e hm, fun e => absurd hρ e⟩, h, hh, hev⟩
  · refine ⟨0, ⟨fun _ => hρ, fun _ => rfl⟩, polePhi E k, polePhi_analyticAt hE h1 k h0 hρ, Eventually.of_forall (fun s => ?_)⟩
    simp

end LastStep
end ZQ
end Schema
end SIDEExplicitFormula
