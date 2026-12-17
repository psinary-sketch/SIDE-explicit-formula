/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Config.lean
THIS PROGRAMME'S WORK (act b829, ruling (R439)(4)(c), [T](3)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE CONFIGURATION OF THE ZEROS OF THE COMPLETED FUNCTION, NONE EXCLUDED, BY THE ROUTE THAT TAKES NO PREMISE.
For an edge `E` of `psiA` (Edge.lean `SignedEdge`), `psiConfig hE` is a configuration of the family (Family.lean `FamConfig`) whose edge
is `E`, whose carrier is the set of every complex `s` with `psiLam s = 0`, and whose multiplicity is the order of vanishing of `psiLam`
(`analyticOrderNatAt`). Its fields, each proved:
  `psiLam` is not the zero function, since `psiLam E ≠ 0` at the edge's point (Edge.lean): so each order is finite
  (`psiLam_order_ne_top`, `psiLam_order_cast`) and at least 1 at a zero (`psi_one_le_mult`);
  every zero has `1 − E < Re ρ < E` (`psi_zero_strip`), by the two half-planes of Edge.lean;
  `1 − conj ρ` is a zero with `ρ` (`psi_reflect_zero`), of the same order (`psi_mult_reflect`), by the functional equation and the
  reflection in the real line of Completed.lean (`psiLam_order_one_sub`, `psiLam_order_conj`);
  the zeros with height in a bounded window are finitely many (`psi_finite_window`): an accumulation point in a compact set would make
  the entire `psiLam` vanish everywhere, at `E` among the points (`psi_zero_finite`; the proof of FamZeros.lean `famA_zero_finite` with
  the edge's point in the place of the pole's value at `1`).
BESIDE IT, IN ONE STATEMENT (`psiConfig_mem_iff`): a complex `s` is in the carrier exactly when `psiLam s = 0`, with no condition on `s`;
neither `0` nor `1` is left out, and a real zero, were there one, is a point of the carrier. The family's carrier at a form
(`LambdaQZeros`, FamZeros.lean :112) excludes `0`, `1` and the negative whole numbers; this one excludes nothing.
No theorem here takes a hypothesis that is a statement about the function.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiLam` is, up to its normalisation, the
completed L-function of a class character of order 3. Nothing here rests on it. Nothing here locates a zero of any function, and nothing
here proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Edge

open scoped ComplexConjugate

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily

/-! ## Analytic, and not the zero function -/

theorem psiLam_analyticAt (z : ℂ) : AnalyticAt ℂ psiLam z :=
  psiLam_differentiable.analyticAt z

/-- The order of `psiLam` is finite at every point: it is not the zero function, being nonzero at the edge's point. -/
theorem psiLam_order_ne_top {E : ℝ} (hE : SignedEdge psiA E) (ρ : ℂ) : analyticOrderAt psiLam ρ ≠ ⊤ := by
  intro ht
  have han : AnalyticOnNhd ℂ psiLam Set.univ := fun z _ => psiLam_analyticAt z
  have e := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ ρ)
    (analyticOrderAt_eq_top.mp ht)
  have h2 : psiLam (E : ℂ) = 0 := e (Set.mem_univ _)
  exact psiLam_ne_zero_of_edge_le hE (by simp) h2

theorem psiLam_order_cast {E : ℝ} (hE : SignedEdge psiA E) (ρ : ℂ) :
    ((analyticOrderNatAt psiLam ρ : ℕ) : ENat) = analyticOrderAt psiLam ρ :=
  Nat.cast_analyticOrderNatAt (psiLam_order_ne_top hE ρ)

/-- At a zero the order is at least 1. -/
theorem psi_one_le_mult {E : ℝ} (hE : SignedEdge psiA E) {ρ : ℂ} (h : psiLam ρ = 0) :
    1 ≤ analyticOrderNatAt psiLam ρ := by
  refine Nat.one_le_iff_ne_zero.mpr (fun h0 => ?_)
  have e := psiLam_order_cast hE ρ
  rw [h0, Nat.cast_zero] at e
  exact (psiLam_analyticAt ρ).analyticOrderAt_eq_zero.mp e.symm h

/-! ## The strip -/

/-- Every zero has `1 − E < Re ρ < E`. -/
theorem psi_zero_strip {E : ℝ} (hE : SignedEdge psiA E) {ρ : ℂ} (h : psiLam ρ = 0) : 1 - E < ρ.re ∧ ρ.re < E := by
  constructor
  · by_contra hc
    push_neg at hc
    exact psiLam_ne_zero_of_re_le hE hc h
  · by_contra hc
    push_neg at hc
    exact psiLam_ne_zero_of_edge_le hE hc h

/-! ## The reflection `ρ ↦ 1 − conj ρ`, with its order -/

theorem psi_reflect_zero {ρ : ℂ} (h : psiLam ρ = 0) : psiLam (Zeta23.reflect ρ) = 0 := by
  show psiLam (1 - (starRingEnd ℂ) ρ) = 0
  rw [psiLam_one_sub, psiLam_conj, h, map_zero]

theorem psiLam_order_one_sub (w : ℂ) : analyticOrderAt psiLam (1 - w) = analyticOrderAt psiLam w := by
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    rw [deriv_const_sub]
    simp
  have e : (psiLam ∘ fun z : ℂ => 1 - z) = psiLam := funext psiLam_one_sub
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := psiLam) hg hg'
  rw [e] at h
  exact h.symm

theorem psiLam_order_conj (ρ : ℂ) : analyticOrderAt psiLam (conj ρ) = analyticOrderAt psiLam ρ := by
  have e : (fun z => conj (psiLam (conj z))) = psiLam := by
    funext z
    rw [psiLam_conj, Complex.conj_conj]
  have h := Zeta23.analyticOrderAt_conj_conj psiLam ρ
  rw [e] at h
  exact h

theorem psi_mult_reflect (ρ : ℂ) : analyticOrderNatAt psiLam (Zeta23.reflect ρ) = analyticOrderNatAt psiLam ρ := by
  have e : analyticOrderAt psiLam (Zeta23.reflect ρ) = analyticOrderAt psiLam ρ := by
    show analyticOrderAt psiLam (1 - (starRingEnd ℂ) ρ) = _
    rw [psiLam_order_one_sub, psiLam_order_conj]
  show (analyticOrderAt psiLam (Zeta23.reflect ρ)).toNat = (analyticOrderAt psiLam ρ).toNat
  rw [e]

/-! ## Finitely many in a window -/

/-- The zeros of `psiLam` in a compact set are finitely many: an accumulation point would make it vanish at the edge's point. -/
theorem psi_zero_finite {E : ℝ} (hE : SignedEdge psiA E) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {ρ : ℂ | psiLam ρ = 0}).Finite := by
  by_contra hinf
  obtain ⟨x, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK Set.inter_subset_left
  have hfreq : ∃ᶠ z in nhdsWithin x {x}ᶜ, psiLam z = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono (fun z hz => hz.2)
  have han : AnalyticOnNhd ℂ psiLam Set.univ := fun z _ => psiLam_analyticAt z
  have h0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ x) hfreq
  have h1 : psiLam (E : ℂ) = 0 := h0 (Set.mem_univ _)
  exact psiLam_ne_zero_of_edge_le hE (by simp) h1

theorem psi_finite_window {E : ℝ} (hE : SignedEdge psiA E) (T₁ T₂ : ℝ) :
    ({ρ : ℂ | psiLam ρ = 0} ∩ {ρ : ℂ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  have hK : IsCompact (Complex.reProdIm (Set.Icc (1 - E) E) (Set.Icc T₁ T₂)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine (psi_zero_finite hE hK).subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hs := psi_zero_strip hE hρ
  exact ⟨⟨⟨hs.1.le, hs.2.le⟩, ⟨hT₁.le, hT₂⟩⟩, hρ⟩

/-! ## The configuration -/

/-- **THE CONFIGURATION OF THE ZEROS, NONE EXCLUDED**, at an edge `E` of `psiA`. -/
def psiConfig {E : ℝ} (hE : SignedEdge psiA E) : FamConfig where
  edge := E
  carrier := {s : ℂ | psiLam s = 0}
  mult := analyticOrderNatAt psiLam
  one_le_mult := fun _ h => psi_one_le_mult hE h
  strip := fun _ h => psi_zero_strip hE h
  reflect_mem := fun _ h => psi_reflect_zero h
  mult_reflect := fun ρ _ => psi_mult_reflect ρ
  finite_window := psi_finite_window hE

/-- **[T](3)**: the configuration's edge is `E`, its carrier the zero set of `psiLam`, its multiplicity the order of vanishing. -/
theorem psiConfig_spec {E : ℝ} (hE : SignedEdge psiA E) :
    (psiConfig hE).edge = E ∧ (psiConfig hE).carrier = {s : ℂ | psiLam s = 0} ∧
      ∀ ρ ∈ (psiConfig hE).carrier, ((psiConfig hE).mult ρ : ENat) = analyticOrderAt psiLam ρ :=
  ⟨rfl, rfl, fun ρ _ => psiLam_order_cast hE ρ⟩

/-- **[T](3), BESIDE IT**: `s` is in the carrier exactly when `psiLam s = 0`, with no condition on `s`. -/
theorem psiConfig_mem_iff {E : ℝ} (hE : SignedEdge psiA E) (s : ℂ) : s ∈ (psiConfig hE).carrier ↔ psiLam s = 0 :=
  Iff.rfl

/-- **[T](3)** at an edge that exists: there is a configuration of the family whose carrier is every zero of `psiLam`. -/
theorem psi_exists_config :
    ∃ E : ℝ, ∃ Z : FamConfig, Z.edge = E ∧ (∀ s : ℂ, s ∈ Z.carrier ↔ psiLam s = 0) ∧
      ∀ ρ ∈ Z.carrier, (Z.mult ρ : ENat) = analyticOrderAt psiLam ρ := by
  obtain ⟨E, hE⟩ := psi_exists_edge
  exact ⟨E, psiConfig hE, rfl, psiConfig_mem_iff hE, (psiConfig_spec hE).2.2⟩

end Field23
end Schema
end SIDEExplicitFormula
