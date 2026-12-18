/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Count.lean
THIS PROGRAMME'S WORK (act b830, ruling (R440)(4)(b), [T](2)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE COUNT IN A WINDOW OF UNIT HEIGHT OF THE ZEROS OF `psiLam`, EVERY ONE, NONE EXCLUDED, BY THE ROUTE THAT TAKES NO PREMISE, following
FamCount.lean at v0.62 with `psiFn` in the place of the family's entire multiple and the configuration `psiConfig hE` (Config.lean :133),
whose carrier is the zero set of `psiLam` with no condition on `s`.
  (i) THE ORDERS SET BESIDE EACH OTHER: `psiFn = (B^s Γ(s)⁻¹) · psiLam` (`psiFn_eq_mul`), so at every complex `ρ` the order of `psiLam`
      is at most that of `psiFn` (`psi_order_le`, `psi_orderNat_le`), and the two are equal where `ρ` is not `0` and not a negative whole
      number (`psi_order_eq`).
  THE CONTROL OF [T](5)(iii): a zero of `psiLam` is a zero of `psiFn` (`psiFn_zero_of_psiLam`), and a zero of `psiFn` that is not a zero
      of `psiLam` is `0` or a negative whole number, and nowhere else (`psi_zero_not_psiLam`); so the count made through `psiFn` bounds the
      configuration's count from above and does not stand in its place.
  (ii) THE LOWER BOUND AT THE CENTRE: on the line `Re c = E` of an edge, `1 − absTail psiA E ≤ |psiFn(c)|` (`psiFn_lower`), with no factor
      `E − 1`, no factor `1 − c` having been put in.
  (iii) THE COUNT OF THE HALF `Re ρ ≥ 1/2` (`psiHalf_count`), by Jensen's bound (`Zeta23.ZerosBound`) on discs about centres on the line
      of the edge, from the growth of Growth.lean (`psiFn_growth`, exponent `2n + 2`) and (ii), each multiplicity at most the order of
      `psiFn` by (i).
  (iv) THE STATEMENT (`psiCount_holds`), by the halving over a configuration (`fam_N_le_two_mul_half`, FamCount.lean :51) as it stands:
      at every edge `3/2 + n` of `psiA` there is `A₀` with `famHCount (psiConfig hE) A₀`; and beside it, in one statement, an edge, its
      proof and an `A₀` (`psi_exists_count`).
  THE CONTROL OF [T](5)(ii): the count is stated at `psiConfig` of Config.lean, whose membership is `psiLam s = 0` (`psiConfig_mem_iff`).
No theorem here takes a hypothesis that is a statement about the function: no Euler product, no multiplicativity, no value or
nonvanishing at `0` or at `1`, nothing on the real axis. The hypotheses bound are the variables, an edge (`SignedEdge`, Edge.lean :45) and
membership of the configuration's carrier.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function: the count bounds how many zeros a window holds and says
nothing of where they lie; and nothing here proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Config
import SIDEExplicitFormula.Schema.Field23.Psi.Growth
import SIDEExplicitFormula.Schema.ZQ.FamCount

open Complex Set Filter Topology Metric

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily Zeta23

/-! ## (i) The orders set beside each other -/

/-- The factor between the two functions: `B^s · Γ(s)⁻¹`, entire. -/
def psiGam (s : ℂ) : ℂ := famBase ZQFamily.control ^ s * (Complex.Gamma s)⁻¹

theorem psiGam_differentiable : Differentiable ℂ psiGam := fun s => by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => famBase ZQFamily.control ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (famBase_ne ZQFamily.control))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) s := Complex.differentiable_one_div_Gamma s
  show DifferentiableAt ℂ (fun s : ℂ => famBase ZQFamily.control ^ s * (Complex.Gamma s)⁻¹) s
  exact h1.mul h2

/-- **(i)** `psiFn = psiGam · psiLam` as functions. -/
theorem psiFn_eq_mul : psiFn = psiGam * psiLam := by
  funext s
  show psiFn s = psiGam s * psiLam s
  unfold psiFn psiGam
  ring

/-- The order of `psiFn` is finite at every point: it is not the zero function, being nonzero at the edge's point. -/
theorem psiFn_order_ne_top {E : ℝ} (hE : SignedEdge psiA E) (ρ : ℂ) : analyticOrderAt psiFn ρ ≠ ⊤ := by
  intro ht
  have han : AnalyticOnNhd ℂ psiFn Set.univ := fun z _ => psiFn_differentiable.analyticAt z
  have e := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ ρ)
    (analyticOrderAt_eq_top.mp ht)
  have h2 : psiFn (E : ℂ) = 0 := e (Set.mem_univ _)
  exact psiFn_ne_zero_of_edge_le hE (by simp) h2

/-- **(i) THE ORDERS**: at every complex `ρ` the order of vanishing of `psiLam` is at most that of `psiFn`. -/
theorem psi_order_le (ρ : ℂ) : analyticOrderAt psiLam ρ ≤ analyticOrderAt psiFn ρ := by
  rw [psiFn_eq_mul, analyticOrderAt_mul (psiGam_differentiable.analyticAt ρ) (psiLam_analyticAt ρ)]
  first
    | exact le_add_self
    | exact le_add_left le_rfl
    | simp

/-- **(i) THE ORDERS**: the two are equal where `ρ` is not `0` and not a negative whole number. -/
theorem psi_order_eq {ρ : ℂ} (hρ : ∀ m : ℕ, ρ ≠ -m) : analyticOrderAt psiLam ρ = analyticOrderAt psiFn ρ := by
  have hne : psiGam ρ ≠ 0 := by
    unfold psiGam
    exact mul_ne_zero (psi_cpow_ne_zero ρ) (inv_ne_zero (Complex.Gamma_ne_zero hρ))
  rw [psiFn_eq_mul, analyticOrderAt_mul (psiGam_differentiable.analyticAt ρ) (psiLam_analyticAt ρ),
    (psiGam_differentiable.analyticAt ρ).analyticOrderAt_eq_zero.mpr hne, zero_add]

/-- **(i)** The same in whole numbers at an edge, both orders being finite there. -/
theorem psi_orderNat_le {E : ℝ} (hE : SignedEdge psiA E) (ρ : ℂ) :
    analyticOrderNatAt psiLam ρ ≤ analyticOrderNatAt psiFn ρ := by
  have e1 := psiLam_order_cast hE ρ
  have e2 : ((analyticOrderNatAt psiFn ρ : ℕ) : ENat) = analyticOrderAt psiFn ρ :=
    Nat.cast_analyticOrderNatAt (psiFn_order_ne_top hE ρ)
  have h := psi_order_le ρ
  rw [← e1, ← e2] at h
  exact_mod_cast h

/-- **THE CONTROL OF [T](5)(iii)**: a zero of `psiLam` is a zero of `psiFn`. -/
theorem psiFn_zero_of_psiLam {ρ : ℂ} (h : psiLam ρ = 0) : psiFn ρ = 0 := by
  unfold psiFn
  rw [h, mul_zero, mul_zero]

/-- **THE CONTROL OF [T](5)(iii)**: a zero of `psiFn` that is not a zero of `psiLam` is `0` or a negative whole number. -/
theorem psi_zero_not_psiLam {ρ : ℂ} (h : psiFn ρ = 0) (h' : psiLam ρ ≠ 0) : ∃ m : ℕ, ρ = -m := by
  by_contra hc
  push_neg at hc
  unfold psiFn at h
  exact mul_ne_zero (psi_cpow_ne_zero ρ) (mul_ne_zero (inv_ne_zero (Complex.Gamma_ne_zero hc)) h') h

/-! ## The rescaled function -/

/-- The rescaled function `g(z) := psiFn(c₀ + κ z) · u`. -/
def psiG (c₀ κ u z : ℂ) : ℂ := psiFn (c₀ + κ * z) * u

theorem psiComp_affine (c₀ κ z : ℂ) : AnalyticAt ℂ (fun z : ℂ => psiFn (c₀ + κ * z)) z := by
  have hL : AnalyticAt ℂ psiFn (c₀ + κ * z) := psiFn_differentiable.analyticAt _
  have haff : AnalyticAt ℂ (fun z : ℂ => c₀ + κ * z) z := by fun_prop
  exact hL.comp_of_eq haff rfl

theorem psiG_analyticAt (c₀ κ u z : ℂ) : AnalyticAt ℂ (psiG c₀ κ u) z :=
  (psiComp_affine c₀ κ z).mul analyticAt_const

/-- Order transport: the order of `g` at `w` is the order of `psiFn` at `c₀ + κ w`. -/
theorem analyticOrderNatAt_psiG {c₀ κ u w : ℂ} (hκ : κ ≠ 0) (hu : u ≠ 0) :
    analyticOrderNatAt (psiG c₀ κ u) w = analyticOrderNatAt psiFn (c₀ + κ * w) := by
  unfold analyticOrderNatAt psiG
  congr 1
  have haff : AnalyticAt ℂ (fun z : ℂ => c₀ + κ * z) w := by fun_prop
  have hcomp : AnalyticAt ℂ (fun z => psiFn (c₀ + κ * z)) w := psiComp_affine c₀ κ w
  have hmul : (fun z ↦ psiFn (c₀ + κ * z) * u) = (fun z => psiFn (c₀ + κ * z)) * fun _ => u := rfl
  rw [hmul, analyticOrderAt_mul hcomp analyticAt_const]
  have hconst : analyticOrderAt (fun _ : ℂ => u) w = 0 :=
    (analyticAt_const).analyticOrderAt_eq_zero.mpr hu
  rw [hconst, add_zero]
  have hderiv : deriv (fun z : ℂ => c₀ + κ * z) w ≠ 0 := by
    rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'']; simpa using hκ
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := psiFn) haff hderiv
  simpa [Function.comp_def] using this

/-! ## (ii) The centre, and finitely many zeros in a compact set -/

/-- **(ii) THE LOWER BOUND AT THE CENTRE**: `1 − absTail psiA E ≤ |psiFn c|` on the line `Re c = E` of an edge. -/
theorem psiFn_lower {E : ℝ} (hE : SignedEdge psiA E) {c : ℂ} (hc : c.re = E) : 1 - absTail psiA E ≤ ‖psiFn c‖ :=
  (psiFn_norm_bounds hE c hc.ge).1

/-- The zeros of `psiFn` in a compact set are finitely many: an accumulation point would make it vanish at the edge's point. -/
theorem psiFn_zero_finite {E : ℝ} (hE : SignedEdge psiA E) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {ρ : ℂ | psiFn ρ = 0}).Finite := by
  by_contra hinf
  obtain ⟨x, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK Set.inter_subset_left
  have hfreq : ∃ᶠ z in nhdsWithin x {x}ᶜ, psiFn z = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono (fun z hz => hz.2)
  have han : AnalyticOnNhd ℂ psiFn Set.univ := fun z _ => psiFn_differentiable.analyticAt z
  have h0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ x) hfreq
  have h1 : psiFn (E : ℂ) = 0 := h0 (Set.mem_univ _)
  exact psiFn_ne_zero_of_edge_le hE (by simp) h1

/-! ## (iii) The disc -/

set_option maxHeartbeats 1600000 in
/-- **(iii) THE DISC** at an edge `3/2 + n`: the `Re ρ ≥ 1/2` half-window count of `psiConfig` is `≪ log(|t| + 3)` at every `t`. -/
theorem psiHalf_count (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) :
    ∃ A₁ : ℝ, ∀ t : ℝ, famHalf (psiConfig hE) t ≤ A₁ * Real.log (|t| + 3) := by
  obtain ⟨M, hM0, hgrowth⟩ := psiFn_growth n hE
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set E : ℝ := 3 / 2 + (n : ℝ) with hEdef
  set m : ℝ := 1 + (n : ℝ) with hm
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hmE : m = E - 1 / 2 := by linarith
  set δ : ℝ := 1 - absTail psiA E with hδdef
  have hδ : 0 < δ := (psiFn_norm_bounds hE (E : ℂ) (by simp)).2.2
  set L : ℝ := 7 * m with hL
  have hL1 : 1 ≤ L := by linarith
  set K' : ℝ := (M + 1) * δ⁻¹ with hK'
  have hK'pos : 0 < K' := mul_pos (by linarith) (inv_pos.mpr hδ)
  set r : ℝ := 87 / 100 with hr
  set R : ℝ := 95 / 100 with hR
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by norm_num [hr, hR])
  set N : ℕ := 2 * n + 2 with hNdef
  refine ⟨1 / Real.log (R / r) * (|Real.log K'| + (N : ℝ) * (Real.log L + 1)), fun t => ?_⟩
  set c₀ : ℂ := ((E : ℝ) : ℂ) + ((t + 1 / 2 : ℝ) : ℂ) * I with hc₀
  have hc₀re : c₀.re = E := famCentre_re E t
  have hc₀im : c₀.im = t + 1 / 2 := famCentre_im E t
  have hκpos : (0 : ℝ) < 13 / 10 * m := by linarith
  set κ : ℂ := ((13 / 10 * m : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := Complex.ofReal_ne_zero.mpr hκpos.ne'
  have hnormκ : ‖κ‖ = 13 / 10 * m := by
    rw [hκ, Complex.norm_real, Real.norm_of_nonneg hκpos.le]
  have hlow : δ ≤ ‖psiFn c₀‖ := psiFn_lower hE hc₀re
  have hne : psiFn c₀ ≠ 0 := fun h => by
    rw [h, norm_zero] at hlow
    linarith
  set u : ℂ := (psiFn c₀)⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hne
  have hnu : ‖u‖ ≤ δ⁻¹ := by
    rw [hu, norm_inv]
    exact inv_anti₀ hδ hlow
  set g : ℂ → ℂ := psiG c₀ κ u with hg
  have hfAnalytic : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) :=
    fun z _ => psiG_analyticAt c₀ κ u z
  have hg0 : g 0 = 1 := by
    show psiFn (c₀ + κ * 0) * u = 1
    rw [mul_zero, add_zero]
    exact mul_inv_cancel₀ hne
  have hfin : (SetOfZeros 1 g).Finite := by
    have hK := psiFn_zero_finite hE (isCompact_closedBall c₀ (13 / 10 * m))
    refine (hK.image fun ρ => (ρ - c₀) / κ).subset ?_
    rintro z ⟨hz, hgz⟩
    have hgz' : psiFn (c₀ + κ * z) * u = 0 := hgz
    refine ⟨c₀ + κ * z, ⟨?_, (mul_eq_zero.mp hgz').resolve_right hu0⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]
      have := mul_le_mul_of_nonneg_left hz hκpos.le
      linarith
    · show (c₀ + κ * z - c₀) / κ = z
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hκ0]
  set B : ℝ := K' * (|t| + L) ^ N with hB
  have htL : 0 < |t| + L := by linarith [abs_nonneg t]
  have hTN : 0 ≤ (|t| + L) ^ N := pow_nonneg htL.le N
  have hfz : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B := by
    intro z hz
    set s : ℂ := c₀ + κ * z with hs
    have hzr := (Complex.abs_re_le_norm z).trans hz
    have hzi := (Complex.abs_im_le_norm z).trans hz
    rw [hR] at hzr hzi
    obtain ⟨hz1, hz2⟩ := abs_le.mp hzr
    obtain ⟨hz3, hz4⟩ := abs_le.mp hzi
    have a1 : m * (-(95 / 100)) ≤ m * z.re := mul_le_mul_of_nonneg_left hz1 hm0
    have a2 : m * z.re ≤ m * (95 / 100) := mul_le_mul_of_nonneg_left hz2 hm0
    have a3 : m * (-(95 / 100)) ≤ m * z.im := mul_le_mul_of_nonneg_left hz3 hm0
    have a4 : m * z.im ≤ m * (95 / 100) := mul_le_mul_of_nonneg_left hz4 hm0
    have hsre : s.re = E + 13 / 10 * m * z.re := by
      rw [hs, Complex.add_re, hc₀re, hκ, famKappa_re]
    have hsim : s.im = t + 1 / 2 + 13 / 10 * m * z.im := by
      rw [hs, Complex.add_im, hc₀im, hκ, famKappa_im]
    have hsh : famShift n = 2 * (n : ℝ) + 2 := rfl
    have hsr : -1 / 2 - (n : ℝ) ≤ s.re := by
      rw [hsre]
      linarith
    have hNs : ‖s + (famShift n : ℂ)‖ ≤ |t| + L := by
      have h2 := Complex.norm_le_abs_re_add_abs_im (s + (famShift n : ℂ))
      rw [famShift_re, famShift_im] at h2
      have h3 : |s.re + famShift n| ≤ 5 * m := by
        rw [hsre, hsh]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h4 : |s.im| ≤ |t| + 2 * m := by
        rw [hsim]
        exact abs_le.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      linarith
    have hinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
    calc ‖g z‖ = ‖psiFn s‖ * ‖u‖ := norm_mul _ _
      _ ≤ (M * (|t| + L) ^ N) * δ⁻¹ :=
          mul_le_mul ((hgrowth s hsr).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNs N) hM0)) hnu (norm_nonneg _)
            (mul_nonneg hM0 hTN)
      _ = (M * δ⁻¹) * (|t| + L) ^ N := by ring
      _ ≤ K' * (|t| + L) ^ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hinv) hTN
  have hZ := ZerosBound (B := B) (r := r) (R := R) (by norm_num [hr]) (by norm_num [hr])
    (by norm_num [hr, hR]) (by norm_num [hR]) hfAnalytic hg0 hfin hfz
  set W : Set ℂ := famWindow (psiConfig hE) t (t + 1) ∩ {ρ | 1 / 2 ≤ ρ.re} with hW
  have hWw : (famWindow (psiConfig hE) t (t + 1)).Finite := (psiConfig hE).finite_window t (t + 1)
  have hWfin : W.Finite := hWw.subset inter_subset_left
  set φ : ℂ → ℂ := fun ρ => (ρ - c₀) / κ with hφ
  have hφinv : ∀ ρ, c₀ + κ * φ ρ = ρ := by
    intro ρ
    have h : κ * ((ρ - c₀) / κ) = ρ - c₀ := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hκ0]
    show c₀ + κ * ((ρ - c₀) / κ) = ρ
    rw [h]
    ring
  have hφinj : Function.Injective φ := by
    intro a b h
    calc a = c₀ + κ * φ a := (hφinv a).symm
      _ = c₀ + κ * φ b := by rw [h]
      _ = b := hφinv b
  have hmemS : ∀ ρ ∈ W, φ ρ ∈ (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset := by
    rintro ρ ⟨⟨hρZ, hρt, hρt1⟩, hρre⟩
    simp only [Set.Finite.mem_toFinset]
    have hρ0 : psiLam ρ = 0 := (psiConfig_mem_iff hE ρ).mp hρZ
    have hzero : psiFn ρ = 0 := psiFn_zero_of_psiLam hρ0
    refine ⟨?_, ?_⟩
    · simp only [hφ, norm_div, hnormκ]
      rw [div_le_iff₀ hκpos, hr]
      have hre : (ρ - c₀).re = ρ.re - E := by rw [Complex.sub_re, hc₀re]
      have him : (ρ - c₀).im = ρ.im - (t + 1 / 2) := by rw [Complex.sub_im, hc₀im]
      have hsq : ‖ρ - c₀‖ ^ 2 ≤ (87 / 100 * (13 / 10 * m)) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have hb' : ρ.re < E := (psi_zero_strip hE hρ0).2
        have hc : 1 / 2 ≤ ρ.re := hρre
        have b1 : (ρ.re - E) * (ρ.re - E) ≤ (E - 1 / 2) * (E - 1 / 2) := by
          linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ρ.re - 1 / 2) (by linarith : (0 : ℝ) ≤ 2 * E - 1 / 2 - ρ.re)]
        have b2 : (ρ.im - (t + 1 / 2)) * (ρ.im - (t + 1 / 2)) ≤ 1 / 4 := by
          linarith [mul_nonneg (sub_nonneg.mpr hρt.le) (sub_nonneg.mpr hρt1)]
        have hE1 : 1 ≤ E - 1 / 2 := by linarith
        have b3 : (E - 1 / 2) * (E - 1 / 2) + 1 / 4 ≤ (87 / 100 * (13 / 10 * m)) ^ 2 := by
          rw [hmE]
          linarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hE1]
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp hsq
    · show g (φ ρ) = 0
      simp only [hg, psiG, hφinv]
      rw [hzero, zero_mul]
  have hmult : ∀ ρ ∈ W, ((psiConfig hE).mult ρ : ℝ) ≤ (analyticOrderNatAt g (φ ρ) : ℝ) := by
    intro ρ _
    rw [hg, analyticOrderNatAt_psiG hκ0 hu0, hφinv]
    exact Nat.cast_le.mpr (psi_orderNat_le hE ρ)
  have hsum : famHalf (psiConfig hE) t ≤ ((∑ ρ' ∈ (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset,
      analyticOrderNatAt g ρ' : ℕ) : ℝ) := by
    unfold famHalf
    rw [← hW, finsum_mem_eq_finite_toFinset_sum _ hWfin]
    calc ∑ ρ ∈ hWfin.toFinset, ((psiConfig hE).mult ρ : ℝ)
        ≤ ∑ ρ ∈ hWfin.toFinset, (analyticOrderNatAt g (φ ρ) : ℝ) :=
          Finset.sum_le_sum (fun ρ hρ => hmult ρ (hWfin.mem_toFinset.mp hρ))
      _ = ∑ w ∈ hWfin.toFinset.image φ, (analyticOrderNatAt g w : ℝ) :=
          (Finset.sum_image (f := fun w => (analyticOrderNatAt g w : ℝ)) (fun a _ b _ h => hφinj h)).symm
      _ ≤ _ := by
          push_cast
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
            exact hmemS ρ (hWfin.mem_toFinset.mp hρ)
          · intros
            positivity
  have hlog3 : 1 ≤ Real.log (|t| + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith [abs_nonneg t]
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogLt : Real.log (|t| + L) ≤ (Real.log L + 1) * Real.log (|t| + 3) := by
    have h1 : |t| + L ≤ L * (|t| + 3) := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L - 1) (abs_nonneg t)]
    have h2 : Real.log (|t| + L) ≤ Real.log L + Real.log (|t| + 3) := by
      rw [← Real.log_mul (by linarith : (0 : ℝ) < L).ne' (by positivity)]
      exact Real.log_le_log htL h1
    have h3 : Real.log L ≤ Real.log L * Real.log (|t| + 3) := le_mul_of_one_le_right hlogL0 hlog3
    calc Real.log (|t| + L) ≤ Real.log L + Real.log (|t| + 3) := h2
      _ ≤ Real.log L * Real.log (|t| + 3) + Real.log (|t| + 3) := by linarith
      _ = (Real.log L + 1) * Real.log (|t| + 3) := by ring
  have hlogB : Real.log B ≤ (|Real.log K'| + (N : ℝ) * (Real.log L + 1)) * Real.log (|t| + 3) := by
    rw [hB, Real.log_mul hK'pos.ne' (pow_pos htL N).ne', Real.log_pow]
    have h1' := le_abs_self (Real.log K')
    have h2 : |Real.log K'| ≤ |Real.log K'| * Real.log (|t| + 3) := le_mul_of_one_le_right (abs_nonneg _) hlog3
    have h3 : (N : ℝ) * Real.log (|t| + L) ≤ (N : ℝ) * ((Real.log L + 1) * Real.log (|t| + 3)) :=
      mul_le_mul_of_nonneg_left hlogLt (Nat.cast_nonneg N)
    calc Real.log K' + (N : ℝ) * Real.log (|t| + L)
        ≤ |Real.log K'| * Real.log (|t| + 3) + (N : ℝ) * ((Real.log L + 1) * Real.log (|t| + 3)) := by linarith
      _ = (|Real.log K'| + (N : ℝ) * (Real.log L + 1)) * Real.log (|t| + 3) := by ring
  calc famHalf (psiConfig hE) t ≤ _ := hsum
    _ ≤ 1 / Real.log (R / r) * Real.log B := by exact_mod_cast hZ
    _ ≤ 1 / Real.log (R / r) * ((|Real.log K'| + (N : ℝ) * (Real.log L + 1)) * Real.log (|t| + 3)) :=
        mul_le_mul_of_nonneg_left hlogB (one_div_nonneg.mpr hlogRr.le)
    _ = _ := by ring

/-! ## (iv) The count, and beside it the form the last act of the build will call -/

/-- **[T](2) THE COUNT** at an edge `3/2 + n`: `famHCount (psiConfig hE) A₀`, the zeros of `psiLam`, every one, none excluded, with
height between `t` and `t + 1`, counted with their orders, at most `A₀ log(|t| + 3)` at every real `t`, `A₀ ≥ 1`. -/
theorem psiCount_holds (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n)) : ∃ A₀ : ℝ, famHCount (psiConfig hE) A₀ := by
  obtain ⟨A₁, hA₁⟩ := psiHalf_count n hE
  refine ⟨max 1 (2 * A₁), le_max_left _ _, fun t => ?_⟩
  have hlog3 : 1 ≤ Real.log (|t| + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith [abs_nonneg t]
  have hhalf : (famN (psiConfig hE) t (t + 1) : ℝ) ≤ 2 * famHalf (psiConfig hE) t :=
    fam_N_le_two_mul_half (psiConfig hE) t (t + 1)
  calc (famN (psiConfig hE) t (t + 1) : ℝ) ≤ 2 * famHalf (psiConfig hE) t := hhalf
    _ ≤ 2 * (A₁ * Real.log (|t| + 3)) := mul_le_mul_of_nonneg_left (hA₁ t) (by norm_num)
    _ = 2 * A₁ * Real.log (|t| + 3) := by ring
    _ ≤ max 1 (2 * A₁) * Real.log (|t| + 3) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- **[T](2), BESIDE IT, IN ONE STATEMENT**: there are an edge `E`, an `hE : SignedEdge psiA E` and an `A₀` with
`famHCount (psiConfig hE) A₀`. -/
theorem psi_exists_count : ∃ E : ℝ, ∃ hE : SignedEdge psiA E, ∃ A₀ : ℝ, famHCount (psiConfig hE) A₀ := by
  obtain ⟨n, hE⟩ := psi_exists_edge_nat
  obtain ⟨A₀, hA⟩ := psiCount_holds n hE
  exact ⟨_, hE, A₀, hA⟩

end Field23
end Schema
end SIDEExplicitFormula
