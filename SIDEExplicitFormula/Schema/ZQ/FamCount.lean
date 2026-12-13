/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamCount.lean
THIS PROGRAMME'S WORK (act b799, ruling (R409)(4)(b), the plan's group 8 of the build T1-c of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE COUNT IN A WINDOW OF HEIGHT ONE, FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, following Count.lean (the control, `c = 6`) with the edge
`E = 3/2 + n` a parameter and the exponent `2n + 3` in the place of the cube. [T](3): for the configuration of FamZeros.lean at such an
edge, `famN Z t (t + 1) ≤ A₀ log(|t| + 3)` with `A₀ ≥ 1` (`famCount_holds`, the kernel's `famHCount`). The route is Count.lean's: the
zeros with `Re ρ < 1/2` are halved onto those with `Re ρ ≥ 1/2` by the reflection (`fam_N_le_two_mul_half`, over `FamConfig`); those are
counted by Jensen's bound (`ZerosBound`) for `g(z) = famA(c₀ + κ z)/famA(c₀)` with the centre `c₀ = E + (t + 1/2) i` on the edge, the
scale `κ = (13/10)(1 + n)` and the radii `87/100` and `95/100`: the half window lies within `0.87 κ` of the centre since
`(1 + n)² + 1/4 ≤ (1.131 (1 + n))²`; the outer disc keeps `Re s ≥ 0.265 − 0.235 n ≥ −1/2 − n`, where the growth bound `famA_growth` of
FamGrowth.lean holds, `|famA(s)| ≤ M |s + 2n + 2|^{2n+3}` with `|s + 2n + 2| ≤ |t| + 7(1 + n)` there; and at the centre
`|famA(c₀)| = |1 − c₀| |Z(c₀)| ≥ (E − 1)(r(1) − tail(E)) > 0` by the half-plane bound of FamBound.lean. The negative whole numbers, zeros of
`famA` that the outer disc can hold, are counted by Jensen's bound with the rest and leave it a bound from above. [T](4), THE ACT'S ONE
TARGET STATEMENT, `exists_famCount`: for every form with `a = b = 1` a function and a configuration with the continuation, the zeros and
the count. The definitions of Family.lean are used as they stand. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
SINCE ACT b808 ((R418)(4)(b), [T](3), [T](7)(v)): the lower bound at the centre reads `(E − 1)(r(m) − tail(E))/m^E` with `m = famLead Q`
the leading value (FamLead.lean) in the place of 1, the factor `m^{−E}` a constant; the bundle is the eight fields, so the count holds at
every form.
-/
import SIDEExplicitFormula.Schema.ZQ.FamZeros
import Zeta23.FromPNTPlus.StrongPNTPrefix
import Zeta23.RvM.Halving

open Complex Set Filter Topology Metric

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

open Zeta23

/-! ### The halving over `FamConfig` ([T](6)(viii)) -/

/-- Monotonicity of `Σ m_ρ` over finite subsets of a window (Count.lean :30's proof over the family's class). -/
theorem fam_finsum_mult_mono (Z : FamConfig) (T₁ T₂ : ℝ) {s t : Set ℂ} (hst : s ⊆ t)
    (ht : t ⊆ famWindow Z T₁ T₂) : ∑ᶠ ρ ∈ s, Z.mult ρ ≤ ∑ᶠ ρ ∈ t, Z.mult ρ := by
  have hW : (famWindow Z T₁ T₂).Finite := Z.finite_window T₁ T₂
  have htf : t.Finite := hW.subset ht
  have hsf : s.Finite := htf.subset hst
  rw [finsum_mem_eq_finite_toFinset_sum _ hsf, finsum_mem_eq_finite_toFinset_sum _ htf]
  apply Finset.sum_le_sum_of_subset
  exact Set.Finite.toFinset_subset_toFinset.mpr hst

/-- **Reflection halving** (Count.lean :40's proof over the family's class; the line `Re ρ = 1/2` is the same line at every edge). -/
theorem fam_N_le_two_mul_half (Z : FamConfig) (T₁ T₂ : ℝ) :
    (famN Z T₁ T₂ : ℝ) ≤ 2 * ∑ᶠ ρ ∈ famWindow Z T₁ T₂ ∩ {ρ | 1 / 2 ≤ ρ.re}, (Z.mult ρ : ℝ) := by
  have hW : (famWindow Z T₁ T₂).Finite := Z.finite_window T₁ T₂
  set A := famWindow Z T₁ T₂ ∩ {ρ | ρ.re < 1 / 2} with hAdef
  set B := famWindow Z T₁ T₂ ∩ {ρ | 1 / 2 ≤ ρ.re} with hBdef
  have hA : A.Finite := hW.subset inter_subset_left
  have hB : B.Finite := hW.subset inter_subset_left
  have hWAB : famWindow Z T₁ T₂ = A ∪ B := by
    ext ρ
    simp only [hAdef, hBdef, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      rcases lt_or_ge ρ.re (1 / 2) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ρ ⟨_, h1⟩ ⟨_, h2⟩
    simp only [mem_setOf_eq] at h1 h2
    linarith
  have hN : famN Z T₁ T₂ = ∑ᶠ ρ ∈ A, Z.mult ρ + ∑ᶠ ρ ∈ B, Z.mult ρ := by
    unfold famN
    rw [hWAB, finsum_mem_union hdisj hA hB]
  have himage : reflect '' A ⊆ B := by
    rintro _ ⟨ρ, ⟨hρW, hlt⟩, rfl⟩
    refine ⟨⟨Z.reflect_mem ρ hρW.1, by simpa [reflect_im] using hρW.2⟩, ?_⟩
    simp only [mem_setOf_eq, reflect_re] at hlt ⊢
    linarith
  have hAB : ∑ᶠ ρ ∈ A, Z.mult ρ ≤ ∑ᶠ ρ ∈ B, Z.mult ρ := by
    calc ∑ᶠ ρ ∈ A, Z.mult ρ = ∑ᶠ ρ ∈ A, Z.mult (reflect ρ) :=
          finsum_mem_congr rfl (fun ρ hρ => (Z.mult_reflect ρ hρ.1.1).symm)
      _ = ∑ᶠ σ ∈ reflect '' A, Z.mult σ := (finsum_mem_image reflect_injective.injOn).symm
      _ ≤ ∑ᶠ σ ∈ B, Z.mult σ := fam_finsum_mult_mono Z T₁ T₂ himage inter_subset_left
  have hcast : (∑ᶠ ρ ∈ B, (Z.mult ρ : ℝ)) = ((∑ᶠ ρ ∈ B, Z.mult ρ : ℕ) : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hB,
      Nat.cast_sum]
  rw [hcast, hN]
  have hAB' : ((∑ᶠ ρ ∈ A, Z.mult ρ : ℕ) : ℝ) ≤ ((∑ᶠ ρ ∈ B, Z.mult ρ : ℕ) : ℝ) := by
    exact_mod_cast hAB
  push_cast
  linarith

/-! ### Orders ([T](6)(ix)) -/

/-- Off `1`, `famA` and the family's function have one order (Count.lean :86 with `famA_eq` of FamGrowth.lean :52). -/
theorem famA_order_eq {Q : BinForm} (hShape : FamShape Q) {ρ : ℂ} (h1 : ρ ≠ 1) :
    analyticOrderAt (famA Q hShape) ρ = analyticOrderAt (famZqFn Q hShape) ρ := by
  have hA : AnalyticAt ℂ (fun s : ℂ => 1 - s) ρ := by fun_prop
  have hZ := famZq_analyticAt hShape h1
  have hev : famA Q hShape =ᶠ[𝓝 ρ] (fun s : ℂ => 1 - s) * famZqFn Q hShape := by
    filter_upwards [isOpen_ne.mem_nhds h1] with s hs
    exact famA_eq hShape hs
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hA hZ]
  have h0 : analyticOrderAt (fun s : ℂ => 1 - s) ρ = 0 :=
    hA.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h1.symm)
  rw [h0, zero_add]

theorem famA_orderNat_eq {Q : BinForm} (hShape : FamShape Q) {ρ : ℂ} (h1 : ρ ≠ 1) :
    analyticOrderNatAt (famA Q hShape) ρ = analyticOrderNatAt (famZqFn Q hShape) ρ := by
  unfold analyticOrderNatAt
  rw [famA_order_eq hShape h1]

/-- The rescaled function `g(z) := famA(c₀ + κ z) · u`. -/
def famG (Q : BinForm) (hShape : FamShape Q) (c₀ κ u z : ℂ) : ℂ := famA Q hShape (c₀ + κ * z) * u

theorem famComp_affine {Q : BinForm} (hShape : FamShape Q) (c₀ κ z : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => famA Q hShape (c₀ + κ * z)) z := by
  have hL : AnalyticAt ℂ (famA Q hShape) (c₀ + κ * z) := (famA_differentiable hShape).analyticAt _
  have haff : AnalyticAt ℂ (fun z : ℂ => c₀ + κ * z) z := by fun_prop
  exact hL.comp_of_eq haff rfl

theorem famG_analyticAt {Q : BinForm} (hShape : FamShape Q) (c₀ κ u z : ℂ) :
    AnalyticAt ℂ (famG Q hShape c₀ κ u) z :=
  (famComp_affine hShape c₀ κ z).mul analyticAt_const

/-- Order transport: the order of `g` at `w` is the order of `famA` at `c₀ + κ w`. -/
theorem analyticOrderNatAt_famG {Q : BinForm} (hShape : FamShape Q) {c₀ κ u w : ℂ} (hκ : κ ≠ 0) (hu : u ≠ 0) :
    analyticOrderNatAt (famG Q hShape c₀ κ u) w = analyticOrderNatAt (famA Q hShape) (c₀ + κ * w) := by
  unfold analyticOrderNatAt famG
  congr 1
  have haff : AnalyticAt ℂ (fun z : ℂ => c₀ + κ * z) w := by fun_prop
  have hcomp : AnalyticAt ℂ (fun z => famA Q hShape (c₀ + κ * z)) w := famComp_affine hShape c₀ κ w
  have hmul : (fun z ↦ famA Q hShape (c₀ + κ * z) * u) = (fun z => famA Q hShape (c₀ + κ * z)) * fun _ => u := rfl
  rw [hmul, analyticOrderAt_mul hcomp analyticAt_const]
  have hconst : analyticOrderAt (fun _ : ℂ => u) w = 0 :=
    (analyticAt_const).analyticOrderAt_eq_zero.mpr hu
  rw [hconst, add_zero]
  have hderiv : deriv (fun z : ℂ => c₀ + κ * z) w ≠ 0 := by
    rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'']; simpa using hκ
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := famA Q hShape) haff hderiv
  simpa [Function.comp_def] using this

/-! ### The disc ([T](6)(v) to (vii)) -/

theorem famCentre_re (E t : ℝ) : (((E : ℝ) : ℂ) + ((t + 1 / 2 : ℝ) : ℂ) * I).re = E := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

theorem famCentre_im (E t : ℝ) : (((E : ℝ) : ℂ) + ((t + 1 / 2 : ℝ) : ℂ) * I).im = t + 1 / 2 := by
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

theorem famKappa_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem famKappa_im (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **The lower bound at the centre** ([T](6)(vi)): `|famA c| ≥ (E − 1)(r(m) − tail(E))/m^E` on the line `Re c = E` of an edge, `m` the
leading value. -/
theorem famA_lower {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) {c : ℂ} (hc : c.re = E) :
    (E - 1) * (((famR Q (famLead Q) : ℝ) - famTail Q E) / (famLead Q : ℝ) ^ E) ≤ ‖famA Q hShape c‖ := by
  have hc1 : c ≠ 1 := fun h => by
    rw [h, Complex.one_re] at hc
    linarith [hE.1]
  have hZ0 := (famZqFn_halfPlane hShape hE c hc.ge).2.2.1
  have hT0 := (famZqFn_halfPlane hShape hE c hc.ge).2.1
  rw [hc] at hZ0
  have hp : (0 : ℝ) < (famLead Q : ℝ) ^ E := Real.rpow_pos_of_pos (famLead_pos_real Q) E
  have hZ : ((famR Q (famLead Q) : ℝ) - famTail Q E) / (famLead Q : ℝ) ^ E ≤ ‖famZqFn Q hShape c‖ := by
    rw [div_le_iff₀ hp, mul_comm]
    exact hZ0
  have hT : 0 < ((famR Q (famLead Q) : ℝ) - famTail Q E) / (famLead Q : ℝ) ^ E := div_pos hT0 hp
  have hrez : (1 - c).re = 1 - E := by rw [Complex.sub_re, Complex.one_re, hc]
  have h5 : E - 1 ≤ ‖1 - c‖ := by
    have h := Complex.abs_re_le_norm (1 - c)
    rw [hrez, abs_of_neg (by linarith [hE.1])] at h
    linarith
  rw [famA_eq hShape hc1, norm_mul]
  exact mul_le_mul h5 hZ hT.le (norm_nonneg _)

/-- Zeros with `Re ρ ≥ 1/2` in the window `(t, t+1]` of a configuration, with multiplicity, as a real number. -/
def famHalf (Z : FamConfig) (t : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ famWindow Z t (t + 1) ∩ {ρ | 1 / 2 ≤ ρ.re}, (Z.mult ρ : ℝ)

set_option maxHeartbeats 1600000 in
/-- **THE DISC** at an edge `3/2 + n`: the `Re ρ ≥ 1/2` half-window count is `≪ log(|t| + 3)` at every `t`. -/
theorem famHalf_count {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n)) :
    ∃ A₁ : ℝ, ∀ t : ℝ, famHalf (famZeroConfig Q hShape hE) t ≤ A₁ * Real.log (|t| + 3) := by
  obtain ⟨M, hM0, hgrowth⟩ := famA_growth hShape n hE
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set E : ℝ := 3 / 2 + (n : ℝ) with hEdef
  set m : ℝ := 1 + (n : ℝ) with hm
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hmE : m = E - 1 / 2 := by linarith
  set δ : ℝ := (E - 1) * (((famR Q (famLead Q) : ℝ) - famTail Q E) / (famLead Q : ℝ) ^ E) with hδdef
  have hδ : 0 < δ := mul_pos (by linarith) (div_pos (sub_pos.mpr hE.2) (Real.rpow_pos_of_pos (famLead_pos_real Q) E))
  set L : ℝ := 7 * m with hL
  have hL1 : 1 ≤ L := by linarith
  set K' : ℝ := (M + 1) * δ⁻¹ with hK'
  have hK'pos : 0 < K' := mul_pos (by linarith) (inv_pos.mpr hδ)
  set r : ℝ := 87 / 100 with hr
  set R : ℝ := 95 / 100 with hR
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by norm_num [hr, hR])
  set N : ℕ := 2 * n + 3 with hNdef
  refine ⟨1 / Real.log (R / r) * (|Real.log K'| + (N : ℝ) * (Real.log L + 1)), fun t => ?_⟩
  set c₀ : ℂ := ((E : ℝ) : ℂ) + ((t + 1 / 2 : ℝ) : ℂ) * I with hc₀
  have hc₀re : c₀.re = E := famCentre_re E t
  have hc₀im : c₀.im = t + 1 / 2 := famCentre_im E t
  have hκpos : (0 : ℝ) < 13 / 10 * m := by linarith
  set κ : ℂ := ((13 / 10 * m : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := Complex.ofReal_ne_zero.mpr hκpos.ne'
  have hnormκ : ‖κ‖ = 13 / 10 * m := by
    rw [hκ, Complex.norm_real, Real.norm_of_nonneg hκpos.le]
  have hlow : δ ≤ ‖famA Q hShape c₀‖ := famA_lower hShape hE hc₀re
  have hne : famA Q hShape c₀ ≠ 0 := fun h => by
    rw [h, norm_zero] at hlow
    linarith
  set u : ℂ := (famA Q hShape c₀)⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hne
  have hnu : ‖u‖ ≤ δ⁻¹ := by
    rw [hu, norm_inv]
    exact inv_anti₀ hδ hlow
  set g : ℂ → ℂ := famG Q hShape c₀ κ u with hg
  have hfAnalytic : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) :=
    fun z _ => famG_analyticAt hShape c₀ κ u z
  have hg0 : g 0 = 1 := by
    show famA Q hShape (c₀ + κ * 0) * u = 1
    rw [mul_zero, add_zero]
    exact mul_inv_cancel₀ hne
  have hfin : (SetOfZeros 1 g).Finite := by
    have hK := famA_zero_finite hShape (isCompact_closedBall c₀ (13 / 10 * m))
    refine (hK.image fun ρ => (ρ - c₀) / κ).subset ?_
    rintro z ⟨hz, hgz⟩
    have hgz' : famA Q hShape (c₀ + κ * z) * u = 0 := hgz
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
    calc ‖g z‖ = ‖famA Q hShape s‖ * ‖u‖ := norm_mul _ _
      _ ≤ (M * (|t| + L) ^ N) * δ⁻¹ :=
          mul_le_mul ((hgrowth s hsr).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNs N) hM0)) hnu (norm_nonneg _)
            (mul_nonneg hM0 hTN)
      _ = (M * δ⁻¹) * (|t| + L) ^ N := by ring
      _ ≤ K' * (|t| + L) ^ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hinv) hTN
  have hZ := ZerosBound (B := B) (r := r) (R := R) (by norm_num [hr]) (by norm_num [hr])
    (by norm_num [hr, hR]) (by norm_num [hR]) hfAnalytic hg0 hfin hfz
  set W : Set ℂ := famWindow (famZeroConfig Q hShape hE) t (t + 1) ∩ {ρ | 1 / 2 ≤ ρ.re} with hW
  have hWw : (famWindow (famZeroConfig Q hShape hE) t (t + 1)).Finite := (famZeroConfig Q hShape hE).finite_window t (t + 1)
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
    have hC := famRho_mem hShape hρZ
    have hzero : famA Q hShape ρ = 0 := by rw [famA_eq hShape hC.2.1, hC.2.2.2, mul_zero]
    refine ⟨?_, ?_⟩
    · simp only [hφ, norm_div, hnormκ]
      rw [div_le_iff₀ hκpos, hr]
      have hre : (ρ - c₀).re = ρ.re - E := by rw [Complex.sub_re, hc₀re]
      have him : (ρ - c₀).im = ρ.im - (t + 1 / 2) := by rw [Complex.sub_im, hc₀im]
      have hsq : ‖ρ - c₀‖ ^ 2 ≤ (87 / 100 * (13 / 10 * m)) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have hb' : ρ.re < E := famRho_re_lt hShape hE hρZ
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
      simp only [hg, famG, hφinv]
      rw [hzero, zero_mul]
  have hmult : ∀ ρ ∈ W, ((famZeroConfig Q hShape hE).mult ρ : ℝ) = (analyticOrderNatAt g (φ ρ) : ℝ) := by
    rintro ρ ⟨⟨hρZ, -, -⟩, -⟩
    rw [hg, analyticOrderNatAt_famG hShape hκ0 hu0, hφinv, famA_orderNat_eq hShape (famRho_mem hShape hρZ).2.1]
    rfl
  have hsum : famHalf (famZeroConfig Q hShape hE) t ≤ ((∑ ρ' ∈ (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset,
      analyticOrderNatAt g ρ' : ℕ) : ℝ) := by
    unfold famHalf
    rw [← hW, finsum_mem_eq_finite_toFinset_sum _ hWfin,
      Finset.sum_congr rfl (fun ρ hρ => hmult ρ (hWfin.mem_toFinset.mp hρ)),
      ← Finset.sum_image (f := fun w => (analyticOrderNatAt g w : ℝ))
        (fun a _ b _ h => hφinj h)]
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
  calc famHalf (famZeroConfig Q hShape hE) t ≤ _ := hsum
    _ ≤ 1 / Real.log (R / r) * Real.log B := by exact_mod_cast hZ
    _ ≤ 1 / Real.log (R / r) * ((|Real.log K'| + (N : ℝ) * (Real.log L + 1)) * Real.log (|t| + 3)) :=
        mul_le_mul_of_nonneg_left hlogB (one_div_nonneg.mpr hlogRr.le)
    _ = _ := by ring

/-! ### The count ([T](3)) and the act's one target statement ([T](4)) -/

/-- **[T](3) THE COUNT** at an edge `3/2 + n`: `famHCount` for the configuration of FamZeros.lean, `A₀ ≥ 1`, every `t`. -/
theorem famCount_holds {Q : BinForm} (hShape : FamShape Q) (n : ℕ) (hE : FamEdge Q (3 / 2 + n)) :
    ∃ A₀ : ℝ, famHCount (famZeroConfig Q hShape hE) A₀ := by
  obtain ⟨A₁, hA₁⟩ := famHalf_count hShape n hE
  refine ⟨max 1 (2 * A₁), le_max_left _ _, fun t => ?_⟩
  have hlog3 : 1 ≤ Real.log (|t| + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith [abs_nonneg t]
  have hhalf : (famN (famZeroConfig Q hShape hE) t (t + 1) : ℝ) ≤ 2 * famHalf (famZeroConfig Q hShape hE) t :=
    fam_N_le_two_mul_half (famZeroConfig Q hShape hE) t (t + 1)
  calc (famN (famZeroConfig Q hShape hE) t (t + 1) : ℝ) ≤ 2 * famHalf (famZeroConfig Q hShape hE) t := hhalf
    _ ≤ 2 * (A₁ * Real.log (|t| + 3)) := mul_le_mul_of_nonneg_left (hA₁ t) (by norm_num)
    _ = 2 * A₁ * Real.log (|t| + 3) := by ring
    _ ≤ max 1 (2 * A₁) * Real.log (|t| + 3) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- **[T](4), THE ACT'S ONE TARGET STATEMENT**: for every form `x² + xy + cy²` (`a = b = 1`) a function and a configuration with the
continuation, the zeros and the count, the part of `FamilyBody` (Family.lean) that stands before the clause on the coefficients; read at
`famZqFn Q` and the configuration of FamZeros.lean at an edge `3/2 + n` that `exists_famEdge_nat` gives. -/
theorem exists_famCount : (Q : BinForm) → (hShape : FamShape Q) →
    ∃ zq : ℂ → ℂ, ∃ Z : FamConfig, FamContinuation Q zq ∧ FamZeros zq Z ∧ ∃ A₀ : ℝ, famHCount Z A₀ := by
  intro Q hShape
  obtain ⟨n, hE⟩ := exists_famEdge_nat hShape
  exact ⟨famZqFn Q hShape, famZeroConfig Q hShape hE, famZqFn_continuation hShape, famZeros_holds Q hShape hE,
    famCount_holds hShape n hE⟩

end ZQFamily
end Schema
end SIDEExplicitFormula
