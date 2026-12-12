/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamZeros.lean
THIS PROGRAMME'S WORK (act b799, ruling (R409)(4)(a), the plan's group 7 of the build T1-c of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE ZEROS AS A CONFIGURATION IN THE FORM'S OWN STRIP, FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, following Zeros.lean (the control, `c = 6`)
with the edge a parameter. [T](1): for every edge `E` of the form (FamBound.lean `FamEdge`, `1 < E`) every zero `ρ` of `LambdaQZeros Z`
lies in `1 − E < Re ρ < E` (`famZeros_strip`): the right side by the half-plane with no zero (`famZqFn_ne_zero_of_edge_le`), the left
side by the functional equation (`famFE`), where `Γ(1 − ρ) ≠ 0` because a whole number `ρ ≥ 2` is real beyond `1` and the function has no
zero there (FamRealAxis.lean), so no bound on `Re ρ` is asked for it. [T](2): `famZeroConfig`, a `FamConfig` with that edge, carrier
`LambdaQZeros Z` and multiplicity the order of `Z` (`analyticOrderNatAt`); Schwarz reflection by the identity theorem on `ℂ ∖ {1}` from the
real series; the reflection `ρ ↦ 1 − ρ̄` with its order by the pair of FamFEPair.lean; finitely many in a window because the entire
multiple `famA` of FamGrowth.lean has finitely many zeros in a compact set, `famA 1 = −famBase ≠ 0`; and `FamZeros (famZqFn Q) _`
(`famZeros_holds`). The negative whole numbers, zeros of `Z` inside the strip when `E > 2`, are not in `LambdaQZeros` by its definition.
The definitions of Family.lean are used as they stand. Nothing here locates a zero or proves RH or GRH for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamGrowth
import SIDEExplicitFormula.Schema.ZQ.Zeros

open scoped ComplexConjugate

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-! ### Analyticity off the pole and Schwarz reflection -/

theorem famZq_differentiableAt {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ (famZqFn Q ha hb) z :=
  (famZqFn_holomorphic ha hb z hz).differentiableAt (isOpen_ne.mem_nhds hz)

theorem famZq_analyticOnNhd {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) :
    AnalyticOnNhd ℂ (famZqFn Q ha hb) ({(1 : ℂ)}ᶜ) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
  exact (famZq_differentiableAt ha hb (by simpa using hz)).differentiableWithinAt

/-- The counts are real, so the series is reflected termwise. -/
theorem famZq_conj_of_one_lt_re {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {s : ℂ} (hs : 1 < s.re) :
    conj (famZqFn Q ha hb (conj s)) = famZqFn Q ha hb s := by
  have hs' : 1 < (conj s).re := by rwa [Complex.conj_re]
  rw [famZqFn_agrees ha hb _ hs', famZqFn_agrees ha hb _ hs]
  show conj (LSeries (fun k => (famR Q k : ℂ)) (conj s)) = LSeries (fun k => (famR Q k : ℂ)) s
  unfold LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    rw [LSeries.term_zero, LSeries.term_zero, map_zero]
  · have harg : ((n : ℂ)).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]
      exact Ne.symm Real.pi_ne_zero
    have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
      have h := Complex.cpow_conj (n : ℂ) s harg
      rwa [Complex.conj_natCast] at h
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    show conj (((famR Q n : ℕ) : ℂ) / (n : ℂ) ^ (conj s)) = ((famR Q n : ℕ) : ℂ) / (n : ℂ) ^ s
    rw [map_div₀, hpow, Complex.conj_conj, Complex.conj_natCast]

/-- **Schwarz reflection for the family's function** off the pole. -/
theorem famZq_conj {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {s : ℂ} (hs : s ≠ 1) :
    famZqFn Q ha hb (conj s) = conj (famZqFn Q ha hb s) := by
  have hζt : AnalyticOnNhd ℂ (fun z => conj (famZqFn Q ha hb (conj z))) ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz1 : conj z ≠ 1 := by
      intro h
      have h2 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_one] at h2
      exact (by simpa using hz : z ≠ 1) h2
    have h3 := (famZq_differentiableAt ha hb hz1).conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have hagree : (fun z => conj (famZqFn Q ha hb (conj z))) =ᶠ[nhds (2 : ℂ)] famZqFn Q ha hb := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact famZq_conj_of_one_lt_re ha hb hz
  have heq := hζt.eqOn_of_preconnected_of_eventuallyEq (famZq_analyticOnNhd ha hb) ZQ.compl_one_preconnected
    ZQ.two_mem_compl hagree
  have h3 : conj (famZqFn Q ha hb (conj s)) = famZqFn Q ha hb s := heq (by simpa using hs)
  calc famZqFn Q ha hb (conj s) = conj (conj (famZqFn Q ha hb (conj s))) := (Complex.conj_conj _).symm
    _ = conj (famZqFn Q ha hb s) := by rw [h3]

/-! ### The entire multiple: its value at `1` and its zeros in a compact set -/

theorem famA_one {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) : famA Q ha hb 1 = -famBase Q := by
  have e : (1 : ℂ) - 1 = 0 := sub_self 1
  unfold famA
  rw [e, zero_mul, zero_mul, sub_zero, Complex.Gamma_one, inv_one, one_mul, zero_sub, Complex.cpow_one,
    mul_neg, mul_one]

/-- **The zeros of the entire multiple in a compact set are finite** ([T](6)(iv)): an accumulation point would make it vanish at `1`. -/
theorem famA_zero_finite {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {ρ : ℂ | famA Q ha hb ρ = 0}).Finite := by
  by_contra hinf
  obtain ⟨x, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK Set.inter_subset_left
  have hfreq : ∃ᶠ z in nhdsWithin x {x}ᶜ, famA Q ha hb z = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono (fun z hz => hz.2)
  have han : AnalyticOnNhd ℂ (famA Q ha hb) Set.univ := fun z _ => (famA_differentiable ha hb).analyticAt z
  have h0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ x) hfreq
  have h1 : famA Q ha hb 1 = 0 := h0 (Set.mem_univ 1)
  rw [famA_one] at h1
  exact famBase_ne Q (neg_eq_zero.mp h1)

/-! ### The carrier and the strip ([T](1)) -/

theorem famRho_mem {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (h : ρ ∈ LambdaQZeros (famZqFn Q ha hb)) :
    ρ ≠ 0 ∧ ρ ≠ 1 ∧ (∀ n : ℕ, ρ ≠ -((n : ℂ) + 1)) ∧ famZqFn Q ha hb ρ = 0 := h

theorem famRho_gamma_ne {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (h : ρ ∈ LambdaQZeros (famZqFn Q ha hb)) :
    Complex.Gamma ρ ≠ 0 := by
  obtain ⟨h1, _, h3, _⟩ := famRho_mem ha hb h
  refine Complex.Gamma_ne_zero (fun m => ?_)
  rcases m with _ | n
  · simpa using h1
  · simpa using h3 n

/-- `Γ(1 − ρ) ≠ 0` at a zero ([T](6)(ii)): `1 − ρ` is a pole of `Γ` only where `ρ` is a whole number `≥ 1`; `ρ = 1` is excluded by the
definition of the zero set, and a whole number `ρ ≥ 2` is real beyond `1`, where the function has no zero (FamRealAxis.lean). -/
theorem famRho_gamma_one_sub {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (h : ρ ∈ LambdaQZeros (famZqFn Q ha hb)) :
    Complex.Gamma (1 - ρ) ≠ 0 := by
  obtain ⟨_, h2, _, h4⟩ := famRho_mem ha hb h
  refine Complex.Gamma_ne_zero (fun m hm => ?_)
  have hρ : ρ = 1 + (m : ℂ) := by linear_combination -hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact h2 (by simpa using hρ)
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have hx : ρ = (((1 + (m : ℝ)) : ℝ) : ℂ) := by
      rw [hρ]
      simp
    exact famZqFn_ne_zero_of_real_one_lt ha hb (1 + (m : ℝ)) (by linarith) (by rw [← hx]; exact h4)

/-- **The right side of the strip** ([T](1), [T](6)(i)): no zero on or right of an edge. -/
theorem famRho_re_lt {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {E : ℝ} (hE : FamEdge Q E) {ρ : ℂ}
    (h : ρ ∈ LambdaQZeros (famZqFn Q ha hb)) : ρ.re < E := by
  by_contra hn
  exact famZqFn_ne_zero_of_edge_le ha hb hE ρ (not_lt.mp hn) (famRho_mem ha hb h).2.2.2

/-- **The left side of the strip** ([T](1), [T](6)(ii)): the functional equation reflects a zero left of `1 − E` past `E`. -/
theorem famRho_re_gt {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {E : ℝ} (hE : FamEdge Q E) {ρ : ℂ}
    (h : ρ ∈ LambdaQZeros (famZqFn Q ha hb)) : 1 - E < ρ.re := by
  by_contra hn
  obtain ⟨h1, h2, _, h4⟩ := famRho_mem ha hb h
  have hre : E ≤ (1 - ρ).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [not_lt.mp hn]
  have fe := famFE ha hb h1 h2 (famRho_gamma_ne ha hb h) (famRho_gamma_one_sub ha hb h)
  rw [h4, mul_zero] at fe
  exact (mul_ne_zero (mul_ne_zero (famBase_cpow_ne Q _) (famRho_gamma_one_sub ha hb h))
    (famZqFn_ne_zero_of_edge_le ha hb hE _ hre)) fe.symm

/-- **[T](1) THE STRIP**: for every edge `E` of the form, every zero lies in `1 − E < Re ρ < E`. -/
theorem famZeros_strip {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {E : ℝ} (hE : FamEdge Q E) {ρ : ℂ}
    (h : ρ ∈ LambdaQZeros (famZqFn Q ha hb)) : 1 - E < ρ.re ∧ ρ.re < E :=
  ⟨famRho_re_gt ha hb hE h, famRho_re_lt ha hb hE h⟩

theorem famRho_conj {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (h : ρ ∈ LambdaQZeros (famZqFn Q ha hb)) :
    conj ρ ∈ LambdaQZeros (famZqFn Q ha hb) := by
  obtain ⟨h1, h2, h3, h4⟩ := famRho_mem ha hb h
  show conj ρ ≠ 0 ∧ conj ρ ≠ 1 ∧ (∀ n : ℕ, conj ρ ≠ -((n : ℂ) + 1)) ∧ famZqFn Q ha hb (conj ρ) = 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    have e2 := congrArg (starRingEnd ℂ) e
    rw [Complex.conj_conj, map_zero] at e2
    exact h1 e2
  · intro e
    have e2 := congrArg (starRingEnd ℂ) e
    rw [Complex.conj_conj, map_one] at e2
    exact h2 e2
  · intro n e
    have e2 := congrArg (starRingEnd ℂ) e
    simp only [Complex.conj_conj, map_neg, map_add, map_one, Complex.conj_natCast] at e2
    exact h3 n e2
  · rw [famZq_conj ha hb h2, h4, map_zero]

theorem famRho_one_sub {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {σ : ℂ} (h : σ ∈ LambdaQZeros (famZqFn Q ha hb)) :
    1 - σ ∈ LambdaQZeros (famZqFn Q ha hb) := by
  obtain ⟨h1, h2, _, h4⟩ := famRho_mem ha hb h
  show 1 - σ ≠ 0 ∧ 1 - σ ≠ 1 ∧ (∀ n : ℕ, 1 - σ ≠ -((n : ℂ) + 1)) ∧ famZqFn Q ha hb (1 - σ) = 0
  refine ⟨sub_ne_zero.mpr h2.symm, ?_, ?_, ?_⟩
  · intro e
    exact h1 (by linear_combination -e)
  · intro n e
    have hσ : σ = ((((n : ℝ) + 2) : ℝ) : ℂ) := by
      push_cast
      linear_combination -e
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact famZqFn_ne_zero_of_real_one_lt ha hb ((n : ℝ) + 2) (by linarith) (by rw [← hσ]; exact h4)
  · have fe := famFE ha hb h1 h2 (famRho_gamma_ne ha hb h) (famRho_gamma_one_sub ha hb h)
    rw [h4, mul_zero] at fe
    exact (mul_eq_zero.mp fe.symm).resolve_left (mul_ne_zero (famBase_cpow_ne Q _) (famRho_gamma_one_sub ha hb h))

/-! ### The order ([T](6)(ix)) -/

theorem famZq_order_ne_top {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (h1 : ρ ≠ 1) :
    analyticOrderAt (famZqFn Q ha hb) ρ ≠ ⊤ := by
  intro ht
  have hρ : ρ ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by simpa using h1
  have e := (famZq_analyticOnNhd ha hb).eqOn_zero_of_preconnected_of_eventuallyEq_zero ZQ.compl_one_preconnected hρ
    (analyticOrderAt_eq_top.mp ht)
  have h2 : famZqFn Q ha hb 2 = 0 := e ZQ.two_mem_compl
  have h3 := famZqFn_ne_zero_of_real_one_lt ha hb 2 (by norm_num)
  rw [Complex.ofReal_ofNat] at h3
  exact h3 h2

theorem famZq_order_cast {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (h1 : ρ ≠ 1) :
    ((analyticOrderNatAt (famZqFn Q ha hb) ρ : ℕ) : ENat) = analyticOrderAt (famZqFn Q ha hb) ρ :=
  Nat.cast_analyticOrderNatAt (famZq_order_ne_top ha hb h1)

theorem famZq_analyticAt {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (h1 : ρ ≠ 1) :
    AnalyticAt ℂ (famZqFn Q ha hb) ρ :=
  famZq_analyticOnNhd ha hb ρ (by simpa using h1)

theorem famRho_one_le_mult {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (h : ρ ∈ LambdaQZeros (famZqFn Q ha hb)) :
    1 ≤ analyticOrderNatAt (famZqFn Q ha hb) ρ := by
  obtain ⟨_, h2, _, h4⟩ := famRho_mem ha hb h
  refine Nat.one_le_iff_ne_zero.mpr (fun h0 => ?_)
  have e := famZq_order_cast ha hb h2
  rw [h0, Nat.cast_zero] at e
  exact (famZq_analyticAt ha hb h2).analyticOrderAt_eq_zero.mp e.symm h4

theorem famZq_order_conj {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (hc : conj ρ ≠ 1) :
    analyticOrderAt (famZqFn Q ha hb) (conj ρ) = analyticOrderAt (famZqFn Q ha hb) ρ := by
  have ev : ∀ᶠ z in nhds (conj ρ), z ≠ 1 := isOpen_ne.mem_nhds hc
  have e : (fun z => conj (famZqFn Q ha hb (conj z))) =ᶠ[nhds (conj ρ)] famZqFn Q ha hb := by
    filter_upwards [ev] with z hz
    rw [famZq_conj ha hb hz, Complex.conj_conj]
  rw [← analyticOrderAt_congr e]
  exact Zeta23.analyticOrderAt_conj_conj (famZqFn Q ha hb) ρ

theorem famPairLam_analyticAt {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    AnalyticAt ℂ (famPair Q ha hb).Λ z := by
  have e : (famPair Q ha hb).Λ = fun s => (famPair Q ha hb).Λ₀ s - 1 / s - 1 / (1 - s) := funext (famPair_Lambda_eq ha hb)
  rw [e]
  have h2 : AnalyticAt ℂ (famPair Q ha hb).Λ₀ z := (famPair Q ha hb).differentiable_Λ₀.analyticAt z
  have h3 : AnalyticAt ℂ (fun s : ℂ => 1 / s) z := analyticAt_const.div analyticAt_id h0
  have h4 : AnalyticAt ℂ (fun s : ℂ => 1 / (1 - s)) z :=
    analyticAt_const.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr h1.symm)
  exact (h2.sub h3).sub h4

theorem famQpow_differentiable (Q : BinForm) : Differentiable ℂ (fun s : ℂ => famBase Q ^ s) := fun _ =>
  DifferentiableAt.const_cpow differentiableAt_id (Or.inl (famBase_ne Q))

/-- The order of the family's function is the order of the pair's `Λ`, off the poles. -/
theorem famZq_order_eq_Lam {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1)
    (hG : Complex.Gamma z ≠ 0) : analyticOrderAt (famZqFn Q ha hb) z = analyticOrderAt (famPair Q ha hb).Λ z := by
  have hq : AnalyticAt ℂ (fun s : ℂ => famBase Q ^ s) z := (famQpow_differentiable Q).analyticAt z
  have hI : AnalyticAt ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) z := Complex.differentiable_one_div_Gamma.analyticAt z
  have hu : AnalyticAt ℂ (fun s : ℂ => famBase Q ^ s * (Complex.Gamma s)⁻¹) z := hq.mul hI
  have hu0 : analyticOrderAt (fun s : ℂ => famBase Q ^ s * (Complex.Gamma s)⁻¹) z = 0 :=
    hu.analyticOrderAt_eq_zero.mpr (mul_ne_zero (famBase_cpow_ne Q z) (inv_ne_zero hG))
  have ev0 : ∀ᶠ s in nhds z, s ≠ 0 := isOpen_ne.mem_nhds h0
  have evG : ∀ᶠ s in nhds z, (Complex.Gamma s)⁻¹ ≠ 0 := hI.continuousAt.eventually_ne (inv_ne_zero hG)
  have e : famZqFn Q ha hb =ᶠ[nhds z] ((fun s : ℂ => famBase Q ^ s * (Complex.Gamma s)⁻¹) * (famPair Q ha hb).Λ) := by
    filter_upwards [ev0, evG] with s hs0 hsG
    have hGs : Complex.Gamma s ≠ 0 := fun e => hsG (by rw [e, inv_zero])
    have m := mul_famZqFn_eq ha hb hs0 hGs
    show famZqFn Q ha hb s = famBase Q ^ s * (Complex.Gamma s)⁻¹ * (famPair Q ha hb).Λ s
    rw [← m, Complex.cpow_neg]
    exact ZQ.zq_mul_aux _ _ _ (famBase_cpow_ne Q s) hGs
  rw [analyticOrderAt_congr e, analyticOrderAt_mul hu (famPairLam_analyticAt ha hb h0 h1), hu0, zero_add]

theorem famPairLam_order_one_sub {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) (w : ℂ) :
    analyticOrderAt (famPair Q ha hb).Λ (1 - w) = analyticOrderAt (famPair Q ha hb).Λ w := by
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    rw [deriv_const_sub]
    simp
  have e : ((famPair Q ha hb).Λ ∘ fun z : ℂ => 1 - z) = (famPair Q ha hb).Λ := funext (famPair_Lambda_one_sub ha hb)
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := (famPair Q ha hb).Λ) hg hg'
  rw [e] at h
  exact h.symm

theorem famRho_mult_reflect {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {ρ : ℂ} (h : ρ ∈ LambdaQZeros (famZqFn Q ha hb)) :
    analyticOrderNatAt (famZqFn Q ha hb) (Zeta23.reflect ρ) = analyticOrderNatAt (famZqFn Q ha hb) ρ := by
  have hσ := famRho_conj ha hb h
  have hτ := famRho_one_sub ha hb hσ
  obtain ⟨σ0, σ1, _, _⟩ := famRho_mem ha hb hσ
  obtain ⟨τ0, τ1, _, _⟩ := famRho_mem ha hb hτ
  have e : analyticOrderAt (famZqFn Q ha hb) (1 - conj ρ) = analyticOrderAt (famZqFn Q ha hb) ρ := by
    rw [famZq_order_eq_Lam ha hb τ0 τ1 (famRho_gamma_ne ha hb hτ), famPairLam_order_one_sub,
      ← famZq_order_eq_Lam ha hb σ0 σ1 (famRho_gamma_ne ha hb hσ)]
    exact famZq_order_conj ha hb σ1
  show (analyticOrderAt (famZqFn Q ha hb) (1 - conj ρ)).toNat = (analyticOrderAt (famZqFn Q ha hb) ρ).toNat
  rw [e]

/-- Finitely many zeros in an ordinate window ([T](6)(iv)): they lie in the compact rectangle `[1 − E, E] × [T₁, T₂]`. -/
theorem famRho_finite_window {Q : BinForm} (ha : Q.a = 1) (hb : Q.b = 1) {E : ℝ} (hE : FamEdge Q E) (T₁ T₂ : ℝ) :
    (LambdaQZeros (famZqFn Q ha hb) ∩ {ρ : ℂ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  have hK : IsCompact (Complex.reProdIm (Set.Icc (1 - E) E) (Set.Icc T₁ T₂)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine (famA_zero_finite ha hb hK).subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  refine ⟨⟨⟨(famRho_re_gt ha hb hE hρ).le, (famRho_re_lt ha hb hE hρ).le⟩, ⟨hT₁.le, hT₂⟩⟩, ?_⟩
  obtain ⟨_, h2, _, h4⟩ := famRho_mem ha hb hρ
  show famA Q ha hb ρ = 0
  rw [famA_eq ha hb h2, h4, mul_zero]

/-! ### The configuration ([T](2)) -/

/-- **THE CONFIGURATION** at an edge `E` of the form: the zeros of `Λ` with their orders, a `FamConfig` with that edge. -/
def famZeroConfig (Q : BinForm) (ha : Q.a = 1) (hb : Q.b = 1) {E : ℝ} (hE : FamEdge Q E) : FamConfig where
  edge := E
  carrier := LambdaQZeros (famZqFn Q ha hb)
  mult := analyticOrderNatAt (famZqFn Q ha hb)
  one_le_mult := fun _ h => famRho_one_le_mult ha hb h
  strip := fun _ h => famZeros_strip ha hb hE h
  reflect_mem := fun _ h => famRho_one_sub ha hb (famRho_conj ha hb h)
  mult_reflect := fun _ h => famRho_mult_reflect ha hb h
  finite_window := famRho_finite_window ha hb hE

theorem famZeroConfig_edge (Q : BinForm) (ha : Q.a = 1) (hb : Q.b = 1) {E : ℝ} (hE : FamEdge Q E) :
    (famZeroConfig Q ha hb hE).edge = E := rfl

/-- **[T](2) THE ZEROS AS A CONFIGURATION**: `FamZeros (famZqFn Q) (famZeroConfig Q hE)` at every edge `E` of the form. -/
theorem famZeros_holds (Q : BinForm) (ha : Q.a = 1) (hb : Q.b = 1) {E : ℝ} (hE : FamEdge Q E) :
    FamZeros (famZqFn Q ha hb) (famZeroConfig Q ha hb hE) where
  carrier_eq := rfl
  mult_order := fun ρ h => by
    have h2 := (famRho_mem ha hb h).2.1
    obtain ⟨g, hg, hg0, hev⟩ := (famZq_analyticAt ha hb h2).analyticOrderAt_eq_natCast.mp (famZq_order_cast ha hb h2).symm
    exact ⟨g, hg, hg0, hev.mono (fun z hz => hz.trans (smul_eq_mul _ _))⟩

/-- **[T](2) at an edge of the kind `3/2 + n`**: for every natural `n` with `3/2 + n` an edge of the form there is a configuration with
that edge whose carrier is the zero set and for which `FamZeros` holds; one such `n` exists (FamBound.lean `exists_famEdge_nat`). -/
theorem exists_famZeros : (Q : BinForm) → (ha : Q.a = 1) → (hb : Q.b = 1) →
    ∃ n : ℕ, ∃ Z : FamConfig, Z.edge = 3 / 2 + n ∧ Z.carrier = LambdaQZeros (famZqFn Q ha hb) ∧ FamZeros (famZqFn Q ha hb) Z := by
  intro Q ha hb
  obtain ⟨n, hE⟩ := exists_famEdge_nat ha hb
  exact ⟨n, famZeroConfig Q ha hb hE, rfl, rfl, famZeros_holds Q ha hb hE⟩

end ZQFamily
end Schema
end SIDEExplicitFormula
