/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/Criterion/Scale.lean
THIS PROGRAMME'S WORK (act b813, ruling (R423)(4)(a), [T](1)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE SCALE MAP WITH A WHOLE FACTOR, AND THE FAMILY'S CONFIGURATION CARRIED TO THE SCHEMA'S STRIP WITH ITS COUNT. For a whole number
`N ≥ 1` the map `s ↦ 1/2 + (s - 1/2)/N` (`scMap`), with its inverse (`scInv`), keeps the reflection `s ↦ 1 - conj s`, divides the
ordinate `γ_ρ = (ρ - 1/2)/i` by `N`, and keeps a point on the line `Re s = 1/2` on it and a point off it off it. For a configuration `Z`
of the family (`FamConfig`, Schema/ZQ/Family.lean :82) with edge `E` and `2E - 1 ≤ N`, the image is a configuration of the schema's closed
strip (`scConfig`), its multiplicities carried by the inverse; where `Z` has the local count with `A₀`, the image has it with
`N (N + 1) A₀` (`scCount`), a window of height one of the image being `N` unit windows of `Z` (`famN_range`), each bounded through
`|N t + j| + 3 ≤ (|t| + 3)^(N + 1)` (`scale_log_le`); the image with its own zero sum as the formula's other side is a `WeilConfig`
(`scWeil`). For a test function `k`, its dilate `x ↦ N k(N x)` (`dilN`) has the transform of `k` at `z/N` (`paperFT_dilN`), stays in
classK (`dilN_classK`, the convolution dilated in `dilN_weilTest`), and carries the image's zero sum at `k` to `Z`'s at the dilate
(`scConfig_sum`). For every `Z` such an `N` exists (`exists_scale`). The route is Schema/Wide/HalfScale.lean's with its factor `2` a whole
number `N`; HalfScale.lean is not edited. Nothing in this file locates a zero of any function; nothing in it proves or refutes the
Riemann Hypothesis, or its counterpart, for any function. Every statement is over an arbitrary configuration.
-/
import SIDEExplicitFormula.Schema.Detector
import SIDEExplicitFormula.Schema.ZQ.Family

open MeasureTheory

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-! ### The scale map with a whole factor -/

/-- The scale map `s ↦ 1/2 + (s - 1/2)/N`. -/
def scMap (N : ℕ) (s : ℂ) : ℂ := 1 / 2 + (s - 1 / 2) / N

/-- Its inverse `w ↦ 1/2 + N (w - 1/2)`. -/
def scInv (N : ℕ) (w : ℂ) : ℂ := 1 / 2 + N * (w - 1 / 2)

theorem scInv_scMap {N : ℕ} (hN : N ≠ 0) (s : ℂ) : scInv N (scMap N s) = s := by
  have h : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  unfold scInv scMap
  calc (1 / 2 : ℂ) + N * (1 / 2 + (s - 1 / 2) / N - 1 / 2) = 1 / 2 + (s - 1 / 2) * ((N : ℂ) / N) := by ring
    _ = s := by rw [div_self h, mul_one]; ring

theorem scMap_injective {N : ℕ} (hN : N ≠ 0) : Function.Injective (scMap N) := fun a b h => by
  rw [← scInv_scMap hN a, h, scInv_scMap hN]

theorem scMap_eq (N : ℕ) (s : ℂ) :
    scMap N s = ((1 / 2 : ℝ) : ℂ) + (((N : ℝ)⁻¹ : ℝ) : ℂ) * (s - ((1 / 2 : ℝ) : ℂ)) := by
  unfold scMap
  push_cast
  ring

theorem scMap_re (N : ℕ) (s : ℂ) : (scMap N s).re = 1 / 2 + (N : ℝ)⁻¹ * (s.re - 1 / 2) := by
  rw [scMap_eq]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]

theorem scMap_im (N : ℕ) (s : ℂ) : (scMap N s).im = (N : ℝ)⁻¹ * s.im := by
  rw [scMap_eq]
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, zero_add, sub_zero]

theorem scMap_im_mul {N : ℕ} (hN : N ≠ 0) (s : ℂ) : (N : ℝ) * (scMap N s).im = s.im := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [scMap_im, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The map keeps the reflection `s ↦ 1 - conj s`. -/
theorem scMap_reflect (N : ℕ) (s : ℂ) : scMap N (Zeta23.reflect s) = Zeta23.reflect (scMap N s) := by
  apply Complex.ext
  · simp only [scMap_re, Zeta23.reflect, Complex.sub_re, Complex.one_re, Complex.conj_re]
    ring
  · simp only [scMap_im, Zeta23.reflect, Complex.sub_im, Complex.one_im, Complex.conj_im]
    ring

/-- The map divides the ordinate `γ_ρ = (ρ - 1/2)/i` by `N`. -/
theorem gammaOf_scMap (N : ℕ) (s : ℂ) : Zeta23.gammaOf (scMap N s) = Zeta23.gammaOf s / N := by
  unfold Zeta23.gammaOf scMap
  ring

/-- The map keeps the line and the points off it. -/
theorem scMap_re_half_iff {N : ℕ} (hN : N ≠ 0) (s : ℂ) : (scMap N s).re = 1 / 2 ↔ s.re = 1 / 2 := by
  rw [scMap_re]
  have hi : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN)
  constructor
  · intro h'
    have h0 : (N : ℝ)⁻¹ * (s.re - 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hi
    · linarith
  · intro h'
    rw [h', sub_self, mul_zero, add_zero]

theorem scMap_re_ne {N : ℕ} (hN : N ≠ 0) {s : ℂ} (h : s.re ≠ 1 / 2) : (scMap N s).re ≠ 1 / 2 :=
  fun h' => h ((scMap_re_half_iff hN s).mp h')

/-- The heights: `T₁ < Im (scMap N s) ≤ T₂` exactly when `N T₁ < Im s ≤ N T₂`. -/
theorem scMap_im_mem {N : ℕ} (hN : N ≠ 0) (s : ℂ) (T₁ T₂ : ℝ) :
    (T₁ < (scMap N s).im ∧ (scMap N s).im ≤ T₂) ↔ ((N : ℝ) * T₁ < s.im ∧ s.im ≤ (N : ℝ) * T₂) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [← scMap_im_mul hN s]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mul_lt_mul_of_pos_left h1 hNpos, mul_le_mul_of_nonneg_left h2 hNpos.le⟩
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_mul_lt_mul_left h1 hNpos.le, le_of_mul_le_mul_left h2 hNpos⟩

/-- The strip: a point with `1 - E < Re ρ < E` is carried into `0 ≤ Re ≤ 1` when `2E - 1 ≤ N`. -/
theorem scMap_strip {N : ℕ} (hN : N ≠ 0) {E : ℝ} (hE : 2 * E - 1 ≤ N) {s : ℂ} (h : 1 - E < s.re ∧ s.re < E) :
    0 ≤ (scMap N s).re ∧ (scMap N s).re ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hi : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hNpos.ne'
  have hip : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
  have e : (N : ℝ)⁻¹ * ((N : ℝ) / 2) = 1 / 2 := by
    rw [show (N : ℝ) / 2 = N * (1 / 2) by ring, ← mul_assoc, hi, one_mul]
  have a1 := mul_le_mul_of_nonneg_left (show s.re - 1 / 2 ≤ (N : ℝ) / 2 by linarith [h.2]) hip
  have a2 := mul_le_mul_of_nonneg_left (show -((N : ℝ) / 2) ≤ s.re - 1 / 2 by linarith [h.1]) hip
  rw [mul_neg, e] at a2
  rw [e] at a1
  rw [scMap_re]
  constructor <;> linarith

/-! ### The carried configuration and its count -/

/-- **The carried configuration**: the image of a family's configuration under `scMap N`, a configuration of the schema's closed
strip (`Zeta23.ZeroConfig`), its multiplicities carried by `scInv N`. -/
def scConfig (Z : FamConfig) (N : ℕ) (hN : N ≠ 0) (hE : 2 * Z.edge - 1 ≤ N) : Zeta23.ZeroConfig where
  carrier := scMap N '' Z.carrier
  mult := fun w => Z.mult (scInv N w)
  one_le_mult := by
    rintro _ ⟨s, hs, rfl⟩
    show 1 ≤ Z.mult (scInv N (scMap N s))
    rw [scInv_scMap hN]
    exact Z.one_le_mult s hs
  strip := by
    rintro _ ⟨s, hs, rfl⟩
    exact scMap_strip hN hE (Z.strip s hs)
  reflect_mem := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨Zeta23.reflect s, Z.reflect_mem s hs, scMap_reflect N s⟩
  mult_reflect := by
    rintro _ ⟨s, hs, rfl⟩
    show Z.mult (scInv N (Zeta23.reflect (scMap N s))) = Z.mult (scInv N (scMap N s))
    rw [← scMap_reflect, scInv_scMap hN, scInv_scMap hN]
    exact Z.mult_reflect s hs
  finite_window := by
    intro T₁ T₂
    refine ((Z.finite_window ((N : ℝ) * T₁) ((N : ℝ) * T₂)).image (scMap N)).subset ?_
    rintro _ ⟨⟨s, hs, rfl⟩, hw⟩
    exact ⟨s, ⟨hs, (scMap_im_mem hN s T₁ T₂).mp hw⟩, rfl⟩

theorem scMap_mem {Z : FamConfig} {N : ℕ} {hN : N ≠ 0} {hE : 2 * Z.edge - 1 ≤ N} {s : ℂ} (hs : s ∈ Z.carrier) :
    scMap N s ∈ (scConfig Z N hN hE).carrier :=
  ⟨s, hs, rfl⟩

/-- A window of the carried configuration is the image of the family's window at `N` times the heights. -/
theorem scConfig_window (Z : FamConfig) {N : ℕ} (hN : N ≠ 0) (hE : 2 * Z.edge - 1 ≤ N) (T₁ T₂ : ℝ) :
    (scConfig Z N hN hE).window T₁ T₂ = scMap N '' famWindow Z ((N : ℝ) * T₁) ((N : ℝ) * T₂) := by
  ext w
  simp only [Zeta23.ZeroConfig.window, famWindow, scConfig, Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h⟩
    exact ⟨s, ⟨hs, (scMap_im_mem hN s T₁ T₂).mp h⟩, rfl⟩
  · rintro ⟨s, ⟨hs, h⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, (scMap_im_mem hN s T₁ T₂).mpr h⟩

/-- The count of the carried configuration over `(T₁, T₂]` is the family's count over `(N T₁, N T₂]`. -/
theorem scConfig_N (Z : FamConfig) {N : ℕ} (hN : N ≠ 0) (hE : 2 * Z.edge - 1 ≤ N) (T₁ T₂ : ℝ) :
    (scConfig Z N hN hE).N T₁ T₂ = famN Z ((N : ℝ) * T₁) ((N : ℝ) * T₂) := by
  unfold Zeta23.ZeroConfig.N famN
  rw [scConfig_window, finsum_mem_image (scMap_injective hN).injOn]
  refine finsum_mem_congr rfl fun s _ => ?_
  show Z.mult (scInv N (scMap N s)) = Z.mult s
  rw [scInv_scMap hN]

/-- A window splits at an interior height (`wide_N_two`, Schema/Wide/HalfScale.lean :136, at any height). -/
theorem famN_split (Z : FamConfig) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    famN Z a c = famN Z a b + famN Z b c := by
  unfold famN
  have hU : famWindow Z a c = famWindow Z a b ∪ famWindow Z b c := by
    ext ρ
    simp only [famWindow, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h, h1, h2⟩
      by_cases hc : ρ.im ≤ b
      · exact Or.inl ⟨h, h1, hc⟩
      · push_neg at hc
        exact Or.inr ⟨h, hc, h2⟩
    · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
      · exact ⟨h, h1, by linarith⟩
      · exact ⟨h, by linarith, h2⟩
  have hD : Disjoint (famWindow Z a b) (famWindow Z b c) := by
    rw [Set.disjoint_left]
    rintro ρ ⟨_, _, h2⟩ ⟨_, h1, _⟩
    linarith
  rw [hU, finsum_mem_union hD (Z.finite_window a b) (Z.finite_window b c)]

theorem famN_self (Z : FamConfig) (t : ℝ) : famN Z t t = 0 := by
  unfold famN
  have h : famWindow Z t t = ∅ := by
    ext ρ
    simp only [famWindow, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1, h2⟩
    linarith
  rw [h, finsum_mem_empty]

/-- **A window of height `n` is `n` windows of height one.** -/
theorem famN_range (Z : FamConfig) (t : ℝ) (n : ℕ) :
    famN Z t (t + n) = ∑ j ∈ Finset.range n, famN Z (t + j) (t + j + 1) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, famN_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact famN_split Z (by linarith) (by linarith)

theorem nat_succ_le_pow (u : ℝ) (hu : 2 ≤ u) : ∀ n : ℕ, (n : ℝ) + 1 ≤ u ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_succ_le_pow u hu n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [pow_succ]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ u)]

/-- **The bound on a unit window**: for `0 ≤ j` and `j + 1 ≤ N`, `log(|N t + j| + 3) ≤ (N + 1) log(|t| + 3)`. -/
theorem scale_log_le (N : ℕ) (t j : ℝ) (hj0 : 0 ≤ j) (hj : j + 1 ≤ N) :
    Real.log (|(N : ℝ) * t + j| + 3) ≤ ((N : ℝ) + 1) * Real.log (|t| + 3) := by
  have ht := abs_nonneg t
  have hb : |(N : ℝ) * t + j| + 3 ≤ (|t| + 3) ^ (N + 1) := by
    have h1 := abs_add_le ((N : ℝ) * t) j
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N), abs_of_nonneg hj0] at h1
    have h2 := nat_succ_le_pow (|t| + 3) (by linarith) N
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ |t| + 3)]
  calc Real.log (|(N : ℝ) * t + j| + 3) ≤ Real.log ((|t| + 3) ^ (N + 1)) := Real.log_le_log (by positivity) hb
    _ = ((N : ℝ) + 1) * Real.log (|t| + 3) := by rw [Real.log_pow, Nat.cast_succ]

/-- **The count passes with a constant**: a family's local count `A₀` gives the carried configuration the local count `N (N + 1) A₀`. -/
theorem scCount (Z : FamConfig) {N : ℕ} (hN : N ≠ 0) (hE : 2 * Z.edge - 1 ≤ N) {A₀ : ℝ} (hc : famHCount Z A₀) :
    B321.HCount (scConfig Z N hN hE) ((N : ℝ) * ((N : ℝ) + 1) * A₀) := by
  obtain ⟨hA, hNc⟩ := hc
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hNN : (1 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) := by
    first
      | exact one_le_mul_of_one_le_of_one_le hN1 (by linarith)
      | nlinarith [mul_le_mul hN1 (show (1 : ℝ) ≤ (N : ℝ) + 1 by linarith) zero_le_one (by linarith)]
  have hA0 : (1 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) * A₀ := by
    first
      | exact one_le_mul_of_one_le_of_one_le hNN hA
      | nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1))]
  refine ⟨hA0, fun t => ?_⟩
  rw [scConfig_N, show (N : ℝ) * (t + 1) = (N : ℝ) * t + N by ring, famN_range, Nat.cast_sum]
  calc ∑ j ∈ Finset.range N, (famN Z ((N : ℝ) * t + j) ((N : ℝ) * t + j + 1) : ℝ)
      ≤ ∑ _j ∈ Finset.range N, A₀ * (((N : ℝ) + 1) * Real.log (|t| + 3)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
        have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
        exact (hNc _).trans (mul_le_mul_of_nonneg_left (scale_log_le N t j (Nat.cast_nonneg j) hj') (by linarith))
    _ = (N : ℝ) * ((N : ℝ) + 1) * A₀ * Real.log (|t| + 3) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **The carried configuration as a configuration of the schema**, its own zero sum standing as the formula's other side, so the
field `ef` holds by definition (`halfWeil`, Schema/Wide/HalfScale.lean :185, at a whole factor); the count is `scCount`. -/
def scWeil (Z : FamConfig) {N : ℕ} (hN : N ≠ 0) (hE : 2 * Z.edge - 1 ≤ N) {A₀ : ℝ} (hc : famHCount Z A₀) : WeilConfig where
  toZeroConfig := scConfig Z N hN hE
  rhs := fun k => ∑' ρ : (scConfig Z N hN hE).carrier, ((scConfig Z N hN hE).mult ρ : ℂ) * Zeta23.paperFT k (Zeta23.gammaOf ρ)
  ef := fun _ _ _ _ => rfl
  count := ⟨(N : ℝ) * ((N : ℝ) + 1) * A₀, scCount Z hN hE hc⟩
  target := ∀ ρ ∈ (scConfig Z N hN hE).carrier, ρ.re = 1 / 2
  target_iff := Iff.rfl

/-- **For every configuration of the family a whole factor exists**: some `N ≠ 0` with `2E - 1 ≤ N`. -/
theorem exists_scale (Z : FamConfig) : ∃ N : ℕ, N ≠ 0 ∧ 2 * Z.edge - 1 ≤ N := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * Z.edge - 1)
  refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
  push_cast
  linarith

/-! ### The dilate with a whole factor -/

/-- The dilate `x ↦ N k(N x)`. -/
def dilN (N : ℕ) (k : ℝ → ℂ) : ℝ → ℂ := fun x => (N : ℂ) * k ((N : ℝ) * x)

/-- The transform of the dilate is the transform at `z/N`. -/
theorem paperFT_dilN {N : ℕ} (hN : N ≠ 0) (k : ℝ → ℂ) (z : ℂ) :
    Zeta23.paperFT (dilN N k) z = Zeta23.paperFT k (z / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun v : ℝ => k v * Complex.exp (Complex.I * (z / N) * (v : ℂ))) (N : ℝ)
  have e : (fun u : ℝ => dilN N k u * Complex.exp (Complex.I * z * (u : ℂ))) =
      fun u : ℝ => (N : ℂ) * (k ((N : ℝ) * u) * Complex.exp (Complex.I * (z / N) * (((N : ℝ) * u : ℝ) : ℂ))) := by
    funext u
    have e2 : Complex.I * (z / N) * (((N : ℝ) * u : ℝ) : ℂ) = Complex.I * z * (u : ℂ) := by
      push_cast
      calc Complex.I * (z / N) * ((N : ℂ) * u) = Complex.I * z * u * ((N : ℂ) / N) := by ring
        _ = Complex.I * z * u := by rw [div_self hN', mul_one]
    rw [e2, dilN]
    ring
  show (∫ u : ℝ, dilN N k u * Complex.exp (Complex.I * z * (u : ℂ))) =
    ∫ u : ℝ, k u * Complex.exp (Complex.I * (z / N) * (u : ℂ))
  rw [e, MeasureTheory.integral_const_mul, h, abs_of_pos (inv_pos.mpr hNpos), Complex.real_smul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ hN', one_mul]

theorem dilN_even (N : ℕ) {k : ℝ → ℂ} (he : ∀ x : ℝ, k (-x) = k x) : ∀ x : ℝ, dilN N k (-x) = dilN N k x := by
  intro x
  simp only [dilN, mul_neg, he]

theorem dilN_contDiff (N : ℕ) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) : ContDiff ℝ 2 (dilN N k) := by
  unfold dilN
  first
    | exact contDiff_const.mul (hk.comp (contDiff_const.mul contDiff_id))
    | fun_prop

theorem dilN_hasCompactSupport {N : ℕ} (hN : N ≠ 0) {k : ℝ → ℂ} (hs : HasCompactSupport k) :
    HasCompactSupport (dilN N k) := by
  have h1 : HasCompactSupport fun x : ℝ => k ((N : ℝ) • x) := hs.comp_smul (Nat.cast_ne_zero.mpr hN)
  have h2 : HasCompactSupport ((fun _ : ℝ => (N : ℂ)) * fun x : ℝ => k ((N : ℝ) • x)) := h1.mul_left
  convert h2 using 1
  funext x
  simp only [dilN, Pi.mul_apply, smul_eq_mul]

/-- **The dilate of a convolution `h ⋆ h~` is the convolution of the dilates**: `N (h ⋆ h~)(N x) = (h_N ⋆ h_N~)(x)` with
`h_N(x) = N h(N x)`, by the change of variables `t = N s`. -/
theorem dilN_weilTest {N : ℕ} (hN : N ≠ 0) (h : ℝ → ℂ) :
    dilN N (Zeta23.EF.weilTest h h) = Zeta23.EF.weilTest (dilN N h) (dilN N h) := by
  funext x
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hG := MeasureTheory.Measure.integral_comp_mul_left
    (fun s : ℝ => h s * (starRingEnd ℂ) (h (-((N : ℝ) * x - s)))) (N : ℝ)
  have e : (fun t : ℝ => (ContinuousLinearMap.mul ℝ ℂ) (dilN N h t) (Zeta23.EF.tilde (dilN N h) (x - t))) =
      fun t : ℝ => ((N : ℂ) * N) * (h ((N : ℝ) * t) * (starRingEnd ℂ) (h (-((N : ℝ) * x - (N : ℝ) * t)))) := by
    funext t
    simp only [ContinuousLinearMap.mul_apply', dilN, Zeta23.EF.tilde, map_mul, map_natCast]
    have e3 : (N : ℝ) * -(x - t) = -((N : ℝ) * x - (N : ℝ) * t) := by ring
    rw [e3]
    ring
  show (N : ℂ) * (∫ t : ℝ, (ContinuousLinearMap.mul ℝ ℂ) (h t) (Zeta23.EF.tilde h ((N : ℝ) * x - t))) =
    ∫ t : ℝ, (ContinuousLinearMap.mul ℝ ℂ) (dilN N h t) (Zeta23.EF.tilde (dilN N h) (x - t))
  rw [e, MeasureTheory.integral_const_mul, hG]
  simp only [Zeta23.EF.tilde, ContinuousLinearMap.mul_apply']
  rw [abs_of_pos (inv_pos.mpr hNpos), Complex.real_smul]
  push_cast
  rw [mul_assoc, mul_inv_cancel_left₀ hN']

/-- **The dilate stays in classK.** -/
theorem dilN_classK {N : ℕ} (hN : N ≠ 0) {k : ℝ → ℂ} (hk : B321.classK k) : B321.classK (dilN N k) := by
  obtain ⟨he, hc, hs, h, hh, hhs, rfl⟩ := hk
  exact ⟨dilN_even N he, dilN_contDiff N hc, dilN_hasCompactSupport hN hs, dilN N h, dilN_contDiff N hh,
    dilN_hasCompactSupport hN hhs, dilN_weilTest hN h⟩

/-! ### The sum reindexed -/

/-- **The sum reindexed over the carrier**: the carried configuration's zero sum at `k` is the family's zero side at the dilate of
`k`. -/
theorem scConfig_sum (Z : FamConfig) {N : ℕ} (hN : N ≠ 0) (hE : 2 * Z.edge - 1 ≤ N) (k : ℝ → ℂ) :
    (∑' w : (scConfig Z N hN hE).carrier, ((scConfig Z N hN hE).mult w : ℂ) * Zeta23.paperFT k (Zeta23.gammaOf w)) =
      ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * Zeta23.paperFT (dilN N k) (Zeta23.gammaOf ρ) := by
  have key := (Equiv.Set.image (scMap N) Z.carrier (scMap_injective hN)).tsum_eq
    (fun w : ↥(scMap N '' Z.carrier) => (Z.mult (scInv N w) : ℂ) * Zeta23.paperFT k (Zeta23.gammaOf w))
  refine Eq.trans ?_ (Eq.trans key.symm (tsum_congr fun ρ => ?_))
  · rfl
  · show (Z.mult (scInv N (scMap N ρ)) : ℂ) * Zeta23.paperFT k (Zeta23.gammaOf (scMap N ρ)) =
      (Z.mult ρ : ℂ) * Zeta23.paperFT (dilN N k) (Zeta23.gammaOf ρ)
    rw [scInv_scMap hN, gammaOf_scMap, paperFT_dilN hN]

end ZQFamily
end Schema
end SIDEExplicitFormula
