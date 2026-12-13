/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamBound.lean
THIS PROGRAMME'S WORK (act b798, ruling (R408)(4)(a), the plan's group 6 of the build T1-b of the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE EDGE AND THE HALF-PLANE WITH NO ZERO, FOR EACH FORM `x² + xy + cy²`, `c ≥ 1`, in the place of Bound.lean's `Z_Q(3/2) < 4` (the
control, `c = 6`). The tail at a real `σ` is the series of `r(k)/k^σ` over the `k ≠ 1` (`famTail`); an edge is a real `E > 1` at which
the tail is less than the count at 1 (`FamEdge`). [T](1), every form has one (`exists_famEdge`): for `k ≥ 2` and `σ ≥ 3/2`,
`k^{−σ} ≤ 2^{−(σ − 3/2)} k^{−3/2}`, so the tail at `3/2 + n` is at most the tail at `3/2` over `2^n` (`famTail_le_half`), and the count
at 1 is at least 1 (FamRealAxis.lean `famR_one_pos`); no figure of Bound.lean is used and nothing asks for the least edge. An edge stays an
edge to its right (`famEdge_mono`). [T](2), on `Re s ≥ E` for an edge `E`: `|Z(s) − r(1)| ≤ tail(E)`, so
`r(1) − tail(E) ≤ |Z(s)| ≤ r(1) + tail(E)` and `Z(s) ≠ 0` (`famZqFn_halfPlane`), following LogDeriv.lean :341. `Z` is FamCont.lean's
`famZqFn`; the definitions of Family.lean are used as they stand. Nothing here locates a zero or proves RH or GRH for any function.
SINCE ACT b804 ((R414)(4)(e), [T](3)): the statements here take the bundle `FamShape Q` (FamShape.lean) in place of the pair of
hypotheses that the coefficients a and b are 1; each proof is v0.56's with the bundle handed on where the pair was.
-/
import SIDEExplicitFormula.Schema.ZQ.FamRealAxis

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- The term of the tail at `σ`: `r(k)/k^σ` off `k = 1`, and `0` at `k = 1`. -/
def famTailTerm (Q : BinForm) (σ : ℝ) (k : ℕ) : ℝ := if k = 1 then 0 else (famR Q k : ℝ) / (k : ℝ) ^ σ

/-- **The tail** at `σ`: the series of `r(k)/k^σ` over the `k` after the leading one. -/
def famTail (Q : BinForm) (σ : ℝ) : ℝ := ∑' k : ℕ, famTailTerm Q σ k

/-- **An edge** of the form: a real `E > 1` at which the tail is less than the count at 1. -/
def FamEdge (Q : BinForm) (E : ℝ) : Prop := 1 < E ∧ famTail Q E < (famR Q 1 : ℝ)

theorem famTailTerm_nonneg (Q : BinForm) (σ : ℝ) (k : ℕ) : 0 ≤ famTailTerm Q σ k := by
  unfold famTailTerm
  split_ifs
  · exact le_refl 0
  · exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) σ)

theorem famTailTerm_le (Q : BinForm) (σ : ℝ) (k : ℕ) : famTailTerm Q σ k ≤ (famR Q k : ℝ) / (k : ℝ) ^ σ := by
  unfold famTailTerm
  split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) σ)
  · exact le_refl _

theorem famTailTerm_summable {Q : BinForm} (hShape : FamShape Q) {σ : ℝ} (hσ : 1 < σ) :
    Summable (famTailTerm Q σ) :=
  Summable.of_nonneg_of_le (famTailTerm_nonneg Q σ) (famTailTerm_le Q σ) (hShape.famR_term_summable hσ)

theorem famTail_nonneg (Q : BinForm) (σ : ℝ) : 0 ≤ famTail Q σ :=
  tsum_nonneg (famTailTerm_nonneg Q σ)

/-- The tail is the whole series less its leading term. -/
theorem famTail_eq {Q : BinForm} (hShape : FamShape Q) {σ : ℝ} (hσ : 1 < σ) :
    famTail Q σ = ∑' k : ℕ, (famR Q k : ℝ) / (k : ℝ) ^ σ - (famR Q 1 : ℝ) := by
  have h1 := (hShape.famR_term_summable hσ).hasSum
  have h2 : HasSum (fun k : ℕ => if k = 1 then (famR Q 1 : ℝ) else 0) (famR Q 1 : ℝ) := hasSum_ite_eq 1 _
  have h3 := h1.sub h2
  have e : (fun k : ℕ => (famR Q k : ℝ) / (k : ℝ) ^ σ - if k = 1 then (famR Q 1 : ℝ) else 0) = famTailTerm Q σ := by
    funext k
    unfold famTailTerm
    by_cases hk : k = 1
    · subst hk
      simp
    · simp [hk]
  rw [e] at h3
  exact h3.tsum_eq

/-- The terms of the tail do not grow as `σ` moves right. -/
theorem famTailTerm_anti (Q : BinForm) {σ τ : ℝ} (h : σ ≤ τ) (k : ℕ) : famTailTerm Q τ k ≤ famTailTerm Q σ k := by
  unfold famTailTerm
  split_ifs with hk
  · exact le_refl 0
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp [famR_zero]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by linarith) σ)
        (Real.rpow_le_rpow_of_exponent_le hk1 h)

theorem famTail_anti {Q : BinForm} (hShape : FamShape Q) {σ τ : ℝ} (hσ : 1 < σ) (h : σ ≤ τ) :
    famTail Q τ ≤ famTail Q σ :=
  hasSum_le (famTailTerm_anti Q h) (famTailTerm_summable hShape (lt_of_lt_of_le hσ h)).hasSum
    (famTailTerm_summable hShape hσ).hasSum

/-- **An edge stays an edge to its right.** -/
theorem famEdge_mono {Q : BinForm} (hShape : FamShape Q) {E E' : ℝ} (hE : FamEdge Q E) (h : E ≤ E') :
    FamEdge Q E' :=
  ⟨lt_of_lt_of_le hE.1 h, (famTail_anti hShape hE.1 h).trans_lt hE.2⟩

/-- For `σ ≥ 3/2`, each term of the tail at `σ` is at most its term at `3/2` over `2^{σ − 3/2}`: `k^{σ − 3/2} ≥ 2^{σ − 3/2}` for
`k ≥ 2`. -/
theorem famTailTerm_le_half (Q : BinForm) {σ : ℝ} (hσ : 3 / 2 ≤ σ) (k : ℕ) :
    famTailTerm Q σ k ≤ famTailTerm Q (3 / 2) k / 2 ^ (σ - 3 / 2) := by
  have h2 : (0 : ℝ) < 2 ^ (σ - 3 / 2) := Real.rpow_pos_of_pos two_pos _
  unfold famTailTerm
  split_ifs with hk
  · simp
  · rcases (by omega : k = 0 ∨ 2 ≤ k) with h0 | h0
    · subst h0
      simp [famR_zero]
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h0
      have hk0 : (0 : ℝ) < k := by linarith
      have e : (k : ℝ) ^ σ = (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (σ - 3 / 2) := by
        rw [← Real.rpow_add hk0]
        congr 1
        ring
      have hp : (2 : ℝ) ^ (σ - 3 / 2) ≤ (k : ℝ) ^ (σ - 3 / 2) :=
        Real.rpow_le_rpow (by norm_num) hk2 (by linarith)
      have hq : (0 : ℝ) < (k : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk0 _
      rw [e, div_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hq h2) (mul_le_mul_of_nonneg_left hp hq.le)

/-- **The tail at `σ ≥ 3/2` is at most the tail at `3/2` over `2^{σ − 3/2}`** ([T](6)(i)). -/
theorem famTail_le_half {Q : BinForm} (hShape : FamShape Q) {σ : ℝ} (hσ : 3 / 2 ≤ σ) :
    famTail Q σ ≤ famTail Q (3 / 2) / 2 ^ (σ - 3 / 2) := by
  have hs : Summable (famTailTerm Q (3 / 2)) := famTailTerm_summable hShape (by norm_num)
  exact hasSum_le (famTailTerm_le_half Q hσ) (famTailTerm_summable hShape (by linarith)).hasSum
    (hs.hasSum.div_const (2 ^ (σ - 3 / 2)))

/-- **An edge of the form `3/2 + n`**, for every form `x² + xy + cy²`. -/
theorem exists_famEdge_nat {Q : BinForm} (hShape : FamShape Q) : ∃ n : ℕ, FamEdge Q (3 / 2 + n) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (famTail Q (3 / 2)) (by norm_num : (1 : ℝ) < 2)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨n, by linarith, ?_⟩
  have h1 : (1 : ℝ) ≤ famR Q 1 := by exact_mod_cast famR_one_pos hShape
  have hle := famTail_le_half hShape (σ := 3 / 2 + n) (by linarith)
  have e : (3 / 2 + (n : ℝ)) - 3 / 2 = (n : ℝ) := by ring
  rw [e, Real.rpow_natCast] at hle
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hlt : famTail Q (3 / 2) / 2 ^ n < 1 := (div_lt_one hp).mpr hn
  linarith

/-- **[T](1) THE EDGE**: every form `x² + xy + cy²`, `c ≥ 1`, has an edge: a real `E > 1` at which the terms after the leading one
sum to less than the leading one. -/
theorem exists_famEdge : (Q : BinForm) → FamShape Q → ∃ E : ℝ, FamEdge Q E := by
  intro Q hShape
  obtain ⟨n, hn⟩ := exists_famEdge_nat hShape
  exact ⟨_, hn⟩

/-- `|Z(s) − r(1)| ≤ tail(E)` on `Re s ≥ E`, for any `E > 1`. -/
theorem famZqFn_sub_le {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : 1 < E) (s : ℂ) (hs : E ≤ s.re) :
    ‖famZqFn Q hShape s - (famR Q 1 : ℂ)‖ ≤ famTail Q E := by
  have hs1 : 1 < s.re := by linarith
  have h1 : LSeriesSummable (fun k => (famR Q k : ℂ)) s := hShape.fam_summable s hs1
  have hone : LSeries.term (fun k => (famR Q k : ℂ)) s 1 = (famR Q 1 : ℂ) := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    show ((famR Q 1 : ℕ) : ℂ) / ((1 : ℕ) : ℂ) ^ s = _
    rw [Nat.cast_one, Complex.one_cpow, div_one]
  have h2 : HasSum (LSeries.term (fun k => (famR Q k : ℂ)) s) (LSeries (fun k => (famR Q k : ℂ)) s) := h1.hasSum
  have hE' : HasSum (fun k => LSeries.term (fun k => (famR Q k : ℂ)) s k - if k = 1 then (famR Q 1 : ℂ) else 0)
      (LSeries (fun k => (famR Q k : ℂ)) s - (famR Q 1 : ℂ)) :=
    h2.sub (hasSum_ite_eq (1 : ℕ) (famR Q 1 : ℂ))
  have hb' : ∀ k, ‖LSeries.term (fun k => (famR Q k : ℂ)) s k - (if k = 1 then (famR Q 1 : ℂ) else 0)‖
      ≤ famTailTerm Q E k := by
    intro k
    unfold famTailTerm
    by_cases hk : k = 1
    · subst hk
      rw [if_pos rfl, if_pos rfl, hone, sub_self, norm_zero]
    · rw [if_neg hk, if_neg hk, sub_zero, LSeries.norm_term_eq]
      by_cases h0 : k = 0
      · rw [if_pos h0]
        exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) E)
      · rw [if_neg h0]
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        have hq : 0 < (k : ℝ) ^ E := Real.rpow_pos_of_pos (by linarith) _
        have hp : (k : ℝ) ^ E ≤ (k : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hk1 hs
        have hn : ‖((famR Q k : ℕ) : ℂ)‖ = (famR Q k : ℝ) := Complex.norm_natCast _
        show ‖((famR Q k : ℕ) : ℂ)‖ / (k : ℝ) ^ s.re ≤ (famR Q k : ℝ) / (k : ℝ) ^ E
        rw [hn]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq hp
  have hn : ‖LSeries (fun k => (famR Q k : ℂ)) s - (famR Q 1 : ℂ)‖ ≤ famTail Q E := by
    rw [← hE'.tsum_eq]
    exact tsum_of_norm_bounded (famTailTerm_summable hShape hE).hasSum hb'
  rw [famZqFn_agrees hShape s hs1]
  exact hn

/-- `r(1) − tail(E) ≤ |Z(s)|` on `Re s ≥ E`, for any `E > 1`. -/
theorem famZqFn_norm_ge {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : 1 < E) (s : ℂ) (hs : E ≤ s.re) :
    (famR Q 1 : ℝ) - famTail Q E ≤ ‖famZqFn Q hShape s‖ := by
  have h := famZqFn_sub_le hShape hE s hs
  have h1 : ‖((famR Q 1 : ℕ) : ℂ)‖ = (famR Q 1 : ℝ) := Complex.norm_natCast _
  have h2 := norm_sub_norm_le ((famR Q 1 : ℕ) : ℂ) (famZqFn Q hShape s)
  rw [norm_sub_rev] at h
  linarith

/-- `|Z(s)| ≤ r(1) + tail(E)` on `Re s ≥ E`, for any `E > 1`. -/
theorem famZqFn_norm_le {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : 1 < E) (s : ℂ) (hs : E ≤ s.re) :
    ‖famZqFn Q hShape s‖ ≤ (famR Q 1 : ℝ) + famTail Q E := by
  have h := famZqFn_sub_le hShape hE s hs
  have h1 : ‖((famR Q 1 : ℕ) : ℂ)‖ = (famR Q 1 : ℝ) := Complex.norm_natCast _
  have h3 : ‖famZqFn Q hShape s‖ ≤ ‖famZqFn Q hShape s - ((famR Q 1 : ℕ) : ℂ)‖ + ‖((famR Q 1 : ℕ) : ℂ)‖ := by
    have h4 := norm_add_le (famZqFn Q hShape s - ((famR Q 1 : ℕ) : ℂ)) ((famR Q 1 : ℕ) : ℂ)
    rwa [sub_add_cancel] at h4
  linarith

/-- **No zero on `Re s ≥ E`** for an edge `E`. -/
theorem famZqFn_ne_zero_of_edge_le {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) (s : ℂ)
    (hs : E ≤ s.re) : famZqFn Q hShape s ≠ 0 := by
  intro h0
  have h := famZqFn_norm_ge hShape hE.1 s hs
  rw [h0, norm_zero] at h
  linarith [hE.2]

/-- **[T](2) THE HALF-PLANE WITH NO ZERO**: for every form `x² + xy + cy²`, every edge `E` of it and every `s` with `Re s ≥ E`,
`|Z(s) − r(1)| ≤ tail(E)`, `r(1) − tail(E) ≤ |Z(s)| ≤ r(1) + tail(E)` with `r(1) − tail(E) > 0`, and `Z(s) ≠ 0`. -/
theorem famZqFn_halfPlane {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) (s : ℂ) (hs : E ≤ s.re) :
    ‖famZqFn Q hShape s - (famR Q 1 : ℂ)‖ ≤ famTail Q E ∧ 0 < (famR Q 1 : ℝ) - famTail Q E ∧
      (famR Q 1 : ℝ) - famTail Q E ≤ ‖famZqFn Q hShape s‖ ∧ ‖famZqFn Q hShape s‖ ≤ (famR Q 1 : ℝ) + famTail Q E ∧
      famZqFn Q hShape s ≠ 0 :=
  ⟨famZqFn_sub_le hShape hE.1 s hs, sub_pos.mpr hE.2, famZqFn_norm_ge hShape hE.1 s hs, famZqFn_norm_le hShape hE.1 s hs,
    famZqFn_ne_zero_of_edge_le hShape hE s hs⟩

end ZQFamily
end Schema
end SIDEExplicitFormula
