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
SINCE ACT b808 ((R418)(4)(a), [T](2)): THE LEADING VALUE `m = famLead Q` (FamLead.lean) TAKES THE PLACE OF 1, in the normal form of
[T](7)(iv): the tail's term is `r(k)·(m/k)^σ` off `k = m` (at `m = 1` the term `r(k)·(1/k)^σ`, which is `r(k)/k^σ`), so that the tail is
`m^σ·∑ r(k)/k^σ − r(m)` (`famTail_eq`); an edge is a real `E > 1` with `tail(E) < r(m)`; every form has one, with no hypothesis that it
represents 1, the terms after the leading one falling by the ratio `(m + 1)/m` in the place of 2 (`famTail_le_half`, `exists_famEdge_nat`);
on `Re s = σ ≥ E`: `|m^s·Z(s) − r(m)| ≤ tail(E)`, `r(m) − tail(E) ≤ m^σ·|Z(s)|`, `|Z(s)| ≤ r(m) + tail(E)` since `m^σ ≥ 1`, and
`Z(s) ≠ 0`. Each statement stands under its name in the place of v0.59's; at `m = 1` each reads as at v0.59.
-/
import SIDEExplicitFormula.Schema.ZQ.FamRealAxis

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- The term of the tail at `σ`: `r(k)·(m/k)^σ` off the leading value `k = m`, and `0` at `k = m`. -/
def famTailTerm (Q : BinForm) (σ : ℝ) (k : ℕ) : ℝ :=
  if k = famLead Q then 0 else (famR Q k : ℝ) * ((famLead Q : ℝ) / (k : ℝ)) ^ σ

/-- **The tail** at `σ`: the series of the terms after the leading one, each over the leading value's power. -/
def famTail (Q : BinForm) (σ : ℝ) : ℝ := ∑' k : ℕ, famTailTerm Q σ k

/-- **An edge** of the form: a real `E > 1` at which the tail is less than the count at the leading value. -/
def FamEdge (Q : BinForm) (E : ℝ) : Prop := 1 < E ∧ famTail Q E < (famR Q (famLead Q) : ℝ)

theorem famTailTerm_nonneg (Q : BinForm) (σ : ℝ) (k : ℕ) : 0 ≤ famTailTerm Q σ k := by
  unfold famTailTerm
  split_ifs
  · exact le_refl 0
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) σ)

theorem famTailTerm_le (Q : BinForm) (σ : ℝ) (k : ℕ) :
    famTailTerm Q σ k ≤ (famLead Q : ℝ) ^ σ * ((famR Q k : ℝ) / (k : ℝ) ^ σ) := by
  unfold famTailTerm
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) σ)
      (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) σ))
  · apply le_of_eq
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

theorem famTailTerm_summable {Q : BinForm} (hShape : FamShape Q) {σ : ℝ} (hσ : 1 < σ) :
    Summable (famTailTerm Q σ) :=
  Summable.of_nonneg_of_le (famTailTerm_nonneg Q σ) (famTailTerm_le Q σ)
    ((hShape.famR_term_summable hσ).mul_left ((famLead Q : ℝ) ^ σ))

theorem famTail_nonneg (Q : BinForm) (σ : ℝ) : 0 ≤ famTail Q σ :=
  tsum_nonneg (famTailTerm_nonneg Q σ)

/-- The tail is the whole series times the leading value's power, less the leading term. -/
theorem famTail_eq {Q : BinForm} (hShape : FamShape Q) {σ : ℝ} (hσ : 1 < σ) :
    famTail Q σ = (famLead Q : ℝ) ^ σ * ∑' k : ℕ, (famR Q k : ℝ) / (k : ℝ) ^ σ - (famR Q (famLead Q) : ℝ) := by
  have h1 := (hShape.famR_term_summable hσ).hasSum.mul_left ((famLead Q : ℝ) ^ σ)
  have h2 : HasSum (fun k : ℕ => if k = famLead Q then (famR Q (famLead Q) : ℝ) else 0) (famR Q (famLead Q) : ℝ) :=
    hasSum_ite_eq (famLead Q) _
  have h3 := h1.sub h2
  have hp : (famLead Q : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos (famLead_pos_real Q) σ).ne'
  have e : (fun k : ℕ => (famLead Q : ℝ) ^ σ * ((famR Q k : ℝ) / (k : ℝ) ^ σ) -
      if k = famLead Q then (famR Q (famLead Q) : ℝ) else 0) = famTailTerm Q σ := by
    funext k
    unfold famTailTerm
    by_cases hk : k = famLead Q
    · rw [if_pos hk, if_pos hk, hk, mul_div_cancel₀ _ hp, sub_self]
    · rw [if_neg hk, if_neg hk, sub_zero, Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
  rw [e] at h3
  exact h3.tsum_eq

/-- The terms of the tail do not grow as `σ` moves right: `m/k ≤ 1` where `r(k) ≠ 0`. -/
theorem famTailTerm_anti (Q : BinForm) {σ τ : ℝ} (h : σ ≤ τ) (k : ℕ) : famTailTerm Q τ k ≤ famTailTerm Q σ k := by
  unfold famTailTerm
  split_ifs with hk
  · exact le_refl 0
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [famR_eq_zero_of_lt_famLead hlt]
      simp
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
      have hle : (famLead Q : ℝ) ≤ k := by exact_mod_cast hgt.le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (div_pos (famLead_pos_real Q) hk0) ((div_le_one hk0).mpr hle) h)
        (Nat.cast_nonneg _)

theorem famTail_anti {Q : BinForm} (hShape : FamShape Q) {σ τ : ℝ} (hσ : 1 < σ) (h : σ ≤ τ) :
    famTail Q τ ≤ famTail Q σ :=
  hasSum_le (famTailTerm_anti Q h) (famTailTerm_summable hShape (lt_of_lt_of_le hσ h)).hasSum
    (famTailTerm_summable hShape hσ).hasSum

/-- **An edge stays an edge to its right.** -/
theorem famEdge_mono {Q : BinForm} (hShape : FamShape Q) {E E' : ℝ} (hE : FamEdge Q E) (h : E ≤ E') :
    FamEdge Q E' :=
  ⟨lt_of_lt_of_le hE.1 h, (famTail_anti hShape hE.1 h).trans_lt hE.2⟩

/-- For `σ ≥ 3/2`, each term of the tail at `σ` is at most its term at `3/2` over `q^{σ − 3/2}`, `q = (m + 1)/m`: for `k ≥ m + 1`,
`(m/k)·q = (m + 1)/k ≤ 1`. -/
theorem famTailTerm_le_half (Q : BinForm) {σ : ℝ} (hσ : 3 / 2 ≤ σ) (k : ℕ) :
    famTailTerm Q σ k ≤ famTailTerm Q (3 / 2) k / famLeadRatio Q ^ (σ - 3 / 2) := by
  have hq : (0 : ℝ) < famLeadRatio Q ^ (σ - 3 / 2) := Real.rpow_pos_of_pos (famLeadRatio_pos Q) _
  rw [le_div_iff₀ hq]
  unfold famTailTerm
  split_ifs with hk
  · simp
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [famR_eq_zero_of_lt_famLead hlt]
      simp
    · have hm := famLead_pos_real Q
      have hm' : (famLead Q : ℝ) ≠ 0 := hm.ne'
      have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
      have hk1 : (famLead Q : ℝ) + 1 ≤ k := by exact_mod_cast hgt
      have hx : (0 : ℝ) ≤ (famLead Q : ℝ) / k := (div_pos hm hk0).le
      have e : ((famLead Q : ℝ) / k) ^ σ =
          ((famLead Q : ℝ) / k) ^ (3 / 2 : ℝ) * ((famLead Q : ℝ) / k) ^ (σ - 3 / 2) := by
        rw [← Real.rpow_add (div_pos hm hk0)]
        congr 1
        ring
      have e2 : ((famLead Q : ℝ) / k) ^ (σ - 3 / 2) * famLeadRatio Q ^ (σ - 3 / 2) =
          ((famLead Q : ℝ) / k * famLeadRatio Q) ^ (σ - 3 / 2) :=
        (Real.mul_rpow hx (famLeadRatio_pos Q).le).symm
      have e3 : (famLead Q : ℝ) / k * famLeadRatio Q = ((famLead Q : ℝ) + 1) / k := by
        unfold famLeadRatio
        rw [div_mul_div_comm, mul_comm (famLead Q : ℝ) ((famLead Q : ℝ) + 1), mul_div_mul_right _ _ hm']
      have h1 : ((famLead Q : ℝ) / k * famLeadRatio Q) ^ (σ - 3 / 2) ≤ 1 := by
        rw [e3]
        exact Real.rpow_le_one (by positivity) ((div_le_one hk0).mpr hk1) (by linarith)
      have hA : (0 : ℝ) ≤ (famR Q k : ℝ) * ((famLead Q : ℝ) / k) ^ (3 / 2 : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx _)
      calc (famR Q k : ℝ) * ((famLead Q : ℝ) / k) ^ σ * famLeadRatio Q ^ (σ - 3 / 2)
          = (famR Q k : ℝ) * ((famLead Q : ℝ) / k) ^ (3 / 2 : ℝ) *
              (((famLead Q : ℝ) / k) ^ (σ - 3 / 2) * famLeadRatio Q ^ (σ - 3 / 2)) := by
            rw [e]
            ring
        _ = (famR Q k : ℝ) * ((famLead Q : ℝ) / k) ^ (3 / 2 : ℝ) *
              ((famLead Q : ℝ) / k * famLeadRatio Q) ^ (σ - 3 / 2) := by rw [e2]
        _ ≤ (famR Q k : ℝ) * ((famLead Q : ℝ) / k) ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 hA
        _ = (famR Q k : ℝ) * ((famLead Q : ℝ) / k) ^ (3 / 2 : ℝ) := mul_one _

/-- **The tail at `σ ≥ 3/2` is at most the tail at `3/2` over `q^{σ − 3/2}`**, `q = (m + 1)/m` ([T](6)(i); at `m = 1`, `q = 2`). -/
theorem famTail_le_half {Q : BinForm} (hShape : FamShape Q) {σ : ℝ} (hσ : 3 / 2 ≤ σ) :
    famTail Q σ ≤ famTail Q (3 / 2) / famLeadRatio Q ^ (σ - 3 / 2) := by
  have hs : Summable (famTailTerm Q (3 / 2)) := famTailTerm_summable hShape (by norm_num)
  exact hasSum_le (famTailTerm_le_half Q hσ) (famTailTerm_summable hShape (by linarith)).hasSum
    (hs.hasSum.div_const (famLeadRatio Q ^ (σ - 3 / 2)))

/-- **An edge of the form `3/2 + n`**, for every form, with no hypothesis that it represents 1. -/
theorem exists_famEdge_nat {Q : BinForm} (hShape : FamShape Q) : ∃ n : ℕ, FamEdge Q (3 / 2 + n) := by
  have h1 : (1 : ℝ) ≤ famR Q (famLead Q) := by exact_mod_cast famR_famLead_pos Q
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (famTail Q (3 / 2)) (one_lt_famLeadRatio Q)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨n, by linarith, ?_⟩
  have hle := famTail_le_half hShape (σ := 3 / 2 + n) (by linarith)
  have e : (3 / 2 + (n : ℝ)) - 3 / 2 = (n : ℝ) := by ring
  rw [e, Real.rpow_natCast] at hle
  have hp : (0 : ℝ) < famLeadRatio Q ^ n := pow_pos (famLeadRatio_pos Q) n
  have hlt : famTail Q (3 / 2) / famLeadRatio Q ^ n < 1 := (div_lt_one hp).mpr hn
  linarith

/-- **[T](1) THE EDGE**: every form has an edge: a real `E > 1` at which the terms after the leading one sum to less than the leading
one. -/
theorem exists_famEdge : (Q : BinForm) → FamShape Q → ∃ E : ℝ, FamEdge Q E := by
  intro Q hShape
  obtain ⟨n, hn⟩ := exists_famEdge_nat hShape
  exact ⟨_, hn⟩

/-- `|m^s·Z(s) − r(m)| ≤ tail(E)` on `Re s ≥ E`, for any `E > 1`. -/
theorem famZqFn_sub_le {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : 1 < E) (s : ℂ) (hs : E ≤ s.re) :
    ‖(famLead Q : ℂ) ^ s * famZqFn Q hShape s - (famR Q (famLead Q) : ℂ)‖ ≤ famTail Q E := by
  have hs1 : 1 < s.re := by linarith
  have hm := famLead_pos_real Q
  have hm0 : famLead Q ≠ 0 := (famLead_pos Q).ne'
  have hc : (famLead Q : ℂ) ^ s ≠ 0 := by
    intro h
    have h' := Complex.norm_natCast_cpow_of_pos (famLead_pos Q) s
    rw [h, norm_zero] at h'
    exact (Real.rpow_pos_of_pos hm s.re).ne' h'.symm
  have h1 : LSeriesSummable (fun k => (famR Q k : ℂ)) s := hShape.fam_summable s hs1
  have h2 : HasSum (LSeries.term (fun k => (famR Q k : ℂ)) s) (LSeries (fun k => (famR Q k : ℂ)) s) := h1.hasSum
  have hE' : HasSum (fun k => (famLead Q : ℂ) ^ s * LSeries.term (fun k => (famR Q k : ℂ)) s k -
      if k = famLead Q then (famR Q (famLead Q) : ℂ) else 0)
      ((famLead Q : ℂ) ^ s * LSeries (fun k => (famR Q k : ℂ)) s - (famR Q (famLead Q) : ℂ)) :=
    (h2.mul_left ((famLead Q : ℂ) ^ s)).sub (hasSum_ite_eq (famLead Q) (famR Q (famLead Q) : ℂ))
  have hb' : ∀ k, ‖(famLead Q : ℂ) ^ s * LSeries.term (fun k => (famR Q k : ℂ)) s k -
      (if k = famLead Q then (famR Q (famLead Q) : ℂ) else 0)‖ ≤ famTailTerm Q E k := by
    intro k
    unfold famTailTerm
    by_cases hk : k = famLead Q
    · rw [if_pos hk, if_pos hk, hk, LSeries.term_of_ne_zero hm0]
      show ‖(famLead Q : ℂ) ^ s * (((famR Q (famLead Q) : ℕ) : ℂ) / ((famLead Q : ℕ) : ℂ) ^ s) -
        ((famR Q (famLead Q) : ℕ) : ℂ)‖ ≤ 0
      rw [mul_div_cancel₀ _ hc, sub_self, norm_zero]
    · rw [if_neg hk, if_neg hk, sub_zero, norm_mul, LSeries.norm_term_eq]
      by_cases h0 : k = 0
      · rw [if_pos h0, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) E)
      · rw [if_neg h0]
        show ‖(famLead Q : ℂ) ^ s‖ * (‖((famR Q k : ℕ) : ℂ)‖ / (k : ℝ) ^ s.re) ≤
          (famR Q k : ℝ) * ((famLead Q : ℝ) / (k : ℝ)) ^ E
        rw [Complex.norm_natCast_cpow_of_pos (famLead_pos Q) s, Complex.norm_natCast]
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · rw [famR_eq_zero_of_lt_famLead hlt]
          simp
        · have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
          have hle : (famLead Q : ℝ) ≤ k := by exact_mod_cast hgt.le
          have e : (famLead Q : ℝ) ^ s.re * ((famR Q k : ℝ) / (k : ℝ) ^ s.re) =
              (famR Q k : ℝ) * ((famLead Q : ℝ) / k) ^ s.re := by
            rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge (div_pos hm hk0) ((div_le_one hk0).mpr hle) hs) (Nat.cast_nonneg _)
  have hn : ‖(famLead Q : ℂ) ^ s * LSeries (fun k => (famR Q k : ℂ)) s - (famR Q (famLead Q) : ℂ)‖ ≤ famTail Q E := by
    rw [← hE'.tsum_eq]
    exact tsum_of_norm_bounded (famTailTerm_summable hShape hE).hasSum hb'
  rw [famZqFn_agrees hShape s hs1]
  exact hn

/-- `r(m) − tail(E) ≤ m^σ·|Z(s)|` on `Re s = σ ≥ E`, for any `E > 1`. -/
theorem famZqFn_norm_ge {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : 1 < E) (s : ℂ) (hs : E ≤ s.re) :
    (famR Q (famLead Q) : ℝ) - famTail Q E ≤ (famLead Q : ℝ) ^ s.re * ‖famZqFn Q hShape s‖ := by
  have h := famZqFn_sub_le hShape hE s hs
  have h1 : ‖((famR Q (famLead Q) : ℕ) : ℂ)‖ = (famR Q (famLead Q) : ℝ) := Complex.norm_natCast _
  have h3 : ‖(famLead Q : ℂ) ^ s * famZqFn Q hShape s‖ = (famLead Q : ℝ) ^ s.re * ‖famZqFn Q hShape s‖ := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (famLead_pos Q) s]
  have h2 := norm_sub_norm_le ((famR Q (famLead Q) : ℕ) : ℂ) ((famLead Q : ℂ) ^ s * famZqFn Q hShape s)
  rw [norm_sub_rev] at h
  linarith

/-- `|Z(s)| ≤ r(m) + tail(E)` on `Re s ≥ E`, for any `E > 1`: `m^σ ≥ 1`. -/
theorem famZqFn_norm_le {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : 1 < E) (s : ℂ) (hs : E ≤ s.re) :
    ‖famZqFn Q hShape s‖ ≤ (famR Q (famLead Q) : ℝ) + famTail Q E := by
  have h := famZqFn_sub_le hShape hE s hs
  have h1 : ‖((famR Q (famLead Q) : ℕ) : ℂ)‖ = (famR Q (famLead Q) : ℝ) := Complex.norm_natCast _
  have h3 : ‖(famLead Q : ℂ) ^ s * famZqFn Q hShape s‖ = (famLead Q : ℝ) ^ s.re * ‖famZqFn Q hShape s‖ := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (famLead_pos Q) s]
  have h4 : ‖(famLead Q : ℂ) ^ s * famZqFn Q hShape s‖ ≤
      ‖(famLead Q : ℂ) ^ s * famZqFn Q hShape s - ((famR Q (famLead Q) : ℕ) : ℂ)‖ +
        ‖((famR Q (famLead Q) : ℕ) : ℂ)‖ := by
    have h5 := norm_add_le ((famLead Q : ℂ) ^ s * famZqFn Q hShape s - ((famR Q (famLead Q) : ℕ) : ℂ))
      ((famR Q (famLead Q) : ℕ) : ℂ)
    rwa [sub_add_cancel] at h5
  have h6 : (1 : ℝ) ≤ (famLead Q : ℝ) ^ s.re := Real.one_le_rpow (one_le_famLead_real Q) (by linarith)
  have h7 : ‖famZqFn Q hShape s‖ ≤ (famLead Q : ℝ) ^ s.re * ‖famZqFn Q hShape s‖ :=
    le_mul_of_one_le_left (norm_nonneg _) h6
  linarith

/-- **No zero on `Re s ≥ E`** for an edge `E`. -/
theorem famZqFn_ne_zero_of_edge_le {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) (s : ℂ)
    (hs : E ≤ s.re) : famZqFn Q hShape s ≠ 0 := by
  intro h0
  have h := famZqFn_norm_ge hShape hE.1 s hs
  rw [h0, norm_zero, mul_zero] at h
  linarith [hE.2]

/-- **[T](2) THE HALF-PLANE WITH NO ZERO**: for every form, every edge `E` of it and every `s` with `Re s = σ ≥ E`, with `m` the leading
value: `|m^s·Z(s) − r(m)| ≤ tail(E)`, `r(m) − tail(E) ≤ m^σ·|Z(s)|` and `|Z(s)| ≤ r(m) + tail(E)` with `r(m) − tail(E) > 0`, and
`Z(s) ≠ 0`. -/
theorem famZqFn_halfPlane {Q : BinForm} (hShape : FamShape Q) {E : ℝ} (hE : FamEdge Q E) (s : ℂ) (hs : E ≤ s.re) :
    ‖(famLead Q : ℂ) ^ s * famZqFn Q hShape s - (famR Q (famLead Q) : ℂ)‖ ≤ famTail Q E ∧
      0 < (famR Q (famLead Q) : ℝ) - famTail Q E ∧
      (famR Q (famLead Q) : ℝ) - famTail Q E ≤ (famLead Q : ℝ) ^ s.re * ‖famZqFn Q hShape s‖ ∧
      ‖famZqFn Q hShape s‖ ≤ (famR Q (famLead Q) : ℝ) + famTail Q E ∧
      famZqFn Q hShape s ≠ 0 :=
  ⟨famZqFn_sub_le hShape hE.1 s hs, sub_pos.mpr hE.2, famZqFn_norm_ge hShape hE.1 s hs, famZqFn_norm_le hShape hE.1 s hs,
    famZqFn_ne_zero_of_edge_le hShape hE s hs⟩

end ZQFamily
end Schema
end SIDEExplicitFormula
