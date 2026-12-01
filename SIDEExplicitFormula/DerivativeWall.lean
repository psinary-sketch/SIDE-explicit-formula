/-
SIDE-explicit-formula -- SIDEExplicitFormula/DerivativeWall.lean
THIS PROGRAMME'S WORK (act b774, ruling (R384)(4), clauses (L)(e) and (L)(f)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

From the navigator's draft of the derivative clause typed as a zero-free line for the derivative of zeta (26 and 27
November 2026, not compiled there), read as a proposal.

ROW 4, THE PENCIL. Two functions real on the line, `A` and `B`, and the member `A + lam * B`. At a point where `B` does
not vanish, the member and its derivative both vanish exactly when the Wronskian `A' * B - A * B'` vanishes there and
`lam = -A / B`, so the double zeros of every member are the zeros of one real function. Stated as real arithmetic at one
point: `wronskianAt`, `pencil_double_zero_iff`, `simple_zero_iff_wronskian_ne`.

FROM THE DRAFT'S OPENING SECTION: the point `linePt t` of the critical line and `SpiraStatement`, a definition (Spira's
statement on the line: a zero of the derivative of zeta on the line is a zero of zeta). The draft's five statements on the
premises `SpeiserStatement`, `SpiraStatement` and `RiemannHypothesis` are not taken here.

ROW 5, SPIRA'S STATEMENT ON THE LINE OUTSIDE ONE STRETCH. On the line, where zeta does not vanish, the real part of its
logarithmic derivative is minus the derivative of the Riemann-Siegel theta function (`re_logDeriv_zeta_linePt`, from
five vendored or Mathlib statements); that derivative is negative at 6.28 and positive at 6.30, each by a certificate
from the compiled series at abscissa 1/4 with the kernel's rational ends for Euler's constant and `log π`
(SIDEExplicitFormula/Window/LogConst.lean :42, :83), and monotone from 0; so a zero of the derivative of zeta on the line
that is not a zero of zeta lies at a height between 6.28 and 6.30 in absolute value (`deriv_zero_on_line_height`,
`spira_off_stretch`). By Spira's theorem (J. London Math. Soc. 44 (1969), 325-328, a source the record has not read at
its text) that hypothesis holds at no height. `spira_on_line` rests on the named premise `DerivNonzeroNearThetaMin`.

NOTHING HERE PROVES SIMPLICITY OR RH, OR LOCATES ANY ZERO.
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Zeta23.GammaFacts
import Zeta23.GammaFacts.Mu
import Zeta23.WeilEF.XiLogDeriv
import Zeta23.WeilEF.GammaRBracket
import Lc.LiCriterion.Basic
import SIDEExplicitFormula.Window.LogConst

noncomputable section

namespace SIDEExplicitFormula
namespace DerivativeWall

open Complex

/-- The point `1/2 + i t` of the critical line. -/
def linePt (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I

/-- **Spira's statement on the line**, as a definition: a zero of the derivative of `riemannZeta` on the critical line
is a zero of `riemannZeta`. -/
def SpiraStatement : Prop :=
  ∀ t : ℝ, deriv riemannZeta (linePt t) = 0 → riemannZeta (linePt t) = 0

/-! ## The pencil: where a member has a double zero on the line

Two functions real on the line, `A` and `B`, and the member `A + lam * B`. A point of the line where `B` does not
vanish is a double zero of the member exactly when the quotient `A / B` takes the value `-lam` there with derivative
zero; equivalently, when the Wronskian `A' * B - A * B'` vanishes there and `lam = -A / B`. So the double zeros of
every member are the zeros of one real function, and a pair of zeros leaving the line passes through one. -/

/-- The Wronskian of two real functions with given derivatives at a point. -/
def wronskianAt (a a' b b' : ℝ) : ℝ := a' * b - a * b'

/-- **The double zero of a member of the pencil**, as real arithmetic at one point: with `b ≠ 0`, the member and its
derivative both vanish exactly when the Wronskian vanishes and `lam = -a / b`. -/
theorem pencil_double_zero_iff (a a' b b' lam : ℝ) (hb : b ≠ 0) :
    (a + lam * b = 0 ∧ a' + lam * b' = 0) ↔ (wronskianAt a a' b b' = 0 ∧ lam = -a / b) := by
  unfold wronskianAt
  have hinv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  constructor
  · rintro ⟨h1, h2⟩
    have hlam : lam = -a / b := by
      rw [eq_div_iff hb]
      linarith
    refine ⟨?_, hlam⟩
    linear_combination b * h2 - b' * h1
  · rintro ⟨hw, hlam⟩
    subst hlam
    refine ⟨?_, ?_⟩
    · linear_combination (-a) * hinv
    · linear_combination b⁻¹ * hw - a' * hinv

/-- **A zero of `A` is simple exactly when the Wronskian does not vanish there**, where `B` does not vanish. -/
theorem simple_zero_iff_wronskian_ne (a' b b' : ℝ) (hb : b ≠ 0) :
    a' ≠ 0 ↔ wronskianAt 0 a' b b' ≠ 0 := by
  unfold wronskianAt
  simp only [zero_mul, sub_zero]
  exact ⟨fun h => mul_ne_zero h hb, fun h => left_ne_zero_of_mul h⟩

/-! ## Spira's statement on the line

The route named at `SpiraStatement`, written out as statements. One real function carries it: the derivative of the
Riemann-Siegel theta function, π times the vendored density `Zeta23.mu` (Zeta23/Defs.lean :99). Its monotonicity on the
heights from 0 is compiled in the vendored Zeta23 files, which are carried from their source and are not this programme's
work (`Zeta23.MuFields.mu_monotoneOn`, Zeta23/GammaFacts/Mu.lean :156; `Zeta23.mu_even`, Zeta23/GammaFacts.lean :76). It is
monotone and not strictly monotone as typed; the argument below needs no strictness. -/

/-- The derivative of the Riemann-Siegel theta function, as π times the vendored density. -/
def thetaDeriv (t : ℝ) : ℝ := Real.pi * Zeta23.mu t

theorem thetaDeriv_monotoneOn : MonotoneOn thetaDeriv (Set.Ici (0 : ℝ)) := fun _ h₁ _ h₂ h =>
  mul_le_mul_of_nonneg_left (Zeta23.MuFields.mu_monotoneOn h₁ h₂ h) Real.pi_pos.le

theorem thetaDeriv_even (t : ℝ) : thetaDeriv (-t) = thetaDeriv t := by
  unfold thetaDeriv; rw [Zeta23.mu_even]

/-! ### The identity on the line, from five compiled statements

Write `s = 1/2 + it`, `L` for the logarithmic derivative of the completed function, `G` for that of the gamma factor,
`Z` for that of zeta. On the line `1 - s` is the conjugate of `s`.
  (1) `L(s) = G(s) + Z(s)`              `Zeta23.WeilEF.logDeriv_completedZeta`, Zeta23/WeilEF/XiLogDeriv.lean :83
  (2) `L(1 - s) = G(1 - s) + Z(1 - s)`  the same, at the mirror point
  (3) `L(1 - s) = -L(s)`                `Zeta23.WeilEF.logDeriv_completedZeta_one_sub`, XiLogDeriv.lean :94
  (4) `Z(1 - s) = conj (Z(s))`          `LiCriterion.logDeriv_conj`, Vendored/Bulka/Lc/LiCriterion/Basic.lean :416, on
                                        Mathlib's `riemannZeta_conj`
  (5) `G(s) + G(1 - s) = Re ψ(1/4 + it/2) - log π`   `Zeta23.WeilEF.gammaR_bracket`, Zeta23/WeilEF/GammaRBracket.lean :114
Add (1) and (2) and use (3): `0 = G(s) + G(1 - s) + Z(s) + conj (Z(s)) = 2 θ'(t) + 2 Re Z(s)`. All five are vendored or
Mathlib's; none is this programme's work. -/

theorem linePt_re (t : ℝ) : (linePt t).re = 1 / 2 := by
  simp [linePt]

/-- On the line, `1 - s` is the conjugate of `s`. -/
theorem one_sub_linePt (t : ℝ) : 1 - linePt t = (starRingEnd ℂ) (linePt t) := by
  apply Complex.ext <;> simp [linePt] <;> norm_num

/-- Twice the derivative of theta, in the form `gammaR_bracket` prints. -/
theorem two_thetaDeriv (t : ℝ) :
    2 * thetaDeriv t = (Complex.digamma (1 / 4 + t / 2 * I)).re - Real.log Real.pi := by
  have harg : (1 / 4 + Complex.I * t / 2 : ℂ) = 1 / 4 + t / 2 * I := by ring
  unfold thetaDeriv Zeta23.mu
  rw [harg]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hinv : Real.pi * (2 * Real.pi)⁻¹ = 1 / 2 := by
    linear_combination (1 / 2 : ℝ) * mul_inv_cancel₀ hπ
  linear_combination (2 * (Complex.digamma (1 / 4 + t / 2 * I)).re - 2 * Real.log Real.pi) * hinv

/-- **On the line, where zeta does not vanish, the real part of its logarithmic derivative is minus `thetaDeriv`.** -/
theorem re_logDeriv_zeta_linePt (t : ℝ) (h : riemannZeta (linePt t) ≠ 0) :
    (deriv riemannZeta (linePt t) / riemannZeta (linePt t)).re = -thetaDeriv t := by
  have hre : (linePt t).re = 1 / 2 := linePt_re t
  have hs0 : linePt t ≠ 0 := fun h0 => by rw [h0] at hre; norm_num at hre
  have hs1 : linePt t ≠ 1 := fun h1 => by rw [h1] at hre; norm_num at hre
  have hbar : 1 - linePt t = (starRingEnd ℂ) (linePt t) := one_sub_linePt t
  have hbre : (1 - linePt t).re = 1 / 2 := by
    rw [Complex.sub_re, Complex.one_re, hre]; norm_num
  have hb1 : 1 - linePt t ≠ 1 := fun h1 => hs0 (by linear_combination -h1)
  have hzb : riemannZeta (1 - linePt t) ≠ 0 := by
    rw [hbar, _root_.riemannZeta_conj]; exact (map_ne_zero _).mpr h
  -- (1), (2), (3)
  have e1 := Zeta23.WeilEF.logDeriv_completedZeta (linePt t) hs1 h (by rw [hre]; norm_num)
  have e2 := Zeta23.WeilEF.logDeriv_completedZeta (1 - linePt t) hb1 hzb (by rw [hbre]; norm_num)
  have e3 := Zeta23.WeilEF.logDeriv_completedZeta_one_sub (linePt t) hs0 hs1
  -- (4)
  have e4 : logDeriv riemannZeta (1 - linePt t) = (starRingEnd ℂ) (logDeriv riemannZeta (linePt t)) := by
    rw [hbar]
    exact LiCriterion.logDeriv_conj (φ := riemannZeta) (fun z => _root_.riemannZeta_conj z) (linePt t)
  -- (5), with the two points in the form `gammaR_bracket` prints
  have hp : linePt t = 1 / 2 + t * I := rfl
  have hm : 1 - linePt t = 1 / 2 - t * I := by rw [hp]; ring
  have e5 : logDeriv Complex.Gammaℝ (linePt t) + logDeriv Complex.Gammaℝ (1 - linePt t)
      = ((2 * thetaDeriv t : ℝ) : ℂ) := by
    rw [hm, hp, Zeta23.WeilEF.gammaR_bracket t, two_thetaDeriv t]
  -- the sum
  have hsum : ((2 * thetaDeriv t : ℝ) : ℂ)
      + (logDeriv riemannZeta (linePt t) + (starRingEnd ℂ) (logDeriv riemannZeta (linePt t))) = 0 := by
    rw [← e5, ← e4]; linear_combination -e1 - e2 + e3
  have hfin := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re, Complex.zero_re] at hfin
  have hZ : (logDeriv riemannZeta (linePt t)).re = -thetaDeriv t := by linarith
  simpa only [logDeriv_apply] using hZ

/-! ### The two signs, as certificates

`thetaDeriv 6.28 < 0` and `0 < thetaDeriv 6.30`, each from the compiled series at abscissa 1/4
(`Zeta23.MuFields.re_digamma_vertical`, Mu.lean :95): thirty terms summed, the tail held between two telescoping
bounds, and the kernel's rational ends for Euler's constant and `log π` (`Window.gamma_bounds`, `Window.logPi_bounds`,
SIDEExplicitFormula/Window/LogConst.lean :42, :83). The numbers, read again by the act in exact rationals before this
file was dispatched: at 3.14 thirty terms ≤ 1.732225630, the tail ≤ 250471/18605000, the head 2500/99221; at 3.15 thirty
terms ≥ 1.735220410, the tail ≥ 151571/11349050, the head 50/1997. The tail: with `a = 1/4`, the function
`W(n) = a/(n + 1/2) + (t² − a²)/(2 (n + 1/2)²)` telescopes to the term's two leading orders, and `W(n) − W(n+1)` exceeds
the term at each `n ≥ 0`; taking `4/(n + 1/2)³` off `W` gives a function whose differences fall below the term from
`n = 30` on. Each of the two inequalities is one quotient of polynomials with nonnegative coefficients. -/

section Signs
open Filter Topology

/-- An upper bound for a series from a telescoping majorant of its tail. -/
theorem tsum_le_sum_add_of_telescope {f U : ℕ → ℝ} (hf : Summable f) {N : ℕ}
    (hU : ∀ n, N ≤ n → 0 ≤ U n) (h : ∀ n, N ≤ n → f n ≤ U n - U (n + 1)) :
    ∑' n, f n ≤ ∑ n ∈ Finset.range N, f n + U N := by
  have key : ∀ K : ℕ, ∑ n ∈ Finset.range (K + N), f n
      ≤ ∑ n ∈ Finset.range N, f n + U N - U (K + N) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hstep := h (K + N) (Nat.le_add_left N K)
      have e : K + 1 + N = (K + N) + 1 := by omega
      rw [e, Finset.sum_range_succ]
      linarith
  have hlim : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + N), f n) atTop (𝓝 (∑' n, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  refine le_of_tendsto' hlim fun K => ?_
  have h1 := key K
  have h2 := hU (K + N) (Nat.le_add_left N K)
  linarith

/-- A lower bound for a series from a telescoping minorant of its tail. -/
theorem sum_add_le_tsum_of_telescope {f V : ℕ → ℝ} (hf : Summable f) {N : ℕ}
    (hV : Tendsto V atTop (𝓝 0)) (h : ∀ n, N ≤ n → V n - V (n + 1) ≤ f n) :
    ∑ n ∈ Finset.range N, f n + V N ≤ ∑' n, f n := by
  have key : ∀ K : ℕ, ∑ n ∈ Finset.range N, f n + V N - V (K + N)
      ≤ ∑ n ∈ Finset.range (K + N), f n := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hstep := h (K + N) (Nat.le_add_left N K)
      have e : K + 1 + N = (K + N) + 1 := by omega
      rw [e, Finset.sum_range_succ]
      linarith
  have hlim : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + N), f n) atTop (𝓝 (∑' n, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  have hlimV : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range N, f n + V N - V (K + N)) atTop
      (𝓝 (∑ n ∈ Finset.range N, f n + V N - 0)) :=
    tendsto_const_nhds.sub (hV.comp (tendsto_add_atTop_nat N))
  have := le_of_tendsto_of_tendsto' hlimV hlim key
  simpa using this

/-- The summand of `re_digamma_vertical` at abscissa 1/4. -/
def psiTerm (t : ℝ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + t ^ 2)

/-- The telescoping function matched to the term's two leading orders. -/
def teleW (t : ℝ) (n : ℕ) : ℝ :=
  (1 / 4) / ((n : ℝ) + 1 / 2) + (t ^ 2 - 1 / 16) / (2 * ((n : ℝ) + 1 / 2) ^ 2)

/-- The same, lowered by a third-order term. -/
def teleV (t : ℝ) (n : ℕ) : ℝ := teleW t n - 4 / ((n : ℝ) + 1 / 2) ^ 3

theorem summable_psiTerm (t : ℝ) : Summable (psiTerm t) :=
  Zeta23.MuFields.summable_re_terms (a := 1 / 4) (by norm_num) (by norm_num) t

theorem re_digamma_quarter (t : ℝ) :
    (Complex.digamma ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * (t : ℂ))).re
      = -Real.eulerMascheroniConstant - (1 / 4) / ((1 / 4) ^ 2 + t ^ 2) + ∑' n, psiTerm t n :=
  Zeta23.MuFields.re_digamma_vertical (a := 1 / 4) (by norm_num) (by norm_num) t

/-- `thetaDeriv` as half of `Re ψ(1/4 + iτ/2) − log π`, in the form `re_digamma_quarter` prints. -/
theorem thetaDeriv_eq (τ : ℝ) :
    thetaDeriv τ = (1 / 2) * ((Complex.digamma ((((1 : ℝ) / 4 : ℝ) : ℂ)
        + Complex.I * ((τ / 2 : ℝ) : ℂ))).re - Real.log Real.pi) := by
  unfold thetaDeriv
  rw [Zeta23.MuFields.mu_eq]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hinv : Real.pi * (2 * Real.pi)⁻¹ = 1 / 2 := by
    linear_combination (1 / 2 : ℝ) * mul_inv_cancel₀ hπ
  linear_combination ((Complex.digamma ((((1 : ℝ) / 4 : ℝ) : ℂ)
      + Complex.I * ((τ / 2 : ℝ) : ℂ))).re - Real.log Real.pi) * hinv

set_option maxHeartbeats 1600000 in
/-- At 3.14 the term lies below the difference of `teleW`, at each index. -/
theorem psiTerm_le_tele (n : ℕ) :
    psiTerm (157 / 50) n ≤ teleW (157 / 50) n - teleW (157 / 50) (n + 1) := by
  have hx : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have key : teleW (157 / 50) n - teleW (157 / 50) (n + 1) - psiTerm (157 / 50) n
      = (297663 / 40000 * (n : ℝ) ^ 3 + 12446233091 / 100000000 * (n : ℝ) ^ 2
          + 22596418057 / 100000000 * (n : ℝ) + 10832329341 / 100000000)
        / (((n : ℝ) + 1) * (((n : ℝ) + 1 + 1 / 4) ^ 2 + (157 / 50) ^ 2)
            * ((n : ℝ) + 1 / 2) ^ 2 * ((n : ℝ) + 3 / 2) ^ 2) := by
    unfold teleW psiTerm
    push_cast
    field_simp <;> ring
  have hnn : 0 ≤ teleW (157 / 50) n - teleW (157 / 50) (n + 1) - psiTerm (157 / 50) n := by
    rw [key]; positivity
  linarith

theorem teleW_nonneg (n : ℕ) : 0 ≤ teleW (157 / 50) n := by
  unfold teleW
  have h : (0 : ℝ) ≤ (157 / 50) ^ 2 - 1 / 16 := by norm_num
  have hn : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  exact add_nonneg (div_nonneg (by norm_num) hn.le) (div_nonneg h (by positivity))

set_option maxHeartbeats 1600000 in
/-- At 3.15 the difference of `teleV` lies below the term, from index 30 on. -/
theorem tele_le_psiTerm (n : ℕ) (hn : 30 ≤ n) :
    teleV (63 / 20) n - teleV (63 / 20) (n + 1) ≤ psiTerm (63 / 20) n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have key : psiTerm (63 / 20) (30 + j) - (teleV (63 / 20) (30 + j) - teleV (63 / 20) (30 + j + 1))
      = (3609 / 800 * (j : ℝ) ^ 5 + 376144 / 625 * (j : ℝ) ^ 4 + 1255887559 / 40000 * (j : ℝ) ^ 3
          + 31750318127 / 40000 * (j : ℝ) ^ 2 + 3065681387633 / 320000 * (j : ℝ)
          + 6862462821493 / 160000)
        / (((j : ℝ) + 31) * (((j : ℝ) + 31 + 1 / 4) ^ 2 + (63 / 20) ^ 2)
            * ((j : ℝ) + 61 / 2) ^ 3 * ((j : ℝ) + 63 / 2) ^ 3) := by
    unfold teleV teleW psiTerm
    push_cast
    field_simp <;> ring
  have hnn : 0 ≤ psiTerm (63 / 20) (30 + j)
      - (teleV (63 / 20) (30 + j) - teleV (63 / 20) (30 + j + 1)) := by
    rw [key]; positivity
  linarith

theorem teleV_tendsto : Tendsto (teleV (63 / 20)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hinv : ∀ k : ℕ, k ≠ 0 →
      Tendsto (fun n : ℕ => (((n : ℝ) + 1 / 2) ^ k)⁻¹) atTop (𝓝 0) := fun k hk =>
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp h1)
  have h := (((hinv 1 one_ne_zero).const_mul (1 / 4 : ℝ)).add
      ((hinv 2 two_ne_zero).const_mul ((((63 / 20 : ℝ)) ^ 2 - 1 / 16) / 2))).sub
      ((hinv 3 (by norm_num)).const_mul (4 : ℝ))
  simp only [mul_zero, add_zero, sub_zero] at h
  refine h.congr fun n => ?_
  unfold teleV teleW
  have hn : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  field_simp <;> ring

set_option maxHeartbeats 3200000 in
/-- Thirty terms at 3.14, from above. The exact sum is a rational whose denominator has 186 digits. -/
theorem psiSum_314_le : ∑ n ∈ Finset.range 30, psiTerm (157 / 50) n ≤ 1.732225630 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, psiTerm]
  norm_num

set_option maxHeartbeats 3200000 in
/-- Thirty terms at 3.15, from below. The exact sum is a rational whose denominator has 114 digits. -/
theorem psiSum_315_ge : (1.735220410 : ℝ) ≤ ∑ n ∈ Finset.range 30, psiTerm (63 / 20) n := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, psiTerm]
  norm_num

theorem thetaDeriv_neg_at : thetaDeriv 6.28 < 0 := by
  have hγ : (36013583 / 62500000 : ℝ) < Real.eulerMascheroniConstant := by
    simpa [Window.gLo] using Window.gamma_bounds.1
  have hπ : (228945919 / 200000000 : ℝ) < Real.log Real.pi := by
    simpa [Window.pLo] using Window.logPi_bounds.1
  have hsum := tsum_le_sum_add_of_telescope (summable_psiTerm (157 / 50)) (N := 30)
    (fun n _ => teleW_nonneg n) (fun n _ => psiTerm_le_tele n)
  have hS := psiSum_314_le
  have hU : teleW (157 / 50) 30 = 250471 / 18605000 := by unfold teleW; norm_num
  have hh : (1 / 4 : ℝ) / ((1 / 4) ^ 2 + (157 / 50) ^ 2) = 2500 / 99221 := by norm_num
  rw [thetaDeriv_eq, show ((6.28 / 2 : ℝ)) = 157 / 50 by norm_num, re_digamma_quarter, hh]
  rw [hU] at hsum
  linarith

theorem thetaDeriv_pos_at : 0 < thetaDeriv 6.30 := by
  have hγ : Real.eulerMascheroniConstant < (144553833 / 250000000 : ℝ) := by
    simpa [Window.gHi] using Window.gamma_bounds.2
  have hπ : Real.log Real.pi < (1144730079 / 1000000000 : ℝ) := by
    simpa [Window.pHi] using Window.logPi_bounds.2
  have hsum := sum_add_le_tsum_of_telescope (summable_psiTerm (63 / 20)) (N := 30)
    teleV_tendsto (fun n hn => tele_le_psiTerm n hn)
  have hS := psiSum_315_ge
  have hV : teleV (63 / 20) 30 = 151571 / 11349050 := by unfold teleV teleW; norm_num
  have hh : (1 / 4 : ℝ) / ((1 / 4) ^ 2 + (63 / 20) ^ 2) = 50 / 1997 := by norm_num
  rw [thetaDeriv_eq, show ((6.30 / 2 : ℝ)) = 63 / 20 by norm_num, re_digamma_quarter, hh]
  rw [hV] at hsum
  linarith

end Signs

/-- `thetaDeriv` vanishes at no height outside a short enclosure of its one positive zero and the mirror of it. -/
theorem thetaDeriv_ne_zero_of_abs_not_mem {t : ℝ} (ht : |t| ∉ Set.Icc (6.28 : ℝ) 6.30) : thetaDeriv t ≠ 0 := by
  have key : ∀ u : ℝ, 0 ≤ u → u ∉ Set.Icc (6.28 : ℝ) 6.30 → thetaDeriv u ≠ 0 := by
    intro u hu hmem
    rcases lt_or_ge u 6.28 with h | h
    · exact (lt_of_le_of_lt (thetaDeriv_monotoneOn hu (by norm_num : (0 : ℝ) ≤ 6.28) h.le) thetaDeriv_neg_at).ne
    · have h' : (6.30 : ℝ) < u := by
        by_contra hc; exact hmem ⟨h, not_lt.mp hc⟩
      exact (lt_of_lt_of_le thetaDeriv_pos_at
        (thetaDeriv_monotoneOn (by norm_num : (0 : ℝ) ≤ 6.30) hu h'.le)).ne'
  rcases le_total 0 t with h | h
  · exact key t h (by rwa [abs_of_nonneg h] at ht)
  · rw [← thetaDeriv_even]; exact key (-t) (by linarith) (by rwa [abs_of_nonpos h] at ht)

/-- **WITH NO PREMISE**: a zero of the derivative on the line that is not a zero of zeta lies at a height between
6.28 and 6.30 in absolute value. By Spira's theorem its hypothesis holds at no height. -/
theorem deriv_zero_on_line_height (t : ℝ) (hd : deriv riemannZeta (linePt t) = 0)
    (hz : riemannZeta (linePt t) ≠ 0) : |t| ∈ Set.Icc (6.28 : ℝ) 6.30 := by
  by_contra hmem
  have h := re_logDeriv_zeta_linePt t hz
  rw [hd, zero_div, Complex.zero_re] at h
  exact thetaDeriv_ne_zero_of_abs_not_mem hmem (by linarith)

/-- **Spira's statement on the line, outside one stretch.** The same content as `deriv_zero_on_line_height`, in the
form a reader should meet it: by Spira's theorem the hypothesis `ζ' = 0 ∧ ζ ≠ 0` holds at no height, so the statement
above is not about zeros that exist; it is Spira's implication proved at each height outside 6.28 to 6.30. -/
theorem spira_off_stretch (t : ℝ) (ht : |t| ∉ Set.Icc (6.28 : ℝ) 6.30)
    (hd : deriv riemannZeta (linePt t) = 0) : riemannZeta (linePt t) = 0 := by
  by_contra hz
  exact ht (deriv_zero_on_line_height t hd hz)

/-- **NAMED NUMERICAL PREMISE**: the derivative of zeta has no zero on the short stretch of the line that the
enclosure leaves. To be discharged by a certified enclosure of `ζ'` there. In Hardy's real function `Z`: on the line
`ζ' = (−i Z' − θ' Z)·e^{−iθ}`, so `ζ'` vanishes at a height exactly when `Z'` and `θ' Z` both vanish there, and the
premise holds wherever `Z' ≠ 0`. -/
def DerivNonzeroNearThetaMin : Prop :=
  ∀ t : ℝ, |t| ∈ Set.Icc (6.28 : ℝ) 6.30 → deriv riemannZeta (linePt t) ≠ 0

/-- **Spira's statement on the line**, on the one numerical premise. -/
theorem spira_on_line (hnum : DerivNonzeroNearThetaMin) : SpiraStatement := by
  intro t hd
  by_contra hz
  exact hnum t (deriv_zero_on_line_height t hd hz) hd

end DerivativeWall
end SIDEExplicitFormula
