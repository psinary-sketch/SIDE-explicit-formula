/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/Family.lean
THIS PROGRAMME'S WORK (act b791, ruling (R401)(4)(c), the order W-ORD-ZQ-FAMILY) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE FAMILY'S STATEMENT AS A DEFINITION, WITH ITS INSTANCE AT THE CONTROL. A form is a triple of integers `(a, b, c)` with `a > 0` and
`b² − 4ac < 0`, read as `Q(m, n) = am² + bmn + cn²`; its representation numbers `famR Q k` count the pairs of integers with `Q = k`
(`famR Q 0 := 0`, the origin excluded); its lattice sum `famZ Q` is their L-series; its gamma base is `2π/√|D|`. The predicates of
Schema/EpsteinZQ.lean :80 (`ZQContinuation`), :99 (`ZQZeros`), :127 (`ZQExplicitFormula`) and :137 (`ZQPremises`) are written again here
with the form a parameter, by the answers of relay data/b791_family_plan.txt to the three design points:
  ONE (the least value of the form): the logarithmic derivative's series and the explicit formula are asked of the forms that represent 1
    (`famR Q 1 ≠ 0`), where the recursion for the coefficients has its start; the continuation, the zeros and the count of every form.
  TWO (the half-plane with no zero): the configuration's strip is a parameter of the form, `1 − edge < Re ρ < edge` (`FamConfig`, the
    fields of `WideConfig`, Schema/Wide/Config.lean :28-:38, with its two numbers `−1/2`, `3/2` replaced by `1 − edge`, `edge`); the
    logarithmic derivative's series is asked on some right half-plane `σ₁ ≤ Re s`, its abscissa a witness of the form.
  THREE (the theta inversion by the shape of the form): nothing here; it is the build's, by tier.
`FamilyStatement` quantifies over every positive definite binary form. THIS FILE PROVES ITS BODY AT THE CONTROL: `familyBody_control`
proves its body at `(1, 1, 6)` from the theorems at the tag v0.49 (zq_continuation, zq_zeros, zq_count_holds, zq_premises'
logarithmic derivative, zq_explicitFormula), each transported along `famR control = rQ`. SINCE THE TAG v0.60 THE STATEMENT IS A THEOREM,
`familyStatement_holds` (Schema/ZQ/EF/FamStatement.lean :43), at every form. Nothing here locates a zero or proves RH or GRH.
-/
import SIDEExplicitFormula.Schema.ZQ.EF.Main

open Complex

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

open B321

/-! ### The form, its representation numbers, its lattice sum and its gamma base -/

/-- **A positive definite binary form** `(a, b, c)`: `Q(m, n) = am² + bmn + cn²` with `a > 0` and discriminant `b² − 4ac < 0`. -/
structure BinForm where
  a : ℤ
  b : ℤ
  c : ℤ
  a_pos : 0 < a
  disc_neg : b ^ 2 - 4 * a * c < 0

namespace BinForm

/-- The discriminant `D = b² − 4ac`. -/
def disc (Q : BinForm) : ℤ := Q.b ^ 2 - 4 * Q.a * Q.c

/-- The form's value at `(m, n)`. -/
def eval (Q : BinForm) (m n : ℤ) : ℤ := Q.a * m ^ 2 + Q.b * m * n + Q.c * n ^ 2

end BinForm

/-- **The control** `(1, 1, 6)`: `x² + xy + 6y²`, discriminant `−23`. -/
def control : BinForm := ⟨1, 1, 6, by norm_num, by norm_num⟩

/-- **The representation numbers** `r_Q(k)`: for `k ≥ 1` the number of pairs of integers with `Q = k`; `r_Q(0) := 0`. -/
def famR (Q : BinForm) (k : ℕ) : ℕ :=
  if k = 0 then 0 else Set.ncard {p : ℤ × ℤ | Q.eval p.1 p.2 = (k : ℤ)}

/-- **The lattice sum** `Z_Q(s) = Σ r_Q(k) k^{−s}`, as Mathlib's `LSeries`. -/
def famZ (Q : BinForm) (s : ℂ) : ℂ := LSeries (fun k => (famR Q k : ℂ)) s

/-- **The gamma base** `2π/√|D|`. -/
def famBase (Q : BinForm) : ℂ := ((2 * Real.pi / Real.sqrt (-(Q.disc : ℝ)) : ℝ) : ℂ)

/-! ### EpsteinZQ.lean :80, the continuation and the functional equation, the form a parameter -/

/-- `ZQContinuation` (Schema/EpsteinZQ.lean :80) with the form a parameter. -/
structure FamContinuation (Q : BinForm) (zq : ℂ → ℂ) : Prop where
  summable : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun k => (famR Q k : ℂ)) s
  agrees : ∀ s : ℂ, 1 < s.re → zq s = famZ Q s
  holomorphic : DifferentiableOn ℂ zq {s : ℂ | s ≠ 1}
  functional_equation : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    famBase Q ^ (-s) * Complex.Gamma s * zq s = famBase Q ^ (-(1 - s)) * Complex.Gamma (1 - s) * zq (1 - s)
  real_on_real : ∀ x : ℝ, x ≠ 1 → (zq (x : ℂ)).im = 0

/-! ### Design point two: the configuration with its strip a parameter -/

/-- **The family's configuration**: the fields of `WideConfig` (Schema/Wide/Config.lean :28-:38) with the strip's two numbers a
parameter, `1 − edge < Re ρ < edge`. -/
structure FamConfig where
  edge : ℝ
  carrier : Set ℂ
  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 1 - edge < ρ.re ∧ ρ.re < edge
  reflect_mem : ∀ ρ ∈ carrier, Zeta23.reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (Zeta23.reflect ρ) = mult ρ
  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

/-- A widened configuration read as the family's, at `edge = 3/2`. -/
def ofWide (Z : WideConfig) : FamConfig where
  edge := 3 / 2
  carrier := Z.carrier
  mult := Z.mult
  one_le_mult := Z.one_le_mult
  strip := fun ρ h => ⟨by have := (Z.strip ρ h).1; linarith, (Z.strip ρ h).2⟩
  reflect_mem := Z.reflect_mem
  mult_reflect := Z.mult_reflect
  finite_window := Z.finite_window

/-- `Wide.window` over the family's configuration. -/
def famWindow (Z : FamConfig) (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}

/-- `Wide.N` over the family's configuration. -/
def famN (Z : FamConfig) (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ famWindow Z T₁ T₂, Z.mult ρ

/-- `Wide.HCount` over the family's configuration. -/
def famHCount (Z : FamConfig) (A₀ : ℝ) : Prop :=
  1 ≤ A₀ ∧ ∀ t : ℝ, (famN Z t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)

/-! ### EpsteinZQ.lean :99, the zeros, over the family's configuration -/

/-- `ZQZeros` (Schema/EpsteinZQ.lean :99) over the family's configuration; the carrier `LambdaQZeros zq`, which names no form. -/
structure FamZeros (zq : ℂ → ℂ) (Z : FamConfig) : Prop where
  carrier_eq : Z.carrier = LambdaQZeros zq
  mult_order : ∀ ρ ∈ Z.carrier, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧ ∀ᶠ z in nhds ρ, zq z = (z - ρ) ^ Z.mult ρ * g z

/-! ### EpsteinZQ.lean :127, the explicit formula, the form a parameter -/

/-- `zeroSideQ` over the family's configuration. -/
def famZeroSide (Z : FamConfig) (k : ℝ → ℂ) : ℂ :=
  ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * Zeta23.paperFT k (Zeta23.gammaOf ρ)

/-- `bracketQ` with the form's gamma base: `2 Re ψ(1/2 + ir) − 2 log(2π/√|D|)`. -/
def famBracket (Q : BinForm) (r : ℝ) : ℝ :=
  2 * (Complex.digamma (1 / 2 + Complex.I * (r : ℂ))).re - 2 * Real.log (2 * Real.pi / Real.sqrt (-(Q.disc : ℝ)))

/-- `archTermQ` with the form's bracket. -/
def famArch (Q : BinForm) (k : ℝ → ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ r : ℝ, Zeta23.paperFT k r * (famBracket Q r : ℂ)

/-- `ZQExplicitFormula` (Schema/EpsteinZQ.lean :127) with the form a parameter, over the family's configuration. -/
structure FamExplicitFormula (Q : BinForm) (Z : FamConfig) (c : ℕ → ℝ) : Prop where
  ef : ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k → (∀ x : ℝ, k (-x) = k x) →
    famZeroSide Z k = poleTerm k - primeTermQ c k + famArch Q k

/-! ### EpsteinZQ.lean :137, the bundle, and the family's statement -/

/-- **The body of the family's statement at one form** (`ZQPremises`, Schema/EpsteinZQ.lean :137, with the form a parameter, by design
points one and two): a function `zq` and a configuration `Z` with the continuation, the zeros and the local count; and, where the form
represents 1, coefficients `c` with the logarithmic derivative's series on some right half-plane and the explicit formula. -/
def FamilyBody (Q : BinForm) : Prop :=
  ∃ zq : ℂ → ℂ, ∃ Z : FamConfig, FamContinuation Q zq ∧ FamZeros zq Z ∧ (∃ A₀ : ℝ, famHCount Z A₀) ∧
    (famR Q 1 ≠ 0 → ∃ c : ℕ → ℝ,
      (∃ σ₁ : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → LSeries (fun n => (c n : ℂ)) s = -(deriv zq s / zq s)) ∧
      FamExplicitFormula Q Z c)

/-- **THE FAMILY'S STATEMENT** (W-ORD-ZQ-FAMILY), a definition: its body at every positive definite binary form. Stated here; proved in
this file at the control (`familyBody_control`) and at every form in Schema/ZQ/EF/FamStatement.lean :43 (`familyStatement_holds`). -/
def FamilyStatement : Prop := ∀ Q : BinForm, FamilyBody Q

/-! ### The control: the family's objects at `(1, 1, 6)` are the control's -/

theorem control_eval (m n : ℤ) : control.eval m n = Q0form m n := by
  simp only [BinForm.eval, control, Q0form]
  ring

theorem control_disc : (-(control.disc : ℝ)) = 23 := by
  norm_num [BinForm.disc, control]

theorem famSet_control {k : ℕ} (hk : k ≠ 0) :
    {p : ℤ × ℤ | control.eval p.1 p.2 = (k : ℤ)} = ↑(ZQ.boxF k) := by
  ext p
  rw [Set.mem_setOf_eq, control_eval, Finset.mem_coe, ZQ.boxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  exact ⟨fun h => ⟨ZQ.mem_box hk h, h⟩, fun h => h.2⟩

theorem famR_control (k : ℕ) : famR control k = rQ k := by
  by_cases hk : k = 0
  · subst hk
    simp [famR, rQ]
  · rw [famR, if_neg hk, famSet_control hk, Set.ncard_coe_finset, ZQ.rQ_eq_card hk]

theorem famR_control_fun : famR control = rQ := funext famR_control

theorem famZ_control : famZ control = ZQ := by
  funext s
  unfold famZ ZQ
  rw [famR_control_fun]

theorem famBase_control : famBase control = qBase := by
  unfold famBase qBase
  rw [control_disc]

theorem famBracket_control : famBracket control = bracketQ := by
  funext r
  unfold famBracket bracketQ
  rw [control_disc]

theorem famArch_control : famArch control = archTermQ := by
  funext k
  unfold famArch archTermQ
  rw [famBracket_control]

/-- `ZQContinuation` at the control, read as the family's. -/
theorem famContinuation_control : FamContinuation control ZQ.zqFn := by
  have h := ZQ.zq_continuation
  refine ⟨?_, ?_, h.holomorphic, ?_, h.real_on_real⟩
  · intro s hs
    rw [famR_control_fun]
    exact h.summable s hs
  · intro s hs
    rw [famZ_control]
    exact h.agrees s hs
  · intro s h0 h1
    rw [famBase_control]
    exact h.functional_equation s h0 h1

/-- **THE FAMILY'S BODY HOLDS AT THE CONTROL** `(1, 1, 6)`, from the theorems at the tag v0.49: the continuation (zq_continuation), the
zeros (zq_zeros) on the configuration zqZeroConfig read at `edge = 3/2`, the count (zq_count_holds), the logarithmic derivative's series
on `3/2 ≤ Re s` (zq_premises) and the explicit formula (zq_explicitFormula) with the coefficients cQ. -/
theorem familyBody_control : FamilyBody control := by
  unfold FamilyBody
  refine ⟨ZQ.zqFn, ofWide ZQ.zqZeroConfig, famContinuation_control,
    ⟨ZQ.zq_zeros.carrier_eq, ZQ.zq_zeros.mult_order⟩, ?_, ?_⟩
  · obtain ⟨A₀, hA⟩ := ZQ.zq_count_holds
    exact ⟨A₀, hA⟩
  · intro _
    refine ⟨fun n => ZQ.cQ n, ⟨3 / 2, ZQ.EF.zq_premises.logDeriv⟩, ⟨fun k hk hs he => ?_⟩⟩
    rw [famArch_control]
    exact ZQ.EF.zq_explicitFormula.ef k hk hs he

end ZQFamily
end Schema
end SIDEExplicitFormula
