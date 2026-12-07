/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Barrier.lean
THIS PROGRAMME'S WORK (act b783, ruling (R393)(4)(h)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE BARRIER AT ζ AND THE CONTROL: the theorem of Invariance Barriers in Analytic Number Theory, §2, which that paper proposes
for later Lean work. The general statement is SIDE-kernel's `derivability_barrier` (Kernel/Cascade/InvarianceBarrier.lean :60
at v1.9); the two kernels share no toolchain and neither requires the other, so `Derives` and `derivability_barrier` are
restated here with their bodies unchanged, in the form of ResidueDischarge.lean.
THE LIST: `Tools f` holds when `f` carries, with some coefficients `a` and some gamma factor `G` (a parameter), the properties
compiled at both functions: the series (the L-series of `a` summable on `Re s > 1` and equal to `f` there), the continuation
(`f` holomorphic off `1`), the functional equation `G s · f s = G (1 − s) · f (1 − s)` on the critical strip, real values on the
real axis off `1`, and the local count (a configuration of the widened class `WideConfig`, Schema/Wide/Config.lean :28, whose
carrier is the zeros of `f` off `0`, `1` and the negative integers, `LambdaQZeros f`, Schema/EpsteinZQ.lean :92, with
`Wide.HCount`). The agreement of two functions is that each carries the list; no relation separating two named functions is
stipulated.
AT ζ: Mathlib's `LSeriesSummable_one_iff` and `LSeries_one_eq_riemannZeta`, `differentiableAt_riemannZeta`,
`riemannZeta_def_of_ne_zero` with `completedRiemannZeta_one_sub` and the gamma factor `Gammaℝ`, and `riemannZeta_conj`; the
kernel's `Zeta23.RvM.zetaZeroConfig_local_count` on `zetaZeroConfig` read as a `WideConfig`, its carrier `LambdaQZeros
riemannZeta` by Mathlib's `riemannZeta_ne_zero_of_one_le_re` and the seam's `zeta_zero_re_nonpos` (Seam.lean :25).
AT THE CONTROL: `zq_continuation` (Schema/ZQ/Continuation.lean :221) with the gamma factor `(2π/√23)^{−s} Γ(s)`, and
`zq_count_holds` (Schema/ZQ/Count.lean :338) on `zqZeroConfig`.
THE STATEMENT: `Tools` holds of `riemannZeta` and of the control `zqFn`, and over the class of functions carrying the list,
`riemannZeta` does not derive "every zero of the configuration has real part 1/2", by `derivability_barrier` with
`zq_offline_zero` (Schema/ZQ/OffZero/SP4.lean :32). No property at ζ needed a statement Mathlib lacks, and none is entered as
a premise. Nothing here proves or refutes RH: a derivation from the list alone would hold at the control, where the conclusion
fails.
-/
import SIDEExplicitFormula.Seam
import SIDEExplicitFormula.Schema.ZQ.Continuation
import SIDEExplicitFormula.Schema.ZQ.Count
import SIDEExplicitFormula.Schema.ZQ.OffZero.SP4
import Zeta23.RvM.LocalCount
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet

open Complex

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Barrier

universe u

/-! ## The general statement, restated from SIDE-kernel (Kernel/Cascade/InvarianceBarrier.lean :50, :60 at v1.9) -/

/-- `x` *derives* `P` over the class `agree` when a derivation at `x` transports to every `agree`-related point
(SIDE-kernel's `InvarianceBarrier.Derives`, its body unchanged). -/
def Derives {α : Type u} (agree : α → α → Prop) (P : α → Prop) (x : α) : Prop :=
  ∀ z, agree x z → P z

/-- **The derivability barrier** (SIDE-kernel's `InvarianceBarrier.derivability_barrier`, its statement and proof unchanged):
one agreeing witness at which the target fails, and `x` does not derive the target over the class. -/
theorem derivability_barrier {α : Type u} {agree : α → α → Prop} {P : α → Prop} {x y : α}
    (h_agree : agree x y) (h_fail : ¬ P y) : ¬ Derives agree P x :=
  fun h_der => h_fail (h_der y h_agree)

/-! ## The list -/

/-- **The list with its parameters**, coefficients `a` and a gamma factor `G`: the series, the continuation, the functional
equation, real values on the real axis and the local count. -/
structure ToolsWith (a : ℕ → ℂ) (G : ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  summable : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s
  series : ∀ s : ℂ, 1 < s.re → f s = LSeries a s
  holomorphic : DifferentiableOn ℂ f {s : ℂ | s ≠ 1}
  functional_equation : ∀ s : ℂ, 0 < s.re → s.re < 1 → G s * f s = G (1 - s) * f (1 - s)
  real_on_real : ∀ x : ℝ, x ≠ 1 → (f (x : ℂ)).im = 0
  local_count : ∃ Z : WideConfig, Z.carrier = LambdaQZeros f ∧ ∃ A₀ : ℝ, Wide.HCount Z A₀

/-- **The list** `Tools f`: some coefficients and some gamma factor carry it. -/
def Tools (f : ℂ → ℂ) : Prop := ∃ (a : ℕ → ℂ) (G : ℂ → ℂ), ToolsWith a G f

/-- Two functions agree for the list when each carries it. -/
def ToolsAgree (f g : ℂ → ℂ) : Prop := Tools f ∧ Tools g

/-- The target: every zero of the configuration, `LambdaQZeros f`, has real part `1/2`. -/
def AllOnLine (f : ℂ → ℂ) : Prop := ∀ ρ ∈ LambdaQZeros f, ρ.re = 1 / 2

/-! ## At ζ -/

/-- `Zeta23.zetaZeroConfig` (the closed strip `0 ≤ Re ρ ≤ 1`) read as a configuration of the widened class. -/
def zetaWide : WideConfig where
  carrier := Zeta23.zetaZeroConfig.carrier
  mult := Zeta23.zetaZeroConfig.mult
  one_le_mult := Zeta23.zetaZeroConfig.one_le_mult
  strip := fun ρ h => by
    have hs := Zeta23.zetaZeroConfig.strip ρ h
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  reflect_mem := Zeta23.zetaZeroConfig.reflect_mem
  mult_reflect := Zeta23.zetaZeroConfig.mult_reflect
  finite_window := Zeta23.zetaZeroConfig.finite_window

/-- Its carrier is the zeros of ζ off `0`, `1` and the negative integers: a zero with real part at least `1` does not exist
(`riemannZeta_ne_zero_of_one_le_re`), and one with real part at most `0` is trivial (`B321.zeta_zero_re_nonpos`). -/
theorem zetaWide_carrier : zetaWide.carrier = LambdaQZeros riemannZeta := by
  have hc : zetaWide.carrier = {ρ | Zeta23.IsNontrivialZero ρ} := Zeta23.zetaZeroConfig_carrier
  rw [hc]
  ext ρ
  simp only [Set.mem_setOf_eq, LambdaQZeros, Zeta23.IsNontrivialZero]
  constructor
  · rintro ⟨hz, h0, h1⟩
    refine ⟨?_, ?_, ?_, hz⟩
    · rintro rfl
      simp at h0
    · rintro rfl
      simp at h1
    · intro n hn
      rw [hn] at h0
      simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.one_re] at h0
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · rintro ⟨_, _, hn, hz⟩
    refine ⟨hz, ?_, ?_⟩
    · by_contra hle
      push_neg at hle
      obtain ⟨n, hn'⟩ := SIDEExplicitFormula.B321.zeta_zero_re_nonpos ρ hz hle
      apply hn (2 * n + 1)
      rw [hn']
      push_cast
      ring
    · by_contra hle
      push_neg at hle
      exact riemannZeta_ne_zero_of_one_le_re hle hz

/-- **The list at ζ**, the coefficients `1` and the gamma factor `Gammaℝ`. -/
theorem tools_zeta : ToolsWith 1 Gammaℝ riemannZeta where
  summable := fun _ hs => LSeriesSummable_one_iff.mpr hs
  series := fun _ hs => (LSeries_one_eq_riemannZeta hs).symm
  holomorphic := fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  functional_equation := fun s h0 _ => by
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at h0
    have h1s : 0 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have h1s0 : 1 - s ≠ 0 := by
      intro h
      rw [h] at h1s
      simp at h1s
    have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
    have hG' : Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos h1s
    rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero h1s0, completedRiemannZeta_one_sub,
      ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hG, mul_div_cancel_left₀ _ hG']
  real_on_real := fun x _ => by
    have h := riemannZeta_conj (x : ℂ)
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  local_count := ⟨zetaWide, zetaWide_carrier, by
    obtain ⟨A₀, h1, h2⟩ := Zeta23.RvM.zetaZeroConfig_local_count
    refine ⟨A₀, h1, fun t => ?_⟩
    have e : Wide.N zetaWide t (t + 1) = Zeta23.zetaZeroConfig.N t (t + 1) := rfl
    rw [e]
    exact h2 t⟩

/-! ## At the control -/

/-- **The list at the control** `zqFn`, the coefficients `rQ` and the gamma factor `(2π/√23)^{−s} Γ(s)`. -/
theorem tools_control :
    ToolsWith (fun k => (SIDEExplicitFormula.Schema.rQ k : ℂ))
      (fun s => SIDEExplicitFormula.Schema.qBase ^ (-s) * Complex.Gamma s) SIDEExplicitFormula.Schema.ZQ.zqFn where
  summable := SIDEExplicitFormula.Schema.ZQ.zq_continuation.summable
  series := SIDEExplicitFormula.Schema.ZQ.zq_continuation.agrees
  holomorphic := SIDEExplicitFormula.Schema.ZQ.zq_continuation.holomorphic
  functional_equation := SIDEExplicitFormula.Schema.ZQ.zq_continuation.functional_equation
  real_on_real := SIDEExplicitFormula.Schema.ZQ.zq_continuation.real_on_real
  local_count := ⟨SIDEExplicitFormula.Schema.ZQ.zqZeroConfig, rfl, SIDEExplicitFormula.Schema.ZQ.zq_count_holds⟩

/-! ## The barrier -/

/-- **THE BARRIER AT ζ AND THE CONTROL.** The list holds of `riemannZeta` and of the control `zqFn`, and over the class of
functions carrying it `riemannZeta` does not derive "every zero of the configuration has real part `1/2`": the control carries
the list and has a zero off the line (`zq_offline_zero`). -/
theorem barrier_at_zeta :
    Tools riemannZeta ∧ Tools SIDEExplicitFormula.Schema.ZQ.zqFn ∧
      ¬ Derives ToolsAgree AllOnLine riemannZeta := by
  have hz : Tools riemannZeta := ⟨1, Gammaℝ, tools_zeta⟩
  have hq : Tools SIDEExplicitFormula.Schema.ZQ.zqFn := ⟨_, _, tools_control⟩
  refine ⟨hz, hq, derivability_barrier (y := SIDEExplicitFormula.Schema.ZQ.zqFn) ⟨hz, hq⟩ ?_⟩
  intro hall
  obtain ⟨ρ, hρ, hre⟩ := SIDEExplicitFormula.Schema.ZQ.OffZero.zq_offline_zero
  exact hre (hall ρ hρ)

/-! ## The list with the gamma factor in the paper's shape (act b785, ruling (R395)(4)(b))

As compiled above, `Tools` lets the gamma factor `G` be any function, and the zero function meets the functional equation, so
`barrier_at_zeta` is a statement about a list weaker than the list T of Invariance Barriers in Analytic Number Theory, §2. Here
`G` is confined to the two shapes the paper's T3 names: `q^(−s) · Gammaℝ s` or `q^(−s) · Γ(s)` for a positive real `q`.
`Gammaℝ s = π^(−s/2) Γ(s/2)` (Mathlib's `Gammaℝ_def`) stands as its own alternative. -/

/-- **The gamma factor's shape**: a positive real `q` with `G s = q^(−s) · Gammaℝ s` for every `s`, or `G s = q^(−s) · Γ(s)` for
every `s`. -/
def GammaShape (G : ℂ → ℂ) : Prop :=
  ∃ q : ℝ, 0 < q ∧
    ((∀ s : ℂ, G s = (q : ℂ) ^ (-s) * Gammaℝ s) ∨ (∀ s : ℂ, G s = (q : ℂ) ^ (-s) * Complex.Gamma s))

/-- **The list T** `ToolsT f`: some coefficients and some gamma factor of that shape carry `ToolsWith`. -/
def ToolsT (f : ℂ → ℂ) : Prop := ∃ (a : ℕ → ℂ) (G : ℂ → ℂ), GammaShape G ∧ ToolsWith a G f

/-- Two functions agree for the list T when each carries it. -/
def ToolsTAgree (f g : ℂ → ℂ) : Prop := ToolsT f ∧ ToolsT g

/-- ζ's gamma factor `Gammaℝ` has the shape, at `q = 1`. -/
theorem gammaShape_zeta : GammaShape Gammaℝ :=
  ⟨1, one_pos, Or.inl fun s => by rw [Complex.ofReal_one, Complex.one_cpow, one_mul]⟩

/-- The control's gamma factor `(2π/√23)^(−s) Γ(s)` has the shape, at `q = 2π/√23`. -/
theorem gammaShape_control :
    GammaShape (fun s => SIDEExplicitFormula.Schema.qBase ^ (-s) * Complex.Gamma s) :=
  ⟨SIDEExplicitFormula.Schema.ZQ.lam, SIDEExplicitFormula.Schema.ZQ.lam_pos, Or.inr fun _ => rfl⟩

/-- **THE BARRIER FOR THE LIST T.** The list T holds of `riemannZeta` and of the control `zqFn`, and over the class of functions
carrying it `riemannZeta` does not derive "every zero of the configuration has real part `1/2`": the control carries the list T
and has a zero off the line (`zq_offline_zero`). -/
theorem barrier_at_zeta_T :
    ToolsT riemannZeta ∧ ToolsT SIDEExplicitFormula.Schema.ZQ.zqFn ∧
      ¬ Derives ToolsTAgree AllOnLine riemannZeta := by
  have hz : ToolsT riemannZeta := ⟨1, Gammaℝ, gammaShape_zeta, tools_zeta⟩
  have hq : ToolsT SIDEExplicitFormula.Schema.ZQ.zqFn := ⟨_, _, gammaShape_control, tools_control⟩
  refine ⟨hz, hq, derivability_barrier (y := SIDEExplicitFormula.Schema.ZQ.zqFn) ⟨hz, hq⟩ ?_⟩
  intro hall
  obtain ⟨ρ, hρ, hre⟩ := SIDEExplicitFormula.Schema.ZQ.OffZero.zq_offline_zero
  exact hre (hall ρ hρ)

end Barrier
end Schema
end SIDEExplicitFormula
