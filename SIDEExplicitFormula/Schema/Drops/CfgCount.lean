/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Drops/CfgCount.lean
THIS PROGRAMME'S WORK (act b873, ruling (R483)(4)(a)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE COUNT OVER CARRIER AND MULTIPLICITY, AND THE ROW one_le_mult. The local count `B321.HCount` (RestBound.lean :44) of a zero
configuration is written here as `cfgCount`, a statement about a carrier and a multiplicity alone (`hcount_iff_cfgCount`, by the
definitions). `WeilConfigNoOneLe` is the structure of `WeilConfig` (Schema/Config.lean :24) with the field one_le_mult removed and
its count written as `cfgCount`; every `WeilConfig` gives one (`toNoOneLe`).

THE ROW one_le_mult -- WITNESS COMPILED (`drop_one_le_mult_witness`): two real points of the strip, each the other's reflection,
off the line, with multiplicity 0 and the arithmetic side 0. Every field but one_le_mult holds, positivity on classK holds, and
the strip form fails: the equivalence fails in the direction positivity ⟹ strip form. A point listed with multiplicity 0 is seen
by no test; the bound 1 ≤ mult is sharp. The witness is a configuration made for this row and is the zero set of no function.
Nothing here is about ζ or about a configuration some function's zeros give. Nothing here proves or refutes RH or GRH or locates
any zero.
-/
import SIDEExplicitFormula.Schema.Config

open Complex
open scoped ComplexOrder

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Drops

/-! ## The count over carrier and multiplicity -/

/-- The local count written over a carrier and a multiplicity alone. -/
def cfgCount (carrier : Set ℂ) (mult : ℂ → ℕ) (A₀ : ℝ) : Prop :=
  1 ≤ A₀ ∧ ∀ t : ℝ, ((∑ᶠ ρ ∈ carrier ∩ {ρ : ℂ | t < ρ.im ∧ ρ.im ≤ t + 1}, mult ρ : ℕ) : ℝ) ≤ A₀ * Real.log (|t| + 3)

/-- **IT IS THE COUNT.** The local count of a zero configuration is `cfgCount` of its carrier and its multiplicity. -/
theorem hcount_iff_cfgCount (Z : Zeta23.ZeroConfig) (A₀ : ℝ) : B321.HCount Z A₀ ↔ cfgCount Z.carrier Z.mult A₀ :=
  Iff.rfl

/-! ## The structure with one_le_mult removed -/

/-- A `WeilConfig` with the field one_le_mult removed and its count written over carrier and multiplicity. -/
structure WeilConfigNoOneLe where
  carrier : Set ℂ
  mult : ℂ → ℕ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, Zeta23.reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (Zeta23.reflect ρ) = mult ρ
  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite
  rhs : (ℝ → ℂ) → ℂ
  ef : ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k → (∀ x : ℝ, k (-x) = k x) →
    (∑' ρ : carrier, (mult ρ : ℂ) * Zeta23.paperFT k (Zeta23.gammaOf ρ)) = rhs k
  count : ∃ A₀ : ℝ, cfgCount carrier mult A₀
  target : Prop
  target_iff : target ↔ ∀ ρ ∈ carrier, ρ.re = 1 / 2

/-- **CONTROL: EVERY CONFIGURATION OF THE SCHEMA GIVES ONE**, keeping its carrier, multiplicity, arithmetic side and target,
its count by `hcount_iff_cfgCount`. -/
def toNoOneLe (C : WeilConfig) : WeilConfigNoOneLe where
  carrier := C.carrier
  mult := C.mult
  strip := C.strip
  reflect_mem := C.reflect_mem
  mult_reflect := C.mult_reflect
  finite_window := C.finite_window
  rhs := C.rhs
  ef := C.ef
  count := C.count.imp fun A₀ hA => (hcount_iff_cfgCount _ A₀).mp hA
  target := C.target
  target_iff := C.target_iff

/-- The map keeps the carrier. -/
theorem toNoOneLe_carrier (C : WeilConfig) : (toNoOneLe C).carrier = C.carrier := rfl

/-- The map keeps the multiplicity. -/
theorem toNoOneLe_mult (C : WeilConfig) : (toNoOneLe C).mult = C.mult := rfl

/-- The map keeps the arithmetic side. -/
theorem toNoOneLe_rhs (C : WeilConfig) : (toNoOneLe C).rhs = C.rhs := rfl

/-! ## The row one_le_mult: a witness -/

/-- The reflection of a real point. -/
theorem reflect_real (a : ℝ) : Zeta23.reflect (a : ℂ) = ((1 - a : ℝ) : ℂ) := by
  unfold Zeta23.reflect
  rw [Complex.conj_ofReal]
  push_cast
  ring

/-- The count of the multiplicity 0 over any carrier, with the constant 1. -/
theorem cfgCount_zero (S : Set ℂ) : cfgCount S (fun _ => 0) 1 := by
  unfold cfgCount
  refine ⟨le_rfl, fun t => ?_⟩
  have hl : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith [abs_nonneg t])
  simpa [finsum_mem_zero] using hl

/-- The carrier of the witness: the real points 1/4 and 3/4, each the other's reflection. -/
def pairCarrier : Set ℂ := {((1 / 4 : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ)}

theorem mem_pairCarrier (ρ : ℂ) : ρ ∈ pairCarrier ↔ ρ = ((1 / 4 : ℝ) : ℂ) ∨ ρ = ((3 / 4 : ℝ) : ℂ) := by
  rw [pairCarrier, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem pairCarrier_finite : pairCarrier.Finite := by
  rw [pairCarrier]
  exact Set.finite_insert.mpr (Set.finite_singleton _)

theorem quarter_mem : ((1 / 4 : ℝ) : ℂ) ∈ pairCarrier := (mem_pairCarrier _).mpr (Or.inl rfl)

/-- **THE WITNESS**: the pair, multiplicity 0, arithmetic side 0, target the strip form. -/
def noOneLeWitness : WeilConfigNoOneLe where
  carrier := pairCarrier
  mult := fun _ => 0
  strip := by
    intro ρ hρ
    rcases (mem_pairCarrier ρ).mp hρ with rfl | rfl
    · rw [Complex.ofReal_re]; norm_num
    · rw [Complex.ofReal_re]; norm_num
  reflect_mem := by
    intro ρ hρ
    rcases (mem_pairCarrier ρ).mp hρ with rfl | rfl
    · rw [reflect_real, mem_pairCarrier]
      exact Or.inr (congrArg Complex.ofReal (by norm_num))
    · rw [reflect_real, mem_pairCarrier]
      exact Or.inl (congrArg Complex.ofReal (by norm_num))
  mult_reflect := fun _ _ => rfl
  finite_window := fun _ _ => pairCarrier_finite.subset Set.inter_subset_left
  rhs := fun _ => 0
  ef := by
    intro k _ _ _
    simp
  count := ⟨1, cfgCount_zero _⟩
  target := ∀ ρ ∈ pairCarrier, ρ.re = 1 / 2
  target_iff := Iff.rfl

/-- **CONTROL: THE WITNESS LACKS THE ONE FIELD.** one_le_mult fails at it. -/
theorem noOneLeWitness_not_one_le_mult : ¬ ∀ ρ ∈ noOneLeWitness.carrier, 1 ≤ noOneLeWitness.mult ρ := by
  intro h
  have h1 := h _ quarter_mem
  change 1 ≤ 0 at h1
  exact absurd h1 (by norm_num)

/-- **THE ROW one_le_mult, WITNESS COMPILED.** A structure with every field of the schema's configuration but one_le_mult, at
which positivity on classK holds, the strip form fails and one_le_mult fails: the equivalence fails in the direction positivity ⟹
strip form. -/
theorem drop_one_le_mult_witness :
    ∃ C : WeilConfigNoOneLe, (∀ k : ℝ → ℂ, B321.classK k → 0 ≤ C.rhs k) ∧ (¬ ∀ ρ ∈ C.carrier, ρ.re = 1 / 2) ∧
      ¬ ∀ ρ ∈ C.carrier, 1 ≤ C.mult ρ := by
  refine ⟨noOneLeWitness, fun _ _ => le_rfl, ?_, noOneLeWitness_not_one_le_mult⟩
  intro h
  have h1 := h _ quarter_mem
  rw [Complex.ofReal_re] at h1
  norm_num at h1

end Drops
end Schema
end SIDEExplicitFormula
