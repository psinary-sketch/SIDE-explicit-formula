/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/FamPair.lean
THIS PROGRAMME'S WORK (act b871, ruling (R481)(4)(a), [T](1)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE FAMILY'S READING OF A CONFIGURATION OF THE SCHEMA, AND THE SUM OF TWO CONFIGURATIONS OF THE FAMILY. [T](1)(i) (`ofWeil`): a
configuration `C` of the schema (`WeilConfig`, Schema/Config.lean :24) read as the family's (`FamConfig`, Schema/ZQ/Family.lean :82) at
the edge `3/2`, with the carrier and the multiplicity of `C`; its zero side is `C`'s (`ofWeil_zeroSide`), a count for `C` is a count for
it with the same constant (`ofWeil_count_of`), and on even `k ∈ C_c²` its zero side is `C.rhs k` (`ofWeil_ef`). [T](1)(ii) (`famJoin`):
for two configurations of the family, the configuration with the larger edge, the union of the carriers and the two multiplicities
added, each read on its own carrier (`famOn`), as Product.lean :44 to :74 builds the schema's sum. [T](1)(iii) (`famJoin_N`,
`famJoin_count`): the count of the sum is the two counts added, and the two constants add. [T](1)(iv) (`famJoin_zeroSide`): with a count
for each, the zero side of the sum is the two zero sides added, each summable by `famZero_sum_summable` (Schema/ZQ/EF/FamZeroSum.lean
:94). [T](1)(v) (`famJoin_productLemma`): with a count for each, the zero side of the sum is at least `0` at every member of classK
exactly when each of the two is, in the order of `ℂ`; it binds the two configurations and a count for each and nothing else, and is
proved by the family's criterion (`fam_config_criterion`, Schema/ZQ/Criterion/Halves.lean :65) at the sum and at each of the two.
THE CONTROLS ([T](6)(i) to (iii)), each named a control: the family's sum of two readings returns the schema's sum (`famJoin_ofWeil`,
Product.lean :142); the reading returns the schema's criterion (`ofWeil_criterion`), at `field23Config` the instance of
Schema/Field23.lean :77 reached a second way (`ofWeil_field23`); and the doubling (`famJoin_self_carrier`, `famJoin_self_mult`,
`famJoin_self_iff`), in the form of Doubling.lean :26, :30 and :38.
Every statement is over arbitrary configurations or at the field's configuration as the kernel defines it; no theorem here takes a
hypothesis that is a statement about a function. Nothing here identifies a configuration with the zeros of an L-function, nothing here
locates a zero of any function, and nothing here proves or refutes the Riemann Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Product
import SIDEExplicitFormula.Schema.ZQ.Criterion.Halves
import SIDEExplicitFormula.Schema.ZQ.EF.FamZeroSum
import SIDEExplicitFormula.Schema.Field23
import SIDEExplicitFormula.Schema.Converse

open Complex
open Classical

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

open B321

/-! ### [T](1)(i) The reading of a configuration of the schema -/

/-- **[T](1)(i) THE READING**: a configuration of the schema read as the family's at the edge `3/2`; the strip `0 ≤ Re ρ ≤ 1` lies inside
`−1/2 < Re ρ < 3/2`, and the other fields are `C`'s own. -/
def ofWeil (C : WeilConfig) : FamConfig where
  edge := 3 / 2
  carrier := C.carrier
  mult := C.mult
  one_le_mult := C.one_le_mult
  strip := fun ρ h => ⟨by have := (C.strip ρ h).1; linarith, by have := (C.strip ρ h).2; linarith⟩
  reflect_mem := C.reflect_mem
  mult_reflect := C.mult_reflect
  finite_window := C.finite_window

theorem ofWeil_edge (C : WeilConfig) : (ofWeil C).edge = 3 / 2 := rfl

theorem ofWeil_carrier (C : WeilConfig) : (ofWeil C).carrier = C.carrier := rfl

theorem ofWeil_mult (C : WeilConfig) (ρ : ℂ) : (ofWeil C).mult ρ = C.mult ρ := rfl

/-- **[T](1)(i)**: the zero side of the reading is `C`'s, the two being one expression. -/
theorem ofWeil_zeroSide (C : WeilConfig) (k : ℝ → ℂ) : famZeroSide (ofWeil C) k = zeroSide_cfg C k := rfl

/-- The count of the reading on every window is `C`'s. -/
theorem ofWeil_N (C : WeilConfig) (T₁ T₂ : ℝ) : famN (ofWeil C) T₁ T₂ = C.N T₁ T₂ := rfl

/-- **[T](1)(i)**: a count for `C` is a count for its reading with the same constant. -/
theorem ofWeil_count_of (C : WeilConfig) {A₀ : ℝ} (h : HCount C.toZeroConfig A₀) : famHCount (ofWeil C) A₀ :=
  ⟨h.1, fun t => by rw [ofWeil_N]; exact h.2 t⟩

/-- **[T](1)(i)**: the reading has a count. -/
theorem ofWeil_count (C : WeilConfig) : ∃ A₀ : ℝ, famHCount (ofWeil C) A₀ := by
  obtain ⟨A₀, h⟩ := C.count
  exact ⟨A₀, ofWeil_count_of C h⟩

/-- **[T](1)(i)**: on even `k ∈ C_c²` the zero side of the reading is `C.rhs k`. -/
theorem ofWeil_ef (C : WeilConfig) (k : ℝ → ℂ) (hk : ContDiff ℝ 2 k) (hs : HasCompactSupport k) (he : ∀ x : ℝ, k (-x) = k x) :
    famZeroSide (ofWeil C) k = C.rhs k := by
  rw [ofWeil_zeroSide]
  exact C.ef k hk hs he

/-! ### [T](1)(ii) The sum of two configurations of the family -/

/-- A configuration's carrier is closed under the reflection both ways. -/
theorem famReflect_mem_iff (Z : FamConfig) (ρ : ℂ) : Zeta23.reflect ρ ∈ Z.carrier ↔ ρ ∈ Z.carrier := by
  constructor
  · intro h
    have h' := Z.reflect_mem _ h
    rwa [Product.reflect_reflect] at h'
  · exact Z.reflect_mem ρ

/-- **A configuration's multiplicity read on its own carrier** (zero off it). -/
def famOn (Z : FamConfig) (ρ : ℂ) : ℕ := if ρ ∈ Z.carrier then Z.mult ρ else 0

theorem famOn_of_mem {Z : FamConfig} {ρ : ℂ} (h : ρ ∈ Z.carrier) : famOn Z ρ = Z.mult ρ := if_pos h

theorem famOn_reflect (Z : FamConfig) (ρ : ℂ) : famOn Z (Zeta23.reflect ρ) = famOn Z ρ := by
  unfold famOn
  by_cases h : ρ ∈ Z.carrier
  · rw [if_pos ((famReflect_mem_iff Z ρ).mpr h), if_pos h, Z.mult_reflect ρ h]
  · rw [if_neg (fun h' => h ((famReflect_mem_iff Z ρ).mp h')), if_neg h]

/-- **The multiplicity of the sum**: the two multiplicities added, each on its own carrier. -/
def famJoinMult (Z₁ Z₂ : FamConfig) (ρ : ℂ) : ℕ := famOn Z₁ ρ + famOn Z₂ ρ

/-- **[T](1)(ii) THE SUM OF TWO CONFIGURATIONS OF THE FAMILY**: the larger edge, the union of the carriers, the multiplicities added. -/
def famJoin (Z₁ Z₂ : FamConfig) : FamConfig where
  edge := max Z₁.edge Z₂.edge
  carrier := Z₁.carrier ∪ Z₂.carrier
  mult := famJoinMult Z₁ Z₂
  one_le_mult := fun ρ hρ => by
    unfold famJoinMult famOn
    rcases hρ with h | h
    · rw [if_pos h]
      exact le_trans (Z₁.one_le_mult ρ h) (Nat.le_add_right _ _)
    · rw [if_pos h]
      exact le_trans (Z₂.one_le_mult ρ h) (Nat.le_add_left _ _)
  strip := fun ρ hρ => by
    have m₁ := le_max_left Z₁.edge Z₂.edge
    have m₂ := le_max_right Z₁.edge Z₂.edge
    rcases hρ with h | h
    · have s := Z₁.strip ρ h
      exact ⟨by linarith [s.1], by linarith [s.2]⟩
    · have s := Z₂.strip ρ h
      exact ⟨by linarith [s.1], by linarith [s.2]⟩
  reflect_mem := fun ρ hρ =>
    hρ.elim (fun h => Or.inl (Z₁.reflect_mem ρ h)) (fun h => Or.inr (Z₂.reflect_mem ρ h))
  mult_reflect := fun ρ _ => by
    unfold famJoinMult
    rw [famOn_reflect Z₁ ρ, famOn_reflect Z₂ ρ]
  finite_window := fun T₁ T₂ => by
    rw [Set.union_inter_distrib_right]
    exact (Z₁.finite_window T₁ T₂).union (Z₂.finite_window T₁ T₂)

/-- **[T](1)(ii)**: the edge of the sum is the larger edge. -/
theorem famJoin_edge (Z₁ Z₂ : FamConfig) : (famJoin Z₁ Z₂).edge = max Z₁.edge Z₂.edge := rfl

/-- **[T](1)(ii)**: the carrier of the sum is the union. -/
theorem famJoin_carrier (Z₁ Z₂ : FamConfig) : (famJoin Z₁ Z₂).carrier = Z₁.carrier ∪ Z₂.carrier := rfl

/-- **[T](1)(ii)**: the multiplicity of the sum is the two added, each read on its own carrier. -/
theorem famJoin_mult (Z₁ Z₂ : FamConfig) (ρ : ℂ) : (famJoin Z₁ Z₂).mult ρ = famOn Z₁ ρ + famOn Z₂ ρ := rfl

/-! ### [T](1)(iii) The count of the sum -/

/-- **[T](1)(iii)**: on every window of heights the count of the sum is the two counts added. -/
theorem famJoin_N (Z₁ Z₂ : FamConfig) (T₁ T₂ : ℝ) :
    famN (famJoin Z₁ Z₂) T₁ T₂ = famN Z₁ T₁ T₂ + famN Z₂ T₁ T₂ := by
  unfold famN
  rw [finsum_mem_def, finsum_mem_def, finsum_mem_def]
  have h1 : (Function.support ((famWindow Z₁ T₁ T₂).indicator Z₁.mult)).Finite :=
    (Z₁.finite_window T₁ T₂).subset Set.support_indicator_subset
  have h2 : (Function.support ((famWindow Z₂ T₁ T₂).indicator Z₂.mult)).Finite :=
    (Z₂.finite_window T₁ T₂).subset Set.support_indicator_subset
  rw [← finsum_add_distrib h1 h2]
  congr 1
  funext ρ
  simp only [Set.indicator_apply, famWindow, famJoin, famJoinMult, famOn, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
  by_cases a : ρ ∈ Z₁.carrier <;> by_cases b : ρ ∈ Z₂.carrier <;>
    by_cases c : (T₁ < ρ.im ∧ ρ.im ≤ T₂) <;> simp [a, b, c]

/-- **[T](1)(iii)**: a count for `Z₁` at `A₁` and a count for `Z₂` at `A₂` give a count for the sum at `A₁ + A₂`. -/
theorem famJoin_count {Z₁ Z₂ : FamConfig} {A₁ A₂ : ℝ} (h₁ : famHCount Z₁ A₁) (h₂ : famHCount Z₂ A₂) :
    famHCount (famJoin Z₁ Z₂) (A₁ + A₂) := by
  refine ⟨by linarith [h₁.1, h₂.1], fun t => ?_⟩
  have e₁ := h₁.2 t
  have e₂ := h₂.2 t
  rw [famJoin_N, Nat.cast_add, add_mul]
  linarith

/-! ### [T](1)(iv) The zero side of the sum -/

/-- **[T](1)(iv) THE ZERO SIDE IS ADDITIVE**: for `k ∈ C_c²`, with a count for each, the zero side of the sum is the two added. -/
theorem famJoin_zeroSide {Z₁ Z₂ : FamConfig} {A₁ A₂ : ℝ} (h₁ : famHCount Z₁ A₁) (h₂ : famHCount Z₂ A₂) {k : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hs : HasCompactSupport k) :
    famZeroSide (famJoin Z₁ Z₂) k = famZeroSide Z₁ k + famZeroSide Z₂ k := by
  unfold famZeroSide
  set F : ℂ → ℂ := fun ρ => Zeta23.paperFT k (Zeta23.gammaOf ρ) with hF
  have s₁ := (summable_subtype_iff_indicator (f := fun ρ => (Z₁.mult ρ : ℂ) * F ρ) (s := Z₁.carrier)).mp
    (famZero_sum_summable Z₁ h₁.1 h₁.2 hk hs)
  have s₂ := (summable_subtype_iff_indicator (f := fun ρ => (Z₂.mult ρ : ℂ) * F ρ) (s := Z₂.carrier)).mp
    (famZero_sum_summable Z₂ h₂.1 h₂.2 hk hs)
  rw [tsum_subtype (famJoin Z₁ Z₂).carrier (fun ρ => ((famJoin Z₁ Z₂).mult ρ : ℂ) * F ρ),
    tsum_subtype Z₁.carrier (fun ρ => (Z₁.mult ρ : ℂ) * F ρ),
    tsum_subtype Z₂.carrier (fun ρ => (Z₂.mult ρ : ℂ) * F ρ), ← s₁.tsum_add s₂]
  congr 1
  funext ρ
  simp only [Set.indicator_apply, famJoin, famJoinMult, famOn, Set.mem_union]
  by_cases a : ρ ∈ Z₁.carrier <;> by_cases b : ρ ∈ Z₂.carrier <;> simp [a, b, add_mul]

/-! ### [T](1)(v) The product lemma in the family's type -/

open scoped ComplexOrder in
/-- **[T](1)(v) THE PRODUCT LEMMA IN THE FAMILY'S TYPE**: with a count for each, the zero side of the sum is at least `0` at every
member of classK exactly when the zero side of each is. It binds the two configurations and a count for each, and nothing else. -/
theorem famJoin_productLemma {Z₁ Z₂ : FamConfig} {A₁ A₂ : ℝ} (h₁ : famHCount Z₁ A₁) (h₂ : famHCount Z₂ A₂) :
    (∀ k, B321.classK k → 0 ≤ famZeroSide (famJoin Z₁ Z₂) k) ↔
      (∀ k, B321.classK k → 0 ≤ famZeroSide Z₁ k) ∧ (∀ k, B321.classK k → 0 ≤ famZeroSide Z₂ k) := by
  refine (fam_config_criterion (famJoin Z₁ Z₂) (famJoin_count h₁ h₂)).trans ?_
  refine Iff.trans ?_ (and_congr (fam_config_criterion Z₁ h₁) (fam_config_criterion Z₂ h₂)).symm
  constructor
  · intro h
    exact ⟨fun ρ hρ => h ρ (Or.inl hρ), fun ρ hρ => h ρ (Or.inr hρ)⟩
  · rintro ⟨g₁, g₂⟩ ρ hρ
    rcases (show ρ ∈ Z₁.carrier ∪ Z₂.carrier from hρ) with h | h
    exacts [g₁ ρ h, g₂ ρ h]

/-! ### The controls of [T](6)(i) to (iii) -/

/-- **[T](6)(i), A CONTROL: THE FAMILY'S SUM RETURNS THE SCHEMA'S**: the sum of two readings and the reading of the schema's sum
(Product.lean :142) have the same carrier, the same multiplicity at every point and the same zero side at every `k`. -/
theorem famJoin_ofWeil (C₁ C₂ : WeilConfig) :
    (famJoin (ofWeil C₁) (ofWeil C₂)).carrier = (ofWeil (Product.sum C₁ C₂)).carrier ∧
      (∀ ρ : ℂ, (famJoin (ofWeil C₁) (ofWeil C₂)).mult ρ = (ofWeil (Product.sum C₁ C₂)).mult ρ) ∧
      ∀ k : ℝ → ℂ, famZeroSide (famJoin (ofWeil C₁) (ofWeil C₂)) k = famZeroSide (ofWeil (Product.sum C₁ C₂)) k :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

open scoped ComplexOrder in
/-- **[T](6)(ii), A CONTROL: THE READING RETURNS THE SCHEMA'S CRITERION**: the zero side of the reading of `C` is at least `0` at every
member of classK exactly when `h2_sign_cfg C`. -/
theorem ofWeil_criterion (C : WeilConfig) :
    (∀ k, B321.classK k → 0 ≤ famZeroSide (ofWeil C) k) ↔ h2_sign_cfg C := by
  obtain ⟨A₀, hA⟩ := ofWeil_count C
  exact (fam_config_criterion (ofWeil C) hA).trans (C.target_iff.symm.trans (h2_sign_cfg_iff_target C).symm)

open scoped ComplexOrder in
/-- **[T](6)(ii), A CONTROL, AT THE FIELD**: at `field23Config` the reading's criterion is `field23_instance` (Schema/Field23.lean :77),
reached a second way. -/
theorem ofWeil_field23 :
    (∀ k, B321.classK k → 0 ≤ famZeroSide (ofWeil Field23.field23Config) k) ↔ RiemannHypothesis ∧ GRHWeil.GRH_chi Field23.chi23 :=
  (ofWeil_criterion _).trans Field23.field23_instance

/-- **[T](6)(iii), A CONTROL: THE DOUBLING**, the carrier (Doubling.lean :26's form): the sum of `Z` with itself has the carrier of `Z`. -/
theorem famJoin_self_carrier (Z : FamConfig) : (famJoin Z Z).carrier = Z.carrier := Set.union_self _

/-- **[T](6)(iii), A CONTROL**, the multiplicity (Doubling.lean :30's form): twice that of `Z` on its carrier. -/
theorem famJoin_self_mult (Z : FamConfig) {ρ : ℂ} (h : ρ ∈ Z.carrier) : (famJoin Z Z).mult ρ = 2 * Z.mult ρ := by
  rw [famJoin_mult, famOn_of_mem h]
  omega

open scoped ComplexOrder in
/-- **[T](6)(iii), A CONTROL**, the criterion (Doubling.lean :38's form): with a count, the zero side of the sum of `Z` with itself is
at least `0` on classK exactly when that of `Z` is. -/
theorem famJoin_self_iff {Z : FamConfig} {A₀ : ℝ} (h : famHCount Z A₀) :
    (∀ k, B321.classK k → 0 ≤ famZeroSide (famJoin Z Z) k) ↔ ∀ k, B321.classK k → 0 ≤ famZeroSide Z k :=
  (famJoin_productLemma h h).trans and_self_iff

end ZQFamily
end Schema
end SIDEExplicitFormula
