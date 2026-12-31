/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/ThreeChars.lean
THIS PROGRAMME'S WORK (act b871, ruling (R481)(4)(b), [T](2)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE THREE CLASS CHARACTERS OF THE FIELD OF DISCRIMINANT −23 UNDER ONE CRITERION, BESIDE THE CONTROL. [T](2)(i) (`threeConfig`): for an
edge `E` at which `psiConfig` is defined (Psi/Config.lean :133), the family's sum (`famJoin`, Schema/ZQ/FamPair.lean) of the reading of
`field23Config` (Schema/Field23.lean :67) with the sum of `psiConfig` at `E` with itself; its carrier is the carrier of `field23Config`
together with every `s` at which `psiLam s = 0` (`threeConfig_carrier`); its carrier and its multiplicity do not depend on the edge
(`threeConfig_edge_free`); and it has a count (`threeConfig_count`). [T](2)(ii) (`threeConfig_mult_two`): at every `s` with
`psiLam s = 0` its multiplicity is at least `2`; the statement is at every zero there may be and says of no point that `psiLam` vanishes
there. [T](2)(iii) (`three_explicitFormula`): at every `k` of classK its zero side is
`poleTerm k − primeTermQ c23 k − 2 * primeTermQ (lc psiA) k + 3 * famArch control k`. [T](2)(iv) (`three_criterion`): that arithmetic
side is at least `0` at every member of classK, in the order of `ℂ`, exactly when `(RiemannHypothesis ∧ GRH_chi chi23)` and every zero of
`psiLam` has real part `1/2`; the statement binds no edge and no hypothesis: an edge and a count are had inside the proof, as
`psi_criterion` (Psi/Criterion.lean :42) has them. [T](2)(v) (`three_beside_control`): the equivalence of (iv) together with the control's
verdict, called from `fam_criterion_control` (Schema/ZQ/Criterion/Control.lean :47) through `famArch_control` (Schema/ZQ/Family.lean
:192) and proved a second time nowhere. The two arithmetic sides carry the same pole term and the same archimedean term, once at the
control and three times at the three; they differ in their weights, `c23 + 2 · lc psiA` against `cQ`.
THE CLASSICAL IDENTITIES CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: that `psiA` is the coefficient sequence of `L(s, ψ)`
for a character ψ of order 3 of the class group and `psiLam` that L-function's completed function (Hecke); that the configuration of the
field is the zeros of the Dedekind zeta function of the field; and that the three together are the zeta function of the Hilbert class
field. Nothing here rests on them. (iv) is an equivalence and proves neither of its sides; nothing here says that its left side holds or
that it fails. Nothing here locates a zero of `ζ`, of `L(s, χ)` or of `psiLam`, and nothing here proves or refutes the Riemann Hypothesis
or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.FamPair
import SIDEExplicitFormula.Schema.Field23.Psi.Criterion
import SIDEExplicitFormula.Schema.ZQ.Criterion.Control

open Complex
open Classical

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open B321 GRHWeil ZQFamily ZQ.MultLogDeriv

/-- `psiConfig` has a count at every edge at which it is defined: its carrier and its multiplicity do not depend on the edge. -/
theorem psi_count_at {E : ℝ} (hE : SignedEdge psiA E) : ∃ A₀ : ℝ, famHCount (psiConfig hE) A₀ := by
  obtain ⟨E', hE', A₀, hc⟩ := psi_exists_count
  exact ⟨A₀, hc⟩

/-! ### [T](2)(i) The configuration of the three -/

/-- **[T](2)(i) THE CONFIGURATION OF THE THREE**: the reading of `field23Config` with the sum of `psiConfig` at `E` with itself. -/
def threeConfig {E : ℝ} (hE : SignedEdge psiA E) : FamConfig :=
  famJoin (ofWeil field23Config) (famJoin (psiConfig hE) (psiConfig hE))

/-- **[T](2)(i)**: its carrier is the carrier of `field23Config` together with every `s` at which `psiLam s = 0`. -/
theorem threeConfig_carrier {E : ℝ} (hE : SignedEdge psiA E) :
    (threeConfig hE).carrier = field23Config.carrier ∪ {s : ℂ | psiLam s = 0} := by
  show field23Config.carrier ∪ ({s : ℂ | psiLam s = 0} ∪ {s : ℂ | psiLam s = 0}) = _
  rw [Set.union_self]

/-- **[T](2)(i)**: its carrier and its multiplicity do not depend on the edge. -/
theorem threeConfig_edge_free {E E' : ℝ} (hE : SignedEdge psiA E) (hE' : SignedEdge psiA E') :
    (threeConfig hE).carrier = (threeConfig hE').carrier ∧ (threeConfig hE).mult = (threeConfig hE').mult :=
  ⟨rfl, rfl⟩

/-- **[T](2)(i)**: it has a count. -/
theorem threeConfig_count {E : ℝ} (hE : SignedEdge psiA E) : ∃ A₀ : ℝ, famHCount (threeConfig hE) A₀ := by
  obtain ⟨A, hA⟩ := psi_count_at hE
  obtain ⟨B, hB⟩ := ofWeil_count field23Config
  exact ⟨_, famJoin_count hB (famJoin_count hA hA)⟩

/-! ### [T](2)(ii) The multiplicity -/

/-- **[T](2)(ii) THE MULTIPLICITY**: at every `s` with `psiLam s = 0` the multiplicity of the configuration of the three at `s` is at
least `2`. The statement is at every zero there may be. -/
theorem threeConfig_mult_two {E : ℝ} (hE : SignedEdge psiA E) {s : ℂ} (hs : psiLam s = 0) : 2 ≤ (threeConfig hE).mult s := by
  have hp : s ∈ (psiConfig hE).carrier := hs
  have hm : s ∈ (famJoin (psiConfig hE) (psiConfig hE)).carrier := Or.inl hp
  have h1 := (psiConfig hE).one_le_mult s hp
  unfold threeConfig
  rw [famJoin_mult, famOn_of_mem hm, famJoin_mult, famOn_of_mem hp]
  omega

/-! ### [T](2)(iii) The explicit formula of the three -/

/-- **[T](2)(iii) THE EXPLICIT FORMULA OF THE THREE**: at every `k` of classK the zero side of the configuration of the three is the
field's pole term, less the prime term at the field's weights and twice the prime term at the class character's, plus three times the
archimedean term of the family at the control's form. -/
theorem three_explicitFormula {E : ℝ} (hE : SignedEdge psiA E) {k : ℝ → ℂ} (hk : B321.classK k) :
    famZeroSide (threeConfig hE) k =
      poleTerm k - primeTermQ c23 k - 2 * primeTermQ (lc psiA) k + 3 * famArch ZQFamily.control k := by
  obtain ⟨A, hA⟩ := psi_count_at hE
  obtain ⟨B, hB⟩ := ofWeil_count field23Config
  obtain ⟨n, hEn⟩ := psi_exists_edge_nat
  have he := hk.1
  have hcd := hk.2.1
  have hs := hk.2.2.1
  unfold threeConfig
  rw [famJoin_zeroSide hB (famJoin_count hA hA) hcd hs, famJoin_zeroSide hA hA hcd hs, ofWeil_ef field23Config k hcd hs he,
    field23_rhs_fam hk, psi_famZeroSide_edge hE hEn k, psi_explicitFormula n hEn k hcd hs he]
  ring

/-! ### [T](2)(iv) The criterion, with no edge and no hypothesis in its statement -/

/-- The points of the field's configuration are on the line exactly when RH and the Generalized Hypothesis at `chi23` hold: the
schema's target (Schema/Config.lean :34) and `field23_instance` (Schema/Field23.lean :77). -/
theorem field23_carrier_online_iff :
    (∀ ρ ∈ field23Config.carrier, ρ.re = 1 / 2) ↔ RiemannHypothesis ∧ GRH_chi chi23 :=
  field23Config.target_iff.symm.trans ((h2_sign_cfg_iff_target field23Config).symm.trans field23_instance)

open scoped ComplexOrder in
/-- **[T](2)(iv) THE CRITERION OF THE THREE**: the arithmetic side of the three is at least `0` at every member of classK exactly when
RH, the Generalized Hypothesis at `chi23` and the line for every zero of `psiLam` hold. No edge and no hypothesis stands in the
statement. -/
theorem three_criterion :
    (∀ k : ℝ → ℂ, B321.classK k →
        0 ≤ poleTerm k - primeTermQ c23 k - 2 * primeTermQ (lc psiA) k + 3 * famArch ZQFamily.control k) ↔
      (RiemannHypothesis ∧ GRH_chi chi23) ∧ ∀ s : ℂ, psiLam s = 0 → s.re = 1 / 2 := by
  obtain ⟨n, hEn⟩ := psi_exists_edge_nat
  obtain ⟨A, hA⟩ := threeConfig_count hEn
  refine Iff.trans ?_ ((fam_config_criterion (threeConfig hEn) hA).trans ?_)
  · exact forall_congr' fun k => imp_congr_right fun hk => by rw [three_explicitFormula hEn hk]
  · rw [threeConfig_carrier]
    constructor
    · intro h
      exact ⟨field23_carrier_online_iff.mp fun ρ hρ => h ρ (Or.inl hρ), fun s hs => h s (Or.inr hs)⟩
    · rintro ⟨h₁, h₂⟩ ρ hρ
      rcases hρ with h | h
      · exact field23_carrier_online_iff.mpr h₁ ρ h
      · exact h₂ ρ h

/-! ### [T](2)(v) Beside the control, in one statement -/

open scoped ComplexOrder in
/-- **[T](2)(v) BESIDE THE CONTROL, IN ONE STATEMENT**: the criterion of the three, and the control's verdict, called from
`fam_criterion_control` (Schema/ZQ/Criterion/Control.lean :47) through `famArch_control` (Schema/ZQ/Family.lean :192) and proved a
second time nowhere ([T](6)(iv), a control). At the weights of the three, positivity on classK is equivalent to three Hypotheses; at
the control's weights it is false. -/
theorem three_beside_control :
    ((∀ k : ℝ → ℂ, B321.classK k →
        0 ≤ poleTerm k - primeTermQ c23 k - 2 * primeTermQ (lc psiA) k + 3 * famArch ZQFamily.control k) ↔
      (RiemannHypothesis ∧ GRH_chi chi23) ∧ ∀ s : ℂ, psiLam s = 0 → s.re = 1 / 2) ∧
    ¬ ∀ k : ℝ → ℂ, B321.classK k → 0 ≤ poleTerm k - primeTermQ (fun n => ZQ.cQ n) k + famArch ZQFamily.control k := by
  refine ⟨three_criterion, ?_⟩
  rw [famArch_control]
  exact fam_criterion_control

end Field23
end Schema
end SIDEExplicitFormula
