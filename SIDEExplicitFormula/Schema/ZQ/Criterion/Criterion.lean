/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/ZQ/Criterion/Criterion.lean
THIS PROGRAMME'S WORK (act b813, ruling (R423)(4)(c), [T](3) and [T](4)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE CRITERION AT A FORM WITH ITS EXPLICIT FORMULA, AND AT EVERY FORM THAT REPRESENTS 1. For a form `Q`, a configuration `Z` of the
family with the local count and real coefficients `c` with the form's explicit formula (`FamExplicitFormula`, Schema/ZQ/Family.lean :135),
the arithmetic side `poleTerm k − primeTermQ c k + famArch Q k` is at least `0` at every member of classK exactly when every point of `Z`
has real part `1/2` (`fam_weil_criterion`): the equivalence over the configuration (Criterion/Halves.lean) with the explicit formula at each
member of classK, as Schema/Wide/HalfScaleControl.lean :26 passes from the zero side to the arithmetic side. THE ACT'S ONE TARGET
(`fam_criterion_of_represents_one`): for every positive definite binary form `Q` with `r_Q(1) ≠ 0`, positivity on classK on the arithmetic
side of `Q`'s explicit formula, with the coefficients `famC Q` of `−Z'/Z` (FamLogDeriv.lean :34) and the form's archimedean term, holds
exactly when every zero of the form's completed function `famZqFn Q` (FamCont.lean :132) off `0`, `1` and the negative whole numbers
(`LambdaQZeros`, Schema/EpsteinZQ.lean :92) has real part `1/2`. It is stated at the named objects and over no witness: the proof takes
`famZeroConfig` (FamZeros.lean :307) at an edge from `exists_famEdge_nat` (FamBound.lean :159), its count `famCount_holds` (FamCount.lean
:387) and its explicit formula `famZq_explicitFormula` (EF/FamMain.lean :123); no edge stands in the statement. The statement is an
equivalence and decides neither side at any form; the coefficients `famC Q` are not those of an Euler product unless the form's zeta
function has one. Nothing in this file locates a zero of any function; nothing in it proves or refutes the Riemann Hypothesis, or its
counterpart, for any function.
-/
import SIDEExplicitFormula.Schema.ZQ.Criterion.Halves
import SIDEExplicitFormula.Schema.ZQ.EF.FamMainAll
import SIDEExplicitFormula.Schema.ZQ.EF.FamMain
import SIDEExplicitFormula.Schema.ZQ.FamCount
import SIDEExplicitFormula.Schema.ZQ.FamBound

open scoped ComplexOrder

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace ZQFamily

/-- **THE CRITERION AT A FORM WITH ITS EXPLICIT FORMULA**: for a form `Q`, a configuration `Z` of the family with the local count, and
real coefficients `c` with `FamExplicitFormula Q Z c`, the arithmetic side is at least `0` at every member of classK exactly when every
point of `Z` has real part `1/2`. -/
theorem fam_weil_criterion (Q : BinForm) (Z : FamConfig) (c : ℕ → ℝ) (hef : FamExplicitFormula Q Z c) {A₀ : ℝ}
    (hc : famHCount Z A₀) :
    (∀ k : ℝ → ℂ, B321.classK k → 0 ≤ B321.poleTerm k - primeTermQ c k + famArch Q k) ↔
      ∀ ρ ∈ Z.carrier, ρ.re = 1 / 2 := by
  refine Iff.trans ?_ (fam_config_criterion Z hc)
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  obtain ⟨he, hcd, hs, -⟩ := hk
  rw [hef.ef k hcd hs he]

/-- **THE ACT'S ONE TARGET STATEMENT, THE CRITERION AT EVERY FORM THAT REPRESENTS 1**: for a positive definite binary form `Q` with
`famR Q 1 ≠ 0`, positivity on classK on the arithmetic side of `Q`'s explicit formula holds exactly when every zero of `famZqFn Q` in
`LambdaQZeros` has real part `1/2`. -/
theorem fam_criterion_of_represents_one (Q : BinForm) (h : famR Q 1 ≠ 0) :
    (∀ k : ℝ → ℂ, B321.classK k → 0 ≤ B321.poleTerm k - primeTermQ (famC Q) k + famArch Q k) ↔
      ∀ ρ ∈ LambdaQZeros (famZqFn Q (famShape_of_represents_one Q h)), ρ.re = 1 / 2 := by
  obtain ⟨n, hE⟩ := exists_famEdge_nat (famShape_of_represents_one Q h)
  obtain ⟨A₀, hc⟩ := famCount_holds (famShape_of_represents_one Q h) n hE
  exact fam_weil_criterion Q (famZeroConfig Q (famShape_of_represents_one Q h) hE) (famC Q)
    (famZq_explicitFormula (famShape_of_represents_one Q h) h n hE) hc

end ZQFamily
end Schema
end SIDEExplicitFormula
