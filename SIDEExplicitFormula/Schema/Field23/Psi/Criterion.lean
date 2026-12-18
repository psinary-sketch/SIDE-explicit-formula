/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/Criterion.lean
THIS PROGRAMME'S WORK (act b831, ruling (R441)(4)(d), [T](4)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE CRITERION AT `psiLam`, BY THE ROUTE THAT TAKES NO PREMISE. [T](4) (`psi_criterion`): the arithmetic side
`−primeTermQ (lc psiA) k + famArch control k` is at least `0` at every member of classK, in the order of `ℂ` in which `B321.h2_sign` is
written, exactly when every `s` with `psiLam s = 0` has real part `1/2`. The statement binds no edge: an edge and a count are had inside the
proof from `psi_exists_count` (Count.lean :379), the equivalence over the configuration is the family's `fam_config_criterion`
(Criterion/Halves.lean :65) at `psiConfig hE` as it stands (the lead of [T](6)(viii)), and the passage from the zero side to the arithmetic
side is the explicit formula of Formula.lean (`psi_explicitFormula`) at an edge `3/2 + n` from `psi_exists_edge_nat` (Edge.lean :125), the
zero side being one sum at the two edges (`psi_famZeroSide_edge`: the carrier and the multiplicity of `psiConfig` do not depend on the
edge). The order of `ℂ` is opened for the one theorem alone, as Criterion/Control.lean :43 opens it ([T](6)(ix)).
BESIDE IT, IN ONE STATEMENT (`field23_psi_sides`): for every `k` of classK, the field's arithmetic side (`field23_rhs_fam`,
Field23/FamSide.lean :233) is `poleTerm k − primeTermQ c23 k + famArch control k`, and it less the arithmetic side at `psiLam` is
`poleTerm k − primeTermQ c23 k + primeTermQ (lc psiA) k`. The statement decides neither side at any `k`.
No theorem here takes a hypothesis that is a statement about the function. The statement is an equivalence and decides neither side.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann
Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Formula
import SIDEExplicitFormula.Schema.ZQ.Criterion.Halves
import SIDEExplicitFormula.Schema.Field23.FamSide

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily ZQ.MultLogDeriv

/-- The zero side over `psiConfig` is one sum at any two edges: the carrier and the multiplicity do not depend on the edge. -/
theorem psi_famZeroSide_edge {E E' : ℝ} (hE : SignedEdge psiA E) (hE' : SignedEdge psiA E') (k : ℝ → ℂ) :
    famZeroSide (psiConfig hE) k = famZeroSide (psiConfig hE') k := rfl

open scoped ComplexOrder in
/-- **[T](4) THE CRITERION AT `psiLam`**: the arithmetic side `−primeTermQ (lc psiA) k + famArch control k` is at least `0` at every
member of classK exactly when every zero of `psiLam` has real part `1/2`. No edge stands in the statement. -/
theorem psi_criterion :
    (∀ k : ℝ → ℂ, B321.classK k → 0 ≤ -primeTermQ (lc psiA) k + famArch ZQFamily.control k) ↔
      ∀ s : ℂ, psiLam s = 0 → s.re = 1 / 2 := by
  obtain ⟨E, hE, A₀, hc⟩ := psi_exists_count
  obtain ⟨n, hEn⟩ := psi_exists_edge_nat
  refine Iff.trans ?_ ((fam_config_criterion (psiConfig hE) hc).trans ?_)
  · refine forall_congr' fun k => imp_congr_right fun hk => ?_
    obtain ⟨he, hcd, hs, -⟩ := hk
    rw [psi_famZeroSide_edge hE hEn k, psi_explicitFormula n hEn k hcd hs he]
  · exact ⟨fun h s hs => h s hs, fun h s hs => h s hs⟩

/-- **BESIDE THE CRITERION, THE TWO ARITHMETIC SIDES IN ONE STATEMENT**: for every `k` of classK, the field's side is
`poleTerm k − primeTermQ c23 k + famArch control k`, and it less the side at `psiLam` is
`poleTerm k − primeTermQ c23 k + primeTermQ (lc psiA) k`. -/
theorem field23_psi_sides {k : ℝ → ℂ} (hk : B321.classK k) :
    field23Config.rhs k = B321.poleTerm k - primeTermQ c23 k + famArch ZQFamily.control k ∧
      field23Config.rhs k - (-primeTermQ (lc psiA) k + famArch ZQFamily.control k)
        = B321.poleTerm k - primeTermQ c23 k + primeTermQ (lc psiA) k := by
  refine ⟨field23_rhs_fam hk, ?_⟩
  rw [field23_rhs_fam hk]
  ring

end Field23
end Schema
end SIDEExplicitFormula
