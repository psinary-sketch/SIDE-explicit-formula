/-
SIDE-explicit-formula -- SIDEExplicitFormula/Schema/Field23/Psi/ZeroSum.lean
THIS PROGRAMME'S WORK (act b831, ruling (R441)(4)(b), [T](2)(ii)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

THE SUM OVER THE ZEROS OF `psiLam`, NONE EXCLUDED, BY THE ROUTE THAT TAKES NO PREMISE, following FamZeroSum.lean at v0.62
(`famZq_zero_sum_limit`, :163) with the configuration `psiConfig hE` (Config.lean :133) in the place of `famZeroConfig` and the count
`psiCount_holds` (Count.lean :362) in the place of `famCount_holds`. [T](2)(ii) (`psi_zero_sum_limit`): at an edge `3/2 + n`, along heights
`j + 6n + 7 ≤ R_j ≤ j + 6n + 8`, the sums of `m_ρ H(ρ)` over the points of `psiConfig hE` with `|Im ρ| < R_j` tend to the sum over the whole
configuration; the sum converges absolutely by `famZero_sum_summable` (FamZeroSum.lean :94, over any configuration with its count, called
as it stands, the census's row :287 in column (A)). In the place of the census's row :288.
No theorem here takes a hypothesis that is a statement about the function. The hypotheses bound are the variables, an edge
(`SignedEdge`, Edge.lean :45), the test function with its class, and heights with their bounds.
THE CLASSICAL IDENTITY CITED, NOT PROVED AND THE HYPOTHESIS OF NO THEOREM HERE: by Hecke's theorem `psiA` is the coefficient sequence of
the L-function `L(s, ψ)` of a character ψ of order 3 of the class group, and `psiLam` is, up to its normalisation, its completed
function. Nothing here rests on it. Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann
Hypothesis or its counterpart for any function.
-/
import SIDEExplicitFormula.Schema.Field23.Psi.Lines
import SIDEExplicitFormula.Schema.ZQ.EF.FamZeroSum

open Complex Topology Filter Set

noncomputable section

namespace SIDEExplicitFormula
namespace Schema
namespace Field23

open ZQFamily Zeta23 Zeta23.WeilEF

/-- **[T](2)(ii) THE SUM OVER THE ZEROS** at an edge `3/2 + n`: along `j + 6n + 7 ≤ R_j ≤ j + 6n + 8` the truncated sums over the points
of `psiConfig hE` with `|Im ρ| < R_j` converge to the full sum over the configuration. -/
theorem psi_zero_sum_limit (n : ℕ) (hE : SignedEdge psiA (3 / 2 + n))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) ≤ R j ∧ R j ≤ (j : ℝ) + ((6 * n + 7 : ℕ) : ℝ) + 1)
    {Z : ℕ → Finset ℂ}
    (hZ : ∀ j : ℕ, ((Z j : Set ℂ) = {ρ : ℂ | ρ ∈ (psiConfig hE).carrier ∧ -R j < ρ.im ∧ ρ.im < R j})) :
    Tendsto (fun j : ℕ => ∑ ρ ∈ Z j, ((psiConfig hE).mult ρ : ℂ) * Hfn k ρ) atTop
      (𝓝 (∑' ρ : (psiConfig hE).carrier, ((psiConfig hE).mult ρ : ℂ) * Hfn k ρ)) := by
  classical
  set Y : FamConfig := psiConfig hE with hYdef
  set g : Y.carrier → ℂ := fun ρ => (Y.mult ρ : ℂ) * Hfn k ρ with hg
  have hsum : Summable g := by
    obtain ⟨A₀, hA₀, hloc⟩ := psiCount_holds n hE
    exact famZero_sum_summable Y hA₀ hloc hk hkc
  have hmemZ : ∀ j ρ, ρ ∈ Z j ↔ ρ ∈ Y.carrier ∧ -R j < ρ.im ∧ ρ.im < R j := by
    intro j ρ
    rw [← Finset.mem_coe, hZ j]
    rfl
  set s : ℕ → Finset Y.carrier :=
    fun j => (Z j).subtype (· ∈ Y.carrier) with hsdef
  have hsum_eq : ∀ j, ∑ x ∈ s j, g x = ∑ ρ ∈ Z j, (Y.mult ρ : ℂ) * Hfn k ρ := by
    intro j
    have h1' := Finset.sum_subtype_eq_sum_filter (s := Z j)
      (p := (· ∈ Y.carrier)) (fun ρ : ℂ => (Y.mult ρ : ℂ) * Hfn k ρ)
    have h2 : (Z j).filter (· ∈ Y.carrier) = Z j := by
      apply Finset.filter_true_of_mem
      intro ρ hρ
      exact ((hmemZ j ρ).mp hρ).1
    rw [h2] at h1'
    rw [← h1']
  have hRmono : ∀ i j : ℕ, i ≤ j → R i ≤ R j := by
    intro i j hij
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [(hR i).2, (hR j).1]
  have hmono : Monotone s := by
    intro i j hij x hx
    rw [Finset.mem_subtype, hmemZ] at hx ⊢
    obtain ⟨h1'', h2, h3⟩ := hx
    have := hRmono i j hij
    exact ⟨h1'', by linarith, by linarith⟩
  have hexh : ∀ b : Finset Y.carrier, ∃ j, b ≤ s j := by
    intro b
    set M : ℝ := ∑ x ∈ b, |((x : ℂ)).im| with hM
    have hMle : ∀ x ∈ b, |((x : ℂ)).im| ≤ M := fun x hx =>
      Finset.single_le_sum (f := fun x : Y.carrier => |((x : ℂ)).im|)
        (fun _ _ => abs_nonneg _) hx
    obtain ⟨j, hj⟩ := exists_nat_gt M
    refine ⟨j, fun x hx => ?_⟩
    rw [Finset.mem_subtype, hmemZ]
    have hx0 : (x : ℂ) ∈ Y.carrier := x.2
    have habs := abs_le.mp (hMle x hx)
    have hRj := (hR j).1
    have hJ0 : (0 : ℝ) ≤ ((6 * n + 7 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨hx0, by linarith [habs.1], by linarith [habs.2]⟩
  have hs_tend : Tendsto s atTop atTop := tendsto_atTop_atTop_of_monotone hmono hexh
  have hT : Tendsto (fun S : Finset Y.carrier => ∑ x ∈ S, g x) atTop
      (𝓝 (∑' x, g x)) := by
    exact hsum.hasSum
  have := hT.comp hs_tend
  refine this.congr (fun j => ?_)
  simp only [Function.comp_apply, hsum_eq]

end Field23
end Schema
end SIDEExplicitFormula
