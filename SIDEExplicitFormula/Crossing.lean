/-
SIDE-explicit-formula -- SIDEExplicitFormula/Crossing.lean
THIS PROGRAMME'S WORK (act b774, ruling (R384)(4), clause (L)(c)) -- NOT VENDORED.
SPIRAL_MAP section 7 rule 9 applies here in full: `theorem`, never `lemma`.

From the navigator's draft of the perpendicular crossing at the critical line for a function with both symmetries and
its instance at xi (26 and 27 November 2026, not compiled there), read as a proposal. ROW 2: Parts 1, 2, 3 and 4 and,
by the author's word of 2026-11-27, Part 6. Row 3 (Parts 5 and 5b) stands in SIDEExplicitFormula/CrossingStability.lean.

The monograph's Chapter 25 (:1600 to :1604) names three theorems of its second route: (1) the derivative of xi along
sigma is purely imaginary at every zero on the critical line; (2) the two partial derivatives of xi have equal modulus,
so both vanish exactly at a multiple zero; (3) the curves Re xi = 0 and Im xi = 0 cross at right angles at every simple
zero. This file states the three for any function with the functional equation and the conjugation symmetry
(`LineSymmetric`), in the form the gradients take, and their instances at `LiCriterion.riemannXi` and at the control's
entire completed function `xiQ`, a function with a compiled zero off the line (`zq_offline_zero`). So none of them bears
on where a zero lies.

PART 6, the two statements of W-ORD-ROUTE-DE-EQUIV: Route E, `F² + F'² > 0` at each height exactly when each zero on
the line is simple, which is the definition of a simple zero on the line written as a sum of two squares; Route D as the
implication from a nonvanishing derivative to a sign change (a zero of odd order above one also changes sign, so Route D
is not an equivalence with simplicity).

The point `linePt t` is defined here and in SIDEExplicitFormula/DerivativeWall.lean, in two namespaces, by the same term.

NOTHING HERE PROVES THE LOCATION OR THE ORDER OF ANY ZERO.
-/
import SIDEExplicitFormula.KeiperIdentities
import Lc.LiCriterion.Fidelity
import Lc.LiCriterion.Pringsheim
import SIDEExplicitFormula.Schema.ZQ.EF.Xi

noncomputable section

namespace SIDEExplicitFormula
namespace Crossing

open Complex
open scoped ComplexConjugate

/-- The point `1/2 + i t` of the critical line. -/
def linePt (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I

theorem linePt_re (t : ℝ) : (linePt t).re = 1 / 2 := by
  simp [linePt]

/-! ## Part 1. Any function with both symmetries -/

/-- **Both symmetries**: the functional equation `f (1 - s) = f s` and the conjugation symmetry
`f (conj s) = conj (f s)`. -/
structure LineSymmetric (f : ℂ → ℂ) : Prop where
  one_sub : ∀ s : ℂ, f (1 - s) = f s
  «conj» : ∀ s : ℂ, f (conj s) = conj (f s)

variable {f : ℂ → ℂ}

/-- On the critical line, conjugation and `s ↦ 1 - s` agree. -/
theorem conj_linePt (t : ℝ) : conj (linePt t) = 1 - linePt t := by
  apply Complex.ext <;> simp [linePt] <;> norm_num

/-- **Real on the line.** A function with both symmetries is real at every point of the critical line. -/
theorem LineSymmetric.im_eq_zero (h : LineSymmetric f) (t : ℝ) : (f (linePt t)).im = 0 := by
  have e : conj (f (linePt t)) = f (linePt t) := by
    rw [← h.conj, conj_linePt, h.one_sub]
  exact Complex.conj_eq_iff_im.mp e

/-- The derivative under `s ↦ 1 - s`. -/
theorem LineSymmetric.deriv_one_sub (h : LineSymmetric f) (hd : Differentiable ℂ f) (s : ℂ) :
    deriv f (1 - s) = -deriv f s := by
  have h1 : HasDerivAt (fun u : ℂ => f (1 - u)) (-deriv f (1 - s)) s :=
    HasDerivAt.comp_const_sub 1 s (hd (1 - s)).hasDerivAt
  have h2 : (fun u : ℂ => f (1 - u)) = f := funext h.one_sub
  rw [h2] at h1
  have h3 := h1.deriv
  linear_combination h3

/-- The derivative under conjugation. -/
theorem LineSymmetric.deriv_conj (h : LineSymmetric f) (s : ℂ) :
    deriv f (conj s) = conj (deriv f s) :=
  LiCriterion.deriv_conj_eq_of_conj_invariant f h.conj s
  -- vendored: Vendored/Bulka/Lc/LiCriterion/Pringsheim.lean :50. It asks no differentiability.

/-- **THEOREM (1), general form.** The derivative of a function with both symmetries has real part zero at every
point of the critical line. It is purely imaginary there, at zeros and elsewhere. -/
theorem LineSymmetric.deriv_re_eq_zero (h : LineSymmetric f) (hd : Differentiable ℂ f) (t : ℝ) :
    (deriv f (linePt t)).re = 0 := by
  have h1 := h.deriv_one_sub hd (linePt t)
  have h2 := h.deriv_conj (linePt t)
  rw [conj_linePt, h1] at h2
  have h3 := congrArg Complex.re h2
  simp only [Complex.neg_re, Complex.conj_re] at h3
  linarith

/-! ## Part 2. The two partial derivatives and the two gradients, at any point of differentiability -/

/-- The partial derivative along sigma is the complex derivative. -/
theorem hasDerivAt_along_re {f' s : ℂ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun x : ℝ => f (s + (x : ℂ))) f' 0 := by
  have h0 : HasDerivAt (fun w : ℂ => f (s + w)) f' ((0 : ℝ) : ℂ) :=
    HasDerivAt.comp_const_add s _ (by simpa using hf)
  exact h0.comp_ofReal

/-- The partial derivative along t is `I` times the complex derivative. -/
theorem hasDerivAt_along_im {f' s : ℂ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun y : ℝ => f (s + (y : ℂ) * I)) (I * f') 0 := by
  have hline : HasDerivAt (fun y : ℝ => s + (y : ℂ) * I) I 0 := by
    have h1 : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using (h1.mul_const I).const_add s
  have hf0 : HasDerivAt f f' (s + ((0 : ℝ) : ℂ) * I) := by simpa using hf
  have h2 := HasDerivAt.scomp (0 : ℝ) hf0 hline
  simpa [Function.comp_def, smul_eq_mul] using! h2

/-- **THEOREM (2), equal moduli.** The two partial derivatives have the same modulus. -/
theorem norm_along_im_eq (f' : ℂ) : ‖I * f'‖ = ‖f'‖ := by
  simp

/-- **THEOREM (2), the vanishing.** Both partial derivatives vanish exactly when the complex derivative does.
At a zero of `f` this is the statement that the zero is multiple. -/
theorem partials_eq_zero_iff (f' : ℂ) : (f' = 0 ∧ I * f' = 0) ↔ f' = 0 := by
  constructor
  · exact fun h => h.1
  · intro h; simp [h]

/-- The gradient of `Re f`, as (along sigma, along t), in terms of the complex derivative. -/
def gradRe (f' : ℂ) : ℝ × ℝ := (f'.re, -f'.im)

/-- The gradient of `Im f`, as (along sigma, along t), in terms of the complex derivative. -/
def gradIm (f' : ℂ) : ℝ × ℝ := (f'.im, f'.re)

/-- `gradRe` is the gradient of `Re f`: these are the Cauchy-Riemann equations read off the two partials. -/
theorem gradRe_spec {f' s : ℂ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun x : ℝ => (f (s + (x : ℂ))).re) (gradRe f').1 0 ∧
    HasDerivAt (fun y : ℝ => (f (s + (y : ℂ) * I)).re) (gradRe f').2 0 := by
  refine ⟨?_, ?_⟩
  · have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_along_re hf)
    simpa [gradRe, Function.comp_def] using! h1
  · have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_along_im hf)
    simpa [gradRe, Function.comp_def, Complex.mul_re] using! h2

/-- `gradIm` is the gradient of `Im f`. -/
theorem gradIm_spec {f' s : ℂ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun x : ℝ => (f (s + (x : ℂ))).im) (gradIm f').1 0 ∧
    HasDerivAt (fun y : ℝ => (f (s + (y : ℂ) * I)).im) (gradIm f').2 0 := by
  refine ⟨?_, ?_⟩
  · have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_along_re hf)
    simpa [gradIm, Function.comp_def] using! h1
  · have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_along_im hf)
    simpa [gradIm, Function.comp_def, Complex.mul_im] using! h2

/-- **THEOREM (3), orthogonality.** The gradients of `Re f` and `Im f` are orthogonal. -/
theorem grad_orthogonal (f' : ℂ) :
    (gradRe f').1 * (gradIm f').1 + (gradRe f').2 * (gradIm f').2 = 0 := by
  simp only [gradRe, gradIm]; ring

/-- The two gradients have the same length, the modulus of the complex derivative. -/
theorem grad_normSq (f' : ℂ) :
    (gradRe f').1 ^ 2 + (gradRe f').2 ^ 2 = Complex.normSq f' ∧
    (gradIm f').1 ^ 2 + (gradIm f').2 ^ 2 = Complex.normSq f' := by
  constructor <;> simp only [gradRe, gradIm, Complex.normSq_apply] <;> ring

/-- **THEOREM (3), non-degeneracy.** Each gradient is nonzero exactly when the complex derivative is. So where the
derivative does not vanish, the level sets of `Re f` and `Im f` through the point meet at a right angle; where it
vanishes, both gradients vanish and no angle is defined. -/
theorem grad_ne_zero_iff (f' : ℂ) :
    (gradRe f' ≠ (0, 0) ↔ f' ≠ 0) ∧ (gradIm f' ≠ (0, 0) ↔ f' ≠ 0) := by
  have key : f' = 0 ↔ f'.re = 0 ∧ f'.im = 0 := by simp [Complex.ext_iff]
  constructor
  · rw [not_iff_not, key]
    simp only [gradRe, Prod.mk.injEq, neg_eq_zero]
  · rw [not_iff_not, key]
    simp only [gradIm, Prod.mk.injEq]
    exact and_comm

/-- **On the line.** For a function with both symmetries the two gradients at a point of the critical line are
`(0, -c)` and `(c, 0)`, with `c` the imaginary part of the derivative. This is the identification that
`PerpendicularCrossing.perpendicular_gradients` in SIDE-kernel carries in a comment. -/
theorem LineSymmetric.grad_on_line (h : LineSymmetric f) (hd : Differentiable ℂ f) (t : ℝ) :
    gradRe (deriv f (linePt t)) = (0, -(deriv f (linePt t)).im) ∧
    gradIm (deriv f (linePt t)) = ((deriv f (linePt t)).im, 0) := by
  have h0 := h.deriv_re_eq_zero hd t
  constructor <;> simp [gradRe, gradIm, h0]

/-! ## Part 3. The instance at xi -/

/-- xi has both symmetries. -/
theorem riemannXi_lineSymmetric : LineSymmetric LiCriterion.riemannXi :=
  ⟨LiCriterion.riemannXi_one_sub, LiCriterion.riemannXi_conj⟩

/-- xi is real on the critical line. -/
theorem riemannXi_im_eq_zero (t : ℝ) : (LiCriterion.riemannXi (linePt t)).im = 0 :=
  riemannXi_lineSymmetric.im_eq_zero t

/-- **THEOREM (1) AT XI.** The derivative of xi is purely imaginary at every point of the critical line. -/
theorem riemannXi_deriv_re_eq_zero (t : ℝ) : (deriv LiCriterion.riemannXi (linePt t)).re = 0 :=
  riemannXi_lineSymmetric.deriv_re_eq_zero Keiper.differentiable_riemannXi t

/-- **THEOREMS (2) AND (3) AT XI.** At a point of the critical line where the derivative of xi does not vanish,
the gradients of `Re xi` and `Im xi` are nonzero, of equal length, and orthogonal; they are `(0, -c)` and `(c, 0)`.
At a zero of xi on the line, the hypothesis is that the zero is simple. The hypothesis that the point is a zero is
not used: orthogonality holds wherever the derivative does not vanish, and the zero matters for which level sets
pass through the point. -/
theorem riemannXi_crossing {t : ℝ} (hs : deriv LiCriterion.riemannXi (linePt t) ≠ 0) :
    gradRe (deriv LiCriterion.riemannXi (linePt t)) ≠ (0, 0) ∧
    gradIm (deriv LiCriterion.riemannXi (linePt t)) ≠ (0, 0) ∧
    (gradRe (deriv LiCriterion.riemannXi (linePt t))).1 * (gradIm (deriv LiCriterion.riemannXi (linePt t))).1 +
      (gradRe (deriv LiCriterion.riemannXi (linePt t))).2 * (gradIm (deriv LiCriterion.riemannXi (linePt t))).2 = 0 :=
  ⟨(grad_ne_zero_iff _).1.mpr hs, (grad_ne_zero_iff _).2.mpr hs, grad_orthogonal _⟩

/-- **THEOREM (2) AT XI, the failure.** At a point of the critical line where the derivative of xi vanishes, both
gradients vanish. At a zero of xi this is the case of a multiple zero. -/
theorem riemannXi_degenerate {t : ℝ} (hm : deriv LiCriterion.riemannXi (linePt t) = 0) :
    gradRe (deriv LiCriterion.riemannXi (linePt t)) = (0, 0) ∧
    gradIm (deriv LiCriterion.riemannXi (linePt t)) = (0, 0) := by
  simp [gradRe, gradIm, hm]

/-! ## Part 4. The same theorems at the control, as a second instance

The completed function of the Epstein control, `lamQ`, has poles at 0 and 1; its functional equation is compiled
(`lamQ_one_sub`, SIDEExplicitFormula/Schema/ZQ/EF/Xi.lean). Its conjugation symmetry is written out here from
`zq_conj` (Schema/ZQ/Zeros.lean), `lamQ_eq_mul` and `lamQ_eq` (Schema/ZQ/EF/Xi.lean), `qBase_eq` and `lam_pos`
(Schema/ZQ/Continuation.lean), with Mathlib's `Complex.Gamma_conj`, `Complex.cpow_conj` and
`WeakFEPair.differentiable_Λ₀`: off 1 and the poles of Γ each of the three factors commutes with conjugation, so `lamQ`
does; adding the two pole terms back, `Λ₀` does on that set; the set is the complement of a countable set, so dense, and
`Λ₀` is continuous, so `Λ₀` commutes with conjugation at each point. The instance is the entire function
`xiQ s = s (1 − s) Λ₀ s − 1`, which is `s (1 − s) lamQ s` off the two poles: the control's analogue of `riemannXi`. -/

section Control

/-- The control's completed function with its two poles removed. Entire. -/
def xiQ (s : ℂ) : ℂ := s * (1 - s) * Schema.ZQ.zqPair.Λ₀ s - 1

/-- Off the two poles, `xiQ` is `s (1 − s)` times the completed function. -/
theorem xiQ_eq_mul {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : xiQ s = s * (1 - s) * Schema.ZQ.EF.lamQ s := by
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hs : s * s⁻¹ = 1 := mul_inv_cancel₀ h0
  have hs' : (1 - s) * (1 - s)⁻¹ = 1 := mul_inv_cancel₀ h1'
  unfold xiQ
  rw [Schema.ZQ.EF.lamQ_eq]
  linear_combination (1 - s) * hs + s * hs'

/-- Off the two poles, the zeros of `xiQ` are the zeros of the completed function. -/
theorem xiQ_eq_zero_iff {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : xiQ s = 0 ↔ Schema.ZQ.EF.lamQ s = 0 := by
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [xiQ_eq_mul h0 h1]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 h0
      · exact absurd h3 h1'
    · exact h2
  · intro h
    rw [h, mul_zero]

/-- The entire part of the control's completed function is invariant under `s ↦ 1 − s`. -/
theorem Lam0_one_sub (s : ℂ) : Schema.ZQ.zqPair.Λ₀ (1 - s) = Schema.ZQ.zqPair.Λ₀ s := by
  have h := Schema.ZQ.EF.lamQ_one_sub s
  rw [Schema.ZQ.EF.lamQ_eq, Schema.ZQ.EF.lamQ_eq, sub_sub_cancel] at h
  linear_combination h

/-- A power of the positive real base commutes with conjugation. -/
theorem qBase_cpow_conj (w : ℂ) : Schema.qBase ^ (conj w) = conj (Schema.qBase ^ w) := by
  have harg : (Schema.qBase).arg ≠ Real.pi := by
    rw [Schema.ZQ.qBase_eq, Complex.arg_ofReal_of_nonneg Schema.ZQ.lam_pos.le]
    exact Real.pi_pos.ne
  have h := Complex.cpow_conj Schema.qBase w harg
  rw [Schema.ZQ.qBase_eq, Complex.conj_ofReal] at h
  rw [Schema.ZQ.qBase_eq]
  exact h

/-- **The control's completed function commutes with conjugation**, off 1 and the poles of Γ. -/
theorem lamQ_conj {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hG : Complex.Gamma s ≠ 0) :
    Schema.ZQ.EF.lamQ (conj s) = conj (Schema.ZQ.EF.lamQ s) := by
  have h0' : conj s ≠ 0 := (map_ne_zero _).mpr h0
  have hG' : Complex.Gamma (conj s) ≠ 0 := by
    rw [Complex.Gamma_conj]
    exact (map_ne_zero _).mpr hG
  rw [Schema.ZQ.EF.lamQ_eq_mul h0' hG', Schema.ZQ.EF.lamQ_eq_mul h0 hG, map_mul, map_mul,
    Complex.Gamma_conj, Schema.ZQ.zq_conj h1, ← map_neg, qBase_cpow_conj]

/-- **The entire part commutes with conjugation**, at each point: from `lamQ_conj` on a dense set, by continuity. -/
theorem Lam0_conj (s : ℂ) : Schema.ZQ.zqPair.Λ₀ (conj s) = conj (Schema.ZQ.zqPair.Λ₀ s) := by
  have hd : Differentiable ℂ Schema.ZQ.zqPair.Λ₀ := Schema.ZQ.zqPair.differentiable_Λ₀
  have hc1 : Continuous fun z : ℂ => Schema.ZQ.zqPair.Λ₀ (conj z) :=
    hd.continuous.comp Complex.continuous_conj
  have hc2 : Continuous fun z : ℂ => conj (Schema.ZQ.zqPair.Λ₀ z) :=
    Complex.continuous_conj.comp hd.continuous
  have hB : (({1} : Set ℂ) ∪ Set.range (fun n : ℕ => -(n : ℂ))).Countable :=
    (Set.countable_singleton 1).union (Set.countable_range _)
  have hdense : Dense (({1} : Set ℂ) ∪ Set.range (fun n : ℕ => -(n : ℂ)))ᶜ := hB.dense_compl ℝ
  have heq : Set.EqOn (fun z : ℂ => Schema.ZQ.zqPair.Λ₀ (conj z))
      (fun z : ℂ => conj (Schema.ZQ.zqPair.Λ₀ z))
      (({1} : Set ℂ) ∪ Set.range (fun n : ℕ => -(n : ℂ)))ᶜ := by
    intro z hz
    have h1 : z ≠ 1 := fun h => hz (Or.inl h)
    have hn : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n h => hz (Or.inr ⟨n, h.symm⟩)
    have h0 : z ≠ 0 := by simpa using hn 0
    have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hn
    have hl := lamQ_conj h0 h1 hG
    rw [Schema.ZQ.EF.lamQ_eq, Schema.ZQ.EF.lamQ_eq] at hl
    simp only [map_sub, map_div₀, map_one] at hl
    show Schema.ZQ.zqPair.Λ₀ (conj z) = conj (Schema.ZQ.zqPair.Λ₀ z)
    linear_combination hl
  exact congrFun (hc1.ext_on hdense hc2 heq) s

theorem xiQ_one_sub (s : ℂ) : xiQ (1 - s) = xiQ s := by
  unfold xiQ
  rw [Lam0_one_sub]
  ring

theorem xiQ_conj (s : ℂ) : xiQ (conj s) = conj (xiQ s) := by
  unfold xiQ
  rw [Lam0_conj]
  simp only [map_sub, map_mul, map_one]

theorem differentiable_xiQ : Differentiable ℂ xiQ := by
  have hd : Differentiable ℂ Schema.ZQ.zqPair.Λ₀ := Schema.ZQ.zqPair.differentiable_Λ₀
  have h : xiQ = fun s : ℂ => s * (1 - s) * Schema.ZQ.zqPair.Λ₀ s - 1 := rfl
  rw [h]
  exact ((differentiable_id.mul ((differentiable_const (1 : ℂ)).sub differentiable_id)).mul hd).sub_const 1

/-- **The control has both symmetries.** -/
theorem xiQ_lineSymmetric : LineSymmetric xiQ := ⟨xiQ_one_sub, xiQ_conj⟩

/-- The control is real on the critical line. -/
theorem xiQ_im_eq_zero (t : ℝ) : (xiQ (linePt t)).im = 0 :=
  xiQ_lineSymmetric.im_eq_zero t

/-- **THEOREM (1) AT THE CONTROL.** Its derivative is purely imaginary at each point of the critical line. -/
theorem xiQ_deriv_re_eq_zero (t : ℝ) : (deriv xiQ (linePt t)).re = 0 :=
  xiQ_lineSymmetric.deriv_re_eq_zero differentiable_xiQ t

/-- **THEOREMS (2) AND (3) AT THE CONTROL.** Where its derivative does not vanish on the line, the two gradients are
nonzero and orthogonal. The same words as `riemannXi_crossing`, at a function with a zero off the line. -/
theorem xiQ_crossing {t : ℝ} (hs : deriv xiQ (linePt t) ≠ 0) :
    gradRe (deriv xiQ (linePt t)) ≠ (0, 0) ∧ gradIm (deriv xiQ (linePt t)) ≠ (0, 0) ∧
    (gradRe (deriv xiQ (linePt t))).1 * (gradIm (deriv xiQ (linePt t))).1 +
      (gradRe (deriv xiQ (linePt t))).2 * (gradIm (deriv xiQ (linePt t))).2 = 0 :=
  ⟨(grad_ne_zero_iff _).1.mpr hs, (grad_ne_zero_iff _).2.mpr hs, grad_orthogonal _⟩

end Control

/-! ## Part 6. The two statements of the order W-ORD-ROUTE-DE-EQUIV

The order asks for Lean in the place of two placeholders in SIDE-kernel, `topological_equivalence_placeholder`
(Kernel/SimplicityRouteD.lean :73) and `energy_positivity_equivalence_placeholder` (Kernel/SimplicityRouteE.lean :82).
Route D, "for every t₀ with F(t₀) = 0 there is ε > 0 with F(t₀ − ε)·F(t₀ + ε) < 0", holds exactly when each zero on the
line has odd order; a simple zero satisfies it, and so does a zero of order three; it is stated as the implication.
Route E, "F² + F'² > 0 at each height exactly when each zero on the line is simple", is the definition of a simple zero
written as a sum of two squares; it is stated as the equivalence and carries nothing beyond that definition.
Both are for any function with the two symmetries; ξ is the instance. `F` is `lineVal f`, the real function
`t ↦ Re f(1/2 + it)`; on the line `f` is real, so this is `f` itself there. -/

section RouteDE
open Filter Topology

/-- The real function on the line. -/
def lineVal (f : ℂ → ℂ) (t : ℝ) : ℝ := (f (linePt t)).re

/-- Its derivative in the height: minus the imaginary part of the complex derivative. -/
theorem LineSymmetric.hasDerivAt_lineVal (h : LineSymmetric f) (hd : Differentiable ℂ f) (t : ℝ) :
    HasDerivAt (lineVal f) (-(deriv f (linePt t)).im) t := by
  have h1 := hasDerivAt_along_im (hd (linePt t)).hasDerivAt
  have hsub : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
  have h2 : HasDerivAt (fun u : ℝ => f (linePt t + ((u - t : ℝ) : ℂ) * I))
      (I * deriv f (linePt t)) t := by
    have h3 := HasDerivAt.scomp t (by simpa using h1) hsub
    simpa [Function.comp_def] using! h3
  have e : (fun u : ℝ => f (linePt t + ((u - t : ℝ) : ℂ) * I)) = fun u => f (linePt u) := by
    funext u
    congr 1
    simp only [linePt]
    push_cast
    ring
  rw [e] at h2
  have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
  show HasDerivAt (fun u : ℝ => (f (linePt u)).re) _ t
  simpa [Function.comp_def, Complex.mul_re] using! h4

/-- On the line, `lineVal f` vanishes exactly where `f` does. -/
theorem LineSymmetric.lineVal_eq_zero_iff (h : LineSymmetric f) (t : ℝ) :
    lineVal f t = 0 ↔ f (linePt t) = 0 := by
  have him := h.im_eq_zero t
  constructor
  · intro h0
    exact Complex.ext (by simpa [lineVal] using h0) (by simpa using him)
  · intro h0
    simp [lineVal, h0]

/-- On the line, the derivative of `lineVal f` vanishes exactly where the complex derivative does. -/
theorem LineSymmetric.deriv_lineVal_eq_zero_iff (h : LineSymmetric f) (hd : Differentiable ℂ f) (t : ℝ) :
    deriv (lineVal f) t = 0 ↔ deriv f (linePt t) = 0 := by
  rw [(h.hasDerivAt_lineVal hd t).deriv, neg_eq_zero]
  have hre := h.deriv_re_eq_zero hd t
  constructor
  · intro h0
    exact Complex.ext (by simpa using hre) (by simpa using h0)
  · intro h0
    simp [h0]

/-- **ROUTE E.** `F² + F'²` is positive at each height exactly when no zero on the line is a zero of the
derivative. It restates the definition of a simple zero on the line. -/
theorem LineSymmetric.routeE (h : LineSymmetric f) (hd : Differentiable ℂ f) :
    (∀ t : ℝ, 0 < lineVal f t ^ 2 + deriv (lineVal f) t ^ 2) ↔
      ∀ t : ℝ, f (linePt t) = 0 → deriv f (linePt t) ≠ 0 := by
  constructor
  · intro hE t hz hd0
    have h1 := hE t
    rw [(h.lineVal_eq_zero_iff t).mpr hz, (h.deriv_lineVal_eq_zero_iff hd t).mpr hd0] at h1
    norm_num at h1
  · intro hS t
    by_cases hz : lineVal f t = 0
    · have hne : deriv (lineVal f) t ≠ 0 := fun h0 =>
        hS t ((h.lineVal_eq_zero_iff t).mp hz) ((h.deriv_lineVal_eq_zero_iff hd t).mp h0)
      have h2 : 0 < deriv (lineVal f) t ^ 2 := by positivity
      rw [hz]
      simpa using h2
    · have h2 : 0 < lineVal f t ^ 2 := by positivity
      have h3 : 0 ≤ deriv (lineVal f) t ^ 2 := sq_nonneg _
      linarith

/-- **ROUTE D, AS AN IMPLICATION.** At a zero on the line where the derivative does not vanish, the real function
takes values of opposite sign at `t₀ − ε` and `t₀ + ε`, for some `ε` below any given bound. The converse is false:
sign change at a zero says its order is odd. -/
theorem LineSymmetric.routeD_of_simple (h : LineSymmetric f) (hd : Differentiable ℂ f) {t₀ : ℝ}
    (hz : f (linePt t₀) = 0) (hs : deriv f (linePt t₀) ≠ 0) :
    ∀ δ > 0, ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ lineVal f (t₀ - ε) * lineVal f (t₀ + ε) < 0 := by
  have hF : HasDerivAt (lineVal f) (-(deriv f (linePt t₀)).im) t₀ := h.hasDerivAt_lineVal hd t₀
  have hF0 : lineVal f t₀ = 0 := (h.lineVal_eq_zero_iff t₀).mpr hz
  have hc0 : -(deriv f (linePt t₀)).im ≠ 0 := by
    intro h0
    have h1 : deriv (lineVal f) t₀ = 0 := by rw [hF.deriv]; exact h0
    exact hs ((h.deriv_lineVal_eq_zero_iff hd t₀).mp h1)
  intro δ hδ
  have hlo := hasDerivAt_iff_isLittleO_nhds_zero.mp hF
  have hev := hlo.def (half_pos (abs_pos.mpr hc0))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmin : 0 < min r δ := lt_min hr hδ
  refine ⟨min r δ / 2, by linarith, by linarith [min_le_right r δ], ?_⟩
  have hεpos : 0 < min r δ / 2 := by linarith
  have hεr : min r δ / 2 < r := by linarith [min_le_left r δ]
  have hp := hball (y := min r δ / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]; exact hεr)
  have hm := hball (y := -(min r δ / 2))
    (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hεpos]; exact hεr)
  simp only [hF0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hεpos] at hp hm
  rw [abs_le] at hp hm
  rw [show t₀ - min r δ / 2 = t₀ + -(min r δ / 2) by ring]
  have hc : (deriv f (linePt t₀)).im ≠ 0 := fun h0 => hc0 (by rw [h0, neg_zero])
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [abs_of_neg hneg] at hp hm
    have hprod := mul_neg_of_pos_of_neg hεpos hneg
    have h1 : 0 < lineVal f (t₀ + min r δ / 2) := by nlinarith [hp.1, hp.2, hprod]
    have h2 : lineVal f (t₀ + -(min r δ / 2)) < 0 := by nlinarith [hm.1, hm.2, hprod]
    exact mul_neg_of_neg_of_pos h2 h1
  · rw [abs_of_pos hpos] at hp hm
    have hprod := mul_pos hεpos hpos
    have h1 : lineVal f (t₀ + min r δ / 2) < 0 := by nlinarith [hp.1, hp.2, hprod]
    have h2 : 0 < lineVal f (t₀ + -(min r δ / 2)) := by nlinarith [hm.1, hm.2, hprod]
    exact mul_neg_of_pos_of_neg h2 h1

/-- Route E at ξ. -/
theorem riemannXi_routeE :
    (∀ t : ℝ, 0 < lineVal LiCriterion.riemannXi t ^ 2 + deriv (lineVal LiCriterion.riemannXi) t ^ 2) ↔
      ∀ t : ℝ, LiCriterion.riemannXi (linePt t) = 0 → deriv LiCriterion.riemannXi (linePt t) ≠ 0 :=
  riemannXi_lineSymmetric.routeE Keiper.differentiable_riemannXi

/-- Route D at ξ, as an implication. -/
theorem riemannXi_routeD_of_simple {t₀ : ℝ} (hz : LiCriterion.riemannXi (linePt t₀) = 0)
    (hs : deriv LiCriterion.riemannXi (linePt t₀) ≠ 0) :
    ∀ δ > 0, ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      lineVal LiCriterion.riemannXi (t₀ - ε) * lineVal LiCriterion.riemannXi (t₀ + ε) < 0 :=
  riemannXi_lineSymmetric.routeD_of_simple Keiper.differentiable_riemannXi hz hs

end RouteDE

end Crossing
end SIDEExplicitFormula
