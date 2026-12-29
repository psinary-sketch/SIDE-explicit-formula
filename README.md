# SIDE-explicit-formula

**The criterion kernel of the PLACE TO STAND programme.** Over Mathlib and the vendored explicit formula for ζ it compiles Weil's criterion as an equivalence with the Riemann Hypothesis, the same criterion at Dirichlet L-functions and in Li's form, and its detection at a control: an Epstein zeta function with a functional equation, no Euler product and a zero off the line.

## What this kernel proves, and how to check it

Each statement below is a theorem of this repository at tag `v0.63`. Each depends on the axioms `propext`, `Classical.choice` and `Quot.sound` and on no other; no file uses `native_decide`, and no print below lists `sorryAx`. To check one: build at the tag, open the file at the line, and run `#print axioms` on the name. `SIDEExplicitFormula/OnePageStatement.lean` gathers the statements in one file.

**The test class.** `classK` (`H2Sign.lean` :24): the even, twice continuously differentiable, compactly supported functions k of the form k = h ⋆ h̃ for a twice continuously differentiable, compactly supported h. *Weil positivity* (`h2_sign`, :29) is the statement that for every k in the class, 0 ≤ P(k) − Σ(k) + A(k): the pole term, less the sum over prime powers, plus the archimedean term of the explicit formula.

| Statement | Declaration | File and line |
|---|---|---|
| Weil positivity on the test class holds if and only if the Riemann Hypothesis does, the Hypothesis as Mathlib defines it (`RiemannHypothesis`). Both directions are proved, with no hypothesis. | `h2_sign_iff_rh` | `OnePageStatement.lean` :65 |
| The same for L(s, χ), χ a primitive Dirichlet character other than the trivial one. | `h2_sign_chi_iff_grh_chi` | `OnePageStatement.lean` :69 |
| Li's criterion: λₙ ≥ 0 for every n if and only if the Riemann Hypothesis. | `li_nonneg_iff_rh` | `OnePageStatement.lean` :78 |
| **The control.** For the Epstein zeta function of x² + xy + 6y² (discriminant −23), which has a functional equation and no Euler product, positivity fails: there is a k in the test class, vanishing outside [−log 1024, log 1024], at which the same expression with the control's coefficients has negative real part. The proof uses the control's coefficients and no zero: k is the autocorrelation of an explicit cubic spline with integer data, each constant of the arithmetic side is bounded on a rational interval, and the sign is a comparison of rational numbers (`arith_num`, `Window/ArithJoin.lean` :188). | `controlFailureExists` | `Window/ArithNeg.lean` :31; stated at `ControlFailureExists.lean` :23 |
| The control has a zero off the line Re s = 1/2 (after Davenport and Heilbronn, 1936). | `zq_offline_zero` | `OnePageStatement.lean` :111 |
| Where the control differs from ζ, in two facts: its prime-side coefficient at 6, which is no prime power, is 2 log 6; and its coefficients are not all nonnegative (the one at 48 is negative), where ζ's are Λ(n) ≥ 0. | `cQ_six`, `cQ_not_nonneg` | `Schema/ZQ/Mechanism/CoeffSign.lean` :247, :291 |
| At the class character ψ of the same field, whose L-function has an Euler product, the criterion is again an equivalence. | `psi_criterion` | `Schema/Field23/Psi/Criterion.lean` :42 |
| From the Riemann Hypothesis and the same hypothesis for every Dirichlet L-function, positivity follows at ζ and at each family member. The two premises are named in the theorem's signature. | `positivity_of_premises` | `Composition.lean` :41 |

**Where the Hypothesis rests.** The inequality W(k) ≥ 0 on the test class is the located statement: the one statement at which the Hypothesis rests. At ζ this kernel holds the equivalence with no premise and the inequality on the two named premises; and the same criterion, run at a function with a functional equation of the same kind and no Euler product, returns a compiled negative. Every equivalence above and every statement at the control holds with no premise.

**How the inequality was located.** By exhaustive enumeration of the specification n² → θ → ξ, which determines ξ and is read as seven instructions, each with its own compiled condition on σ. That work is in the kernels SIDE-kernel and SIDE-lv-conservation, and *Weil positivity is equivalent to the Riemann Hypothesis* sets it beside the criterion.

**Where the prints are kept.** The relay's bank `data/b855_rows_in_prints.txt` holds, for each row of each paper's Correspondence table, the axiom print at this tag. The papers are deposited at Zenodo; the monograph's record for all versions is 10.5281/zenodo.19675355.

## Build and history


The modules under `Zeta23/` are byte-identical copies of files in `anthropics/formal-math` (the `zeta23` formalization) at the
pin recorded below, and those under `Vendored/Bulka/` of the second source tabled in the section amended at b566; each carries
a prepended attribution header and nothing else was changed. The modules under `SIDEExplicitFormula/` are this programme's.

| | |
|:--|:--|
| source | `anthropics/formal-math`, the `zeta23` formalization |
| pin | `v1.0` = `3635e74826a4c1fcece7d1cd2b6fa75e43a00510` |
| modules vendored | 57 -- the local import closure of `Zeta23.WeilEF.Main` |
| of those, derived from PrimeNumberTheoremAnd | 10, under `Zeta23/FromPNTPlus/` |
| toolchain | `leanprover/lean4:v4.33.0-rc2` -- as zeta23 pins it |
| mathlib | `51e6992efd06` -- as zeta23 pins it |
| licence | Apache 2.0; `LICENSE` and `NOTICE` carried whole from the source |

**WHY THE PIN IS `v1.0`.** `EF_lit`'s statement was read at tag `v1.0` and at `fbdc36b` and
the two are byte-identical (sha256 `0255fa699a72c941d7dcb70e0232a0184fb9e0c48c66659a6a237c4022000fe6`), so the order's rule
selects the tag. The comparison is banked at `relay/data/b495_pin.txt`.

**THE PROFILE.** `h2_sign_iff_rh` depends on the axioms
`[propext, Classical.choice, Quot.sound]` and on no other (relay
`data/b536_components.txt` :12); each section below names the
relay bank that holds the prints of the declarations it lists.

**TOOLCHAIN DIVERGENCE IS EXPECTED.** SPIRAL_MAP section 7 rule 4 pins the federation to one
toolchain "unless stated otherwise"; this kernel states otherwise, and pins what its source
pins, because a vendored body must compile against the library its author compiled it against.

## Amended at act b566 (ruling (R176)(3)) -- the toolchain moved, and a second source vendored

**The two pin rows above are superseded by this section, which is appended; nothing above it is edited.** At b566 the kernel's
toolchain and Mathlib moved to the pins of the second vendored source, after a trial both ways (relay `data/b566_trials.txt`):
the backport of that source to `v4.33.0-rc2` / `51e6992e` stopped on three unknown identifiers (`ite_eq_right`, `ite_eq_left`,
core lemmas that enter Lean at `v4.34.0-rc1`), and the forward move built every module of this kernel with no source edit.

| | |
|:--|:--|
| toolchain | `leanprover/lean4:v4.34.0-rc1` |
| mathlib | `de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11` |
| second source | `github.com/nicholasbulka/li-criterion-rh-equivalence-lean` |
| its pin | `35df682f3b709ffe5fbcfdd452dfa964bd622b87` |
| modules vendored | 33 -- the local import closure of `Lc.LiCriterion.Fidelity`, which contains that of the converse `LiCriterion.positivity_implies_RH`; under `Vendored/Bulka/`, as the library `BulkaVendored` |
| licence | Apache 2.0; its `LICENSE` carried whole at `Vendored/Bulka/LICENSE`; attribution in `NOTICE`; the source carries no NOTICE file |
| bodies | byte-identical to the source at the pin, each under a prepended attribution header carrying its body's sha256 (Zeta23's form) |

**What this programme wrote at b566** is `SIDEExplicitFormula/LiCriterionBridge.lean` (with `AxiomCheckLiCriterion.lean`):
the equality of the kernel's `LiCoeff (n + 1)` with the vendored Taylor coefficient's real part, and from it
`li_nonneg_iff_rh : (∀ n, 0 ≤ LiCoeff n) ↔ RiemannHypothesis` and `arith_limit_nonneg_iff_rh`, the vendored converse consumed
by name. Their prints are banked at relay `data/b566_prints.txt`. A vendored copy is not a result; a print is a print.

## Appended at act b567 (ruling (R177)(5)-(6)) -- the residue premise, and the representation of L(s, χ) on the strip

**Nothing above this section is edited; the toolchain and pins are b566's.** What this programme wrote at b567:

| module | what it holds |
|:--|:--|
| `SIDEExplicitFormula/ResidueDischarge.lean` | `Register4_positivity`, restated from SIDE-lv-conservation (`RegisterPentagon.lean` :152 at `2f71068`, cited, not imported); `liCoeff_zero`; `register4_positivity_liCoeff_imp_rh : Register4_positivity LiCoeff → RiemannHypothesis` -- the Li-channel premise of lv's `residue_irreducible` at `lam := LiCoeff` |
| `SIDEExplicitFormula/Chi/ZetaBoundsStrip.lean` | for `χ ≠ 1`: `LFunction_eq_mul_integral : L(s, χ) = s ∫_(1,∞) S_χ(t) t^(−s−1) dt` on `0 < re s` (Mathlib's `LSeries_eq_mul_integral`, its Mellin differentiability, the identity theorem); the analogues of Zeta23's `HasDerivAtZeta0`, `Zeta0EqZeta`, `DerivZeta0EqDerivZeta` and `ZetaBnd_aux1b` for `LFunction0` |
| `SIDEExplicitFormula/Chi/Statement.lean` | `literatureRHS_chi` and `EF_lit_chi`, the explicit formula for `χ`, STATED and not proved; the archimedean bracket by parity |

Their prints: `AxiomCheckResidue.lean` and `AxiomCheckChiStrip.lean`, banked at relay `data/b567_residue_prints.txt` and
`data/b567_chi_prints.txt`. Nothing here proves RH or GRH; a print is a print.

## Appended at act b569 (ruling (R179)(2), (6)) -- the page's two converses, and EF_lit's route for χ to its good heights

**Nothing above this section is edited; the toolchain and pins are b566's.** What this programme wrote at b569:

| module | what it holds |
|:--|:--|
| `SIDEExplicitFormula/PageConverses.lean` | `rh_imp_register4_positivity_liCoeff`, `register4_positivity_liCoeff_iff_rh`, `rh_imp_taylorCoeff_nonneg`, `taylorCoeff_nonneg_iff_rh` -- the converses of the two compiled implications the page THE_CLAUSE_AND_ITS_COMPILED_FACES.md carried at v0.10, each a composition of compiled pieces |
| `SIDEExplicitFormula/Chi/ZetaGrowth.lean` | for `χ ≠ 1`: `LFunction χ` entire; `‖L(s, χ)‖ ≤ (N + 1)‖s‖ / Re s` on `0 < Re s`; linear growth and its consumer forms; on `Re s ≥ 2`, `‖L(s, χ) − 1‖ ≤ π²/6 − 1` and the bounds it gives (the analogue of Zeta23's `RvM/ZetaGrowth.lean`) |
| `SIDEExplicitFormula/Chi/LocalCount.lean` | `chiZeroConfig_local_count : N_χ(t, t+1] ≤ A₀ log(|t| + 3)` (the analogue of `RvM/LocalCount.lean`) |
| `SIDEExplicitFormula/Chi/ZeroSummability.lean` | `EF_zero_sum_summable_chi` -- the Summable conjunct of `EF_lit_chi` (Zeta23's generic summability at `chiZeroConfig`) |
| `SIDEExplicitFormula/Chi/XiLogDeriv.lean` | `Λ(·, χ) = gammaFactor χ · L(·, χ)` on `0 < Re s`; `rootNumber_ne_zero`; `Λ'/Λ(1 − s, χ) = −(log N + Λ'/Λ(s, χ⁻¹))` |
| `SIDEExplicitFormula/Chi/CountByIntegral.lean` | the zeros of `Λ(·, χ)` are exactly the nontrivial zeros of `L(·, χ)`; its order on `0 < Re s` |
| `SIDEExplicitFormula/Chi/Landau.lean` | `LFunction_logDeriv_partial_fraction` -- Landau's partial fraction for `L'/L(·, χ)` |
| `SIDEExplicitFormula/Chi/GoodHeights.lean` | `good_heights_chi` -- heights with `L ≠ 0` and `‖L'/L‖ ≪ log²` on the horizontal segments |

`EF_lit_chi`'s proof is HELD at the χ-analogue of Zeta23's `WeilEF/VerticalLine.lean`: for odd `χ` the Γ factor is
`Γℝ(s + 1)`, and Zeta23's `norm_logDeriv_Gammaℝ_le` (from `digamma_growth_strip`, `1/4 ≤ Re w ≤ 1`) does not reach
`σ + 1 ∈ [3/2, 5/2]`; the attempt is on the branch `grh-weil-b569-held` and is not on main. Their prints:
`AxiomCheckConverses.lean` and `AxiomCheckChiRoute.lean`, banked at relay `data/b569_converse_axiomcheck.txt` and
`data/b569_chi_prints.txt`. Nothing here proves RH or GRH; a print is a print.

## Appended at act b570 (ruling (R180)(5)) -- the wider strip, the odd case, the prime and Γ sides for χ, the rectangle

**Nothing above this section is edited; the toolchain and pins are b566's; Zeta23's files are unedited.** What this
programme wrote at b570:

| module | what it holds |
|:--|:--|
| `SIDEExplicitFormula/Chi/GammaWide.lean` | `digamma_growth_strip_wide` (`1/4 ≤ Re s ≤ 2`) and `norm_logDeriv_Gammaℝ_le_wide` (`3/2 ≤ σ ≤ 5/2`): Zeta23's own argument with the interval changed |
| `SIDEExplicitFormula/Chi/VerticalLine.lean` | `norm_logDeriv_gammaFactor_le` (the odd case by the wider strip); the prime side for χ on `Re s = c > 1` (`prime_side_line_chi`: `Σ χ(n)Λ(n) n^(−1/2) k(log n)`, from Mathlib's `LSeries_twist_vonMangoldt_eq`); the Γ side `gamma_line_shift_chi` |
| `SIDEExplicitFormula/Chi/Contour.lean` | `rectangle_identity_chi`: the weighted argument principle for `H·Λ'/Λ(·, χ)`; no pole terms |

`EF_lit_chi`'s proof is HELD at Zeta23's `WeilEF/FullLine.lean`: its fold of the left vertical onto the right line uses
`Λ'/Λ(1 − s) = −Λ'/Λ(s)`, which for χ is `−(log N + Λ'/Λ(s, χ⁻¹))` (`Chi/XiLogDeriv.lean`); FullLine's χ statement carries
χ⁻¹ and the conductor and is not yet stated. Prints: `AxiomCheckChiAct5.lean`, banked at relay `data/b570_chi_prints.txt`.
Nothing here proves RH or GRH; a print is a print.

## Appended at act b571 (ruling (R181)(4)) -- FullLine at χ⁻¹ with the conductor, the route after it, the explicit formula for χ

**Nothing above this section is edited; the toolchain and pins are b566's; Zeta23's files are unedited.** What this
programme wrote at b571:

| module | what it holds |
|:--|:--|
| `SIDEExplicitFormula/Chi/FullLine.lean` | the full-line integrand for χ, `Fline_chi` -- `H(c+it)·Λ'/Λ(c+it, χ) + H(1−c−it)·Λ'/Λ(c+it, χ⁻¹) + H(1−c−it)·log N`, the conductor term (`FlineCond_chi`) its own summand; the fold `verticals_eq_chi` through `Λ'/Λ(1 − s, χ) = −(log N + Λ'/Λ(s, χ⁻¹))`; the heights lemma (the left half by the functional equation onto χ⁻¹ and b562's pairing) |
| `SIDEExplicitFormula/Chi/Horizontal.lean` | `horizontal_vanish_chi`: the horizontal sides vanish along good heights; the χ⁻¹ side bounded through the pairing differentiated, `logDeriv_LFunction_inv_conj` |
| `SIDEExplicitFormula/Chi/ZeroSumLimit.lean` | `zero_sum_limit_chi`: the truncated zero sums converge to the tsum over `chiZeroConfig` |
| `SIDEExplicitFormula/Chi/FullLineAssembly.lean` | `full_line_identity_chi`: `(1/2π)∫ Fline_chi = Σ_ρ m_ρ H(ρ)`, no pole terms |
| `SIDEExplicitFormula/Chi/Main.lean` | `EF_lit_chi_holds : EF_lit_chi χ hχ h1` for primitive `χ ≠ 1`: the Γ part on the critical line (`gammaFactor_bracket`), the prime lines at χ and at χ⁻¹ (`χ⁻¹(n) = conj χ(n)`), and the conductor term `log N·(1/2π)∫ h`, which joins the Γ part's `−log π` in the bracket's `log(N/π)` |

Prints: `AxiomCheckChiAct6.lean`, banked at relay `data/b571_chi_prints.txt` -- every declaration within
`[propext, Classical.choice, Quot.sound]`. `EF_lit_chi` (Chi/Statement.lean) is unedited; this act proves it.
Nothing here proves RH or GRH or locates any zero of any `L(s, χ)`; a print is a print.

## Appended at act b572 (ruling (R182)(4)) -- the criterion at the χ-instance

**Nothing above this section is edited; the toolchain and pins are b566's; Zeta23's files are unedited.** What this
programme wrote at b572:

| module | what it holds |
|:--|:--|
| `SIDEExplicitFormula/Chi/CriterionForward.lean` | `zeroSide_chi` and its identity with `archTerm_chi − primeSum_chi` (from `EF_lit_chi_holds`); `rh_strip_chi` and its equivalence with `GRH_chi`; the forward half `grh_chi_imp_h2_sign_chi` |
| `SIDEExplicitFormula/Chi/CriterionConverse.lean` | PowerLimit's L7e carried to `chiZeroConfig` with `chiZeroConfig_local_count` (generated by named replacements); `h2_sign_chi_imp_grh_chi`; **`h2_sign_chi_iff_grh_chi`** |

The statement is b562's `h2_sign_chi` (GRHWeil.lean), over the χ-configuration alone: the ζ criterion's proof consumes the
configuration's reflection ρ ↦ 1 − ρ̄ and no conjugation fact. Prints: `AxiomCheckChiAct7.lean`, banked at relay
`data/b572_chi_prints.txt` -- every declaration within `[propext, Classical.choice, Quot.sound]`.
An equivalence between open statements: nothing here proves RH or GRH or locates any zero of any `L(s, χ)`.

## Appended at act b573 (ruling (R183)(4)) -- the generic schema, ζ and χ as instances

**Nothing above this section is edited; the toolchain and pins are b566's; Zeta23's files are unedited.** What this
programme wrote at b573:

| module | what it holds |
|:--|:--|
| `SIDEExplicitFormula/Schema/Config.lean` | `WeilConfig`: Zeta23's `ZeroConfig` and three fields read off the consuming lemmas -- EF (`rhs`, `ef`), COUNT (`count`), TARGET (`target`, `target_iff`); `h2_sign_cfg`, `online`; the forward half |
| `SIDEExplicitFormula/Schema/Converse.lean` | PowerLimit's L7e carried to any `WeilConfig` (generated by named, asserted replacements); `h2_sign_cfg_iff_online`, **`h2_sign_cfg_iff_target`** |
| `SIDEExplicitFormula/Schema/Instances.lean` | `zetaWeilConfig`, `chiWeilConfig`; the two equality-of-statements checks, each by `rfl`: the schema at ζ is `h2_sign ↔ RiemannHypothesis`, at χ `h2_sign_chi χ ↔ GRH_chi χ` |

Prints: `AxiomCheckSchemaAct8.lean`, banked at relay `data/b573_schema_prints.txt` -- every declaration within
`[propext, Classical.choice, Quot.sound]`. Equivalences between open statements: nothing here proves RH or GRH or locates
any zero.

## Appended at act b743 (ruling (R353)(4)(A)) -- the Epstein instance on the branch zq-b730

The branch `zq-b730` (at `14ca5725`), not this README's main, carries the Epstein zeta of x² + xy + 6y² as a Lean object, 46 modules under `SIDEExplicitFormula/Schema/ZQ/`. On it: one zero of Z_Q0 located off the line in Lean, in box A at γ ≈ 16.29, with the standard three; Li-nonnegativity for zqZeroConfig refuted as a theorem; 68 zeros numerically located stand numerical; nothing here bears on ζ (`zq_offline_zero` and `zq_li_nonneg_fails`, `SIDEExplicitFormula/Schema/ZQ/OffZero/SP4.lean` :32 and :36, run 42068096322). The branch stays a branch; nothing on main changes by this section.
