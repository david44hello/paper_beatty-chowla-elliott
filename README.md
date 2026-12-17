# Frantzikinakis's (2020) Beatty Conjecture and Its Chowla Cousin Solved for Any Number of Sequences

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25316963](https://doi.org/10.5281/zenodo.25316963)  
**Hexagon:** [hexagon:2612.03286](https://hexagonmath.org/2612.03286)

This repository contains the frozen manuscript (`v201`), public LaTeX source, and Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization companion (`lean/`, `comparator/`, and `notes/`) for *Frantzikinakis's (2020) Beatty Conjecture and Its Chowla Cousin Solved for Any Number of Sequences*.

*(Manuscript note for `v201`: the earlier Figure 2 was removed during presentation cleanup, so the former Figure 3 is now Figure 2 in the `v201` manuscript; all theorem and equation numbers referenced by the Lean formalization are unchanged.)*

All 12 headline targets and 4 interface consistency witnesses compile with **zero errors**, **zero warnings**, **zero custom axioms**, and **strictly standard axioms** (`[propext, Classical.choice, Quot.sound]`).

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/beatty_chowla_elliott_v201.pdf` | Frozen `v201` manuscript PDF (47 pages) |
| `paper/beatty_chowla_elliott.tex` | Public LaTeX source for `v201` (with `paper/figs/`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`BeattyChowlaElliott`, `12` headline targets + `4` witnesses, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file and configuration (`nanoda 0.4.32`) |
| `notes/` | Theorem-by-theorem `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, and `FROZEN_STATEMENTS_SHA256SUMS` |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Overview of Targets

| # | Theorem | Paper Anchor | Scope Class | Summary |
|---:|---|---|---|---|
| 1 | `target1_collision_freeness_and_entropy_deficit` | Sec. 2.1 Eq. (2.2), Prop. 3.1 Eqs. (3.18)/(3.25), Lemmas 3.2–3.4(1), Sec. 3.2, Lemma 3.5 | Unconditional | Uniform Beatty preimage multiplicity `M_{c,C}`, inverse-branch reduction, Lemma 3.2(1)–(2) offset bound & exact squarefree collision exclusion, Lemma 3.4(1) rational-ratio prime exclusion, binary entropy deficit `b²/2 ≤ log 2 - h₂((1+b)/2)`, Gibbs entropy bound `H(P) ≤ C H(Q)`, and Prop. 3.1 sampling ratio `[1/3, 2/3]` & exponent decay |
| 2 | `target2_farey_spacing_and_component_sign_algebra` | Lemma 4.1 Eqs. (4.2)–(4.4), Sec. 4.2 Eqs. (4.8)–(4.10), Sec. 4.3 Eq. (4.21) | Unconditional | Farey cross-difference `1 / (4 L²)`, moving-slope intermediate-height bound `O_{c,C}(1/M + D/X)` and common-prime collision bound `O_{c,C}(1/M + 1/P)`, positive-domain rational sign extension, `IsRootedPartition (heightRoot M b)`, exact connected-component fair-sign Walsh expectation & odd-block residual identity, and squarefree-mask truncation `O_{c,C}(1/R)` |
| 3 | `target3_nested_floors_and_short_interval_reduction` | Sec. 4.4 Eqs. (4.23)–(4.25), Prop. 3.6 disjoint-class step, Sec. 5.2 Eq. (5.11) | Unconditional | Exact depth-`(r+1)` nested-floor error recursion `E_{r+1}(n)` and uniform bound `abs(E_r(n)) ≤ K_r`, finiteness & exact 1D Beatty increment-word complexity `≤ H + 1`, Prop. 3.6 disjoint-class-to-overlapping short-interval implication, and uniform ordinary-to-logarithmic partial summation on `(U, V]` as `V / U → ∞` |
| 4 | `target4_return_window_obstructions_prop17` | Prop. 1.7(1)–(3) abstract reductions, Cor. 1.5(2)–(3) Eqs. (5.21)–(5.22) | Unconditional | Abstract mean-zero sign reductions for all three Prop. 1.7 return-window obstructions (countable measurable window `→ 1/2`, doubling-sign set `A ⊇ 2ℕ` `→ 1/4`, explicit open `U ⊆ AddCircle 1` with `0 ∈ U`, `volume U ≤ 3/40 < 1/10`, and correlation `≥ 1/4` on both `[1, X]` and `[X, 2X]` at common arbitrarily large `X`), plus nilpotent expansion & metric Urysohn separator |
| 5 | `target5_thm12_thm13_cor16_moving_slope_and_chrst` | Conditional dyadic reductions for Theorems 1.2(2) & 1.3 | Quantitative reduction | From `MovingSlopeSamplingInput` and Target 2 (`FareyAndWalsh`), derives weighted dyadic sign laws for arbitrary tests `Ψ` and squarefree-mask tests `Φ` (Eq. 4.22) along `D_X → ∞, D_X = o(X)`, plus the fixed pairwise-irrational zero-edge threshold and `2^{-k}` dyadic sign uniformity for the given abstract sign function `ℓ` |
| 6 | `target6_periodic_approximation_and_resonance_merging` | Lemma 5.1 Eqs. (5.4), (5.6), Sec. 5.3 Eq. (5.14), Theorem 5.2 Eq. (5.17) | Unconditional | Divergent-loss finite-prime upper bound & CRT limiting mean, small-prime truncation `L¹` approximation with `roughPhase`, exact periodicity of `U_{f,R,J}` modulo `q ∏_{p ≤ R} p^J` & real-character `L¹` bound with `1 - f(p) χ(p)`, and exact resonance-merging factorization `∏ f_j(A_j m) = V_G(m) F_G(m)` with multiplicativity of `F_G` and periodicity of `V_{G,J}` |
| 7 | `target7_pretentious_distance_randomization_and_centering` | Theorem 2.3(6) Eq. (2.8), Lemma 6.2 Eqs. (6.9), (6.11), (6.19)–(6.20), Lemma 6.4 Eqs. (6.26)–(6.27) | Unconditional | Pretentious distance triangle inequality & prime-sum transfer, Rademacher unit-phase lift (`Re(z ω̄) = ‖z‖²`) & deterministic finite-expectation realization, local `p`-adic factor bounds `‖ν_p‖ ≤ 1` and `‖ν_p - 1‖ ≤ 2/(p-1)`, positive-domain fixed dilation of `S_W, B_W, R_W`, local product expansion error, contraction telescoping, and alternating binomial cancellation |
| 8 | `target8_torus_taylor_leibniz_and_vandermonde` | Lemma 7.1 Eq. (7.8), Lemma 7.2(1) single-step, Eq. (7.19), Lemma 7.3, Theorem 1.4 Parts 2 & 4 Eqs. (7.28)–(7.30) | Unconditional | Uniform logarithmic Taylor bound `2 (∑ abs(t_j)) (C_q/X)^{D+1}`, single-step zero-wraparound cell lemma, exact `r`-fold finite-difference expansion & discrete Leibniz product rule, linear independence on `[1, 2]` of `{log u, u⁻¹, ..., u⁻ᴰ}` and `{u⁻ʰ, ..., u⁻⁽ʰ⁺ᴰ⁾}`, closed-box `O(X)` height extraction, and Vandermonde `O(X^{m₀-1})` height inversion |
| 9 | `target9_second_derivative_cotangent_and_sharpness_witness` | Lemma 7.4 Eq. (7.26), Eq. (7.27), Theorem 1.4(1) | Unconditional | Exact cotangent reciprocal identity `(e^{id}-1)⁻¹ = -1/2 - (i/2) cot(d/2)`, monotone-cotangent Abel-summation bound `4 / sin(δ/2)` on gap intervals, exact one-step van der Corput differencing inequality, and unconditional `∃ c > 0` sharpness witness achieving correlation `> 1/2` on `(X, 2X]` at every order `k ≥ 2` |
| 10 | `target10_thm11_thm14_thm52_frantzikinakis_and_elliott` | Pretentious-branch factorization & distance/height extraction reductions for Theorems 1.1 & 1.4 | Quantitative reduction | From `FrantzikinakisCellInput`, derives individual ordinary means `M(f_j)`, ordinary product factorization `∏ M(f_j)`, and identical logarithmic limit on `(U, V]`; from `ElliottMomentInput`, derives transferred pretentious distance `≤ 2 K₁ + 3 K₀`, closed-box `O(X)` height, Vandermonde `O(X^{m₀-1})` height, and the unconditional `∃ c > 0` sharpness witness |
| 11 | `target11_weyl_equidistribution_and_hper_prod_free_frantzikinakis` | Sec. 5.4 Eq. (5.20), Theorem 1.1(1) pretentious branch without `hper_prod` | Quantitative reduction (Clauses 1–2 unconditional) | Proves multidimensional Weyl equidistribution on `(AddCircle 1)^d` for `ℚ`-linearly independent `{1, θ₁, ..., θ_d}`, unconditionally discharges Eq. (5.20) joint periodic-function equidistribution along Beatty sequences via Portmanteau weak convergence, and derives Theorem 1.1(1) pretentious-branch ordinary & logarithmic factorization from `FrantzikinakisIndepInput` (`hper_prod` removed) |
| 12 | `target12_full_small_c_sharpness_and_iterated_vdc` | Theorem 1.4(1) full small-`c` quantifier, Eq. (7.27) `r`-fold iterated van der Corput, Lemma 7.2(1) `r`-cube | Unconditional | Proves the full small-`c` quantifier (`∃ c₀ > 0, ∀ 0 < c ≤ c₀`) for the Theorem 1.4(1) `O(X)` sharpness witness at every order `k ≥ 2`, the exact `r`-fold iterated van der Corput differencing inequality with explicit `(2^r - 1)(1/L + 2L/N) + (2/L)^r` constants (Eq. 7.27), and the multi-step `r`-fold zero-wraparound cube lemma (Lemma 7.2(1)) |

## Scope Boundaries and Structured Intermediate Inputs

- **Targets 1–4, 6–9, and 12** (plus Clauses 1–2 of **Target 11**) are standalone unconditional Lean 4 + Mathlib theorems with zero external interfaces.
- **Targets 5, 10, and 11 (Clause 3)** are conditional quantitative reductions taking structured intermediate paper interfaces declared in `lean/BeattyChowlaElliott/Core.lean` and `lean/BeattyChowlaElliott/Phase2Core.lean` (note that the historical identifier names `target5_thm12_thm13_cor16_...` and `target10_thm11_thm14_thm52_...` are preserved for lock compatibility and must be read strictly according to their exact Lean types):
  1. **`MovingSlopeSamplingInput`** (used by Target 5 together with Target 2 in `MovingSlopeReduction.lean`; Target 3 in `NestedFloors.lean` is proved separately): assumes the paper's masked fixed-height-`M` odd-block residual bound `≤ C_samp / M` uniform across fixed squarefree cutoffs `R` and masks on dyadic intervals `I_X ⊆ [X, 2X]`, for an abstract completely multiplicative sign sequence `ℓ : ℕ → ℤ`. The deterministic entropy-budget argument (Proposition 3.1), `[Ope26]`/`[Voj26]`, and instantiation for the concrete Liouville function remain in the paper.
  2. **`FrantzikinakisCellInput`** (used by Target 10 together with Targets 1, 3, 6, and 7) and **`FrantzikinakisIndepInput`** (used by Target 11 Clause 3 together with Targets 6 and 10): both records assume the pretentious prime-sum condition Eq. (5.13). Target 10 assumes the joint periodic-approximant equidistribution Eq. (5.20) (`hper_prod`); Target 11 derives Eq. (5.20) from the assumed `ℚ`-linear independence of `{1, α₁, ..., α_k}`. The strongly aperiodic branch, general Haar/orbit-closure law, and Corollary 1.6 / full Theorem 5.2 assembly remain in the paper.
  3. **`ElliottMomentInput`** (used by Target 10 together with Targets 7–9): assumes the Lemma 6.1/6.4 pretentious distances, closed-box `M₁(y)` bound for `t_X`, and separated general-slope moments for the separate family `t_gen`. Deduction of those inputs from a large correlation, primitive characters, cell construction, and twist separation (`[Pou26a]`) remain in the paper.
- **Domain convention:** `beattyPos α β e n := (perturbedBeatty α β e n).toNat` maps nonpositive values to `0`; for positive slopes `α ≥ c > 0` and uniformly bounded offsets/errors, all sampled arguments on `[X, 2X]` are positive for sufficiently large `X`, so the convention is asymptotically harmless.
- **Consistency witnesses:** `lean/BeattyChowlaElliott/ConsistencyWitnesses.lean` and `lean/BeattyChowlaElliott/TorusEquidistribution.lean` prove `Nonempty` for all four interface records via explicit examples (`nonempty_moving_slope_sampling_input`, `nonempty_frantzikinakis_cell_input`, `nonempty_elliott_moment_input`, and the irrational-slope `α 0 = √2` witness `nonempty_frantzikinakis_indep_input`). These witness inhabitance only and do not establish the paper's analytic hypotheses for the Liouville function or general pretentious multiplicative functions.

Detailed per-target scope disclosures live in `notes/CLAIM_MAP.tsv` and `notes/WHAT_TO_READ.md`.

## Verification and Reproduction

From the repository root:

```bash
sha256sum -c notes/FROZEN_STATEMENTS_SHA256SUMS && (cd lean && lake build BeattyChowlaElliott && lake env lean PrintAxioms.lean && lake env leanchecker --verbose BeattyChowlaElliott)
```

To verify definitional declaration-type equality between `comparator/Challenge.lean` and the compiled `BeattyChowlaElliott` library with Lake Comparator, assemble a comparator workspace containing `comparator/Challenge.lean`, `comparator/comparator.json`, `comparator/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/BeattyChowlaElliott.lean`, and `lean/BeattyChowlaElliott/`, and run:

```bash
lake --no-cache comparator --config=comparator.json
```

*(Note: native `leanchecker` replay peaked at ~6.09 GiB RSS during independent verification; allow memory headroom accordingly.)*

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, `notes/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
