# Frantzikinakis's (2020) Beatty Conjecture and Its Chowla Cousin Solved for Any Number of Sequences

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/IARSP.RWQGY  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25670540  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25316963  
**Hexagon Math:** https://hexagonmath.org/2612.03286

## Abstract

We prove Frantzikinakis's (2020) Beatty conjecture and Conjecture 5.2 of Crnčević, Hernández, Rizk, Sereesuchart, and Tao in ordinary averages for every fixed number k ≥ 1 of Beatty sequences ⌊α_j n + β_j⌋ (α_j > 0, β_j ∈ ℝ), under each conjecture's independence hypothesis. We assume no quantitative Diophantine approximation conditions. In the irrational-ratio Beatty setting, earlier full-cancellation results beyond k=1 reached only k=2 in logarithmic averages, together with a partial logarithmic bound in the homogeneous case for k ≥ 3. When 1, α_1, ..., α_k are linearly independent over ℚ, we show that correlations of fixed real multiplicative functions into [-1,1] factor into the product of their means. For arbitrary fixed slopes the limit still exists, and we evaluate it by an explicit torus resonance law. When the ratios α_i/α_j are pairwise irrational, Liouville products cancel against bounded integer perturbations and bounded weights whose joint record is empirical-measure deterministic, and we deduce moving-orbit Beatty–Sarnak disjointness. We also prove a uniform moving-slope joint Liouville and Möbius sign law on compact positive-slope and bounded-offset ranges, together with a sharp inverse theorem for varying multiplicative functions at fixed slopes with 1, α_1, ..., α_k linearly independent over ℚ. Finally, we obtain extensions to convex Bohr windows, continuous nilsequences, and nested floors within each theorem's scope, and counterexamples for unrestricted return windows. Our proofs build on recent preprints establishing the extended Riemann hypothesis and Vojdanovski's and Pouly's integer-affine theorems.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_beatty-chowla-elliott/tree/main/lean

## Contents

- `paper/beatty_chowla_elliott_v4.pdf`: the paper (v4, 49 pages).
- `paper/beatty_chowla_elliott_v4.tex`: its LaTeX source.
- `paper/figs/fig1_beatty_landscape.pdf, paper/figs/fig2_farey_collision_and_components.pdf, paper/figs/fig3_elliott_height_sharpness.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_beatty-chowla-elliott/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_beatty-chowla-elliott/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:15:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_beatty-chowla-elliott/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_beatty-chowla-elliott/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:18:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981465** (`2026-12-24 19:41:33 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_beatty-chowla-elliott/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_beatty-chowla-elliott/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:40:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981756** (`2026-12-26 23:49:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
