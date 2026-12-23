# Frantzikinakis's (2020) Beatty Conjecture and Its Chowla Cousin Solved for Any Number of Sequences

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/IARSP.RWQGY  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25560749  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25316963  
**Hexagon:** https://hexagonmath.org/2612.03286  

## Repository Contents

- `paper/beatty_chowla_elliott_v2.pdf` — Frozen `v2` manuscript PDF (47 pages).
- `paper/beatty_chowla_elliott_v2.tex` — Public LaTeX source for `v2` (with `paper/figs/`).
- `lean/`, `comparator/`, `notes/` — Pure-Mathlib Lean 4 formalization companion and `lake comparator` harness (pinned at tag [`v2`](https://github.com/david44hello/paper_beatty-chowla-elliott/tree/v2/lean), Apache License 2.0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_beatty-chowla-elliott/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 9 of 12 checked statements are proved unconditionally (nine standalone structural components covering Beatty collision-freeness and entropy deficits of Sections 2–3, Farey spacing and connected-component Walsh sign algebra of Section 4, nested-floor error bounds, Sturmian carry complexity, and short-interval and partial-summation reductions of Sections 3–5, abstract mean-zero return-window obstructions for Proposition 1.7, periodic approximation and resonance merging of Section 5, pretentious-distance and centering identities of Section 6, logarithmic Taylor, discrete Leibniz, and Vandermonde height bounds of Section 7, cotangent exponential-sum and one-step van der Corput bounds of Section 7, and the full small-c sharpness witness, r-fold iterated van der Corput inequality, and r-cube lemma of Theorem 1.4 part 1 and Section 7), and 3 (the conditional moving-slope and pairwise-irrational dyadic sign reductions for Theorems 1.2 part 2 and 1.3, the pretentious-branch factorization and Elliott distance and height reductions for Theorems 1.1 and 1.4, and the independence-driven pretentious-branch factorization for Theorem 1.1 part 1 (whose first two clauses prove multidimensional Weyl and periodic Beatty equidistribution unconditionally)) are proved from four satisfiable intermediate paper interfaces encoding the masked fixed-height odd-block sampling bound, pretentious prime-sum and periodic-approximant equidistribution hypotheses, and Elliott distance and boxed/separated moment bounds (while the underlying analytic inputs from (OpenAI, 2026; Vojdanovski, 2026; Pouly, 2026), Proposition 3.1, and instantiation for the concrete Liouville function remain in the paper), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The full unconditional conjectures of Theorems 1.1–1.4 and 5.2, Corollaries 1.5–1.6, the concrete Liouville instantiation of Proposition 1.7, the strongly aperiodic branch, and the general orbit-closure Haar law are not formalized as stated.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, `notes/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:15:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
