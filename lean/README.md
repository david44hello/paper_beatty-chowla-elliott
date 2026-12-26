<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization.** Lean proves supporting results and checks deductions that assume steps of this paper’s own proof. The full Frantzikinakis and Beatty–Chowla conjectures are outside Lean.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel accepted the proofs under their stated hypotheses. | passed |
| nanoda | An independent proof checker agreed with Lean. | passed |
| Comparator | The proofs match the 12 selected Lean statements. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_beatty-chowla-elliott/
<!-- LIVE-LINKS-END -->

# Correlations along Beatty sequences

Theorem numbers as in version 3 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_beatty-chowla-elliott).

**What Lean proves.** Nine statements (1–4, 6–9 and 12) give supporting results, including collision bounds, estimates for nested floors and an iterated van der Corput inequality. The first two parts of [statement 11](BeattyChowlaElliott/TorusEquidistribution.lean) prove equidistribution on a torus and the corresponding limit for products of periodic functions along Beatty sequences under rational independence.

**What remains in the paper.**

- Statement 5 assumes a sampling bound for an abstract sign sequence. Lean does not establish it for the Liouville function.
- Statement 10 assumes a prime-sum condition, joint equidistribution of periodic approximants, and distance and moment bounds in [Core.lean](BeattyChowlaElliott/Core.lean). Lean does not derive the moment estimates from large correlation.
- The last part of statement 11 uses the equidistribution result above but still assumes the prime-sum condition in [Phase2Core.lean](BeattyChowlaElliott/Phase2Core.lean). The strongly aperiodic case and the general resonance law in Theorem 1.1 remain outside Lean.

The [claim map](../notes/CLAIM_MAP.tsv) lists the twelve statements in [Challenge.lean](../comparator/Challenge.lean). The [reading guide](../notes/WHAT_TO_READ.md) links them to the proofs.

## How to check the proofs

Install Git and [elan](https://github.com/leanprover/elan). From this `lean/` directory, run

```bash
lake exe cache get
lake build
lake env lean PrintAxioms.lean
```

The project selects Lean 4.35.0. A successful build checks the library. [PrintAxioms.lean](PrintAxioms.lean) lists the axiom dependencies of the twelve statements and four consistency witnesses. Expect only Lean’s three standard axioms. The witnesses show that the hypotheses can hold in examples.

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](../LICENSE-APACHE).
