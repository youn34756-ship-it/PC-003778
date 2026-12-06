# PC-003778 — Local parent Hamiltonians for even-occupation Dicke states

Jing-Hong Han — College of Science, China Agricultural University.

**Verified: the entire registered theorem passes Lean 4.35.0 and `lake comparator` with the official challenge statement and axiom whitelist.**

- [Verified standalone Solution.lean](https://github.com/youn34756-ship-it/PC-003778/blob/2f1e0546bd33f43978ac77bf5f04a847aa706c6d/Solution.lean)
- [Official Challenge.lean](Challenge.lean)
- [Analytical proof](PROOF.md): the uniform bound R=2r, its analytic sharpness, and range r for N>2r.
- [Successful GitHub Actions verification (run 28)](https://github.com/youn34756-ship-it/PC-003778/actions/runs/47655894081)
- Verified commit: `2f1e0546bd33f43978ac77bf5f04a847aa706c6d`.

The registered theorem `evenOccupation_uniformLocalRightFactors` depends only on `propext`, `Classical.choice`, and `Quot.sound`. The comparator reports: "Lean default kernel accepts the solution" and "Your solution is okay!"

The official problem package contains a single registered theorem. Its checker assigns score 1 and milestone L4 (level A) when the comparator succeeds. The GitHub run reproduced the registered comparator configuration using the official Lean and Mathlib versions. Independent Physics Commons submission and acceptance have not yet occurred.

The verified standalone file is the authoritative submission artifact. Other modular Lean files are intermediate development snapshots and are not required for submission. The sharp lower bound R≥2r is proved analytically in PROOF.md, not included in the registered machine-checked target. The unrestricted arbitrary-selection and energy-assignment questions are not claimed to be solved.

## Reproduction

The project pins Lean v4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run the workflow in `.github/workflows/lean.yml`, which checks the standalone solution and calls the comparator with the official target and permitted axioms.
