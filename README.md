# PC-3778 — Local parent Hamiltonians for proper subsets of symmetric occupation states

Jing-Hong Han — College of Science, China Agricultural University.

**Complete solution of the registered even-occupation annihilator theorem.** We prove that one may choose the uniform locality bound R=2r for every d>=2 and r>=1. For N>2r the original range r suffices. The separate analytic sharpness argument shows that 2r cannot be improved uniformly. The official registered existence theorem is Lean-verified; the sharpness proof is not part of the machine-checked target.

## Submission and verification

- [submission/Solution.lean](submission/Solution.lean): the standalone source consumed by the registered checker, identical to the verified source.
- [check_output.txt](check_output.txt): actual complete successful comparator step output.
- [log.md](log.md): mathematical method and work log.
- [trace/verification.md](trace/verification.md): redacted, reconstructed engineering record and actual verification links (not a full raw session export).
- [PROOF.md](PROOF.md): mathematical derivation.
- [Successful GitHub Actions verification](https://github.com/youn34756-ship-it/PC-003778/actions/runs/47655894081), verified commit `2f1e0546bd33f43978ac77bf5f04a847aa706c6d`.
- Verified source Git blob: `1c17379c5b9eba088bd831d0b2eac16cc9325074`.

Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The exact registered target `evenOccupation_uniformLocalRightFactors` depends only on `propext`, `Classical.choice`, and `Quot.sound`. The configured comparator completed successfully and reported:

    Running Lean default kernel on solution
    Lean default kernel accepts the solution
    Your solution is okay!

The registered checker assigns score 1 and L4 (level A) if its comparator accepts the sole registered theorem. The GitHub run verifies the same theorem and permitted axioms independently. The original Python-wrapper JSON verdict and independent Physics Commons review are still pending.

## Reproduction

Compare the submission against the tested source with `cmp Solution.lean submission/Solution.lean`. The root Lean project and `.github/workflows/lean.yml` reproduce the successful comparator run. Obtain the original problem package for execution of the official wrapper against `submission/` in its specified environment. Intermediate modular Lean files are retained for development history and are not submission inputs.

## Sources

- [Physics Commons PC-3778](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3778) and the supplied registered task package PC-003778.
- Keita Omiya, *Any local Hamiltonian with ferromagnetic quantum many-body scars has a generalized Shiraishi-Mori form*, arXiv:2601.11806v2, Sections 7–8, https://arxiv.org/abs/2601.11806.

Tools: ChatGPT (GPT-6.2), Lean 4, Mathlib, GitHub Actions, Lean comparator.

The arbitrary-selection and energy-assignment questions in the original broader research problem are not claimed to be solved.
