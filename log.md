# Work log — PC-3778

Retrospective log reconstructed from the public commits and verification jobs. The complete analytic derivation is in [PROOF.md](PROOF.md).

- 2026-12-06: identified the registered even-occupation annihilator question in Omiya, arXiv:2601.11806v2, Section 8. Constructed the uniform range bound R=2r and a separate analytic sharpness argument.
- Commit 965b862852ae: published the mathematical proof. Began Lean formalization with finite-support and occupation-count lemmas.
- Commits a7081178c00a, faa27735cb9a, 9ae66be7611e, b8d381b6d0a6: formalized the full-chain branch, parity rigidity, anchored inclusion-exclusion, and matrix-lift construction.
- Commit d7918d851e85; [run 11](https://github.com/youn34756-ship-it/PC-003778/actions/runs/47624065648): all five independent modules compiled; 19 reported axiom checks were clean.
- Commits 498214a759db through a9c56088f141: connected occupation shifts to cyclic block embeddings, encoded arbitrary words in Boolean cubes, proved exact supportwise cancellation and feasible occupation realization, and constructed the final right-factor decomposition.
- Commit 6095efc757b8: assembled standalone Solution.lean with the original declarations and registered theorem.
- Initial standalone CI attempts encountered cancellation and elaboration problems. Commits 45407d4489be and cc4d458cfc30 corrected finite-index typing, sums and embedding equalities. Run 26 still reported six errors. Run 27 reported one redundant tactic after the goal was already closed; all 45 reported auxiliary axiom checks and the target axiom check were already clean.
- Commit 2f1e0546bd33f43978ac77bf5f04a847aa706c6d: removed that redundant tactic. [Run 28](https://github.com/youn34756-ship-it/PC-003778/actions/runs/47655894081) compiled Solution.lean and passed the configured Lean comparator against Challenge with theorem evenOccupation_uniformLocalRightFactors. The comparator replayed the solution in the default Lean kernel and accepted it.
- The recorded proof imports Mathlib. Lean 4.35.0; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; theorem whitelist propext, Classical.choice, Quot.sound.
- Submission packaging: copied the verified source without edits into submission/Solution.lean. Its Git blob is 1c17379c5b9eba088bd831d0b2eac16cc9325074. Archived the actual comparator output in check_output.txt. No official intake verdict is claimed.

## Reproduction

Use the pinned project and .github/workflows/lean.yml. The checked root Solution.lean and submission/Solution.lean must be byte-identical. In a configured Lean environment, run:

    cmp Solution.lean submission/Solution.lean
    lake env lean Solution.lean
    printf '\n[[lean_lib]]\nname = "Solution"\n' >> lakefile.toml
    lake comparator --config=comparator.json

The workflow creates comparator.json with the registered theorem and the three permitted axioms. For the separate official Python wrapper, obtain the original PC-003778 package and follow its environment and tests/verifier/check.py instructions, pointing it at submission/. The original wrapper has not been executed in this chat environment.

## Scope

The complete registered theorem is verified. The analytic lower bound R>=2r is separate from the Lean-checked target. Arbitrary occupation-family classification and arbitrary energy assignments are not claimed.
