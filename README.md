# A Three-Query Simulator Separation for Seven-Round Feistel

Qian Peng (corresponding author) and Peiwei Wu. Preprint, version 1.0.0, December 7, 2026.

[Read the paper](manuscript/feistel7-three-wing-separation.pdf) · [Single-file TeX source](manuscript/feistel7-three-wing-separation.tex) · [Versioned release](https://github.com/zxcipo753/feistel7-three-wing-separation/releases/tag/v1.0.0)

Two forward construction queries, one inverse query and at most twelve exterior round queries suffice to distinguish real seven-round Feistel from six deferred `ThreeWingRepair` policies. The policies combine three schedules with public or private eligibility of the opposite outer cell. For a half-block of $n$ bits and $N=2^n\ge 4$, the complete public transcript has total variation

$$
1-\frac{N^3-2}{(N^2-1)(N^2-2)}.
$$

On distinct-near-word real transcripts, which carry mass $1-1/N$, the ideal-to-real likelihood ratio is $N^3/[(N^2-1)(N^2-2)]$. With at most two adaptive construction queries and access to the exterior functions, the exact optimum is $1/N-1/(N^2-1)$. The separation and the query minimum are both relative to the models stated in the paper.

The `before-inner` refinement certifies a pending path before returning a fresh opposite inner word. It retains the $49Q^2/4$ bound on physical simulator permutation queries for $Q$ distinct public round addresses. For the paper's three-query observer, pointwise transcript estimates give TV upper bounds of 0.011167 at 12 bits and 0.000702 at 16 bits. Full indifferentiability security of this refinement against unrestricted adaptive observers remains open.

The paper reconstructs the conflicting public calls in three twelve-bit trials and one ten-bit trial. In the separate paired grid of 120,000 trials, the refinement cleared 749 eight-bit failures and introduced 773. The same four ten-bit trials failed under both policies. Neither policy had a public path mismatch over the 60,000 trials at 12, 14 and 16 bits. [Query traces and results](results)

## Reproduce the results

Run the following from the repository root with Python 3.8 or later, Lean 4.36.0 and a C++20 compiler. The script works in a temporary directory, runs one job at a time and compares every generated result with its published SHA-256 digest.

```sh
python3 -B verification/reproduce.py
```

The full run checks the Lean proofs, compiles the five C++ programs, replays the targeted cohorts, performs the finite counts and then replays all 120,000 paired grid trials. For a shorter run, add `--reuse-grid`. That option checks every saved grid mask against its archived baseline and replays the first 256 seeds of the eight-bit interleaved cohort. The seeded C++ receipts were generated with Apple Clang 16 and libc++. Other standard libraries may implement the random-distribution and shuffle algorithms differently. The finite formulas use ideal random tapes. The variables `CXX` and `LEAN` select compiler executables.

- [Lean development](lean/RoundEight.lean) and [kernel output](results/lean.txt). The 56 named theorems cover Feistel identities, finite atom and overlap counts, projection inequalities, permutation dealing and capped rank weights.
- [Exact interpolation](verification/exact.py) and [independent audit](verification/audit.py). These compare finite function counts, reconstruct public paths, check two exact extension counts and reconcile paired failures.
- [Deferred policy](verification/include/deferred/three_wing.hpp), [refined policy and trace hooks](verification/include/instrumented/three_wing.hpp), and [row weights](verification/include/row_law.hpp). The paper gives the analytic argument relating these transitions to the probability laws. The conditioned replays exercise both the indexed and scanning implementations.
- [Verification receipt](results/verification.json), [per-width TV bounds](results/repair-bounds.csv), [paired grid](results/regression.csv), and [individual failure masks](results/regression-cases.csv). The 16 low-order bits in each mask correspond to the 16 checked paths in their evaluation order.

The manuscript includes the TikZ figure and bibliography in one source file. To compile it into a separate directory, run

```sh
mkdir -p paper-output
tectonic --keep-logs --outdir paper-output manuscript/feistel7-three-wing-separation.tex
```

## Authors

- Qian Peng, corresponding author, qianpeng@student.unimelb.edu.au. [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)
- Peiwei Wu. [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the seven-round Feistel simulator-separation problem, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

The manuscript and figure are licensed under CC BY 4.0. The code and accompanying verification data are licensed under MIT. [License terms](LICENSE)
