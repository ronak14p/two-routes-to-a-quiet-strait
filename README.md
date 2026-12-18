# Two Routes to a Quiet Strait

**Fab Reshoring, Advanced Packaging and the Silicon Shield**

Ronak Patel, Avon Labs · December 18, 2026 · Version 1.0.0

Read [the paper](main.pdf) or its [LaTeX source](main.tex). The appendix pairs each of the 75 numbered results with a declaration in the namespace `MidstreamGeopolitics`.

## Research question

How can an alternative manufacturing route weaken and then restore deterrence? The model counts matched fab and advanced packaging slots. Backup output directly reduces the challenger's incentive, while reducing the ally's incentive to maintain readiness. With the specified quadratic payoffs, pressure is positive only between two thresholds.

The sponsor can pay for independently qualified slots as well as matched output. Splitting a fixed total rate differently changes the set of pure supplier equilibria while preserving each firm's profit at matched profiles. The paper derives a sharp budget test for a quiet production guarantee and solves a separate minimax problem for a sponsor trading target error against pressure. The joint witness uses reference demand 10, center 5 and half-width 3. It varies contracts, targets and pressure weights within that environment.

The model is illustrative. It does not estimate conflict probabilities. The proofs concern pure supplier equilibria under complete information, a fixed readiness mandate and the specified cost and incentive functions.

## Reproduce the checks

Use Lean and Mathlib 4.33.1, Python 3.10 or later, GNU coreutils and a TeX installation with pdfLaTeX, AMS packages, PGF/TikZ, geometry, booktabs, longtable and hyperref. Run from the package root. Lean requires the pinned dependencies in the Lake manifest. On a fresh machine with Elan, provision the Mathlib cache with `lake exe cache get` before the first build. An already populated cache needs no download.

```sh
sha256sum -c SHA256SUMS.txt
python3 audit.py
python3 verify.py
```

The audit scans the project's Lean sources outside the dependency cache, runs `nice -n 15 lake build` and submits one `#print axioms` query per theorem. It fails on missing results, forbidden constructs, build diagnostics or dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. It writes the complete transcript to `lean_check.log`. The top-level import is [MidstreamGeopolitics.lean](MidstreamGeopolitics.lean).

The standard-library replay uses seed 20261218, exact fractions and 210 parameter draws. Its 42,318 checks include deviations at candidate extrema and additional actions, perturbations around thresholds, comparisons of loss over piecewise quadratic candidates, and a direct comparison to the numerical rows in the manuscript. The replay is finite. The Lean proofs establish the universally quantified claims.

| Module | Results | Subject |
| --- | --- | --- |
| Matching | 1–8 | Complementarity and resource costs |
| Crisis | 9–18 | Readiness and challenge responses |
| Geography | 19–28 | Participation boundaries |
| Contracts | 29–37 | Supplier incentives and equilibria |
| Selection | 38–46 | Worst pressure and robust spending |
| Policy | 47–55 | Low pressure weights |
| Transition | 56–62 | Critical and high pressure weights |
| Design | 63–69 | Implementation across all equilibria |
| Witness | 70–75 | Exact scenario and joint feasibility |

## Typesetting

```sh
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode main.tex || exit 1
done
```

Verify the distribution before regenerating the PDF. Local TeX versions and PDF metadata can change its byte-level hash. All figures are drawn in TikZ.

## Citation and licenses

See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE). The manuscript is licensed under CC BY 4.0. The original code and software documentation are licensed under MIT.
