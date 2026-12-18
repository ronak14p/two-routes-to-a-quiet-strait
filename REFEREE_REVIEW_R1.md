# Independent Cross-Family R1 Adversarial Referee Report

Verdict: APPROVE
Blockers: 0

**Manuscript:** *Two Routes to a Quiet Strait: Fab Reshoring, Advanced Packaging and the Silicon Shield*  
**Author:** Ronak Patel (Avon Labs)  
**Release Date:** 2026-12-18  
**Lean Toolchain / Mathlib:** `leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`

---

## Executive Assessment

This package analyzes how Leontief complementarity between front-end wafer fabrication and advanced packaging interacts with endogenous allied readiness and geopolitical coercion, and how a sponsor can structure standalone qualification credits versus matched-output supplements to achieve robust implementation across all pure supplier Nash equilibria. Both the mathematical formalization (75 Lean 4 theorems across 9 modules) and the accompanying manuscript and rational verification suite pass every check of the R1 adversarial referee audit with zero defects.

---

## 1. Independent Rebuild and Axiom Audit

- **Lake Build:** Executed `source ./env.sh && nice -n 15 lake build` on CPU only (`LEAN_NUM_THREADS=4`). All 882 build jobs succeeded with 0 errors and 0 warnings.
- **Fresh Source Re-Elaboration:** Independently re-elaborated every project Lean file (`MidstreamGeopolitics.lean` and all 9 modules under `MidstreamGeopolitics/`) directly via `nice -n 15 lake env lean` to rule out cached `.olean` suppression of diagnostics; 0 errors and 0 compiler warnings were emitted.
- **Automated & Independent Axiom Audit:** Executed `python3 audit.py` (`PASS 75 theorems, zero warnings, dependencies ['Classical.choice', 'Quot.sound', 'propext']`). Independently scanned all `.lean` files for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, and `constant`; 0 occurrences were found. `lakefile.toml` enforces `autoImplicit = false` and `relaxedAutoImplicit = false`. Every one of the 75 top-level theorems depends exclusively on `{propext, Classical.choice, Quot.sound}`.

---

## 2. Mathematical and Game-Theoretic Substance Audit

All 9 modules under `MidstreamGeopolitics/` were inspected line-by-line:

1. **`Matching.lean` (Results 1–8):** Formalizes `pairs f p = min f p` and quadratic resource cost `cost f p = f^2 + p^2`. Proves the mismatch identity, bottleneck-expansion equivalence (`fab_gain_iff`), strict failure of unilateral capacity moves versus joint moves (`complementary_jump`), the sharp resource floor $2x^2 \le f^2 + p^2$ and equality characterization $f = p = x$, procurement feasibility $2x^2 \le B$, interval preservation, and the rebalancing saving $(f-p)^2/2$.
2. **`Crisis.lean` (Results 9–18):** Formalizes `Responds v z` as a genuine global best-response condition over all nonnegative deviations (`0 ≤ z ∧ ∀ w : ℝ, 0 ≤ w → reward v w ≤ reward v z`) with strong-concavity quadratic regret (`deviation_bound`). Under `Regular q m r` ($0 < r < m$ and $m + r < q$), proves positivity of primitives $a = 2(q-m) > 0$ and $0 < v = q^2 - m^2 + r^2 < q^2$, the exact separation between direct denial (`fixed_effort_decline`) and endogenous readiness erosion (`feedback_increment`), reduction to $G(x) = r^2 - (x-m)^2$, and the global-peace threshold (`global_peace_iff`).
3. **`Geography.lean` (Results 19–28):** Characterizes the two quiet regions $(-\infty, m-r] \cup [m+r, \infty)$ and the active danger interval $(m-r, m+r)$, proves unique peak attainment $r^2$ at $x = m$, strict erosion on $[m-r, m]$ and restoration on $[m, m+r]$, reflection symmetry, two-stage quiet manufacturing profiles (`physical_quiet_iff`), and the joint bottleneck reversal across $(m, m-r), (m-r, m), (m, m), (m+r, m+r)$ (`paired_reversal`).
4. **`Contracts.lean` (Results 29–37):** Formalizes decentralized supplier profit $\pi_s(f,p) = 2df + 2(s-d)\min(f,p) - f^2$, global nonnegative best response `Best` over all $w \ge 0$ (`best_iff` via `contract_regret`), and simultaneous pure-strategy Nash equilibrium `Nash d s t f p := Best d s f p ∧ Best d t p f`. Proves that the exact equilibrium set for $0 \le d \le \min(s,u)$ is the diagonal segment $\{(x,x) : d \le x \le \min(s,u)\}$ (`nash_iff`), strict Pareto dominance of the upper endpoint $(\min(s,u), \min(s,u))$ for both suppliers (`top_dominates`), and exact invariance of diagonal payoffs to the qualification/matching credit split (`split_invariance`).
5. **`Selection.lean` (Results 38–46):** Proves that the clipped projection $z_* = \operatorname{clip}_{d, \min(s,u)}(m)$ supports the worst-case Nash equilibrium $(z_*, z_*)$ maximizing crisis pressure (`worst_equilibrium`), characterizes universal equilibrium quiet (`robust_iff`: $\min(s,u) \le m-r \lor m+r \le d$) and full peak exposure (`full_risk_iff`), establishes the floor $\max(x, m+r) \le d$ for any target $x > m-r$ (`robust_target_iff`), and derives the sharp minimum robust transfer budget $4\max(x, m+r)^2 \le B$ (`robust_budget_iff`).
6. **`Policy.lean` (Results 47–55) & `Transition.lean` (Results 56–62):** Solves global minimization of $J(x) = (x-T)^2 + kY(x)$ over all $x \in \mathbb{R}$ (`Optimal`). Establishes $x = T$ for quiet targets, restriction to $[m-r, m+r]$ for $T \in [m-r, m+r]$, the unique clipped-vertex policy $P = \operatorname{clip}_{m-r, m+r}((T-km)/(1-k))$ with $(1-k)$ strong convexity for $k < 1$ and saturation thresholds $m \pm (1-k)r$, corner jumps to $m-r$ ($T < m, k \ge 1$) and $m+r$ ($T > m, k \ge 1$), the flat plateau $[m-r, m+r]$ at $(T,k) = (m,1)$, the disconnected endpoint optimum $\{m-r, m+r\}$ at $T = m, k > 1$, and global existence (`optimal_exists`).
7. **`Design.lean` (Results 63–69):** Couples pure supplier Nash outcomes with optimal crisis continuations (`Outcome`, `Guarantees`), proves physical feasibility $[0,q]$ of all global minimizers under regularity (`physical_optimum`), characterizes the exact minimax loss ceiling (`minimax_value`) and optimal contracts (`optimal_contract_iff`), and proves that a contract with strict equilibrium multiplicity ($d < \min(s,u)$) attains the minimax loss if and only if $k = 1$, $T = m$, and $[d, \min(s,u)] \subseteq [m-r, m+r]$ (`latitude_iff`).
8. **`Witness.lean` (Results 70–75):** Instantiates a single common structural environment $(q, m, r) = (10, 5, 3)$ (inducing $v = 84, a = 10, [L, U] = [2, 8]$) across `Scenario`, `SelectionCase`, `BudgetCase`, `PolicyCase`, and `DesignCase`, joined in `master_feasibility`. Both Lean and the manuscript transparently state that $(q, m, r)$ is held fixed while contract rates and policy parameters $(d, s, u, T, k)$ vary across comparative-statics treatments. No vacuous or incompatible assumptions appear anywhere.

---

## 3. Paper-to-Lean 1-to-1 Fidelity Audit

- Every numbered statement 1 through 75 in `main.tex` was compared individually against its mapped Lean declaration in Appendix A (`Formalization index`). All 75 statements, local hypotheses, standing domain assumptions, threshold formulas, inequality directions, and proof cross-references match 1-to-1.
- Every numerical entry in Table 1 (`tab:out`, 3 rows $\times$ 6 columns) and Table 2 (`tab:policy`, 8 rows $\times$ 5 columns) matches both `Witness.lean` (`selection_witness`, `policy_witness`) and `verify.py`.
- Both TikZ figures accurately depict the proved geometry (Figure 1 plots the exact quadratic $(x-2)(8-x)$ on $[2,8]$; Figure 2 plots the exact $(T,k)$ phase diagram of Results 52–61).
- The abstract, introduction, model setup, and discussion are commendably candid about modeling boundaries—explicitly noting that the ally's readiness mandate responds to unbacked exposure $q-x$ without a direct payoff term in realized pressure $y$, that quadratic functional forms drive the closed-form thresholds, and that the transfer budget problem and soft loss problem are distinct analyses. There is zero overclaiming beyond what Lean proves.

---

## 4. Exact Rational Verification (`verify.py`) Audit

- Executed `python3 verify.py`: `PASS 42318 exact checks, 75 results, zero failures`.
- Inspected the AST and traced runtime local frames of `verify.py`: zero `float` literals, zero runtime `float` instances, and zero approximate comparisons (`math.isclose`, `numpy`, etc.) occur anywhere. All arithmetic uses `fractions.Fraction` and exact `int` values with deterministic seeding (`Random(20261218)`).
- Checks are genuinely independent: supplier best responses and Nash equilibria are tested against explicit deviation sets `(0, d, s, p, w)`, policy minimizers are found by optimizing `loss(x)` over candidate piecewise-quadratic extrema and perturbations, and `calibration()` parses the `% exact` table rows directly from `main.tex` to verify exact equality with computed rational tuples.

---

## 5. Typesetting, Hygiene, Checksum, and Scope Disjointness Audit

- **Typesetting (`main.log` & `main.pdf`):** 14 pages, letterpaper, 0 LaTeX errors, 0 warnings, 0 overfull or underfull boxes, 0 undefined references, 0 multiply-defined labels, and 0 `??` tokens in extracted PDF text. PDF metadata (`Title: Two Routes to a Quiet Strait`, `Author: Ronak Patel`) is clean.
- **Zero Internal Leaks:** Scanned all source files, `main.pdf` text, and `main.pdf` binary strings for internal task identifiers, local home/mount paths, Tailscale IPs, hostnames, model names, and internal workflow terminology; 0 leaks found.
- **Checksums & File Hygiene:** `sha256sum -c SHA256SUMS.txt` passed 20/20 (`OK`). `SHA256SUMS.txt` covers all 20 release artifacts and properly excludes `.lake/`, `__pycache__/`, `env.sh`, `*.log`, TeX auxiliary files, and referee reports.
- **Metadata & Licensing:** `CITATION.cff` (`date-released: "2026-12-18"`, Ronak Patel, Avon Labs, `MIT` software / `CC-BY-4.0` report), `LICENSE`, and `README.md` are complete and mutually consistent.
- **Scope Disjointness:** Verified 100% topical and lexical disjointness from upstream critical-mineral extraction/embargoes and downstream power-grid/datacenter model-serving analyses.

---

## Non-Blocking Suggestions

1. **Terminology in Section 1 roadmap (`main.tex`, lines 71–73):** The prose refers to "Theorems 43--46" and "Theorems 67--69", whereas in the shared numbering counter Result 43 is a Corollary, Result 45 is a Lemma, and Result 68 is a Proposition. Referring to them as "Results 43--46" and "Results 67--69" in a future edition would match the convention used elsewhere in the text.
2. **Source-scan keyword list (`audit.py`, line 10):** Adding `partial` and `opaque` to the `banned` regular expression in `audit.py` would further harden the syntactic pre-check alongside `#print axioms` (neither keyword appears anywhere in the Lean library).
