# WeightedOracleComplexity

[![Lean Action CI](https://github.com/yoeldr/item-wf-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/yoeldr/item-wf-lean/actions/workflows/lean_action_ci.yml)
[![Documentation](https://github.com/yoeldr/item-wf-lean/actions/workflows/docs.yml/badge.svg)](https://yoeldr.github.io/item-wf-lean/docs/WeightedOracleComplexity/MainTheorems.html)

Lean 4 formalization of *Exact oracle complexity for function-value suboptimality under weighted
initial conditions* by Yoel Drori ([arXiv:2609.33360](https://arxiv.org/abs/2609.33360)).

All 15 headline theorems and specializations in `WeightedOracleComplexity/MainTheorems.lean` are
completely machine-checked with **zero `sorry`s**, zero compiler/linter warnings, and only Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Browse interactive docs:** [Main Theorems](https://yoeldr.github.io/item-wf-lean/docs/WeightedOracleComplexity/MainTheorems.html) · [Full API Docs](https://yoeldr.github.io/item-wf-lean/docs/)

## Repository Layout

The project separates **pure definitions**, **clean theorem statements**, and **proof code** into
three distinct layers so non-Lean readers can audit the definitions and statements without wading
through proof tactics:

```text
WeightedOracleComplexity/
├── Definitions/                  ← pure mathematical definitions (zero proofs/tactics)
│   ├── ProblemClass.lean         — Section 2: ℱ_{μ,L}, weights, 𝒫^{μ,L}_{w,R}, 𝒜_{N,d}, mathscr{R}_N
│   ├── ScalarRecurrence.lean     — Section 2.1 & 4.2–4.3: (a_k, b_k), 𝒪_N(q), r_{η,w}, H_w(η), c_1
│   ├── Itemwf.lean               — Section 6 (Algorithm 1): ITEM-wf direct form & oracle wrapper
│   └── Specializations.lean      — Appendix B: Θ_k(w), OGM θ_N, χ_k, and ITEM-f parameters
│
├── MainTheorems.lean             ← all 15 headline theorems & specializations (one-line delegations)
│
└── Proofs/                       ← all proof code, mirroring the paper's sections (zero `sorry`s)
    ├── Basic.lean                — elementary properties & oracle equivalence of ITEM-wf
    ├── RecurrenceProps.lean      — Section 4: Lemmas 4.1, 4.3, 4.6, 4.8–4.9 & Corollary 4.2
    ├── ExplicitCoefficients.lean — Lemma 4.4 & Appendix B: Propositions B.1, B.2, and B.3
    ├── ScalarExistence.lean      — Section 4: Proposition 4.7 (`P:mixed-existence`)
    ├── ConvexAnalysis.lean       — smooth strongly convex toolkit, interpolation slack Δ, Lemmas 3.3–3.4
    ├── ZeroChain.lean            — Section 3 & Appendices A.1–A.2: Lemma 3.2, Props. 3.7 & 3.10
    ├── CandidateChain.lean       — Section 5 & Appendix A.3: Lemmas A.2, 5.1, 5.3, Eq. (5.6) & scaling
    ├── LowerBound.lean           — Section 5: Theorem 5.4 (`T:mixed-realization`)
    ├── ItemwfUpperBound.lean     — Section 6: Lemmas 6.2–6.4 & Theorem 6.5 (`T:itemw-performance`)
    ├── ExactMinimax.lean         — Section 7: Theorem 2.3 (`T:intro-main`, assembled from the 3 blocks)
    └── Specializations.lean      — Appendix B: Propositions B.1–B.3, Remarks 2.1 & B.1, corollaries
```

## Quick Guide for Non-Lean Readers

| Lean notation | Mathematical meaning |
|---|---|
| `EuclideanSpace ℝ (Fin d)` | $\mathbb{R}^d$ with the standard Euclidean inner product and norm `‖·‖` |
| `∇ f x` | Gradient $\nabla f(x) \in \mathbb{R}^d$ |
| `StrongConvexOn Set.univ μ f` | $f$ is $\mu$-strongly convex on $\mathbb{R}^d$ ($x \mapsto f(x) - \frac{\mu}{2}\|x\|^2$ is convex; ordinary convexity when $\mu = 0$) |
| `EReal` | Extended real line $[-\infty, +\infty]$; `(c : EReal)` embeds $c \in \mathbb{R}$, and `⊤` is $+\infty$ |
| `⨅` / `⨆` | Infimum ($\inf$) / supremum ($\sup$) |
| `∃! η, P η` | There exists a unique $\eta$ satisfying `P η` |

## Building

```bash
lake build
```

## License

This formalization is released under the [Apache License 2.0](LICENSE).
