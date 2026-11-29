# An 11-vertex counterexample to Cazenave’s conjecture

**Disproves Conjecture 2 (#20829) · Lean 4 verified · 28 November 2026**

[Original conjecture](https://arxiv.org/html/2611.03879v1#S7) · [Proof PDF](cazenave_20829_disproof.pdf) · [Lean proof](Proof.lean) · [TeX source](paper.tex) · [Python checker](verify_cazenave_20829.py) · [Verification record](verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figures/witness-dark.svg">
  <img src="figures/witness-light.svg" width="568" alt="Two four-vertex diamonds joined via the four-edge path 0, 8, 9, 10, 4.">
</picture>

## What the example shows

Cazenave’s claim was that the second-largest adjacency eigenvalue λ₂ is at least 2 below the largest graph Laplacian eigenvalue μ₁. The graph above violates that inequality.

| Quantity | Exact bound |
|:--|:--|
| Second-largest adjacency eigenvalue, λ₂ | ≥ 293/111 |
| Largest Laplacian eigenvalue, μ₁ | < 37/8 |
| Violation, λ₂ − (μ₁ − 2) | **> 13/888** |

Both bounds are rational. The lower bound uses two explicit vectors. The upper bound checks that all eleven leading principal minors of 37I − 8L are positive. The PDF derives both and explains why they settle the conjecture.

## Paper

[Read the full two-page PDF](cazenave_20829_disproof.pdf)

<a href="cazenave_20829_disproof.pdf">
  <img src="figures/paper-first-page.png" width="570" alt="First page of the proof paper. Open the full PDF.">
</a>

## Verification ledger

| Evidence | What it checks |
|:--|:--|
| [Written proof](cazenave_20829_disproof.pdf) | Derives both exact spectral bounds and explains the graph construction |
| [Lean 4 proof](Proof.lean) | Negates the universal statement using Mathlib’s ordered adjacency and Laplacian eigenvalues, and proves the strict margin |
| [Python checker](verify_cazenave_20829.py) | Recomputes the graph and exact arithmetic independently of the Lean proof |
| [Verification record](verification.md) | Pins the versions, records the build and axiom outputs, and explains what was checked |

## Reproduce

```sh
python3 verify_cazenave_20829.py
```

The Python checker uses only the standard library. To check the Lean proof with the pinned Lean and Mathlib versions, follow the [setup and verification commands](verification.md#lean-4).

## Attribution

Henry Van Ness directed the investigation. Zip (OpenAI) found the counterexample and developed the proof and checker. No external peer review or claim of publication priority is asserted. The presentation and verification layout were inspired by [LuminaBench’s solved-conjectures collection](https://github.com/LuminaBench/solved-conjectures); this is a different result.
