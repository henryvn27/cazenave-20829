# Verification record

**Target:** [Cazenave §7, Conjecture 2 (#20829)](https://arxiv.org/html/2611.03879v1#S7). The claim concerns the second-largest eigenvalue of the ordinary adjacency matrix, counted with multiplicity, and the largest eigenvalue of the ordinary Laplacian, on finite simple connected graphs of order at least two.

## Exact arithmetic

Run `python3 -O verify_cazenave_20829.py`:

```text
PASS: connected simple graph, 11 vertices and 14 edges
PASS: all 11 leading principal minors of 37I - 8L are positive
PASS: lambda_2 - (mu_1 - 2) > 13/888
```

The checker verifies the graph and the arithmetic certificates. The written argument explains the Courant–Fischer and Sylvester steps that connect those certificates to the conjecture. The Python run alone is not a formal spectral proof.

## Lean 4

The [Lean source](Proof.lean) encodes the same connected graph and negates the universal claim in `Cazenave20829.disproof`. The indexed eigenvalues are Mathlib's descending real eigenvalues counted with multiplicity. The proof identifies two adjacency eigenvalues by exact root isolation and bounds the largest Laplacian eigenvalue using a rational sum-of-squares certificate. It does not assume the spectral inequality or replace it with a weaker statement.

Lean proves λ₂ > 293/111 and μ₁ ≤ 37/8. The written proof proves λ₂ ≥ 293/111 and μ₁ < 37/8. The strict gap > 13/888 follows either way.

- Lean: `v4.33.1`, recorded in [lean-toolchain](lean-toolchain).
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`, recorded in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).

With Elan installed, run in the repository root:

```sh
lake exe cache get Mathlib.Analysis.Matrix.PosDef Mathlib.Combinatorics.SimpleGraph.LapMatrix Mathlib.Topology.Order.IntermediateValue Mathlib.Tactic
lake env lean -DwarningAsError=true Proof.lean
```

The check succeeded with warnings treated as errors. [Recorded axiom output](verification.txt) shows only `propext`, `Classical.choice`, and `Quot.sound` for both final theorems.

## Scope

The Lean proof and Python checker are separate verification paths; neither is a claim of independent human review. No public priority claim or external peer review is asserted.

## Independent AI check

Henry ran Gemini 4 Hydrogen on High in a fresh chat with the conjecture statement and edge list, but without the proof. Its separate argument used the two local antisymmetric modes and then split their orthogonal complement by reflection. The even and odd adjacency blocks each have an eigenvalue above 21/8, and all Laplacian eigenvalues are below 231/50. Thus μ₁ − λ₂ < 399/200 = 1.995 < 2.

We recomputed the characteristic polynomials and the rational sign checks. Hydrogen could not access the original manuscript or execute code in that chat. We separately checked the original statement against §7. This was an independent AI check, not peer review.
