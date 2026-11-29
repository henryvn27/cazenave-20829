# A counterexample to Cazenave #20829

**Henry Van Ness** · 28 November 2026

[Cazenave's conjecture](https://arxiv.org/html/2611.03879v1#S7) predicts an eigenvalue gap of at least 2. This 11-vertex graph has a gap of about 1.977. The proof uses exact arithmetic.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figures/witness-dark.svg">
  <img src="figures/witness-light.svg" width="568" alt="Two four-vertex diamonds joined by a four-edge path.">
</picture>

## Paper

[Open the PDF](cazenave_20829_disproof.pdf)

[![Page 1: The graph and the lower bound](figures/paper-1.png)](cazenave_20829_disproof.pdf)

[![Page 2: The upper bound and conclusion](figures/paper-2.png)](cazenave_20829_disproof.pdf)

## Check the proof

[Lean 4 proof](Proof.lean) · [Verification instructions](verification.md)

```sh
python3 verify_cazenave_20829.py
```

Henry directed the investigation; Zip (OpenAI) found the counterexample and developed the proof and checker.
