# A counterexample to Cazenave #20829

**Henry Van Ness** · 28 November 2026

[Cazenave's conjecture](https://arxiv.org/html/2611.03879v1#S7) predicts an eigenvalue gap of at least 2. This 11-vertex graph has a gap of about 1.977. The proof uses exact arithmetic.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figures/witness-dark.svg">
  <img src="figures/witness-light.svg" width="568" alt="Two four-vertex diamonds joined by a four-edge path.">
</picture>

## Paper

[Open the PDF](https://github.com/henryvn27/cazenave-20829/blob/8855baa1d644f3a18aedff1daf022f85f9d4f71f/cazenave_20829_disproof.pdf)

[![Page 1: The graph and the lower bound](https://raw.githubusercontent.com/henryvn27/cazenave-20829/8855baa1d644f3a18aedff1daf022f85f9d4f71f/figures/paper-1.png)](https://github.com/henryvn27/cazenave-20829/blob/8855baa1d644f3a18aedff1daf022f85f9d4f71f/cazenave_20829_disproof.pdf)

[![Page 2: The upper bound and conclusion](https://raw.githubusercontent.com/henryvn27/cazenave-20829/8855baa1d644f3a18aedff1daf022f85f9d4f71f/figures/paper-2.png)](https://github.com/henryvn27/cazenave-20829/blob/8855baa1d644f3a18aedff1daf022f85f9d4f71f/cazenave_20829_disproof.pdf)

## Check the proof

[Lean 4 proof](Proof.lean) · [Verification instructions](verification.md)

```sh
python3 verify_cazenave_20829.py
```
