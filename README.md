# Finite-dimensional spaces with numerical index zero and second numerical index one are Euclidean (KLMM16 Problem 10.5, finite-dimensional case)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/finite-dim-spaces-with-index-zero-and-second-index-one
- **Repository:** https://github.com/mathdiscoveries/finite-dim-spaces-with-index-zero-and-second-index-one
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **S. K. Kim, H. J. Lee, M. Martín, and J. Merí**, *"On a second numerical index for Banach spaces"* (`https://arxiv.org/abs/1604.06198`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definitions of v, Z(X), n(X), n'(X) . Theorem 3.3 : Hilbert spaces have n' = 1. Example 5.6 : H (+)_inf W...
- **M. Martín, J. Merí, and A. Rodríguez-Palacios**, *"Finite-dimensional Banach spaces with numerical index zero"* (`https://doi.org/10.1512/iumj.2004.53.2447`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). structure of finite-dimensional spaces with n = 0; Corollary 2.7: dim Z(X) <= n(n-1)/2 for a real space of...

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
