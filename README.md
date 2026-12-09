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

- **S. K. Kim, H. J. Lee, M. Martín, and J. Merí**, *"On a second numerical index for Banach spaces"* (`https://arxiv.org/abs/1604.06198`, *Proc. Roy. Soc. Edinburgh Sect. A* 150 (2020), no. 2, 1003–1051) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definitions of `v`, `Z(X)`, `n(X)`, `n'(X)`; Theorem 3.3 (Hilbert spaces have `n' = 1`); Example 5.6 (`H ⊕_∞ W` and `H ⊕_1 W` have `n' < 1` for `dim H ≥ 2`, `W` nontrivial); Example 5.11 (dimension two).
- **M. Martín, J. Merí, and A. Rodríguez-Palacios**, *"Finite-dimensional Banach spaces with numerical index zero"* (`https://doi.org/10.1512/iumj.2004.53.2447`, *Indiana Univ. Math. J.* 53 (2004), 1279–1289) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Structure of finite-dimensional spaces with `n = 0`; Corollary 2.7 (`dim Z(X) ≤ n(n - 1)/2` for a real space of dimension `n`, with equality exactly for Hilbert spaces).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
