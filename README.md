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

- **S. K. Kim, H. J. Lee, M. Martín, and J. Merí**, *"On a second numerical index for Banach spaces"* (`https://arxiv.org/abs/1604.06198`, `https://doi.org/10.1017/prm.2018.75`, *Proc. Roy. Soc. Edinburgh Sect. A* 150 (2020), no. 2, 1003–1051) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definitions of `v`, `Z(X)`, `n(X)`, `n'(X)`; Theorem 3.3 (Hilbert spaces have `n' = 1`); Example 5.6 (`H ⊕_∞ W` and `H ⊕_1 W` have `n' < 1` for `dim H ≥ 2`, `W` nontrivial); Example 5.11 (dimension two).
- **M. Martín, J. Merí, and A. Rodríguez-Palacios**, *"Finite-dimensional Banach spaces with numerical index zero"* (`https://doi.org/10.1512/iumj.2004.53.2447`, *Indiana Univ. Math. J.* 53 (2004), 1279–1289) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Structure of finite-dimensional spaces with `n = 0`; Corollary 2.7 (`dim Z(X) ≤ n(n - 1)/2` for a real space of dimension `n`, with equality exactly for Hilbert spaces).
- **C. M. McGregor**, *"Finite-Dimensional Normed Linear Spaces with Numerical Index 1"* (`https://doi.org/10.1112/jlms/s2-3.4.717`, *J. London Math. Soc.* (2) 3 (1971), 717–721; unread closed journal, bibliographic metadata verified via Crossref and cited via Kim–Lee–Martín–Merí 2020 and `arXiv:2604.03690`) — Classical finite-dimensional `n(X) = 1` characterization (`|f(x)| = 1` for every primal and dual extreme pair). When `Z(X) = {0}`, `n'(X) = n(X)` and the annihilation hypothesis holds automatically, so taking `g = id` in Remark 13 recovers McGregor's conclusion; Remark 13 handles critical pairs when `Z(X)` can be nonzero.
- **H. P. Rosenthal**, *"Functional Hilbertian sums"* (`https://doi.org/10.2140/pjm.1986.124.417`, *Pacific J. Math.* 124 (1986), no. 2, 417–467) — Sections 1–2 and Introduction read in cached open-access full text. Studies the Lie algebra of skew-Hermitian operators of a real Banach space and proves Theorem 3 (p. 421): a real `n`-dimensional Banach space (`n >= 2`) with `dim Z(X) > (n - 1)(n - 2)/2` is Euclidean.
- **M. Chica, M. Martín, and J. Merí**, *"Numerical radius of rank-one operators on Banach spaces"* (`https://doi.org/10.1093/qmath/has050`, *Quart. J. Math.* 65 (2014)) — Related prior work logged in the literature search (author copy read in part: Lemma 4.2 on the rank-one numerical index; operator norm without quotient by `Z(X)`).
- **V. Kadets, M. Martín, J. Merí, A. Pérez, and A. Quero**, *"On the numerical index with respect to an operator"* (`https://arxiv.org/abs/1905.12257`, `https://doi.org/10.4064/dm805-9-2019`, *Dissertationes Math.* 547 (2020)) — Related prior work logged in the literature search (abstract and Theorems 4.5 and 4.7 read; studies numerical index with respect to a norm-one operator without quotient by `Z(X)`).
- **S. Dantas, S. K. Kim, H. J. Lee, and M. Mazzitelli**, *"On various types of density of numerical radius attaining operators"* (`https://arxiv.org/abs/2010.00280`, `https://doi.org/10.1080/03081087.2023.2176413`, *Linear and Multilinear Algebra* (2023)) — Related prior work logged in the literature search (section around Definition 1 read; establishes a Bishop-Phelps-Bollobás point property for micro-transitive norms with `n'(X) > 0`, no converse characterization of Hilbert spaces).
- **F. Cabello Sánchez, V. Ferenczi, and B. Randrianantoanina**, *"On Mazur rotations problem and its multidimensional versions"* (`https://arxiv.org/abs/2012.08344`, 2020) — Related prior work logged in the literature search (section on Rosenthal read; survey on norm symmetries and isometries of Hilbertian sums under transitivity hypotheses, no numerical radius).
- **D. García, M. Maestre, M. Martín, and Ó. Roldán**, *"On the compact operators case of the Bishop-Phelps-Bollobás property for numerical radius"* (`https://doi.org/10.1007/s00025-021-01430-5`, `https://arxiv.org/abs/2102.10937`, *Results Math.* (2021)) — Related prior work logged in the literature search (`arXiv:2102.10937` grepped in full; defines a compact-operator second numerical index `n'_K` and proves `n'_K(H) = 1` for real Hilbert spaces, no converse).
- **S. Dantas, D. García, M. Maestre, and Ó. Roldán**, *"The Bishop-Phelps-Bollobás Theorem: An Overview"* (`https://doi.org/10.1007/978-3-031-02104-6_16`, 2022) — Related prior work logged in the literature search (open repository copy grepped in full and Section 2.7 read; quotes the definition of `n'(X)` only, no converse).
- **M. Martín, J. Merí, A. Quero, S. Roy, and D. Sain**, *"A numerical range approach to Birkhoff-James orthogonality with applications"* (`https://arxiv.org/abs/2306.02638`, 2023) — Related prior work logged in the literature search (grepped in full; characterizes Hilbert spaces via Birkhoff-James orthogonality without `Z(X)`).
- **S. Ghosh**, *"On the simultaneous zero inclusion property and characterization of Inner product space"* (`https://arxiv.org/abs/2610.13378`, 2026) — Related prior work logged in the literature search (grepped; characterizes smooth almost-LUR inner product spaces via simultaneous zero inclusion, without `Z(X)` or quotient distance).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
