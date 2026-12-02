# Frozen statement: finite-dim-spaces-with-index-zero-and-second-index-one (P1)

Frozen 2026-12-01 (00:1xZ) by the pod manager. Changes go through the pod
manager and are logged at the foot of this file.

## Definitions (KLMM = Kim, Lee, Martin, Meri, arXiv:1604.06198v1)

X is a real Banach space of finite dimension; B its unit ball; X* its dual;
L(X) its linear operators with the operator norm.

- A state is a pair (x, f), x in X, f in X*, with |x| = |f| = f(x) = 1.
- v(T) = max{ |f(Tx)| : (x, f) a state }, the numerical radius. It is a
  seminorm with v(T) <= |T|.
- Z(X) = { S in L(X) : v(S) = 0 }, the skew-Hermitian operators (the Lie
  algebra of the isometry group).
- n(X) = inf{ v(T) : |T| = 1 }, the numerical index.
- n'(X) = inf{ v(T) / dist(T, Z(X)) : T not in Z(X) }, the second numerical
  index, dist in the operator norm. KLMM print it as
  inf{ v(T)/|T + Z(X)| : T in L(X), T not in Z(X) }, the same number.

n(X) = 0 iff Z(X) != {0} (finite dimension). Always v(T) <= dist(T, Z(X)),
so n'(X) = 1 iff v(T) = dist(T, Z(X)) for every T.

## Theorem

Let X be a nonzero finite-dimensional real Banach space with n(X) = 0 and
n'(X) = 1. Then the norm of X comes from an inner product.

## Edges and converse (cited, not part of the claim)

- dim X = 1: Z(X) = {0} and n(X) = 1, the hypothesis fails.
- dim X = 2: n(X) = 0 already forces Hilbert (KLMM Example 5.11).
- Converse: every real Hilbert space of dimension at least 2 has n(X) = 0 and
  n'(X) = 1 (KLMM Theorem 3.3). So in dimension at least 2 the hypotheses hold
  exactly for Hilbert spaces.

## Printed question

KLMM arXiv:1604.06198v1, Problem 10.5, verbatim (read by the pod manager in the
v1 text, line 2089): "Are Hilbert spaces the unique Banach spaces with
numerical index zero and second numerical index one?" The authors' 2017
revision numbers it Problem 9.5, with the same sentence (read in that text,
line 2154). arXiv holds only v1, so the 2017 numbering comes from the authors'
copy.

## Ceiling on wording

"answers KLMM Problem 10.5 in finite dimensions". Never "settles 10.5". The
infinite-dimensional question is untouched.

## Printed cases, cited and not claimed (v1 numbers, 2017 numbers in brackets)

- Dimension 2: KLMM Example 5.11 [4.12].
- Dimension 3: KLMM Proposition 8.9 [7.9]: sup of n' over 3-dimensional X with
  n(X) = 0, X not Hilbert, is below 1.
- 1-unconditional bases, any dimension: KLMM Theorem 9.1 [8.1].
- Absolute sums of two spaces: KLMM Corollary 8.7 [7.7]: if X = Y (+)_a W with
  nontrivial Y, W is an absolute sum and n'(X) = 1, the sum is l_inf, l_1 or
  l_2. Example 5.6 [4.6] excludes l_inf and l_1 when one summand is Hilbert of
  dimension at least 2. KLMM do not settle the l_2 sum.
- Four combinations with Rosenthal, "Functional Hilbertian sums", Pacific
  J. Math. 124 (1986), each giving a 1-unconditional basis and then KLMM 9.1.
  All four carry the label "combination not found printed": dim Z(X) >=
  (n-1)(n-2)/2 with n = dim X >= 3 (his Theorem 3); dimension 4 with
  dim Z(X) != 1 (his p. 443 to 445); dimension 2n or 2n+1 with a commutative
  n-dimensional subalgebra of Z(X) (his p. 445 Remark, crediting Vidav 1976);
  rank-two skew operators whose ranges span X (his Theorem 1) or a hyperplane
  (a reader's deduction, unchecked).
- The smallest case none of these covers is dimension 4 with dim Z(X) = 1.

Unread, [to check]: Vidav 1976; Rosenthal 1985 (LNM 1166); Gordon-Loewy 1979;
the typeset KLMM; KISTI TRKO202000002788; Bhunia-Mal 2024.

## Change log

(none)

## Part 2: Remark 13 of Draft 2 (critical values), added 2026-12-02

Everything above this heading is theorem.md, byte for byte. This part adds one
claim: Remark 13 of Draft 2
(papers/finite-dim-spaces-with-index-zero-and-second-index-one/draft2,
label rem:critical). Its text and the conventions it uses are copied verbatim
from the Draft 2 source below.

Conventions (Draft 2, Section 2, Preliminaries), verbatim:

Throughout, $X$ is a real normed space, $B$ and $B^{*}$ are the closed
unit balls of $X$ and $X^{*}$, and $\Iso(X)=\{g\in L(X):\|gx\|=\|x\|\
\text{for all}\ x\}$ is the set of linear isometries.

Context (Draft 2, Proposition 12, label prop:A, which Remark 13 extends;
context only, not a new claim), verbatim:

Let $X$ be a nonzero finite-dimensional real normed space with $n'(X)=1$.
If $x$ is an extreme point of $B$ and $f$ is an extreme point of $B^{*}$,
then there is $g\in\Iso(X)$ with $f(gx)=1$ or $f(gx)=-1$.

Claim R13 (Draft 2, Remark 13, label rem:critical), verbatim:

The proof shows more: if $n'(X)=1$, $x$ is extreme in $B$, $f$ is extreme
in $B^{*}$ and $g\in\Iso(X)$ satisfies $f(Sgx)=0$ for every $S\in Z(X)$,
then $f(gx)=\pm1$.

Here $Z(X)$ and $n'(X)$ are as in the Definitions section above, and $X$ is
a real Banach space of finite dimension as stated there.
