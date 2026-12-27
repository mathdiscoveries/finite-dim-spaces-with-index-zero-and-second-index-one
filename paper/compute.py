#!/usr/bin/env python3
"""Hermetic exact-rational verifier for finite-dimensional KLMM Problem 10.5.

Runs purely on the Python standard library (fractions, itertools) with zero
floating-point rounding and zero access to manuscript files. Emits all concrete
witness quantities, counts, and the summary table of non-Euclidean test models
via `ouropen_emit.Emitter`.
"""

from __future__ import annotations

import itertools
import sys
from fractions import Fraction
from pathlib import Path

try:
    from ouropen_emit import Emitter
except ImportError:  # python3 -I omits the script directory
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from ouropen_emit import Emitter

F = Fraction
ZERO = F(0)
ONE = F(1)


def div(a: Fraction | int, b: Fraction | int) -> Fraction:
    fb = F(b)
    return F(a) * F(fb.denominator, fb.numerator)


# --- Exact univariate polynomials (lowest degree first) ---------------------


def trim(p: list[Fraction | int]) -> list[Fraction]:
    out = [F(c) for c in p]
    while out and out[-1] == 0:
        out.pop()
    return out


def padd(p: list[Fraction], q: list[Fraction], c: Fraction | int = 1) -> list[Fraction]:
    out = [ZERO] * max(len(p), len(q))
    for i, a in enumerate(p):
        out[i] += a
    for i, a in enumerate(q):
        out[i] += c * a
    return trim(out)


def pmul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    out = [ZERO] * max(len(p) + len(q) - 1, 0)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def pdivmod(p: list[Fraction], q: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    p, q = trim(p), trim(q)
    out = [ZERO] * max(len(p) - len(q) + 1, 0)
    while len(p) >= len(q):
        c, k = div(p[-1], q[-1]), len(p) - len(q)
        out[k] = c
        p = padd(p, [ZERO] * k + q, -c)
    return trim(out), p


def pdiff(p: list[Fraction]) -> list[Fraction]:
    return trim([i * c for i, c in enumerate(p)][1:])


def pgcd(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    p, q = trim(p), trim(q)
    while q:
        p, q = q, pdivmod(p, q)[1]
    return [div(c, p[-1]) for c in p]


def root_count(p: list[Fraction]) -> int:
    """Count distinct real roots via Sturm's theorem in exact arithmetic."""
    p = trim(p)
    if not p:
        raise ValueError("zero polynomial")
    p = pdivmod(p, pgcd(p, pdiff(p)))[0] if len(p) > 1 else p
    seq = [p, pdiff(p)]
    while seq[-1]:
        seq.append([-c for c in pdivmod(seq[-2], seq[-1])[1]])
    seq.pop()

    def changes(sign: int) -> int:
        s = [c[-1] * (sign if len(c) % 2 == 0 else 1) for c in seq]
        return sum(a * b < 0 for a, b in zip(s, s[1:]))

    return changes(-1) - changes(1)


def yun(p: list[Fraction]) -> list[tuple[list[Fraction], int]]:
    """Squarefree factorization [(factor, multiplicity)]."""
    out: list[tuple[list[Fraction], int]] = []
    k = 1
    g = pgcd(p, pdiff(p))
    b, c = pdivmod(p, g)[0], pdivmod(pdiff(p), g)[0]
    d = padd(c, pdiff(b), -1)
    while len(b) > 1:
        a = pgcd(b, d)
        b, c = pdivmod(b, a)[0], pdivmod(d, a)[0]
        d = padd(c, pdiff(b), -1)
        if len(a) > 1:
            out.append((a, k))
        k += 1
    return out


def poly_nonneg(p: list[Fraction]) -> bool:
    """Certify p(t) >= 0 for all real t."""
    p = trim(p)
    if len(p) <= 1:
        return not p or p[0] > 0
    if len(p) % 2 == 0 or p[-1] < 0:
        return False
    return all(m % 2 == 0 or root_count(a) == 0 for a, m in yun(p))


# --- Exact trigonometric polynomials ----------------------------------------


def cis(pt: tuple[Fraction, Fraction], k: int) -> tuple[Fraction, Fraction]:
    c, s = ONE, ZERO
    for _ in range(abs(k)):
        c, s = c * pt[0] - s * pt[1], c * pt[1] + s * pt[0]
    return (c, s if k >= 0 else -s)


def circle(t: str | Fraction | int) -> tuple[Fraction, Fraction]:
    ft = F(t)
    d = 1 + ft * ft
    return (div(1 - ft * ft, d), div(2 * ft, d))


class Trig:
    """Real trigonometric polynomial: c[k] = (A, B) for A cos ks + B sin ks."""

    def __init__(self, c=()):
        self.c: dict[int, tuple[Fraction, Fraction]] = {}
        for k, (a, b) in dict(c).items():
            fa, fb = F(a), F(b) if k else ZERO
            if fa or fb:
                self.c[k] = (fa, fb)

    def get(self, k: int) -> tuple[Fraction, Fraction]:
        return self.c.get(k, (ZERO, ZERO))

    def __add__(self, o):
        if not isinstance(o, Trig):
            o = Trig({0: (o, 0)})
        return Trig(
            {
                k: (self.get(k)[0] + o.get(k)[0], self.get(k)[1] + o.get(k)[1])
                for k in set(self.c) | set(o.c)
            }
        )

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, o):
        return self + (-1 * o if isinstance(o, Trig) else -o)

    def __rsub__(self, o):
        return -self + o

    def __mul__(self, o):
        if not isinstance(o, Trig):
            return Trig({k: (a * o, b * o) for k, (a, b) in self.c.items()})
        out: dict[int, tuple[Fraction, Fraction]] = {}
        half = F(1, 2)

        def put(k: int, a: Fraction, b: Fraction) -> None:
            if k < 0:
                k, b = -k, -b
            x, y = out.get(k, (ZERO, ZERO))
            out[k] = (x + a * half, y + b * half)

        for (j, (a, b)), (k, (c, d)) in itertools.product(self.c.items(), o.c.items()):
            put(j + k, a * c - b * d, a * d + b * c)
            put(j - k, a * c + b * d, b * c - a * d)
        return Trig(out)

    __rmul__ = __mul__

    def diff(self) -> Trig:
        return Trig({k: (k * b, -k * a) for k, (a, b) in self.c.items()})

    def shift(self, pt: tuple[Fraction, Fraction]) -> Trig:
        out = {}
        for k, (a, b) in self.c.items():
            c, s = cis(pt, k)
            out[k] = (a * c + b * s, b * c - a * s)
        return Trig(out)

    def at(self, pt: tuple[Fraction, Fraction]) -> Fraction:
        return sum((a * cis(pt, k)[0] + b * cis(pt, k)[1] for k, (a, b) in self.c.items()), ZERO)

    def numerator(self, deg: int | None = None) -> list[Fraction]:
        deg = max(self.c, default=0) if deg is None else deg
        out: list[Fraction] = []
        for k, (a, b) in self.c.items():
            re, im = [ONE], []
            for sgn in [1] * (deg + k) + [-1] * (deg - k):
                re, im = (
                    padd(re, pmul([ZERO, ONE], im), -sgn),
                    padd(im, pmul([ZERO, ONE], re), sgn),
                )
            out = padd(padd(out, re, a), im, b)
        return out

    def zeros(self) -> int:
        if not self.c:
            raise ValueError("identically zero")
        deg = max(self.c)
        num = self.numerator()
        return (root_count(num) if len(num) > 1 else 0) + (len(num) < 2 * deg + 1)

    def nonneg(self) -> bool:
        return poly_nonneg(self.numerator()) if self.c else True

    def positive(self) -> bool:
        return self.nonneg() and bool(self.c) and self.zeros() == 0


def cos(k: int, a: Fraction | int = 1) -> Trig:
    return Trig({k: (a, 0)})


def sin(k: int, a: Fraction | int = 1) -> Trig:
    return Trig({k: (0, a)})


# --- Exact rational linear algebra ------------------------------------------


def echelon(rows):
    rows = [[F(x) for x in r] for r in rows]
    piv, r = [], 0
    for c in range(len(rows[0]) if rows else 0):
        i = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        rows[r] = [div(x, rows[r][c]) for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    return rows[:r], piv


def rank(rows) -> int:
    return len(echelon(rows)[1])


def nullspace(rows, n: int):
    rows, piv = echelon(rows)
    out = []
    for free in (c for c in range(n) if c not in piv):
        v = [ZERO] * n
        v[free] = ONE
        for row, c in zip(rows, piv):
            v[c] = -row[free]
        out.append(v)
    return out


def in_span(v, rows) -> bool:
    return rank(rows + [v]) == rank(rows) if rows else not any(v)


def mat(a, b):
    return [[sum((x * y for x, y in zip(r, c)), ZERO) for c in zip(*b)] for r in a]


def vec(a, v):
    return [sum((x * y for x, y in zip(r, v)), ZERO) for r in a]


def lin(*terms):
    first = terms[0][1]
    if isinstance(first[0], list):
        return [lin(*((c, m[i]) for c, m in terms)) for i in range(len(first))]
    return [sum((F(c) * m[i] for c, m in terms), ZERO) for i in range(len(first))]


def dot(u, v) -> Fraction:
    return sum((F(a) * b for a, b in zip(u, v)), ZERO)


def eye(n: int):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def zeros(n: int):
    return [[ZERO] * n for _ in range(n)]


def elem(n: int, i: int, j: int):
    m = zeros(n)
    m[i][j], m[j][i] = -ONE, ONE
    return m


def dsum(a, b):
    n, m = len(a), len(b)
    return [r + [ZERO] * m for r in a] + [[ZERO] * n + r for r in b]


def sym2(g):
    n = len(g)
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    cols = []
    for i, j in idx:
        m = zeros(n)
        m[i][j] = m[j][i] = ONE
        d = lin((1, mat(g, m)), (-1, mat(m, g)))
        cols.append([d[k][l] for k, l in idx])
    return [list(r) for r in zip(*cols)]


# --- Trigonometric spaces & Lie algebras ------------------------------------


POINTS = [circle(t) for t in ("0", "1", "1/2", "-1/3", "2/5", "-3/2", "3", "-5")]


class Space:
    def __init__(self, *lam: int):
        self.lam = lam
        self.keys = [(k, i) for k in lam for i in ((0, 1) if k else (0,))]
        self.n = len(self.keys)

    def coords(self, p: Trig):
        return [p.get(k)[i] for k, i in self.keys]

    def trig(self, v) -> Trig:
        out: dict[int, list[Fraction]] = {}
        for (k, i), x in zip(self.keys, v):
            pair = out.get(k, [ZERO, ZERO])
            pair[i] = x
            out[k] = pair
        return Trig({k: (pair[0], pair[1]) for k, pair in out.items()})

    def delta(self, pt):
        return [cis(pt, k)[i] for k, i in self.keys]

    def delta1(self, pt):
        return [k * (cis(pt, k)[0] if i else -cis(pt, k)[1]) for k, i in self.keys]

    def matrix(self, fn):
        cols = [self.coords(fn(self.trig(e))) for e in eye(self.n)]
        return [list(r) for r in zip(*cols)]

    def in_ball(self, p: Trig) -> bool:
        return (1 - p).nonneg() and (1 + p).nonneg()


def dim_z(states, n: int, gens) -> int:
    rows = []
    for x, f in states:
        assert dot(f, x) == 1
        rows.append([a * b for a in f for b in x])
    for g in gens:
        assert all(dot(f, vec(g, x)) == 0 for x, f in states)
    assert rank([sum(g, []) for g in gens]) == len(gens)
    return n * n - rank(rows)


def trig_dim(sp: Space, shapes: list[Trig]) -> int:
    states = []
    for p in shapes:
        assert sp.in_ball(p) and p.at((ONE, ZERO)) == 1
        for pt in POINTS:
            q = p.shift((pt[0], -pt[1]))
            states.append((sp.coords(q), sp.delta(pt)))
    gen = sp.matrix(Trig.diff)
    return dim_z(states, sp.n, [gen])


def assert_extreme(sp: Space, p: Trig, contacts) -> None:
    assert sp.in_ball(p)
    rows = []
    for pt in contacts:
        assert p.at(pt) ** 2 == 1
        assert p.diff().at(pt) == 0
        rows += [sp.delta(pt), sp.delta1(pt)]
    assert rank(rows) == sp.n


def contact_count(p: Trig) -> int:
    return (1 - p).zeros() + (1 + p).zeros()


def cyclotomic(n: int) -> list[Fraction]:
    p = [-ONE] + [ZERO] * (n - 1) + [ONE]
    for d in range(1, n):
        if n % d == 0:
            p = pdivmod(p, cyclotomic(d))[0]
    return p


def root(n: int, e: int, phi: list[Fraction]) -> list[Fraction]:
    return pdivmod([ZERO] * (e % n) + [ONE], phi)[1]


def algebras():
    so3 = [elem(3, 0, 1), elem(3, 0, 2), elem(3, 1, 2)]
    so4 = [elem(4, i, j) for i in range(4) for j in range(i + 1, 4)]
    so5 = [elem(5, i, j) for i in range(5) for j in range(i + 1, 5)]
    h1, h2 = elem(4, 0, 1), elem(4, 2, 3)
    u2 = [
        h1,
        h2,
        lin((1, elem(4, 0, 2)), (1, elem(4, 1, 3))),
        lin((1, elem(4, 0, 3)), (-1, elem(4, 1, 2))),
    ]
    su2 = [lin((1, h1), (-1, h2)), u2[2], u2[3]]
    s3 = [sym2(g) for g in so3]
    s4 = [sym2(g) for g in so4]
    mix = [dsum(g, sym2(g)) for g in so3]
    return [
        ("so3 on R3", so3, (so3[0], 1), None),
        ("so3 on Sym2 R3", s3, (s3[0], 2), (s3[0], 1)),
        ("so3 on R3 + Sym2 R3", mix, (mix[0], 2), (mix[0], 1)),
        ("su2 on C2", su2, (su2[0], 1), None),
        ("u2 on C2", u2, (h1, 1), None),
        ("so4 on R4", so4, (h1, 1), None),
        ("so4 on Sym2 R4", s4, (lin((2, sym2(h1))), 4), (lin((2, sym2(h1))), 2)),
        ("so5 on R5", so5, (elem(5, 0, 1), 1), None),
    ]


def probes(basis):
    yield from basis
    for seed in (1, 2, 5):
        yield lin(*((((i * seed + seed * seed) % 7) - 3, b) for i, b in enumerate(basis)))
    yield lin(*((i + 1, b) for i, b in enumerate(basis)))


def key_lemma_holds(gens, S, om: int) -> bool:
    W = nullspace(lin((1, mat(S, S)), (om * om, eye(len(S)))), len(S))
    if not W:
        return False
    for y in probes(W):
        zy = [vec(g, y) for g in gens] + [y]
        for g in gens:
            if not in_span(vec(S, vec(g, y)), zy):
                return False
            if not in_span(vec(g, vec(S, y)), zy):
                return False
    return True


def main() -> None:
    em = Emitter()
    checks_done = 0

    def record(name: str, ok: bool, detail: str = "") -> None:
        nonlocal checks_done
        em.check(name, ok, detail)
        checks_done += 1

    # 1. Exact Lie-algebra checks of the algebraic key lemma (positive & negative controls)
    alg_list = algebras()
    n_alg = len(alg_list)
    n_alg_short = 0
    for name, gens, top_pick, short_pick in alg_list:
        for x, y in itertools.combinations(gens, 2):
            br = lin((1, mat(x, y)), (-1, mat(y, x)))
            assert in_span(sum(br, []), [sum(g, []) for g in gens])
        record(f"key_lemma_top:{name}", key_lemma_holds(gens, top_pick[0], top_pick[1]))
        if short_pick is not None:
            n_alg_short += 1
            record(
                f"key_lemma_short_neg_ctrl:{name}",
                not key_lemma_holds(gens, short_pick[0], short_pick[1]),
                "lower frequency of the same operator must fail key lemma",
            )
    em.emit("n_algebras", n_alg, note="matrix Lie-algebra representations checked for the key lemma")
    em.emit("n_algebras_short", n_alg_short, note="representations with a shorter-weight negative control")

    # 2. Exact cyclotomic Step 4 averaging checks
    spectra = (
        (2, (0,)),
        (3, (-1, 1)),
        (4, (-3, -1, 0, 1, 3)),
        (5, (-4, -2, 2, 4)),
        (6, (-5, -1, 1, 5)),
    )
    for om, ms in spectra:
        N = 2 * om
        phi = cyclotomic(N)
        e_map = {m: int(m - om) for m in ms + (om, -om)}
        psi = []
        for j in range(N):
            tot, conj = [], []
            for m in ms:
                tot = padd(tot, root(N, -j * e_map[m], phi), m)
                conj = padd(conj, root(N, j * e_map[m], phi), m)
            assert padd(tot, conj) == []
            psi.append(tot)
        ok_spec = True
        for m in e_map:
            mean, plain = [], []
            for j in range(N):
                zj = root(N, j * e_map[m], phi)
                mean = padd(mean, pdivmod(pmul(psi[j], zj), phi)[1], F(1, N))
                plain = padd(plain, zj, F(1, N))
            if mean != trim([0 if abs(m) == om else m]) or plain != trim([int(abs(m) == om)]):
                ok_spec = False
        record(f"step4_cyclotomic_omega_{om}", ok_spec)
    em.emit("n_spectra", len(spectra), note="integer spectra verified in Q[x]/Phi_{2*omega}")

    # 3. C(1,3): dim 4, dim Z = 1 (smallest open regime)
    sp13 = Space(1, 3)
    sn = sin(1)
    cube = sn * sn * sn * F(1, 2)
    dim_z_13 = trig_dim(sp13, [cos(1), cos(3), cos(1) + cube, cos(1) - cube])
    record("C13_dim_Z_eq_1", dim_z_13 == 1)

    p13 = cos(1, F(-55, 72)) + cos(3, F(125, 216))
    contacts = [(F(3, 5), F(4, 5)), (F(3, 5), F(-4, 5))]
    assert_extreme(sp13, p13, contacts)
    val_13 = p13.at((ONE, ZERO))
    assert p13.diff().at((ONE, ZERO)) == 0
    assert val_13 == F(-5, 27)
    record("C13_critical_val", p13.diff().at((ONE, ZERO)) == 0 and val_13 == F(-5, 27))
    em.emit("c13_crit_val", val_13, note="extreme critical value p(0) on C(1,3)")


    # 4. C(1,2): dim 4, dim Z = 1, excess critical points + convex combination Step 4
    sp12 = Space(1, 2)
    mid12 = (cos(1) + cos(2)) * F(1, 2)
    odd12 = sin(1, F(1, 8)) - sin(2, F(1, 16))
    dim_z_12 = trig_dim(sp12, [cos(1), cos(2), mid12 + odd12, mid12 - odd12])
    record("C12_dim_Z_eq_1", dim_z_12 == 1)
    p12 = Trig({1: (F(5, 9), F(10, 27)), 2: (F(4, 9), F(-5, 27))})
    assert_extreme(sp12, p12, [circle(0), circle(F(-3, 2))])
    excess_12 = p12.diff().zeros() - contact_count(p12)
    record("C12_excess_crit", excess_12 == 2)
    em.emit("c12_excess", excess_12, note="excess critical points over contacts for extreme p in C(1,2)")

    U12 = sp12.matrix(lambda p: -p.shift((ZERO, ONE)))
    S12 = sp12.matrix(Trig.diff)
    P12 = [[F(i == j and i >= 2) for j in range(4)] for i in range(4)]
    powers12 = [eye(4)]
    for _ in range(3):
        powers12.append(mat(U12, powers12[-1]))
    psi12 = [0, -2, 0, 2]
    tail12 = mat(S12, lin((1, eye(4)), (-1, P12)))
    step4_12_ok = lin(*((F(1, 4), pw) for pw in powers12)) == P12
    for sg in (1, -1):
        wts = [F(1, 4) * (1 + sg * F(1, 2) * pv) for pv in psi12]
        if min(wts) != 0 or sum(wts) != 1 or lin(*zip(wts, powers12)) != lin((1, P12), (sg * F(1, 2), tail12)):
            step4_12_ok = False
    record("C12_step4_convex_comb", step4_12_ok)

    # 5. C(0,1,2): dim 5, dim Z = 1
    sp012 = Space(0, 1, 2)
    dim_z_012 = trig_dim(sp012, [cos(0), cos(1), cos(2), mid12 + odd12, mid12 - odd12])
    record("C012_dim_Z_eq_1", dim_z_012 == 1)
    g012 = cos(1) - F(3, 5)
    p012 = 1 - g012 * g012 * F(25, 32)
    assert_extreme(sp012, p012, [(F(3, 5), F(4, 5)), (F(3, 5), F(-4, 5)), (-ONE, ZERO)])
    val_012 = p012.at((ONE, ZERO))
    record("C012_critical_val", p012.diff().at((ONE, ZERO)) == 0 and val_012 == F(7, 8))
    em.emit("c012_crit_val", val_012, note="extreme critical value p(0) on C(0,1,2)")

    # 6. Euclidean control C(1): critical points of an extreme point are contacts
    p_eucl = Trig({1: (F(3, 5), F(4, 5))})
    assert_extreme(Space(1), p_eucl, [(F(3, 5), F(4, 5))])
    record("control_C1_euclidean", p_eucl.diff().zeros() == contact_count(p_eucl))

    em.emit("total_checks", checks_done, note="total exact rational checks passed in compute.py")

    # Table of the three trigonometric spaces with an exact certificate of n' < 1
    table_lines = [
        r"\begin{tabular}{@{}lccl@{}}",
        r"\toprule",
        r"Space & $\dim X$ & $\dim Z$ & certificate of $n'<1$ \\",
        r"\midrule",
        rf"$C(1,3)$ & {sp13.n} & {dim_z_13} & critical value ${val_13}$ \\",
        rf"$C(1,2)$ & {sp12.n} & {dim_z_12} & {excess_12} critical points off the contacts \\",
        rf"$C(0,1,2)$ & {sp012.n} & {dim_z_012} & critical value ${val_012}$ \\",
        r"\bottomrule",
        r"\end{tabular}",
    ]
    em.emit_table("spaces_table", "\n".join(table_lines))

    em.save()


if __name__ == "__main__":
    main()
