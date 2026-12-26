#!/usr/bin/env python3
"""finite.py - finite tests of the combinatorial statements of the paper.

Written from the text of the paper only.  Standard library, one process,
fixed random seed.  Exit code 0 if every statement passes AND every damaged
control statement fails somewhere; 1 otherwise.

Conventions (Section 3 of the paper).  Labels 0..n-1 in the initial order.
A half-period is a list of swaps; event e = 1, 2, ... has a SMALLER slope than
all events before it.  The clock has positions T = 1, 2, ..., 2E+1; an even
T = 2e is the tie of event e, an odd T is a cut.  So "slope >= threshold"
means "event e with 2e <= T".
"""
import random
import sys
import time
from collections import Counter, defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb

rnd = random.Random(20261226)
CNT, BAD, FIRST = Counter(), Counter(), {}
CTRL = {}


def check(name, ok, info=None):
    CNT[name] += 1
    if not ok:
        BAD[name] += 1
        FIRST.setdefault(name, info)


def control(name, ok):
    """A damaged statement: at least one instance must be false."""
    CTRL[name] = CTRL.get(name, 0) + (not ok)


# ---------------------------------------------------------------- half-periods
class Half:
    def __init__(self, n, swaps):
        self.n, self.swaps, self.E = n, swaps, len(swaps)
        self.t = [[0] * n for _ in range(n)]
        perm, self.perms = list(range(n)), [tuple(range(n))]
        for e, (a, b) in enumerate(swaps, 1):
            i = perm.index(a)
            assert a < b and perm[i + 1] == b and self.t[a][b] == 0
            perm[i], perm[i + 1] = b, a
            self.t[a][b] = self.t[b][a] = e
            self.perms.append(tuple(perm))
        assert self.E == n * (n - 1) // 2
        self.rank = [{p: i for i, p in enumerate(q)} for q in self.perms]

    def sign(self, a, b, c):
        """Alternating sign; + for a cup on an increasing triple."""
        s = 1
        if a > b: a, b, s = b, a, -s
        if b > c: b, c, s = c, b, -s
        if a > b: a, b, s = b, a, -s
        return s if self.t[a][b] > self.t[b][c] else -s


def all_halves(n):
    def rec(perm, swaps):
        if len(swaps) == n * (n - 1) // 2:
            yield Half(n, list(swaps)); return
        for i in range(n - 1):
            if perm[i] < perm[i + 1]:
                q = perm[:]; q[i], q[i + 1] = q[i + 1], q[i]
                swaps.append((perm[i], perm[i + 1]))
                yield from rec(q, swaps)
                swaps.pop()
    yield from rec(list(range(n)), [])


def monotone_signs(n):
    """All sign maps on increasing triples with at most one change in (3.3)."""
    level = [{}]
    for t in sorted(combinations(range(n), 3), key=lambda t: t[::-1]):
        i, j, m = t; new = []
        for c in level:
            for s in (1, -1):
                if all((c[l, i, j] != c[l, i, m]) + (c[l, i, m] != c[l, j, m]) + (c[l, j, m] != s) <= 1 for l in range(i)):
                    new.append({**c, t: s})
        level = new
    return level


def random_half(n):
    perm, swaps = list(range(n)), []
    while len(swaps) < n * (n - 1) // 2:
        i = rnd.choice([i for i in range(n - 1) if perm[i] < perm[i + 1]])
        swaps.append((perm[i], perm[i + 1]))
        perm[i], perm[i + 1] = perm[i + 1], perm[i]
    return Half(n, swaps)


def half_from_signs(n, chi, first=()):
    """Random half-period with prescribed signs chi[(a,b,c)], a<b<c; the swaps
    in first are made first."""
    perm, swaps, done = list(range(n)), [], set()

    def allowed(a, b):
        for c in range(n):
            if c in (a, b): continue
            tr = tuple(sorted((a, b, c)))
            seq = [(tr[1], tr[2]), (tr[0], tr[2]), (tr[0], tr[1])]
            if chi[tr] < 0: seq.reverse()
            k = seq.index((a, b))
            if any(s not in done for s in seq[:k]) or any(s in done for s in seq[k:]):
                return False
        return True
    while len(swaps) < n * (n - 1) // 2:
        free = [i for i in range(n - 1) if perm[i] < perm[i + 1] and allowed(perm[i], perm[i + 1])]
        i = rnd.choice(free)
        if len(swaps) < len(first): i = next(i for i in free if (perm[i], perm[i + 1]) == first[len(swaps)])
        swaps.append((perm[i], perm[i + 1])); done.add(swaps[-1])
        perm[i], perm[i + 1] = perm[i + 1], perm[i]
    return Half(n, swaps)


# --------------------------------------------- a non-stretchable 9-label system
# A perturbation of the Pappus configuration, labels ordered from left to right.
# The certificate is a list of 5-point Grassmann-Pluecker relations (pivot; pairs)
# each giving |lo1*lo2| < |hi1*hi2| for real determinants with these signs; the
# products of all left and all right sides are the same monomial.  So no real
# determinants exist: the system is not stretchable.
NP_SIGNS = ("--------+----+++++--------+++++++++++++---++-+-+++++++"
            "----+-+-++--------++++++++-+++")
NP_CERT = """018.025<015.028 015.068<018.056 027.034<023.047*2 026.047<027.046*2
128.136<126.138*2 137.158<135.178 147.156<145.167 146.178<147.168 026.245<025.246*2
028.246<026.248*2 025.268<026.258 124.238<128.234*2 126.237<127.236 235.246<236.245*2
236.257<235.267 023.138<013.238 013.367<036.137 023.367<036.237 135.236<136.235
138.236<136.238 046.234<034.246*2 145.248<124.458*2 147.456<146.457 147.458<145.478
056.126<026.156 036.678<068.367*2 267.568<268.567 468.567<456.678 047.167<067.147
067.478<047.678 127.457<147.257 048.258<028.458 068.458<048.568 168.458<158.468"""


def non_pappus():
    chi = {t: (1 if c == '+' else -1)
           for t, c in zip(combinations(range(9), 3), NP_SIGNS)}

    def alt(t):
        s = 1
        for i, j in combinations(range(3), 2):
            if t[i] > t[j]: s = -s
        return s * chi[tuple(sorted(t))]
    low, high = Counter(), Counter()
    for item in NP_CERT.split():
        item, _, mult = item.partition('*'); mult = int(mult or 1)
        lo, hi = [[tuple(map(int, x)) for x in side.split('.')] for side in item.split('<')]
        (a,) = set(lo[0]) & set(lo[1])
        b, c = [x for x in lo[0] if x != a]; d, e = [x for x in lo[1] if x != a]
        # terms of [abc][ade] - [abd][ace] + [abe][acd] = 0
        terms = {frozenset((frozenset((b, c)), frozenset((d, e)))): alt((a, b, c)) * alt((a, d, e)),
                 frozenset((frozenset((b, d)), frozenset((c, e)))): -alt((a, b, d)) * alt((a, c, e)),
                 frozenset((frozenset((b, e)), frozenset((c, d)))): alt((a, b, e)) * alt((a, c, d))}
        big = [k for k in terms if list(terms.values()).count(terms[k]) == 1]
        key = frozenset(frozenset(set(x) - {a}) for x in hi)
        assert big == [key], "certificate line " + item
        for x in lo: low[x] += mult
        for x in hi: high[x] += mult
    assert low == high and sum(low.values()) > 0
    return chi


# --------------------------------------------------------- convex independence
def singleton_elements(H, quad):
    """Elements that are alone with their sign in the circuit (3.2)."""
    a, b, c, d = quad
    v = (H.sign(b, c, d), -H.sign(a, c, d), H.sign(a, b, d), -H.sign(a, b, c))
    return [quad[i] for i in range(4) if v.count(v[i]) == 1], v


def singles_table(H):
    return {q: singleton_elements(H, q)[0] for q in combinations(range(H.n), 4)}


def independent(tab, Y):
    return not any(tab[q] for q in combinations(sorted(Y), 4))


def max_convex_brute(H, tab):
    for k in range(H.n, 0, -1):
        if any(independent(tab, Y) for Y in combinations(range(H.n), k)):
            return k


# ------------------------------------------------------------------ rank paths
class Ranks:
    """Chains and the four ranks (3.6) of a restriction X (sorted tuple)."""

    def __init__(self, H, X):
        self.H, self.X, t = H, X, H.t
        cE, uE, cS, uS = {}, {}, {}, {}
        for j, b in enumerate(X):
            for a in X[:j]:
                s = t[a][b]
                cE[a, b] = 1 + max((cE[c, a] for c in X if c < a and t[c][a] < s), default=0)
                uE[a, b] = 1 + max((uE[c, a] for c in X if c < a and t[c][a] > s), default=0)
        for i in range(len(X) - 1, -1, -1):
            a = X[i]
            for b in X[i + 1:]:
                s = t[a][b]
                cS[a, b] = 1 + max((cS[b, c] for c in X if c > b and t[b][c] > s), default=0)
                uS[a, b] = 1 + max((uS[b, c] for c in X if c > b and t[b][c] < s), default=0)
        self.A, self.U = max(cE.values(), default=0), max(uE.values(), default=0)
        self.last = 2 * H.E + 1
        self.x, self.w, self.z, self.v = {}, {}, {}, {}
        for p in X:
            L = [q for q in X if q < p]; R = [q for q in X if q > p]
            self.x[p] = self.up([(2 * t[q][p], cE[q, p]) for q in L])
            self.z[p] = self.down([(2 * t[q][p], uE[q, p]) for q in L])
            self.w[p] = self.down([(2 * t[p][q], cS[p, q]) for q in R])
            self.v[p] = self.up([(2 * t[p][q], uS[p, q]) for q in R])

    def up(self, ev):       # maximum over events at times <= T
        out, m, d = [0] * (self.last + 1), 0, dict(ev)
        for T in range(1, self.last + 1):
            if T in d: m = max(m, d[T])
            out[T] = m
        return out

    def down(self, ev):     # maximum over events at times >= T
        out, m, d = [0] * (self.last + 2), 0, dict(ev)
        for T in range(self.last, 0, -1):
            if T in d: m = max(m, d[T])
            out[T] = m
        return out

    def end(self, p, T): return self.x[p][T], self.U - self.z[p][T]
    def start(self, p, T): return self.A - self.w[p][T], self.v[p][T]


def full_path(R, p, kind):
    """All lattice vertices of the ending/starting path and the position of the
    path at each clock time; also reports whether the jumps are as claimed."""
    pos = R.end if kind == 'end' else R.start
    verts, at, ok, cur = [(0, 0)], [0] * (R.last + 1), True, (0, 0)
    for T in range(1, R.last + 2):
        new = pos(p, T) if T <= R.last else (R.A, R.U)
        dx, dy = new[0] - cur[0], new[1] - cur[1]
        if dx < 0 or dy < 0 or (dx and dy): ok = False
        if 1 < T <= R.last:
            entering = T % 2 == 0           # from a cut into a tie
            if entering and (dy if kind == 'end' else dx): ok = False
            if not entering and (dx if kind == 'end' else dy): ok = False
        for i in range(1, dx + 1): verts.append((cur[0] + i, cur[1]))
        for i in range(1, dy + 1): verts.append((new[0], cur[1] + i))
        cur = new
        if T <= R.last: at[T] = len(verts) - 1
    return verts, at, ok


# ---------------------------------------------------------------------- sweeps
def row_orders(H, X, y, J, strict=False):
    """pi_0..pi_J of Lemma 9; y[c,b] is the row coordinate of c at the event cb.
    Each order is returned as the set of inverted pairs (a,b), a<b."""
    t, out = H.t, []
    for j in range(J + 1):
        arrows = defaultdict(set)
        for c, b in combinations(X, 2):
            if (y[c, b] < j) if strict else (y[c, b] <= j):
                arrows[c].add(b)
                for d in X:
                    if c < d < b and t[c][d] > t[c][b]: arrows[d].add(b)
        reach = {}
        for d in reversed(X):
            r = set()
            for f in arrows[d]: r |= {f} | reach[f]
            reach[d] = r
        out.append({(a, b) for a in X for b in reach[a]})
    return out


def is_linear(X, inv):
    return all(not ((a, b) in inv and (b, e) in inv and (a, e) not in inv)
               and not ((a, e) in inv and (a, b) not in inv and (b, e) not in inv)
               for a, b, e in combinations(X, 3))


def before(inv, p, q):
    """p before q in the order whose inverted pairs are inv."""
    return (p, q) not in inv if p < q else (q, p) in inv


def ordered(inv, S):
    S = list(S)
    return sorted(S, key=lambda p: sum(before(inv, q, p) for q in S if q != p))


# ------------------------------------------------------------- tests on (P, X)
def test_basic(H, tab, subsets):
    n, t = H.n, H.t
    for a, b, c in combinations(range(n), 3):                        # (3.1)
        ok = t[a][b] > t[a][c] > t[b][c] or t[a][b] < t[a][c] < t[b][c]
        check('(3.1) slope order on triples', ok, H.swaps)
        control('(3.1) with ac extreme', not (t[a][b] > t[a][c] > t[b][c]))
    for a, b in combinations(range(n), 2):                           # above a tie
        for w in range(n):
            if w not in (a, b):
                above = H.rank[t[a][b]][w] < H.rank[t[a][b]][b]
                check('(3.1) above the tie iff sign +', above == (H.sign(a, b, w) > 0), H.swaps)
    for q in combinations(range(n), 4):
        check('(3.2) both signs occur', len(set(singleton_elements(H, q)[1])) == 2, H.swaps)
    for X in subsets:                                                # exposed
        first, last = set(), set()
        for r in H.perms:
            s = [p for p in r if p in X]; first.add(s[0]); last.add(s[-1])
        inner = {e for q in combinations(X, 4) for e in tab[q]}
        for e in X:
            check('exposed elements lemma', (e not in inner) == (e in first or e in last), (H.swaps, X))
            control('exposed: "first" only', (e not in inner) == (e in first))


def chains(H, X):
    """All caps and cups with at least one edge, as tuples."""
    t, caps, cups = H.t, [], []

    def rec(ch, s, out):
        out.append(ch)
        for q in X:
            if q > ch[-1] and (t[ch[-1]][q] - t[ch[-2]][ch[-1]]) * s > 0: rec(ch + (q,), s, out)
    for a, b in combinations(X, 2):
        rec((a, b), 1, caps); rec((a, b), -1, cups)
    return caps, cups


def weights(h, A):
    """Pairs (r,h) with p = r/h, caps of length <= r, r <= h/2."""
    return [Fr(r, h) for r in range(max(A, 1), h // 2 + 1)]


def test_join(H, tab, conv, X, RP):
    caps, cups = chains(H, X)
    R = Ranks(H, X)
    check('ranks agree with chains', R.A == max((len(c) - 1 for c in caps), default=0)
          and R.U == max((len(c) - 1 for c in cups), default=0), (H.swaps, X))
    ends = defaultdict(lambda: ([], []))
    for c in caps: ends[c[0], c[-1]][0].append(c)
    for c in cups: ends[c[0], c[-1]][1].append(c)
    h0 = max(conv, 2)
    ps = [(h0, Fr(1, 2))] + [(h, p) for h in range(h0, h0 + 3) for p in weights(h, RP.A)]
    for c in caps + cups: check('chains are independent', independent(tab, c), (H.swaps, c))
    best = Counter()
    for (cs, us) in ends.values():
        for c in cs:
            for u in us:
                S = set(c) | set(u); i, j = len(c) - 1, len(u) - 1
                check('join lemma: independent, size i+j', len(S) == i + j + (i + j == 2 and len(S) == 2) * 0
                      and independent(tab, S), (H.swaps, c, u))
                control('join: size i+j+1', len(S) == i + j + 1)
                best[i, j] += 1
    for (i, j), m in best.items():
        for h, p in ps:
            q = 1 - p
            check('(3.4) qi+pj <= 2pqh', q * i + p * j <= 2 * p * q * h, (H.swaps, X, i, j, h, p))
            control('(3.4) with p, q exchanged', p * i + q * j <= 2 * p * q * h)
    for h, p in ps:
        q, E = 1 - p, R.A + R.U - h
        check('(3.4) A,U <= h-1 and qA+pU <= C0+pE',
              max(R.A, R.U) <= h - 1 and q * R.A + p * R.U <= 2 * p * q * h + p * E, (H.swaps, X, h, p))


def test_ranks(H, X, R):
    """Lemma 8 and the shape of the paths."""
    t = H.t
    path = {p: full_path(R, p, 'end') for p in X}
    for p in X:
        ok = path[p][2] and full_path(R, p, 'start')[2] and path[p][0][-1] == (R.A, R.U)
        check('paths: unit jumps east on entering, north on leaving', ok, (H.swaps, X))
        check('x<=u and v<=y at all thresholds',
              all(R.x[p][T] + R.w[p][T] <= R.A and R.z[p][T] + R.v[p][T] <= R.U
                  for T in range(1, R.last + 1)), (H.swaps, X))
    for a, b in combinations(X, 2):
        T = 2 * t[a][b]
        (xa, ya), (xb, yb), (ua, va), (ub, vb) = R.end(a, T), R.end(b, T), R.start(a, T), R.start(b, T)
        check('(3.7) four strict rank inequalities', xa < xb and ya > yb and ua < ub and va > vb,
              (H.swaps, X, a, b))
        T -= 1
        control('(3.7) at the cut before the event', R.end(a, T)[0] < R.end(b, T)[0])
    check('ending paths distinct', len({tuple(path[p][0]) for p in X}) == len(X), (H.swaps, X))
    check('(3.8) |X| <= binom(S,A)', len(X) <= comb(R.A + R.U, R.A), (H.swaps, X))
    control('(3.8) with binom - 1', len(X) <= comb(R.A + R.U, R.A) - 1)
    return path


def test_crude(H, conv, RP):
    """log N <= B + mu h, exactly:  N r^r (h-r)^(2h-r) <= h^(2h), p = r/h."""
    h0 = max(conv, 2)
    for h in range(h0, h0 + 3):
        for r in range(max(RP.A, 1), h // 2 + 1):
            check('(3.8) log N <= B + mu h', H.n * r ** r * (h - r) ** (2 * h - r) <= h ** (2 * h), H.swaps)
    check('(3.8) S(P) <= 2h-2', RP.A + RP.U <= 2 * h0 - 2, H.swaps)


def columns(path, p):
    """k_r: column of north step r, r = 1..U."""
    v = path[p][0]
    return [None] + [v[i][0] for i in range(1, len(v)) if v[i][1] > v[i - 1][1]]


def test_sweeps(H, X, R, path):
    t = H.t
    ev = {(a, b): 2 * t[a][b] for a, b in combinations(X, 2)}
    y = {(c, b): R.end(c, T)[1] for (c, b), T in ev.items()}
    x = {(c, b): R.end(c, T)[0] for (c, b), T in ev.items()}
    yb = {(c, b): R.end(b, T)[1] for (c, b), T in ev.items()}
    xb = {(c, b): R.end(b, T)[0] for (c, b), T in ev.items()}
    pi = row_orders(H, X, y, R.U)
    # negated slopes: reverse the sequence and every permutation
    neg = Half(H.n, list(reversed(H.swaps)))
    Rn = Ranks(neg, X)
    yn = {(c, b): Rn.end(c, 2 * neg.t[c][b])[1] for c, b in ev}
    check('negated slopes: ending vertex (z, A-x)', Rn.U == R.A and Rn.A == R.U and
          all(yn[k] == R.A - x[k] and Rn.end(k[0], 2 * neg.t[k[0]][k[1]])[0] == R.z[k[0]][ev[k]] for k in ev),
          (H.swaps, X))
    pn = row_orders(neg, X, yn, R.A)
    allp = set(ev)
    sg = [allp - pn[R.A - i] for i in range(R.A + 1)]
    for S in (pi, sg):
        ok = all(is_linear(X, inv) for inv in S) and all(S[i] <= S[i + 1] for i in range(len(S) - 1)) \
            and not S[0] and S[-1] == allp
        check('two sweeps: linear, single exchange, ends', ok, (H.swaps, X))
    k = {p: columns(path, p) for p in X}
    for (a, b) in ev:
        for j in range(R.U + 1):
            inv = (a, b) in pi[j]
            check('(3.10) two implications', (y[a, b] > j or inv) and (not inv or yb[a, b] < j), (H.swaps, X, a, b, j))
        r = next(j for j in range(R.U + 1) if (a, b) in pi[j])
        l = next(i for i in range(R.A + 1) if (a, b) in sg[i]) - 1
        check('(3.9) y_b < r <= y_a', yb[a, b] < r <= y[a, b], (H.swaps, X, a, b))
        check('(3.9) k_r(a) <= x_a <= l < x_b <= k_r(b)',
              k[a][r] <= x[a, b] <= l < xb[a, b] <= k[b][r], (H.swaps, X, a, b))
        control('(3.9) with k_r(a) < x_a', k[a][r] < x[a, b])
        # (8.5): component limits at the tie, band [k, l] = the two levels
        lo, hi, T = k[a][r], k[b][r], ev[a, b]
        check('(8.5) component limits at a tie',
              R.x[a][T] <= hi - 1 and R.z[a][T] <= R.U - r and R.w[b][T] <= R.A - lo - 1 and R.v[b][T] <= r - 1,
              (H.swaps, X, a, b))
    bad = row_orders(H, X, y, R.U, strict=True)
    for (a, b) in ev:
        r = next((j for j in range(R.U + 1) if (a, b) in bad[j]), 10 ** 6)
        control('(3.9) sweep built with y_c < j', yb[a, b] < r <= y[a, b])
    return pi, sg, k


def test_visitors(H, X, R, path, pi, sg):
    t = H.t
    visits = defaultdict(list)
    for p in X:
        for i, M in enumerate(path[p][0]): visits[M].append(p)
    for M, V in visits.items():
        i, j = M; m = i + j
        for a, b in combinations(V, 2):
            T = 2 * t[a][b]
            sa, sb = path[a][1][T], path[b][1][T]
            check('visitors: both event vertices on one side', (sa < m and sb < m) or (sa > m and sb > m), (H.swaps, X, M))
            bef = sa < m
            check('(3.11) pi_j = sigma_i on visitors, inverts before-edges',
                  ((a, b) in pi[j]) == bef == ((a, b) in sg[i]), (H.swaps, X, M, a, b))
            if j: control('(3.11) with pi_(j-1)', ((a, b) in pi[j - 1]) == bef)
        for a in V:
            for T in range(1, R.last + 1):
                if path[a][1][T] != m: continue
                cut = H.rank[T // 2]
                for b in V:
                    if b == a: continue
                    s = 2 * t[a][b]
                    check('attainment test and order at the threshold',
                          s != T and (path[a][1][s] < m) == (s < T)
                          and before(pi[j], a, b) == (cut[a] < cut[b]), (H.swaps, X, M, a, b, T))


def longest(H, Y, bef, which, end, p):
    """Longest cap/cup in Y ending (end=True) or starting at p that uses only
    edges with bef[edge] == which[1]; which[0] is +1 for caps, -1 for cups."""
    t, best = H.t, 0
    stack = [((p,), None)]
    while stack:
        ch, s = stack.pop(); best = max(best, len(ch) - 1)
        for q in Y:
            if (q < ch[-1]) if end else (q > ch[-1]):
                e = t[q][ch[-1]]; key = (min(q, ch[-1]), max(q, ch[-1]))
                if bef[key] != which[1]: continue
                if s is None or ((s - e) if end else (e - s)) * which[0] > 0: stack.append((ch + (q,), e))
    return best


def marks_of(H, X, path):
    """mark M -> points attaining M at an event with another point of X, with
    the evaluation time: the largest slope label of P at which M is attained."""
    out = defaultdict(dict)
    for a in X:
        inc = {path[a][1][2 * H.t[a][b]] for b in X if b != a}
        for T in range(2, 2 * H.E + 1, 2):
            m = path[a][1][T]
            if m in inc and a not in out[path[a][0][m]]: out[path[a][0][m]][a] = T
    return out


def test_split(H, X, R, path, limit):
    marks = marks_of(H, X, path)
    for M, Z in marks.items():
        m = sum(M)
        check('marks are interior', 0 < m < R.A + R.U, (H.swaps, X, M))
        pts = sorted(Z)
        bef = {(a, b): path[a][1][2 * H.t[a][b]] < m for a, b in combinations(pts, 2)}
        subs = [Y for k in range(1, len(pts) + 1) for Y in combinations(pts, k)]
        if len(subs) > limit: subs = [tuple(pts)] + rnd.sample(subs, limit)
        for Y in subs:
            S = Ranks(H, Y); A = U = B = 0
            for a in Y:
                T = Z[a]; got = (S.x[a][T], S.w[a][T], S.z[a][T], S.v[a][T])
                want = (longest(H, Y, bef, (1, True), True, a), longest(H, Y, bef, (1, False), False, a),
                        longest(H, Y, bef, (-1, False), True, a), longest(H, Y, bef, (-1, True), False, a))
                check('split lemma: before/after ranks', got == want, (H.swaps, X, M, Y))
                if len(Y) > 1: control('split lemma, before/after exchanged',
                                       got[0] == longest(H, Y, bef, (1, False), True, a))
                A, U = max(A, got[0] + got[1]), max(U, got[2] + got[3])
            check('(3.12) A(Y), U(Y) from the split ranks', (A, U) == (S.A, S.U), (H.swaps, X, M, Y))
    return marks


def test_primary_transfer(H, X, path, pi, RP, pathP, sgP, k):
    """(6.3): on the set where the primary column paused during north step r is
    i, pi_(r-1) = pi_r = sigma_i of P.  In a gap between two events the paths
    move one at a time, so the primary path has or has not moved yet."""
    U = path[X[0]][0][-1][1]
    for r in range(1, U + 1):
        for _ in range(2):
            iota = {}
            for p in X:
                v, at, _ok = path[p]
                s = next(i for i in range(1, len(v)) if v[i][1] == r and v[i - 1][1] == r - 1)
                slots = [0] + [at[2 * e] for e in range(1, H.E + 1)] + [len(v) - 1]
                g = next(i for i in range(len(slots) - 1) if slots[i] < s <= slots[i + 1])
                vp, ap, _ok = pathP[p]
                sp = [0] + [ap[2 * e] for e in range(1, H.E + 1)] + [len(vp) - 1]
                iota[p] = vp[sp[g + rnd.randint(0, 1)]][0]
            for a, b in combinations(X, 2):
                if iota[a] == iota[b]:
                    i = iota[a]
                    check('(6.3) transfer to the primary orders',
                          ((a, b) in pi[r - 1]) == ((a, b) in pi[r]) == ((a, b) in sgP[i]), (H.swaps, X, r))
                    if i: control('(6.3) with sigma_(i-1)', ((a, b) in pi[r]) == ((a, b) in sgP[i - 1]))


def test_red(H, X, R, path, pi, conv):
    """Span argument and joins of the rectangle lemma (Lemma 21)."""
    t = H.t
    c = rnd.randint(1, len(X) - 1) if len(X) < 10 else len(X) // 2
    BL = [p for p in X[:c] if rnd.random() < .8] or [X[0]]
    BR = [p for p in X[c:] if rnd.random() < .8] or [X[-1]]
    vert = lambda p, T: path[p][0][path[p][1][T]]
    col = {(a, b): (vert(a, 2 * t[a][b]), vert(b, 2 * t[a][b])) for a in BL for b in BR}
    for M, N in set(col.values()):
        red = {e for e in col if col[e] == (M, N)}
        rows, cols = {a for a, _ in red}, {b for _, b in red}
        ro, co = ordered(pi[M[1]], rows), ordered(pi[N[1]], cols)
        for a in ro:
            for b in co:
                cs = [co.index(q) for q in cols if (a, q) in red]; rs = [ro.index(q) for q in rows if (q, b) in red]
                inrow, incol = min(cs) <= co.index(b) <= max(cs), min(rs) <= ro.index(a) <= max(rs)
                if inrow and incol: check('entry in both spans is red', (a, b) in red, (H.swaps, X, BL, BR, M, N))
                control('entry in a red row and a red column is red', (a, b) in red)
                if inrow and incol and min(cs) < co.index(b) < max(cs) and min(rs) < ro.index(a) < max(rs):
                    CNT['   of these, entries strictly inside both spans'] += 1
        a0 = rnd.choice(sorted(rows))
        SR = sorted(b for b in cols if (a0, b) in red); SL = sorted(a for a in rows if all((a, b) in red for b in SR))
        bl = {(a, b): path[a][1][2 * t[a][b]] < sum(M) for a, b in combinations(SL, 2)}
        br = {(a, b): path[a][1][2 * t[a][b]] < sum(N) for a, b in combinations(SR, 2)}
        for a in SL:
            i1, j1 = longest(H, SL, bl, (1, True), False, a), longest(H, SL, bl, (-1, False), False, a)
            for b in SR:
                i2, j2 = longest(H, SR, br, (1, False), True, b), longest(H, SR, br, (-1, True), True, b)
                check('bridged caps and cups fit in P', i1 + 1 + i2 <= R.A and j1 + 1 + j2 <= R.U
                      and i1 + i2 + j1 + j2 + 2 <= conv, (H.swaps, X, SL, SR))


def test_common_vertex(H, X, R, path, k, pi):
    """Order of a receiving mark and a common vertex (Lemma 22, first part)."""
    row = {(a, b): next(j for j in range(R.U + 1) if (a, b) in pi[j]) for a, b in combinations(X, 2)}
    for (a, b), r in row.items():
        for z, s in ((a, b), (b, a)):               # z receives, s sends
            mark, kk = path[z][1][2 * H.t[a][b]], k[s][r]
            for y in X:
                if y == z or k[y][r] != kk: continue
                for M in set(path[z][0]) & set(path[y][0]):
                    check('receiving mark versus common vertex',
                          mark < sum(M) if r <= M[1] else mark > sum(M), (H.swaps, X, a, b, M))


def test_saved_suffixes(H, X, R, pi, k):
    """The sets P_e of (8.10)-(8.11) for one random row, side and level."""
    if R.U == 0: return
    r, side = rnd.randint(1, R.U), rnd.choice((1, -1))           # +1: right receiver -> left sender
    o1, o2 = (pi[r - 1], pi[r]) if side > 0 else (pi[r], pi[r - 1])
    alpha = -1 if side > 0 else 1                                 # receiver sign
    if side < 0:                                                  # reverse sequence
        pass
    kk, width = rnd.randint(0, R.A), rnd.randint(1, 4)
    lev = {p: k[p][r] for p in X}
    BK = [p for p in X if 0 <= alpha * (kk - lev[p]) <= width]
    senders = [p for p in X if lev[p] == kk]
    groups = [(p,) for p in senders] + [g for g in combinations(senders, 2)]
    Y = {G: {z for z in BK if all(before(o1, g, z) and before(o2, z, g) for g in G)} for G in groups}
    Y = {G: S for G, S in Y.items() if S}
    budget = {G: rnd.randint(0, 1) for G in Y}
    cover = defaultdict(set)
    for T in (0, 1):
        for j in {lev[z] for z in BK} - {kk}:
            L = ordered(o1, [p for p in X if lev[p] == j])
            check('levels have the same order on both sides of a row', L == ordered(o2, L), (H.swaps, X, r))
            iv = {}
            for G in Y:
                if budget[G] != T: continue
                idx = [L.index(z) for z in Y[G] if lev[z] == j]
                if idx:
                    check('traces are intervals', len(idx) == max(idx) - min(idx) + 1, (H.swaps, X, r))
                    iv[G] = (min(idx), max(idx))
            todo, done, PE = sorted({i for a, b in iv.values() for i in range(a, b + 1)}), -1, []
            while True:
                rest = [i for i in todo if i > done]
                if not rest: break
                G = max((G for G in iv if iv[G][0] <= rest[0] <= iv[G][1]), key=lambda G: iv[G][1])
                suf = L[rest[0]:iv[G][1] + 1]; done = iv[G][1]
                s1, s2 = ordered(o1, X), ordered(o2, X)
                sp1 = s1[min(map(s1.index, suf)):max(map(s1.index, suf)) + 1]
                sp2 = s2[min(map(s2.index, suf)):max(map(s2.index, suf)) + 1]
                P = set(sp1) & set(sp2)
                check('(8.11) levels and P_e in Y_G', all(alpha * (kk - lev[z]) > 0 for z in P)
                      and P & set(BK) <= Y[G], (H.swaps, X, r, kk, j))
                check('saved sets P_e are disjoint', all(not (P & Q) for Q, _ in PE), (H.swaps, X, r))
                PE.append((P, set(suf)))
            for G in iv:
                tr = {L[i] for i in range(iv[G][0], iv[G][1] + 1)}
                hit = [P for P, s in PE if s & tr]
                check('at most two saved suffixes, covering', len(hit) <= 2 and tr <= set().union(*hit), (H.swaps, X, r))


def fine_clock(H, vecs, order):
    """Merge several paths on the clock with a slot per event; vecs = list of
    (vertices, index at each even T).  Returns positions at every clock time and
    the clock index of every event slot."""
    E = H.E
    slots = [[0] + [at[2 * e] for e in range(1, E + 1)] + [len(v) - 1] for v, at in vecs]
    cur, seq, where = [0] * len(vecs), [tuple([0] * len(vecs))], {}
    for g in range(E + 1):
        for i in order(len(vecs)):
            while cur[i] < slots[i][g + 1]:
                cur[i] += 1; seq.append(tuple(cur))
        if g < E: where[g + 1] = len(seq) - 1
    return seq, where


def test_tight(H, X, path, pathP, RP, marks):
    """Table (4.2), identity (4.3) and Lemma 11 for random selections."""
    ms = list(marks)
    ML, MR = rnd.choice(ms), rnd.choice(ms)
    both = sorted(set(marks[ML]) & set(marks[MR]))
    if not both: return
    Y = tuple(sorted(rnd.sample(both, rnd.randint(1, len(both)))))
    grow = lambda M: tuple(sorted(set(Y) | {p for p in marks[M] if rnd.random() < .7}))
    ZL, ZR = grow(ML), grow(MR)
    RL, RR = Ranks(H, ZL), Ranks(H, ZR)
    lL = (max(RL.x[p][marks[ML][p]] for p in ZL), max(RL.z[p][marks[ML][p]] for p in ZL))
    lR = (max(RR.w[p][marks[MR][p]] for p in ZR), max(RR.v[p][marks[MR][p]] for p in ZR))
    a, c = rnd.randint(0, RP.A), rnd.randint(0, RP.U)
    b, vals = 0, {}
    for p in Y:
        vp, ap, _ = pathP[p]
        east = [i for i in range(1, len(vp)) if vp[i][0] > vp[i - 1][0]]
        north = [i for i in range(1, len(vp)) if vp[i][1] > vp[i - 1][1]]
        sel = set(rnd.sample(east, a)) | set(rnd.sample(north, c))
        f = [(0, 0)]
        for i in range(1, len(vp)):
            f.append((f[-1][0] + (i in sel and vp[i][0] > vp[i - 1][0]), f[-1][1] + (i in sel and vp[i][1] > vp[i - 1][1])))
        cl, cr = full_path(RL, p, 'end'), full_path(RR, p, 'start')
        seq, where = fine_clock(H, [(vp, ap), cl[:2], cr[:2]], lambda m: rnd.sample(range(m), m))
        for C, idx in ((cl[0], 1), (cr[0], 2)):
            for co in (0, 1):
                low = 0
                for s in seq:                       # smallest b for (4.1)
                    d = f[s[0]][co] - C[s[idx]][co]
                    low = min(low, d); b = max(b, d - low)
        vals[p] = f[seq[where[marks[ML][p] // 2]][0]], f[seq[where[marks[MR][p] // 2]][0]]
    d, P = 0, Fr(1, 3)
    for p in Y:
        fL, fR = vals[p]
        dL = (lL[0] + b - fL[0], lL[1] + b - (c - fL[1])); dR = (lR[0] + b - (a - fR[0]), lR[1] + b - fR[1])
        check('(4.2) table of slacks', min(dL + dR) >= 0, (H.swaps, X, Y))
        J = lambda f: 2 * ((1 - P) * f[0] - P * f[1])
        for al, be, l, dd, ff in ((1, 2 * P * c, lL, dL, fL), (-1, 2 * (1 - P) * a, lR, dR, fR)):
            T = 5
            De = 2 * (T - (1 - P) * l[0] - P * l[1] + (1 - P) * dd[0] + P * dd[1])
            check('(4.3) height identity', al * J(ff) + De == 2 * T - be + 2 * b)
        d = max((d,) + dL + dR)
    S = Ranks(H, Y)
    if sum(MR) <= sum(ML):
        check('Lemma 11: A(Y) <= a+2d if R<=L', S.A <= a + 2 * d, (H.swaps, X, Y))
        control('Lemma 11 with 2d replaced by 2d-1', S.A <= a + 2 * d - 1)
    if sum(ML) <= sum(MR):
        check('Lemma 11: U(Y) <= c+2d if L<=R', S.U <= c + 2 * d, (H.swaps, X, Y))


def test_config(H, subsets, heavy):
    tab = singles_table(H)
    P = tuple(range(H.n))
    test_basic(H, tab, subsets)
    conv = max_convex_brute(H, tab)
    RP = Ranks(H, P); pathP = {p: full_path(RP, p, 'end') for p in P}
    test_crude(H, conv, RP)
    polygon = max((len(c) + len(u) - 2 for c in chains(H, P)[0] for u in chains(H, P)[1]
                   if c[0] == u[0] and c[-1] == u[-1]), default=1) if H.n <= 6 else None
    if polygon: check('largest cap+cup polygon = largest independent set', polygon == conv, H.swaps)
    sgP = None
    for X in heavy:
        test_join(H, tab, conv, X, RP)
        R = Ranks(H, X)
        path = test_ranks(H, X, R)
        if len(X) < 2: continue
        pi, sg, k = test_sweeps(H, X, R, path)
        if sgP is None:
            sgP = sg if X == P else test_sweeps(H, P, RP, pathP)[1]
        test_visitors(H, X, R, path, pi, sg)
        marks = test_split(H, X, R, path, 6)
        test_primary_transfer(H, X, path, pi, RP, pathP, sgP, k)
        test_red(H, X, R, path, pi, conv)
        test_common_vertex(H, X, R, path, k, pi)
        for _ in range(3): test_saved_suffixes(H, X, R, pi, k)
        for _ in range(3): test_tight(H, X, path, pathP, RP, marks)


# ------------------------------------------------------- abstract order types
def acyclic_uniform(n):
    """All sign maps on triples satisfying the three-term chirotope axiom and
    acyclicity, by adding one label at a time."""
    def circuit_ok(chi, q):
        a, b, c, d = q
        return len({chi[b, c, d], -chi[a, c, d], chi[a, b, d], -chi[a, b, c]}) == 2

    def alt(chi, *t):
        s = 1
        for i, j in combinations(range(3), 2):
            if t[i] > t[j]: s = -s
        return s * chi[tuple(sorted(t))]

    def three_term(chi, S):
        for a in S:
            b, c, d, e = [x for x in S if x != a]
            if len({alt(chi, a, b, c) * alt(chi, a, d, e), -alt(chi, a, b, d) * alt(chi, a, c, e),
                    alt(chi, a, b, e) * alt(chi, a, c, d)}) == 1: return False
        return True
    level = [{(0, 1, 2): 1}, {(0, 1, 2): -1}]
    for m in range(3, n):
        new, pairs = [], list(combinations(range(m), 2))
        for chi in level:
            partial = [dict(chi)]
            for (i, j) in pairs:                    # add the sign of (i,j,m)
                nxt = []
                for c0 in partial:
                    for s in (1, -1):
                        c = dict(c0); c[i, j, m] = s
                        if all(circuit_ok(c, (l, i, j, m)) for l in range(i)) and \
                           all(three_term(c, (g, l, i, j, m)) for g, l in combinations(range(i), 2)): nxt.append(c)
                partial = nxt
            new += partial
        level = new
    return level


def test_order_lemma(chi, n):
    lab = range(n)

    def sg(*t):
        s = 1
        for i, j in combinations(range(3), 2):
            if t[i] > t[j]: s = -s
        return s * chi[tuple(sorted(t))]

    def cl(S):
        S, out = set(S), set(S)
        for x in lab:
            if x in S: continue
            for tr in combinations(sorted(S), 3):
                a, b, c, d = x, *tr
                v = (sg(b, c, d), -sg(a, c, d), sg(a, b, d), -sg(a, b, c))
                if v[1] == v[2] == v[3] != v[0]: out.add(x)
        return out
    subs = [set(S) for m in range(n + 1) for S in combinations(lab, m)]
    C = {frozenset(S): cl(S) for S in subs}
    check('order types: closure idempotent and monotone',
          all(C[frozenset(C[k])] == C[k] for k in C) and all(C[a] <= C[b] for a in C for b in C if a <= b) if n <= 5
          else all(C[frozenset(C[k])] == C[k] for k in C))
    ext = [e for e in lab if e not in C[frozenset(set(lab) - {e})]]
    closed = [k for k in C if C[k] == k and len(k) < n]
    mx = [k for k in closed if not any(k < l for l in closed)]
    check('order types: maximal closed sets miss one label', all(len(k) == n - 1 for k in mx) and len(ext) >= 3)
    for e in ext:
        rest = [i for i in lab if i != e]
        rk = {i: sum(sg(e, j, i) > 0 for j in rest if j != i) for i in rest}
        order = [e] + sorted(rest, key=rk.get)
        ok = sorted(rk.values()) == list(range(n - 1))
        new = {t: sg(*(order[i] for i in t)) for t in combinations(range(n), 3)}
        for a, b, c, d in combinations(range(n), 4):
            s = [new[a, b, c], new[a, b, d], new[a, c, d], new[b, c, d]]
            ok = ok and sum(s[i] != s[i + 1] for i in range(3)) <= 1
        check('order lemma: linear order, packets (3.3)', ok, order)
        # the inductive construction of the half-period
        seq = []
        for a in range(n - 2, -1, -1):
            pos = [p for p in seq if new[(a,) + p] > 0]; neg = [p for p in seq if new[(a,) + p] < 0]
            perm = list(range(a + 1, n))
            for (x, y) in pos: i = perm.index(x); perm[i], perm[i + 1] = perm[i + 1], perm[i]
            seq = pos + [(a, x) for x in perm] + neg
        try:
            H = Half(n, seq)
            ok = all(H.sign(*t) == new[t] for t in new)
        except (AssertionError, IndexError):
            ok = False
        check('order lemma: constructed half-period has the signs', ok, seq)


# ------------------------------------------------------- general finite lemmas
def test_two_traversals():
    """(3.5) sup distance of raw heights <= 2 max coordinate difference."""
    for _ in range(6000):
        V = [[rnd.randint(0, 1) for _ in range(rnd.randint(0, 8))] for _ in range(2)]
        pos, d, i, j = [[0, 0], [0, 0]], 0, 0, 0
        while i < len(V[0]) or j < len(V[1]):
            w = rnd.choice([0] * (i < len(V[0])) + [1] * (j < len(V[1])) + [2] * (i < len(V[0]) and j < len(V[1])) * 3)
            if w != 1: pos[0][V[0][i]] += 1; i += 1
            if w != 0: pos[1][V[1][j]] += 1; j += 1
            d = max(d, abs(pos[0][0] - pos[1][0]), abs(pos[0][1] - pos[1][1]))
        ht = [[0], [0]]
        for h, W in zip(ht, V):
            for s in W: h.append(h[-1] + (1 if s == 0 else -1))
            h += [h[-1]] * (10 - len(h))
        dist = max(abs(a - b) for a, b in zip(*ht))
        check('(3.5) height distance <= 2d', dist <= 2 * d)
        control('(3.5) with 2d-1', dist <= max(2 * d - 1, 0))


def circle_neighbours(word):
    m = len(word)
    tests = [(1 << m) - 1] + [sum(1 << i for i in range(a, b) if word[i] == l)
                              for a in range(m) for b in range(a + 1, m + 1) for l in 'EN']
    tests = [x for x in set(tests) if x]
    pc = [bin(x).count('1') for x in range(1 << m)]
    near = [[V for V in range(1 << m) if all(abs(pc[V & x] - pc[U & x]) <= 1 for x in tests)] for U in range(1 << m)]
    zero = [[V for V in range(1 << m) if all(pc[V & x] == pc[U & x] for x in tests)] for U in range(1 << m)]
    return near, zero


def circle_holds(label, near, m):
    full = (1 << m) - 1
    for U in range(1 << m):
        if label[U] == 0:
            got = 0
            for V in near[U]:
                if label[V]: got |= 1 << (label[V] - 1)
            if (got | U) == full: return True
    return False


def odd_circles(label, word):
    """a_0: number of circles showing every free label once and one zero."""
    m, count = len(word), 0
    lin = [i for i in range(m) if word[i] == 'E'] + [i for i in range(m) if word[i] == 'N']
    for r in range(m + 1):
        for free in combinations(range(m), r):
            fixed = sum(1 << i for i in range(m) if i not in free)
            order = [-1] + [i for i in lin if i in free]
            pred = {order[i]: order[i - 1] for i in range(1, r + 1)}
            for circ in permutations(free):
                ring = (-1,) + circ; labels = []
                for g in range(r + 1):
                    read = ring[g:] + ring[:g]; where = {x: i for i, x in enumerate(read)}
                    S = fixed + sum(1 << i for i in free if where[pred[i]] < where[i])
                    labels.append(label[S])
                if sorted(labels) == [0] + sorted(i + 1 for i in free): count += 1
    return count


def test_circle():
    opts = lambda S, m: [0] + [i + 1 for i in range(m) if S >> i & 1]
    for m in (1, 2, 3):
        for word in map(''.join, product('EN', repeat=m)):
            near, zero = circle_neighbours(word)
            for label in product(*[opts(S, m) for S in range(1 << m)]):
                check('selection lemma, all labellings m<=3', circle_holds(label, near, m), (word, label))
                control('selection lemma with discrepancy 0', circle_holds(label, zero, m))
    for m, reps in ((4, 700), (5, 250), (6, 60)):
        for _ in range(reps):
            word = ''.join(rnd.choice('EN') for _ in range(m)); near, _z = circle_neighbours(word)
            for style in range(3):
                label = [0 if S == 0 or rnd.random() < .15 * style else rnd.choice(opts(S, m)[1:]) for S in range(1 << m)]
                if style == 2: label = [max(opts(S, m)) if rnd.random() < .7 else l for S, l in enumerate(label)]; label[0] = 0
                check('selection lemma, random labellings m=4..6', circle_holds(label, near, m), (word, label))
                if m == 4 or (m == 5 and style == 0):
                    check('selection lemma: a_0 is odd', odd_circles(label, word) % 2 == 1, (word, label))


def random_sweep(n):
    return [q for i, q in enumerate(random_half(n).perms) if i % rnd.randint(1, 3) == 0 or i in (0, n * (n - 1) // 2)]


def test_patterns():
    for _ in range(1500):
        n = rnd.randint(6, 14); H = random_half(n); k = rnd.randint(2, 5)
        rows = sorted(rnd.randint(0, H.E) for _ in range(k))
        pre = [set(H.perms[r][:rnd.randint(1, n - 1)]) for r in rows]
        pats = {tuple(p in S for S in pre) for p in range(n)}
        check('patterns: no 101 with 010', not any(
            {tuple(p[i] for i in c) for p in pats} >= {(True, False, True), (False, True, False)}
            for c in combinations(range(k), 3)))
        check('patterns: at most 1+k+binom(k,2) from k prefixes', len(pats) <= 1 + k + comb(k, 2))
        control('patterns: at most k+binom(k,2)', len(pats) <= k + comb(k, 2))


def test_alternation():
    """Lemma 19: the two sides of E_y sym.diff. E_z change at most twice."""
    for _ in range(9000):
        n = rnd.randint(5, 11); H = random_half(n); r0 = rnd.randint(0, H.E - 1)
        y, z = rnd.sample(range(n), 2)
        rk, E = H.rank, {}
        for p in (y, z):
            c = rnd.randint(r0, H.E)
            E[p] = {q for q in range(n) if rk[r0][p] < rk[r0][q] and rk[c][q] < rk[c][p]}
        side = [(q in E[y]) for q in H.perms[r0] if (q in E[y]) != (q in E[z])]
        ch = sum(side[i] != side[i + 1] for i in range(len(side) - 1))
        check('end sets alternate at most twice', ch <= 2, (H.swaps, r0, y, z))
        control('end sets alternate at most once', ch <= 1)


def test_walk(reps):
    """The exact inequalities behind Lemma 19 on small matched lists."""
    for rep in range(reps):
        m, a0, nb = rnd.randint(4, 6), rnd.randint(1, 3), rnd.randint(2, 3)
        H = random_half(rnd.randint(4, 6)); rk = H.rank
        pts = [[rnd.randrange(H.n) for _ in range(m)] for _ in range(2)]
        parts = [[rnd.randrange(rnd.randint(1, 3)) for _ in range(m)] for _ in range(nb)]
        if rep == 0:       # an instance in which the walk does not mix at all
            m, a0, nb = 3, 1, 2; parts = [[0, 0, 0], [0, 1, 2]]; pts = [[0, 2, 4], [1, 3, 5]]
            signs = {t: 1 if t[0] // 2 != t[1] // 2 else -1 for t in combinations(range(6), 3)}
            H = half_from_signs(6, signs, [(0, 1), (2, 3), (4, 5)]); rk = H.rank
        KF = [[[Fr(p[i] == p[j], p.count(p[i])) for j in range(m)] for i in range(m)] for p in parts]
        mul = lambda A, B: [[sum(A[i][l] * B[l][j] for l in range(m) if A[i][l]) for j in range(m)] for i in range(m)]
        K = [[sum(k[i][j] for k in KF) / nb for j in range(m)] for i in range(m)]
        pw, tot = [[Fr(i == j) for j in range(m)] for i in range(m)], [[Fr(0)] * m for _ in range(m)]
        for _t in range(a0):
            tot = [[tot[i][j] + pw[i][j] / a0 for j in range(m)] for i in range(m)]; pw = mul(pw, K)
        s = rnd.randint(0, 1) if rep else 0; S, Q = pts[s], pts[1 - s]          # starts, ends
        r0 = rnd.randint(0, H.E - 1); cut = [rnd.randint(r0, H.E) for _ in range(m)]
        if rep == 0: r0, cut = 0, [3, 3, 3]
        E = [{z for z in range(m) if rk[r0][S[y]] < rk[r0][Q[z]] and rk[cut[y]][Q[z]] < rk[cut[y]][S[y]]} for y in range(m)]
        lab = sorted(range(m), key=lambda z: (rk[r0][Q[z]], z))
        for g in range(nb):
            L = mul(tot, KF[g])
            cum = []
            for y in range(m):
                c = [Fr(0)]
                for z in lab: c.append(c[-1] + L[y][z])
                cum.append(c)
            br = [[c[i] ** 2 + c[i] * c[i + 1] + c[i + 1] ** 2 for i in range(m)] for c in cum]
            dist = [[max(abs(a - b) for a, b in zip(cum[y], cum[z])) for z in range(m)] for y in range(m)]
            Lz = lambda z, f: sum(L[z][lab[i]] * f[i] for i in range(m))
            for y in range(m):
                check('(7.1) telescoping bound', abs(sum(K[y][z] * sum(L[z][w] for w in E[y]) for z in range(m))
                                                    - sum(L[y][w] for w in E[y])) <= Fr(1, a0))
                check('(7.2) L_y([P_y]) = 1', Lz(y, br[y]) == 1)
                for z in range(m):
                    check('(7.2) cubic inequality', 2 * dist[y][z] ** 3 <= 2 * Lz(z, br[y]) + 2 * Lz(y, br[z]) - 4)
                    control('(7.2) with factor 9 on the left', 9 * dist[y][z] ** 3 <= 2 * Lz(z, br[y]) + 2 * Lz(y, br[z]) - 4)
            check('mean cube <= 6/a0', sum(K[y][z] * dist[y][z] ** 3 for y in range(m) for z in range(m)) / m <= Fr(6, a0))
            zeta = sum(sum(L[y][w] for w in E[y]) for y in range(m)) / m
            cs = []
            for F in KF:
                c = sum(F[y][z] * sum(L[z][w] for w in E[y]) for y in range(m) for z in range(m)) / m
                D = sum(F[y][z] * dist[y][z] for y in range(m) for z in range(m)) / m
                check('(7.5) zeta^2 <= 2c + 2 mean distance', zeta ** 2 <= 2 * c + 2 * D)
                control('(7.5) without the distance term', zeta ** 2 <= 2 * c)
                cs.append(c)
            check('(7.5) average of c <= zeta + 1/a0', sum(cs) / nb <= zeta + Fr(1, a0))
            f = rnd.randrange(nb); W = mul(KF[f], L)
            ok = all(W[y][z] == W[y2][z2] for y in range(m) for y2 in range(m) if parts[f][y] == parts[f][y2]
                     for z in range(m) for z2 in range(m) if parts[g][z] == parts[g][z2])
            W2 = mul(mul(KF[g], tot), KF[f])
            check('walk: constant on products, reversible', ok and all(W[y][z] == W2[z][y] for y in range(m) for z in range(m)))
            adj = [{z for z in range(m) if K[y][z]} for y in range(m)]
            for y in range(m):
                ball = {y}
                for _t in range(a0 + 1): ball = set().union(*(adj[v] for v in ball))
                check('walk: positive pairs within a0+1 moves', all(z in ball for z in range(m) if W[y][z]))


def test_small_combinatorics():
    for _ in range(3000):                                          # shortest violation
        C, b = [0], rnd.randint(0, 3)
        for _i in range(rnd.randint(5, 25)): C.append(C[-1] + rnd.choice((1, 1, 0, -1)))
        bad = [(v - u, u, v) for u in range(len(C)) for v in range(u + 1, len(C)) if C[v] - C[u] > b]
        if bad:
            _l, u, v = min(bad)
            check('shortest violating interval', C[v] - C[u] == b + 1 and C[v] - C[v - 1] == 1
                  and all(0 <= C[w] - C[u] <= b + 1 for w in range(u, v + 1)))
    for _ in range(1500):                                          # minimal transversals
        g, bb = rnd.randint(3, 7), rnd.randint(1, 3)
        lists = [frozenset(rnd.sample(range(g), rnd.randint(1, bb))) for _i in range(rnd.randint(1, 6))]
        hit = lambda T: all(T & l for l in lists)
        depth, nodes = 0, {frozenset()}
        mins = Counter(); occ = defaultdict(set)
        while nodes and depth <= 8:
            occ[depth] = nodes; nxt = set()
            for T in nodes:
                l = next((l for l in lists if not (T & l)), None)
                if l is not None: nxt |= {T | {x} for x in l}
            nodes, depth = nxt, depth + 1
        for i in range(1, g + 1):
            for T in map(frozenset, combinations(range(g), i)):
                if hit(T) and not any(hit(T - {x}) for x in T):
                    mins[i] += 1; check('minimal transversals occur at depth i', T in occ[i])
        check('at most b^i minimal transversals', all(c <= bb ** i for i, c in mins.items()))
    for _ in range(400):                                           # rejected incidences
        base = rnd.sample(range(6), 3)
        lists = {x: frozenset([rnd.choice(base)] + rnd.sample(range(6), rnd.randint(0, 2))) for x in range(-40, 41)}
        got = {}
        for x in range(-6, 7):
            for i in range(1, 4):
                c = next((T for T in map(frozenset, combinations(base, i))
                          if all(T & lists[u] for u in range(x - (2 * i - 1), x + 2 * i))), None)
                if c: got[x] = (i, c); break
        for z0 in range(-5, 6):
            for x in (z0 - 1, z0, z0 + 1):
                if x not in got: continue
                i, T = got[x]; fam = [lists[u] for u in range(z0 - (2 * i - 2), z0 + 2 * i - 1)]
                check('rejected subsets are minimal transversals', all(T & l for l in fam)
                      and all(any(not ((T - {y}) & l) for l in fam) for y in T), (x, z0, i))
    for d in range(1, 6):                                          # cells in a span
        for a in range(2 ** d):
            for b in range(a, 2 ** d):
                cells = [(l, i) for l in range(d + 1) for i in range(2 ** l)
                         if a <= i * 2 ** (d - l) and (i + 1) * 2 ** (d - l) - 1 <= b
                         and not (l and a <= i // 2 * 2 ** (d - l + 1) and (i // 2 + 1) * 2 ** (d - l + 1) - 1 <= b)]
                c = Counter(l for l, _i in cells)
                check('at most two shallowest cells per depth', max(c.values()) <= 2 and c[0] <= 1)
    for _ in range(1500):                                          # block pair in Lemma 21
        c, m1, m2 = rnd.randint(1, 3), rnd.randint(1, 30), rnd.randint(1, 30)
        lohi = lambda m: (rnd.randrange(m // 4 + 1), m - 1 - rnd.randrange(m // 4 + 1))
        (r1, r2), (s1, s2) = lohi(m1), lohi(m2)
        red = {(i, j) for i in range(r1, r2 + 1) for j in range(s1, s2 + 1)
               if (i - r1) * (s2 - s1 + 1) <= (j - s1 + 1) * (r2 - r1 + 1) * rnd.choice((1, 1, 4))}
        if len(red) * c < m1 * m2: continue
        blk = lambda m: [(i * m // (8 * c), (i + 1) * m // (8 * c)) for i in range(8 * c)]
        rows, cols = defaultdict(list), defaultdict(list)
        for i, j in red: rows[i].append(j); cols[j].append(i)
        B1, B2 = blk(m1), blk(m2)
        inb = lambda B, i: next(b for b in B if b[0] <= i < b[1])
        keep = Counter()
        for i, j in red:
            bi, bj = inb(B1, i), inb(B2, j)
            if min(rows[i]) <= bj[0] and bj[1] - 1 <= max(rows[i]) and min(cols[j]) <= bi[0] and bi[1] - 1 <= max(cols[j]):
                keep[bi, bj] += 1
        check('retained red entries and best block pair', 2 * c * sum(keep.values()) >= m1 * m2
              and 128 * c ** 3 * max(keep.values()) >= m1 * m2)


# --------------------------------------------------------- entropy margin lemma
def test_margin():
    getcontext().prec = 50
    ln2, pad = Decimal(2).ln(), Decimal(10) ** -40              # pad covers rounding
    lg = lambda f: (Decimal(f.numerator) / Decimal(f.denominator)).ln() / ln2
    for K in range(3, 161):                                       # p lambda > q mu, exactly
        for m in range(1, (K + 1) // 2):
            check('margin: p log(1/p) > q log(1/q), exact', m ** m * K ** (K - 2 * m) < (K - m) ** (K - m) if K >= 2 * m
                  else False, (m, K))
    for eps in (Fr(1, 100), Fr(1, 20), Fr(1, 10), Fr(1, 4), Fr(2, 5)):
        ps = [eps + (Fr(1, 2) - eps) * Fr(i, 60) for i in range(60)]
        ps += [Fr(1, 2) - Fr(1, 10 ** k) for k in range(2, 9) if Fr(1, 2) - Fr(1, 10 ** k) >= eps]
        data = []
        for p in ps:
            q = 1 - p; lam, mu = -lg(p), -lg(q)
            data.append((p, q, lam, mu, (lam * p.numerator / p.denominator - mu * q.numerator / q.denominator) / (lam - mu)))
        low = min(d[4] for d in data)                             # bound at delta = 0
        check('margin: lower bound positive on the grid', low > pad, eps)
        check('margin: tends to (1-ln 2)/2 at 1/2', abs(data[-1][4] - (1 - ln2) / 2) < Decimal(10) ** -6, eps)
        delta = min(Decimal(1) / 11, low / 4)                     # one admissible choice
        gamma = low / 4
        for p, q, lam, mu, _x in data:
            pd, qd = Decimal(p.numerator) / p.denominator, Decimal(q.numerator) / q.denominator
            R0 = lam - mu
            for h in (2, 7, 40):
                for s in (Fr(1, 3), 1, 2, h):
                    sd = Decimal(Fr(s).numerator) / Fr(s).denominator
                    edge = pd * h - (mu + 2 * delta) * sd / R0     # smallest a allowed
                    for a in {edge} | {Decimal(i) for i in range(0, h + 1)}:
                        c = h + sd - a
                        exc = qd * a + pd * c - 2 * pd * qd * h
                        if R0 * (pd * h - a) <= (mu + 2 * delta) * sd + pad:
                            check('margin lemma (2.4) on the grid', exc >= gamma * sd - pad, (eps, p, h, s, a))
                        if R0 * (pd * h - a) <= lam * sd: control('margin lemma, mu replaced by lambda', exc >= gamma * sd)


# ------------------------------------------------- construction and Theorem 1
def es_set(i, j):
    if i == 0 or j == 0: return [(Fr(0), Fr(0))]
    L, R = es_set(i, j - 1), es_set(i - 1, j)
    wL = max(x for x, _y in L)
    slope = max([abs((b[1] - a[1]) / (b[0] - a[0])) for S in (L, R) for a, b in combinations(S, 2)], default=Fr(0))
    span = max(abs(y) for _x, y in L + R) * 2 + 1
    width = wL + 1 + max(x for x, _y in R)
    up = (slope + 1) * width + span
    return L + [(x + wL + 1, y + up) for x, y in R]


def test_construction():
    det = lambda p, q, r: (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    for i in range(0, 6):
        for j in range(0, 6 - min(i, 5) + 1):
            S = es_set(i, j); n = len(S)
            if n > 20: continue
            d = {t: det(*[S[k] for k in t]) for t in combinations(range(n), 3)}
            check('construction: size, general position', n == comb(i + j, i) and all(d.values()) and
                  all(S[k][0] < S[k + 1][0] for k in range(n - 1)))
            if n > 1:
                slope = {(a, b): (S[b][1] - S[a][1]) / (S[b][0] - S[a][0]) for a, b in combinations(range(n), 2)}
                rank = {s: r for r, s in enumerate(sorted(set(slope.values()), reverse=True), 1)}
                t = [[0] * n for _ in range(n)]
                for (a, b), s in slope.items(): t[a][b] = rank[s]
                cap, cup = {}, {}
                for b in range(n):
                    for a in range(b):
                        cap[a, b] = 1 + max((cap[c, a] for c in range(a) if t[c][a] < t[a][b]), default=0)
                        cup[a, b] = 1 + max((cup[c, a] for c in range(a) if t[c][a] > t[a][b]), default=0)
                A, U = max(cap.values()), max(cup.values())
            else: A = U = 0
            check('construction: caps <= i edges, cups <= j edges', A <= i and U <= j, (i, j))
            # largest convex subset by brute force over subsets (planar test, no cups/caps)
            sg = lambda a, b, c: d[tuple(sorted((a, b, c)))] > 0

            def convex(Y):
                for q in combinations(Y, 4):
                    a, b, c, e = q
                    v = (sg(b, c, e), not sg(a, c, e), sg(a, b, e), not sg(a, b, c))
                    if v.count(True) in (1, 3): return False
                return True
            top, layer = 0, [()]
            while layer:                                          # grow convex subsets
                top += 1
                layer = [Y + (p,) for Y in layer for p in range((Y[-1] + 1) if Y else 0, n)
                         if all(convex(q + (p,)) for q in combinations(Y, 3))]
                if len(layer) > 60000: top = None; break
            if top is not None:
                check('construction: convex subsets <= max(i+j,1)', top - 1 <= max(i + j, 1), (i, j, top - 1))
                control('construction: convex subsets <= i+j-1', top - 1 <= i + j - 1)


def test_theorem1_end():
    for n in range(3, 61):
        for a in range(3, n + 1):
            for u in range(max(3, n + 2 - a), n + 1):
                S = sum(comb(n - 2, i) for i in range(max(n - u, 0), a - 1)); h, r, s = n - 1, a - 2, u - 2
                assert n - u >= 0
                if r + s <= h:
                    check('Theorem 1, case r+s<=h: equality', comb(r + s, r) == S, (n, a, u)); continue
                k = min(r, s, h // 2)
                inside = [i for i in (k, n - 2 - k) if n - u <= i <= a - 2]
                check('Theorem 1, case r+s>h: C(h,k) <= 2 sum', comb(h, k) <= 2 * comb(n - 2, k) and inside
                      and comb(h, k) <= 2 * S, (n, a, u))
                control('Theorem 1: factor 1 for the single term', comb(h, k) <= comb(n - 2, k))
                control('Theorem 1: k itself always in the range', k in inside)
    for l in range(2, 80):                                          # (12.1)
        for k in range(1, l):
            c = comb(l, k) * k ** k * (l - k) ** (l - k)
            check('(12.1) entropy bounds for binomials', c <= l ** l <= (l + 1) * c)


# ------------------------------------------ small truth check of the N formula
def etv_sum(n, a, u): return sum(comb(n - 2, i) for i in range(n - u, a - 1))


def extremal_signs(n, a, u):
    """Blocks i = n-u..a-2 of the construction lemma for (i, n-2-i), placed so
    that (x,x',later) is a cap, (earlier,x,x') a cup, three blocks a cup."""
    blocks, lab = [], []
    for i in range(n - u, a - 1):
        S = es_set(i, n - 2 - i); lab += [(i, p) for p in S]
    chi = {}
    for t in combinations(range(len(lab)), 3):
        (i, p), (j, q), (k, r) = (lab[x] for x in t)
        if i == j == k: chi[t] = 1 if (q[0] - p[0]) * (r[1] - p[1]) > (q[1] - p[1]) * (r[0] - p[0]) else -1
        else: chi[t] = -1 if i == j else 1
    return len(lab), chi


def sizes(N, chi):
    """Longest cap, cup (edges) and largest cap+cup polygon."""
    capL = {}; cupL = {}; A = U = 0; C = 1
    for j in range(N):
        for m in range(j):
            for i in range(m + 1):
                if i == m: capL[i, m, j] = cupL[i, m, j] = 1; continue
                capL[i, m, j] = max((capL[i, l, m] + 1 for l in range(i, m) if capL[i, l, m] and chi[l, m, j] < 0), default=0)
                cupL[i, m, j] = max((cupL[i, l, m] + 1 for l in range(i, m) if cupL[i, l, m] and chi[l, m, j] > 0), default=0)
        for i in range(j):
            x = max(capL[i, m, j] for m in range(i, j)); y = max(cupL[i, m, j] for m in range(i, j))
            A, U, C = max(A, x), max(U, y), max(C, x + y)
    return A, U, C


def exhaustive_max(n, a, u, node_limit):
    """Largest generalized configuration with no n independent points, no cap of
    a and no cup of u points, by adding a last point in all possible ways."""
    nodes, best = 0, 0

    def extend(q, sign, capL, cupL):
        """All admissible sign vectors for the new last point q."""
        def vectors(m, s):
            """Signs of (l,m,q), l < m, compatible with all packets (3.3)."""
            stack = [()]
            while stack:
                bits = stack.pop(); l = len(bits)
                if l == m: yield bits; continue
                for b in (-1, 1):
                    for i in range(l):
                        v0, v1, v2 = sign[i, l, m], s[i, l], bits[i]
                        if (v0 != v1) + (v1 != v2) + (v2 != b) > 1: break
                    else: stack.append(bits + (b,))

        def rec(m, s, cN, uN, capBest, cupBest):
            if m == q: yield dict(s), dict(cN), dict(uN); return
            for bits in vectors(m, s):
                c2, u2, cb, ub, ok = {}, {}, list(capBest), list(cupBest), True
                for i in range(m + 1):
                    c = 1 if i == m else max((capL[i, l, m] + 1 for l in range(i, m) if bits[l] < 0 and capL[i, l, m]), default=0)
                    w = 1 if i == m else max((cupL[i, l, m] + 1 for l in range(i, m) if bits[l] > 0 and cupL[i, l, m]), default=0)
                    c2[i, m, q], u2[i, m, q] = c, w
                    cb[i], ub[i] = max(cb[i], c), max(ub[i], w)
                    if c > a - 2 or w > u - 2 or cb[i] + ub[i] > n - 1: ok = False; break
                if ok:
                    yield from rec(m + 1, {**s, **{(l, m): bits[l] for l in range(m)}}, {**cN, **c2}, {**uN, **u2}, cb, ub)
        yield from rec(0, {}, {}, {}, [0] * q, [0] * q)

    def dfs(q, sign, capL, cupL):
        nonlocal nodes, best
        nodes += 1; best = max(best, q)
        if nodes > node_limit: raise OverflowError
        for s, c, w in extend(q, sign, capL, cupL):
            if a == u and q == 2 and s[0, 1] < 0: continue      # exchange caps and cups
            dfs(q + 1, {**sign, **{(i, l, q): v for (i, l), v in s.items()}}, {**capL, **c}, {**cupL, **w})
    dfs(1, {}, {}, {})
    return best, nodes


def test_truth(rows):
    for n in range(3, 8):
        for a in range(3, n + 1):
            for u in range(max(3, n + 2 - a), n + 1):
                N, chi = extremal_signs(n, a, u)
                ok = N == etv_sum(n, a, u)
                for q in combinations(range(N), 4) if N <= 16 else (tuple(sorted(rnd.sample(range(N), 4))) for _ in range(3000)):
                    v = (chi[q[0], q[1], q[2]], chi[q[0], q[1], q[3]], chi[q[0], q[2], q[3]], chi[q[1], q[2], q[3]])
                    if sum(v[i] != v[i + 1] for i in range(3)) > 1: ok = False
                A, U, C = sizes(N, chi)
                check('lower bound: maximum >= sum, n<=7', ok and A <= a - 2 and U <= u - 2 and C <= n - 1, (n, a, u))
                control('lower bound sets also avoid n-1 points', C <= n - 2)
    for n, a, u in [(3, 3, 3)] + [(4, a, u) for a in (3, 4) for u in (3, 4)] + \
                   [(5, a, u) for a in (3, 4, 5) for u in (3, 4, 5) if a + u >= 7]:
        try: best, nodes = exhaustive_max(n, a, u, 400000)
        except OverflowError: rows.append((n, a, u, etv_sum(n, a, u), 'node limit')); continue
        rows.append((n, a, u, etv_sum(n, a, u), best, nodes))
        check('exhaustive maximum = sum, n<=5', best == etv_sum(n, a, u), (n, a, u, best))


# ------------------------------------------------------------------------ main
def main():
    start = time.process_time()
    stamp = lambda what: print('  %-46s %6.1f s cpu' % (what, time.process_time() - start), flush=True)
    counts = {}
    for n in (2, 3, 4):
        Hs = list(all_halves(n)); counts[n] = len(Hs)
        for H in Hs:
            subs = [X for m in range(1, n + 1) for X in combinations(range(n), m)]
            test_config(H, subs, subs)
    stamp('all half-periods, n=2,3,4 (all subsets)')
    Hs = list(all_halves(5)); counts[5] = len(Hs)
    subs = [X for m in range(1, 6) for X in combinations(range(5), m)]
    for H in Hs: test_config(H, subs, [subs[-1]] + rnd.sample(subs[15:30], 4))
    stamp('all half-periods, n=5')
    systems = [monotone_signs(n) for n in (3, 4, 5, 6)]
    check('number of sign systems is 2, 8, 62, 908', [len(x) for x in systems] == [2, 8, 62, 908])
    for chi in systems[3]:
        X = tuple(sorted(rnd.sample(range(6), rnd.randint(3, 5))))
        test_config(half_from_signs(6, chi), [X, tuple(range(6))], [tuple(range(6)), X])
    stamp('all 908 sign systems, n=6 (one swap order each)')
    for n, reps in ((6, 60), (7, 90), (8, 60), (9, 40)):
        for _ in range(reps):
            H = random_half(n); P = tuple(range(n))
            sub = [tuple(sorted(rnd.sample(P, rnd.randint(3, n)))) for _ in range(12)]
            test_config(H, [P] + sub, [P, sub[0]])
        counts[n] = reps
    stamp('random half-periods, n=6..9')
    for i, j, reps in ((2, 2, 10), (3, 2, 10), (2, 3, 10), (3, 3, 3)):   # few ranks, many points
        S = es_set(i, j); m = len(S); X = tuple(range(m))
        det = lambda p, q, w: (q[0] - p[0]) * (w[1] - p[1]) - (q[1] - p[1]) * (w[0] - p[0])
        chi = {t: 1 if det(*(S[v] for v in t)) > 0 else -1 for t in combinations(X, 3)}
        for _ in range(reps):
            H = half_from_signs(m, chi); R = Ranks(H, X)
            path = test_ranks(H, X, R); pi, sg, k = test_sweeps(H, X, R, path)
            test_visitors(H, X, R, path, pi, sg)
            for _r in range(6): test_red(H, X, R, path, pi, max(i + j, 1)); test_saved_suffixes(H, X, R, pi, k)
    stamp('extremal cup-cap sets with up to 20 points')
    chi = non_pappus()
    for _ in range(15):
        H = half_from_signs(9, chi); P = tuple(range(9))
        assert all(H.sign(*t) == chi[t] for t in chi)
        sub = [tuple(sorted(rnd.sample(P, rnd.randint(4, 8)))) for _ in range(20)]
        test_config(H, [P] + sub, [P] + sub[:3])
        CNT['non-Pappus half-periods (certificate checked)'] += 1
    stamp('non-Pappus, 9 labels')
    types = {}
    for n, take in ((4, None), (5, None), (6, 1500)):
        L = acyclic_uniform(n); types[n] = len(L)
        for chi6 in (L if take is None else rnd.sample(L, take)): test_order_lemma(chi6, n)
    big = [dict(zip(combinations(range(9), 3), (chi[t] for t in combinations(range(9), 3))))]
    test_order_lemma(big[0], 9)
    stamp('abstract order types, n=4,5 all, n=6 sample')
    test_two_traversals(); test_circle(); test_patterns(); test_alternation(); test_walk(120); test_small_combinatorics()
    stamp('general finite lemmas')
    test_margin(); test_construction(); test_theorem1_end()
    stamp('margin, construction, end of Theorem 1')
    rows = []; test_truth(rows)
    stamp('truth check of the formula')

    print('\nhalf-periods by n:', counts, '  acyclic uniform sign maps by n:', types)
    print('\n%-62s %9s %6s' % ('statement', 'tests', 'failed'))
    for k in CNT: print('%-62s %9d %6d' % (k, CNT[k], BAD[k]))
    print('\n%-62s %16s' % ('damaged statement (must fail)', 'counterexamples'))
    for k, v in CTRL.items(): print('%-62s %16d' % (k, v))
    print('\nformula N(n,a,u): (n, a, u, sum, exhaustive maximum, search nodes)')
    for r in rows: print('  ', r)
    failed = [k for k in CNT if BAD[k]]; silent = [k for k, v in CTRL.items() if not v]
    for k in failed: print('FAILED', k, 'first at', FIRST[k])
    for k in silent: print('CONTROL DID NOT FAIL', k)
    print('\n%s  (%d tests, %d controls, %.1f s cpu)' % ('ALL PASSED' if not failed and not silent else 'PROBLEMS',
          sum(CNT.values()), len(CTRL), time.process_time() - start))
    return 1 if failed or silent else 0


if __name__ == '__main__':
    sys.exit(main())
