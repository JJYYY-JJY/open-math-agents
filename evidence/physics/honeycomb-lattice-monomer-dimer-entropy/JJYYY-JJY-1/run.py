#!/usr/bin/env python3
"""Certified enclosure of the monomer-dimer entropy h_hc of the honeycomb lattice.

The theorems behind the bounds, their proofs and the error analysis are in README.md.  Summary:

  M(m,n)   number of matchings of the brick-wall graph H(m,n) (rows i=1..m, columns j=1..n,
           edges (i,j)-(i,j+1), and (i,j)-(i+1,j) when i+j is even).
  T_odd, T_even  column transfer matrices; state = set of rows whose edge to the next column is used.
  mu_m^2 = rho(T_odd T_even) for the strip of m rows (free top and bottom),
  nu_M^2 = rho(T_odd T_even) for the cylinder of M rows (rows taken mod M), M even.

  Theorem A (lower bound): for even m >= 2 and p >= 1,  h_hc >= (ln mu_{m+2p} - ln mu_m) / (2p).
  Theorem B (upper bound): for even M >= 2,              h_hc <= ln(nu_M) / M.

Used here (see M_LOW, M_CYL below): m = 18, p = 1 for the lower bound, M = 18 for the upper bound.  Every spectral radius is
enclosed by the Collatz-Wielandt inequalities  min_i (Qx)_i/x_i <= rho(Q) <= max_i (Qx)_i/x_i
(Q >= 0, x > 0), evaluated in exact integer arithmetic (Python ints); the logarithms are enclosed by
the atanh series (all terms positive) with an explicit remainder bound, in exact rational arithmetic.
Floating point is used only to find a good positive test vector x: it never enters a bound.
The last line printed is {"interval": ["lo", "hi"]} with exact decimal endpoints.
"""
import json
import sys
import time
from fractions import Fraction
from functools import lru_cache
from itertools import product

import numpy as np

T0 = time.time()


def log(msg):
    print("[%6.1fs] %s" % (time.time() - T0, msg), file=sys.stderr, flush=True)


# ----------------------------------------------------------------------------------------------
# 1. Column transfer matrices, applied without forming them.
#    A vector is an array of shape (2,)*m indexed by the bits s_1..s_m of a state s (s_i = 1 when the
#    edge (i,j)-(i,j+1) leaving the current column is used).  For column j with rung pairs P_j
#    (the pairs {i,i+1} with i+j even) the matrix is
#        T_j[s,t] = [s and t disjoint] * prod over {a,b} in P_j of (2 if a,b are in neither s nor t else 1),
#    the number of ways to complete column j: each vertex not covered by a horizontal edge is either
#    left unmatched or, if its rung partner is also uncovered, matched to it.  T_j is a tensor product
#    of one 4x4 factor per rung pair and one 2x2 factor [[1,1],[1,0]] per unpaired row.
#    apply_column(v, pairs, singles) returns T_j^T v (T_j is symmetric).
# ----------------------------------------------------------------------------------------------

def _ix(m, assign):
    idx = [slice(None)] * m
    for ax, val in assign.items():
        idx[ax] = val
    return tuple(idx)


def apply_column(v, pairs, singles):
    m = v.ndim
    for (a, b) in pairs:
        v00 = v[_ix(m, {a: 0, b: 0})]
        v01 = v[_ix(m, {a: 0, b: 1})]
        v10 = v[_ix(m, {a: 1, b: 0})]
        v11 = v[_ix(m, {a: 1, b: 1})]
        w = np.empty_like(v)
        # out(t_a,t_b) = sum over in(s_a,s_b) with s_a t_a = s_b t_b = 0, weight 2 if all four bits are 0
        w[_ix(m, {a: 0, b: 0})] = 2 * v00 + v01 + v10 + v11
        w[_ix(m, {a: 0, b: 1})] = v00 + v10
        w[_ix(m, {a: 1, b: 0})] = v00 + v01
        w[_ix(m, {a: 1, b: 1})] = v00
        v = w
    for a in singles:
        v0 = v[_ix(m, {a: 0})]
        v1 = v[_ix(m, {a: 1})]
        w = np.empty_like(v)
        w[_ix(m, {a: 0})] = v0 + v1
        w[_ix(m, {a: 1})] = v0
        v = w
    return v


def column_types(m, periodic):
    """Rung pairs (0-based rows) of an odd column and of an even column, and the unpaired rows."""
    if periodic:
        assert m % 2 == 0 and m >= 4
        odd = ([(i, i + 1) for i in range(0, m, 2)], [])
        even = ([(i, (i + 1) % m) for i in range(1, m, 2)], [])
    else:
        assert m % 2 == 0 and m >= 2
        odd = ([(i, i + 1) for i in range(0, m, 2)], [])
        even = ([(i, i + 1) for i in range(1, m - 1, 2)], [0, m - 1])
    return odd, even


def apply_Q(v, types):
    """Q v with Q = (T_odd T_even)^T, which has the same spectral radius as T_odd T_even."""
    (po, so), (pe, se) = types
    return apply_column(apply_column(v, po, so), pe, se)


# ----------------------------------------------------------------------------------------------
# 2. Self-checks of the encodings against brute force on small graphs (sanity, not part of the proof).
# ----------------------------------------------------------------------------------------------

def count_matchings(nv, edges):
    adj = [[] for _ in range(nv)]
    for (x, y) in edges:
        adj[x].append(y)
        adj[y].append(x)

    @lru_cache(maxsize=None)
    def rec(mask):  # mask = vertices still available
        if mask == 0:
            return 1
        v = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << v)
        total = rec(rest)
        for u in adj[v]:
            if rest >> u & 1:
                total += rec(rest & ~(1 << u))
        return total

    return rec((1 << nv) - 1)


def brick_edges(m, n, periodic):
    vid = lambda i, j: (i - 1) * n + (j - 1)
    edges = []
    for i in range(1, m + 1):
        for j in range(1, n):
            edges.append((vid(i, j), vid(i, j + 1)))
    for i in range(1, m + 1):
        if i == m and not periodic:
            continue
        i2 = i + 1 if i < m else 1
        for j in range(1, n + 1):
            if (i + j) % 2 == 0:
                edges.append((vid(i, j), vid(i2, j)))
    return m * n, edges


def column_count(m, n, periodic):
    types = column_types(m, periodic)
    v = np.zeros((2,) * m, dtype=object)
    v[(0,) * m] = 1
    for j in range(1, n + 1):
        pairs, singles = types[0] if j % 2 == 1 else types[1]
        v = apply_column(v, pairs, singles)
    return int(v[(0,) * m])


def path_matchings_without(n, removed):
    """Matchings of the path 1-2-...-n with the vertices in `removed` deleted."""
    total, run = 1, 0
    fib = [1, 1]
    while len(fib) <= n + 1:
        fib.append(fib[-1] + fib[-2])
    for j in range(1, n + 2):
        if j == n + 1 or j in removed:
            total *= fib[run]  # a path on r vertices has F(r+1) matchings: 1,1,2,3,5,...
            run = 0
        else:
            run += 1
    return total


def row_matrices(n):
    oddc = [j for j in range(1, n + 1) if j % 2 == 1]
    evenc = [j for j in range(1, n + 1) if j % 2 == 0]
    subsets = lambda cols: [frozenset(c for c, bit in zip(cols, bits) if bit) for bits in product((0, 1), repeat=len(cols))]
    A, B = subsets(oddc), subsets(evenc)
    F = [[path_matchings_without(n, a | b) for b in B] for a in A]
    u = [path_matchings_without(n, a) for a in A]
    return F, u


def matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]


def self_checks():
    known = {(1, 2): 2, (2, 3): 18, (2, 5): 148, (4, 4): 2679}
    for (m, n), val in known.items():
        assert count_matchings(*brick_edges(m, n, False)) == val, (m, n)
    for m in (2, 4, 6):
        for n in range(1, 7):
            brute = count_matchings(*brick_edges(m, n, False))
            assert column_count(m, n, False) == brute, ("column transfer", m, n)
            F, u = row_matrices(n)
            A = matmul(F, [list(r) for r in zip(*F)])
            vec = [[x] for x in u]
            for _ in range((m - 2) // 2):
                vec = matmul(A, vec)
            assert sum(u[i] * vec[i][0] for i in range(len(u))) == brute, ("row transfer", m, n)
    for M in (4, 6):
        for n in range(1, 6):
            brute = count_matchings(*brick_edges(M, n, True))
            assert column_count(M, n, True) == brute, ("cylinder column transfer", M, n)
            F, u = row_matrices(n)
            A = matmul(F, [list(r) for r in zip(*F)])
            P = A
            for _ in range(M // 2 - 1):
                P = matmul(P, A)
            assert sum(P[i][i] for i in range(len(P))) == brute, ("cylinder trace", M, n)
    # the tensor-product application agrees with the definition of T_j, entry by entry
    for m, periodic in ((4, False), (6, False), (4, True), (6, True)):
        for (pairs, singles) in column_types(m, periodic):
            for s in range(1 << m):
                e = np.zeros((2,) * m, dtype=object)
                e[tuple((s >> (m - 1 - k)) & 1 for k in range(m))] = 1
                col = apply_column(e, pairs, singles)
                for t in range(1 << m):
                    tb = tuple((t >> (m - 1 - k)) & 1 for k in range(m))
                    sb = tuple((s >> (m - 1 - k)) & 1 for k in range(m))
                    if any(x and y for x, y in zip(sb, tb)):
                        want = 0
                    else:
                        free = [not (sb[k] or tb[k]) for k in range(m)]
                        want = 2 ** sum(1 for (a, b) in pairs if free[a] and free[b])
                    assert col[tb] == want, ("T entry", m, periodic, s, t)
    log("self-checks passed")


# ----------------------------------------------------------------------------------------------
# 3. Certified enclosure of a Perron root by Collatz-Wielandt, exact integers.
# ----------------------------------------------------------------------------------------------

def perron_enclosure(m, periodic, float_iters=60, exact_iters=8):
    types = column_types(m, periodic)
    v = np.ones((2,) * m)
    for _ in range(float_iters):
        v = apply_Q(v, types)
        v = v / v.max()
    assert np.all(v > 0)
    # a positive integer test vector close to the Perron vector
    x = np.array([max(1, int(round(t * 2.0 ** 60))) for t in v.ravel()], dtype=object).reshape(v.shape)
    for _ in range(exact_iters):  # exact power steps: keep x > 0 and move it closer to the Perron vector
        x = apply_Q(x, types)
    y = apply_Q(x, types)
    xs, ys = x.ravel(), y.ravel()
    assert all(int(t) > 0 for t in xs)
    ratios = [Fraction(int(b), int(a)) for a, b in zip(xs, ys)]
    lo, hi = min(ratios), max(ratios)
    log("m=%d %s: rho in [%.17g, %.17g], relative width %.3g" % (
        m, "periodic" if periodic else "free", float(lo), float(hi), float((hi - lo) / lo)))
    return lo, hi


# ----------------------------------------------------------------------------------------------
# 4. Rigorous natural logarithm of a rational number >= 1 (outward rounded).
#    ln q = k ln 2 + 2 atanh(z),  z = (y-1)/(y+1),  y = q / 2^k in [1,2),  ln 2 = 2 atanh(1/3).
#    atanh(z) = sum_{j>=0} z^(2j+1)/(2j+1); for 0 <= z <= 1/3 the partial sum S_N satisfies
#    S_N <= atanh(z) <= S_N + z^(2N+1) / ((2N+1)(1 - z^2)).
# ----------------------------------------------------------------------------------------------

N_TERMS = 45
PREC_BITS = 256


def atanh_bounds(z):
    assert 0 <= z <= Fraction(1, 3)
    s, term, z2 = Fraction(0), z, z * z
    for j in range(N_TERMS):
        s += term / (2 * j + 1)
        term *= z2
    rem = term / ((2 * N_TERMS + 1) * (1 - z2))  # term = z^(2N+1) here
    return s, s + rem


def _round_down(q):
    return Fraction((q.numerator << PREC_BITS) // q.denominator, 1 << PREC_BITS)


def _round_up(q):
    return Fraction(-((-q.numerator << PREC_BITS) // q.denominator), 1 << PREC_BITS)


LN2_LO, LN2_HI = (2 * t for t in atanh_bounds(Fraction(1, 3)))


def ln_bounds(q):
    """(lo, hi) with lo <= ln q <= hi, for rational q >= 1."""
    assert q >= 1
    k = q.numerator.bit_length() - q.denominator.bit_length()
    while Fraction(2) ** k > q:
        k -= 1
    while Fraction(2) ** (k + 1) <= q:
        k += 1
    y = q / Fraction(2) ** k  # 1 <= y < 2
    ylo, yhi = _round_down(y), _round_up(y)  # ln is increasing
    zlo, zhi = (ylo - 1) / (ylo + 1), (yhi - 1) / (yhi + 1)
    assert 0 <= zlo <= zhi <= Fraction(1, 3)  # yhi <= 2 because y < 2 and 2 is a multiple of 2^-PREC_BITS
    a_lo, _ = atanh_bounds(zlo)
    _, a_hi = atanh_bounds(zhi)
    return k * LN2_LO + 2 * a_lo, k * LN2_HI + 2 * a_hi


# sizes: Theorem A with m = M_LOW, p = 1; Theorem B with M = M_CYL
M_LOW = 18
M_CYL = 18
DIGITS = 20


def main():
    self_checks()
    # Theorem A, p = 1:  h >= (ln mu_{m+2} - ln mu_m) / 2 = (ln rho_free(m+2) - ln rho_free(m)) / 4
    rho_a_lo, _ = perron_enclosure(M_LOW + 2, False)
    _, rho_b_hi = perron_enclosure(M_LOW, False)
    # Theorem B:          h <= ln(nu_M) / M = ln rho_cyl(M) / (2M)
    _, rho_c_hi = perron_enclosure(M_CYL, True)
    la_lo, _ = ln_bounds(rho_a_lo)
    _, lb_hi = ln_bounds(rho_b_hi)
    _, lc_hi = ln_bounds(rho_c_hi)
    h_lo = (la_lo - lb_hi) / 4
    h_hi = lc_hi / (2 * M_CYL)
    assert h_lo < h_hi
    D = 10 ** DIGITS
    lo = Fraction((h_lo.numerator * D) // h_lo.denominator, D)          # rounded down
    hi = Fraction(-((-h_hi.numerator * D) // h_hi.denominator), D)      # rounded up
    assert lo <= h_lo and h_hi <= hi
    fmt = lambda q: "%d.%0*d" % (q.numerator * D // q.denominator // D, DIGITS, q.numerator * D // q.denominator % D)
    assert Fraction(fmt(lo)) == lo and Fraction(fmt(hi)) == hi
    log("h_hc in [%s, %s] (width %.3g)" % (fmt(lo), fmt(hi), float(hi - lo)))
    print(json.dumps({"interval": [fmt(lo), fmt(hi)]}))


if __name__ == "__main__":
    main()
