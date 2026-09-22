"""Reproducible exact certificate for the finite ingredients shown for Erdős 1062.

Every value below is computed with integers and Fractions only. Where the
manuscript's statements are finite, they are checked directly:

* Theorem 2.2 on every grid S(x) = {2^a 3^b <= x} with x <= 324: the largest
  fork-free subset is found by exhaustive search and compared with R(x); the
  displayed configuration (the rectangle construction from the proof) is checked
  to be fork-free of size R(x); and every maximum configuration is enumerated.
* Lemma 3.1 on every union S(t) u 5*S(t/5) with t <= 324: the exhaustive maximum
  equals R(t) + R(t/5) - 1_B(t), and for t in B every maximum configuration of
  S(t) contains 2*3^b and 4*3^b while every maximum configuration of S(t/5)
  contains 2*3^b, so the three cannot coexist.
* Theorem 1.1 for every n <= 324: f(n) <= U(n) because U(n) is the sum of the
  exhaustive maxima over the classes m*2^a*3^b, (m, 6) = 1, the pair (m, 5m)
  taken together when n/m lies in B; and f(n) >= U(n) because the Section 4
  construction (parity-restricted grid sets driven by the cutoff recursion) is
  rebuilt here and checked to be a fork-free subset of (n/8, n] of size U(n).
  For n <= 40 a plain branch-and-bound over all fork-free subsets of {1..n}
  recomputes f(n) with no formula input at all.
* Theorem 1.2: c is enclosed twice, by exact integration over E and B with a
  tail bound, formula (4), and by exact summation of the two coefficient series
  with tail bounds, formula (5). The enclosures must overlap and are compared
  with the 66 digits printed in the manuscript.
* The values f(10^6), f(10^12), f(10^24) quoted in the manuscript are recomputed
  from the formula by summing the jumps of R.

It does not verify Theorem 1.3 (irrationality), the general proofs, or the Lean
development. If Erdos1062PartII.lean sits next to this script, its size and
SHA-256 are compared with the figures recorded in Section 8.4 of the manuscript.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path
import hashlib
import json
import sys
import time

MAX_N = 324
BRUTE_LIMIT = 40
MANUSCRIPT_C = "0.672965651199489347471227919852209644752814733132999025108932699233"
MANUSCRIPT_BIG = {"10^6": 672964, "10^12": 672965651200, "10^24": 672965651199489347471228}
MANUSCRIPT_LEAN = {"bytes": 4965602, "sha256Prefix": "2ebc87b0"}
sys.setrecursionlimit(20000)


# --- elementary exact helpers -------------------------------------------------
def floor_log(base, x):
    """Largest e >= 0 with base**e <= x, for x >= 1."""
    e, p = 0, 1
    while p * base <= x:
        p *= base
        e += 1
    return e


def in_E(x):
    x = F(x)
    if x < 1:
        return 0
    return int(2 * 4 ** floor_log(4, x) <= x and 2 * 3 ** floor_log(3, x) <= x)


def in_B(x):
    """1 if x lies in some [10*3^b, 12*3^b) and in some [4^j, (5/4)*4^j)."""
    x = F(x)
    if x < 10:
        return 0
    b = floor_log(3, x / 10)
    j = floor_log(4, x)
    return int(x < 12 * 3 ** b and 4 * x < 5 * 4 ** j)


def R(x):
    """Theorem 2.2, both expressions, which must agree."""
    x = F(x)
    if x < 1:
        return 0
    a, b = floor_log(2, x), floor_log(3, x)
    delta = int(x >= 2 * 3 ** b)
    r1 = a // 2 + b + 1 + (a % 2) * delta
    r2 = 1 + floor_log(4, x) + b + in_E(x)
    assert r1 == r2, (x, r1, r2)
    return r1


def pow23(limit):
    out = []
    a = 0
    while 2 ** a <= limit:
        b = 0
        while 2 ** a * 3 ** b <= limit:
            out.append(2 ** a * 3 ** b)
            b += 1
        a += 1
    return sorted(out)


POW23 = pow23(10 ** 7)


def grid(x):
    """Lattice points (a, b, 2^a 3^b) of S(x), sorted by value."""
    x = F(x)
    pts = []
    a = 0
    while 2 ** a <= x:
        b = 0
        while 2 ** a * 3 ** b <= x:
            pts.append((a, b, 2 ** a * 3 ** b))
            b += 1
        a += 1
    return sorted(pts, key=lambda p: p[2])


def breakpoint(x):
    """Largest element of <2,3> not exceeding x, or None."""
    x = F(x)
    if x < 1:
        return None
    best = None
    for s in POW23:
        if s <= x:
            best = s
        else:
            break
    return best


def is_fork_free(values):
    vals = sorted(set(values))
    for a in vals:
        if sum(1 for b in vals if b != a and b % a == 0) > 1:
            return False
    return True


# --- exhaustive fork-free search on a small divisibility poset ---------------
def fork_free_search(items, divides, chain_of, block_of=None, caps=None,
                     mode="max", target=None, force_in=(), force_out=()):
    """items are ordered so that every item's proper divisors come after it.

    divides(i, j) says item i properly divides item j.  Each chain (a set of
    pairwise comparable items) can hold at most two members of a fork-free set,
    which is the pruning bound, tightened per block by an optional cap.
    mode="max" returns (size, set); mode="all" returns every set of size target.
    """
    n = len(items)
    block_of = block_of or [0] * n
    divs = [[j for j in range(n) if j != i and divides(j, i)] for i in range(n)]
    for i in range(n):
        for j in divs[i]:
            assert j > i, "order must put multiples before divisors"
    chains = sorted(set(chain_of))
    blocks = sorted(set(block_of))
    chain_block = {}
    for i in range(n):
        chain_block[chain_of[i]] = block_of[i]
    alive = {c: sum(1 for i in range(n) if chain_of[i] == c) for c in chains}
    chosen_chain = {c: 0 for c in chains}
    chosen_block = {b: 0 for b in blocks}
    count = [0] * n
    chosen = []
    results = []
    best = [-1, None]
    force_in, force_out = set(force_in), set(force_out)

    def bound():
        total = len(chosen)
        for b in blocks:
            s = sum(min(max(0, 2 - chosen_chain[c]), alive[c]) for c in chains if chain_block[c] == b)
            if caps and caps.get(b) is not None:
                s = min(s, caps[b] - chosen_block[b])
            total += s
        return total

    def rec(i):
        if i == n:
            if mode == "max":
                if len(chosen) > best[0]:
                    best[0], best[1] = len(chosen), list(chosen)
            elif len(chosen) == target:
                results.append(list(chosen))
            return
        bd = bound()
        if mode == "max" and bd <= best[0]:
            return
        if mode == "all" and bd < target:
            return
        c, b = chain_of[i], block_of[i]
        was_alive = count[i] <= 1
        if was_alive:
            alive[c] -= 1
        if was_alive and i not in force_out:
            chosen.append(i)
            chosen_chain[c] += 1
            chosen_block[b] += 1
            killed = []
            for j in divs[i]:
                count[j] += 1
                if count[j] == 2:
                    alive[chain_of[j]] -= 1
                    killed.append(j)
            rec(i + 1)
            for j in divs[i]:
                count[j] -= 1
            for j in killed:
                alive[chain_of[j]] += 1
            chosen.pop()
            chosen_chain[c] -= 1
            chosen_block[b] -= 1
        if i not in force_in:
            rec(i + 1)
        if was_alive:
            alive[c] += 1

    rec(0)
    return (best[0], best[1]) if mode == "max" else results


def grid_search(points, mode="max", target=None):
    """points as returned by grid(); indices refer to that ascending order."""
    order = list(range(len(points) - 1, -1, -1))          # descending value
    items = [points[i] for i in order]
    div = lambda i, j: items[i][0] <= items[j][0] and items[i][1] <= items[j][1]
    chain = [p[0] for p in items]
    res = fork_free_search(items, div, chain, mode=mode, target=target)
    if mode == "max":
        return res[0], sorted(order[k] for k in res[1])
    return [sorted(order[k] for k in s) for s in res]


# --- Theorem 2.2: the rectangle construction from the proof -------------------
def rectangle_construction(x):
    """The extremal set built in the proof of Theorem 2.2, plus its corners."""
    x = F(x)
    if x < 1:
        return [], []
    a_star = floor_log(2, x)
    beta = lambda a: floor_log(3, x / 2 ** a)
    if a_star == 0:
        return [(0, 0)], [(0, 0)]
    cols = list(range(a_star % 2, a_star + 1, 2))
    pts, corners = set(), []
    for idx, a in enumerate(cols):
        h = (beta(a) - beta(cols[idx + 1])) if idx + 1 < len(cols) else beta(a) + 1
        assert h in (1, 2), (x, a, h)
        corner = (a, beta(a))
        corners.append(corner)
        pts.add(corner)
        if idx == 0 and a == 0:                             # width-one first rectangle
            if h == 2:
                pts.add((0, beta(a) - 1))
        else:                                               # width-two rectangle
            pts.add((a - 1, beta(a)))
            if h == 2:
                pts.add((a, beta(a) - 1))
    return sorted(pts), corners


# --- Section 4: parity-restricted grid sets and the cutoff recursion ---------
def parity(s):
    a = 0
    while s % 2 == 0:
        s //= 2
        a += 1
    return a % 2


def h(p, z):
    z = F(z)
    if p == 0:
        return floor_log(4, z) + floor_log(3, z) + 1 if z >= 1 else 0
    return floor_log(4, z / 2) + floor_log(3, z / 2) + 2 if z >= 2 else 0


def W(p, z):
    """W_p(z) from (7)."""
    z = F(z)
    return sorted([s for s in POW23 if z / 4 < s <= z and parity(s) == p]
                  + [s for s in POW23 if z / 6 < s <= z / 2 and parity(s) == 1 - p])


LEVEL = {}
for _p in (0, 1):
    _J = sorted({1} | {4 ** i for i in range(1, 30)} | {3 ** j for j in range(1, 30)})
    if _p == 1:
        _J = [2 * j for j in _J]
    LEVEL[_p] = {0: (F(0), F(_J[0]))}
    for _i, _z in enumerate(_J):
        _k = h(_p, _z)
        if _k not in LEVEL[_p]:
            LEVEL[_p][_k] = (F(_z), F(_J[_i + 1]) if _i + 1 < len(_J) else None)
assert 1 not in LEVEL[1] and 1 in LEVEL[0]


def level_set(p, k):
    """[lambda_p(k), mu_p(k)) or None when h_p never takes the value k."""
    return LEVEL[p].get(k)


@lru_cache(maxsize=None)
def state(u, eps):
    """(p_eps(u), z_eps(u)) by the recursion (8)-(10) with the priority rule."""
    if u < 1:
        return (0, F(0))
    p5, z5 = state(u / 5, 1)
    p7, z7 = state(u / 7, eps)
    k = R(u) - eps * in_B(5 * u)
    first = floor_log(2, u) % 2
    for p in (first, 1 - first):
        lv = level_set(p, k)
        if lv is None:
            continue
        lam, mu = lv
        gamma = lambda q: 4 if p == q else 6
        zeta = max(F(3, 4) * u, lam, gamma(p5) * z5, gamma(p7) * z7)
        if zeta <= u and (mu is None or zeta < mu):
            return (p, zeta)
    raise RuntimeError(f"the cutoff recursion does not succeed at u={u}, eps={eps}")


def U_direct(n):
    return sum(R(F(n, m)) - in_B(F(n, m)) for m in range(1, n + 1) if gcd(m, 6) == 1)


def construction_set(n):
    """The set A_n of Lemma 4.2, checked fiber by fiber."""
    A = []
    for m in range(1, n + 1):
        if gcd(m, 6) != 1:
            continue
        hh, g = 1, m
        while g % 5 == 0:
            g //= 5
            hh *= 5
        while g % 7 == 0:
            g //= 7
            hh *= 7
        u, eps = F(n, m), int(hh % 5 == 0)
        p, z = state(u, eps)
        assert F(3, 4) * u <= z <= u
        fiber = W(p, z)
        assert is_fork_free(fiber), (n, m)
        assert len(fiber) == h(p, z) == R(u) - eps * in_B(5 * u), (n, m, fiber)
        for s in fiber:
            v = m * s
            assert 8 * v > n and v <= n
            A.append(v)
    assert len(A) == len(set(A))
    return sorted(A)


def brute_force_f(n):
    """f(n) by branch and bound over all fork-free subsets of {1..n}; no formula."""
    items = list(range(n, 0, -1))
    div = lambda i, j: items[j] % items[i] == 0
    odd = lambda v: v // (v & -v)
    size, chosen = fork_free_search(items, div, [odd(v) for v in items])
    values = sorted(items[k] for k in chosen)
    assert is_fork_free(values) and len(values) == size
    return size, values


# --- Theorem 1.2: two exact enclosures of c ------------------------------------
def intersect(A, B, M):
    out = []
    for a1, b1 in A:
        for a2, b2 in B:
            lo, hi = max(a1, a2), min(b1, b2, M)
            if lo < hi:
                out.append((F(lo), F(hi)))
    return sorted(out)


def E_intervals(M):
    I4 = [(2 * 4 ** j, 4 ** (j + 1)) for j in range(0, 400) if 2 * 4 ** j < M]
    I3 = [(2 * 3 ** b, 3 ** (b + 1)) for b in range(0, 500) if 2 * 3 ** b < M]
    return intersect(I4, I3, M)


def B_intervals(M):
    I3 = [(10 * 3 ** b, 12 * 3 ** b) for b in range(0, 500) if 10 * 3 ** b < M]
    I4 = [(F(4 ** j), F(5 * 4 ** j, 4)) for j in range(0, 400) if 4 ** j < M]
    return intersect(I3, I4, M)


def integral(intervals):
    return sum(1 / lo - 1 / hi for lo, hi in intervals)


def phi(t):
    if t < F(16, 15): return 78
    if t < F(10, 9): return 30
    if t < F(4, 3): return -30
    if t < F(3, 2): return 30
    if t < 2: return 0
    if t < F(8, 3): return -60
    return -12


def psi(s):
    if s < F(4, 3): return 30
    if s < F(8, 5): return 35
    if s < F(5, 3): return 29
    if s < 2: return 24
    return -60


def mantissa(x, base):
    return F(x, base ** floor_log(base, x))


def digits(lo, hi, D=200):
    """Decimal digits on which every number of [lo, hi] agrees."""
    a, b = (lo * 10 ** D).__floor__(), (hi * 10 ** D).__floor__()
    sa, sb = str(a).rjust(D + 1, "0"), str(b).rjust(D + 1, "0")
    assert len(sa) == len(sb)
    k = len(sa) - D                                          # digits before the point
    i = 0
    while i < len(sa) and sa[i] == sb[i]:
        i += 1
    s = sa[:i]
    return s[:k] + "." + s[k:] if i > k else s[:k]


# --- the exact formula for large n, by summing the jumps of R ------------------
def N6(y):
    return y - y // 2 - y // 3 + y // 6


def U_jumps(n):
    total, prev = 0, 0
    for s in pow23(n):
        r = R(s)
        dr = r - prev
        prev = r
        assert dr in (0, 1)
        if dr:
            total += N6(n // s)
    for alpha, beta in B_intervals(n + 1):
        assert alpha.denominator == 1 and beta.denominator == 1
        total -= N6(n // int(alpha)) - N6(n // int(beta))
    return total


def main():
    t0 = time.time()

    # -- grids: Theorem 2.2 for every S(x), x <= MAX_N -------------------------
    grids, grid_by_s = [], {}
    for s in pow23(MAX_N):
        pts = grid(s)
        r = R(s)
        gmax, gset = grid_search(pts)
        assert gmax == r, (s, gmax, r)
        maxima = grid_search(pts, mode="all", target=r)
        assert gset in maxima
        cons, corners = rectangle_construction(s)
        idx = {(a, b): i for i, (a, b, _) in enumerate(pts)}
        assert all(c in idx for c in cons), (s, cons)
        cvals = [pts[idx[c]][2] for c in cons]
        assert is_fork_free(cvals) and len(cvals) == r, (s, cvals)
        chosen = sorted(idx[c] for c in cons)
        assert chosen in maxima
        for c in corners:                                   # corners are the maximal chosen elements
            assert not any(o != c and c[0] <= o[0] and c[1] <= o[1] for o in cons)
        x = F(s)
        row = {
            "s": s, "aMax": max(p[0] for p in pts), "bMax": max(p[1] for p in pts),
            "points": [[a, b, v] for a, b, v in pts],
            "R": r, "aStar": floor_log(2, x), "bStar": floor_log(3, x),
            "delta": int(x >= 2 * 3 ** floor_log(3, x)), "inE": in_E(x),
            "chosen": chosen, "corners": sorted(idx[c] for c in corners),
            "maxima": len(maxima),
        }
        grids.append(row)
        grid_by_s[s] = row
    print(f"grids: {len(grids)} values of x, every exhaustive maximum equals R(x)  [{time.time()-t0:.1f}s]")

    def all_maxima_values(s):
        pts = grid(s)
        return [[pts[i][2] for i in m] for m in grid_search(pts, mode="all", target=R(s))]

    # -- pairs: Lemma 3.1 for every S(t) u 5 S(t/5), t <= MAX_N ----------------
    @lru_cache(maxsize=None)
    def pair_result(s1, s2):
        left = grid(s1)
        right = grid(s2) if s2 else []
        items = [("L", a, b, v) for a, b, v in left] + [("R", a, b, 5 * v) for a, b, v in right]
        order = sorted(range(len(items)), key=lambda i: -items[i][3])
        ordered = [items[i] for i in order]
        def div(i, j):
            p, q = ordered[i], ordered[j]
            if p[0] == "R" and q[0] == "L":
                return False
            return p[1] <= q[1] and p[2] <= q[2]
        chain = [(it[0], it[1]) for it in ordered]
        block = [0 if it[0] == "L" else 1 for it in ordered]
        caps = {0: grid_by_s[s1]["R"], 1: grid_by_s[s2]["R"] if s2 else 0}
        size, chosen = fork_free_search(ordered, div, chain, block, caps)
        pick = [items[order[k]] for k in chosen]
        assert is_fork_free([p[3] for p in pick])
        # displayed set: the rectangle construction on the left, then the best compatible right block
        cons, _ = rectangle_construction(s1)
        cons_set = set(cons)
        fin = [k for k in range(len(ordered)) if ordered[k][0] == "L" and (ordered[k][1], ordered[k][2]) in cons_set]
        fout = [k for k in range(len(ordered)) if ordered[k][0] == "L" and (ordered[k][1], ordered[k][2]) not in cons_set]
        size2, chosen2 = fork_free_search(ordered, div, chain, block, caps, force_in=fin, force_out=fout)
        left_full = size2 == size
        if left_full:
            pick = [items[order[k]] for k in chosen2]
        assert is_fork_free([p[3] for p in pick]) and len(pick) == size
        lidx = {(a, b): i for i, (a, b, _) in enumerate(left)}
        ridx = {(a, b): i for i, (a, b, _) in enumerate(right)}
        return {
            "max": size, "leftFull": left_full,
            "left": sorted(lidx[(p[1], p[2])] for p in pick if p[0] == "L"),
            "right": sorted(ridx[(p[1], p[2])] for p in pick if p[0] == "R"),
        }

    bps = sorted({1} | set(pow23(MAX_N)) | {5 * s for s in pow23(MAX_N // 5)})
    pairs = []
    for i, lo in enumerate(bps):
        hi = bps[i + 1] if i + 1 < len(bps) else MAX_N + 1
        assert all(in_B(t) == in_B(lo) for t in range(lo, hi))
        s1, s2 = breakpoint(lo), breakpoint(F(lo, 5))
        rl, rr = R(lo), R(F(lo, 5))
        assert rl == grid_by_s[s1]["R"] and rr == (grid_by_s[s2]["R"] if s2 else 0)
        res = pair_result(s1, s2)
        assert res["max"] == rl + rr - in_B(lo), (lo, res["max"], rl, rr)
        row = {"lo": lo, "hi": hi, "s1": s1, "s2": s2, "inB": in_B(lo), "RL": rl, "RR": rr, **res, "forced": None}
        if in_B(lo):
            b = floor_log(3, F(lo, 10))
            assert 10 * 3 ** b <= lo < 12 * 3 ** b
            two, four = 2 * 3 ** b, 4 * 3 ** b
            assert all(two in m and four in m for m in all_maxima_values(s1))
            assert all(two in m for m in all_maxima_values(s2))
            lidx = {v: i for i, (_, _, v) in enumerate(grid(s1))}
            ridx = {v: i for i, (_, _, v) in enumerate(grid(s2))}
            row["forced"] = {"b": b, "values": [two, four, 5 * two],
                             "left": [lidx[two], lidx[four]], "right": [ridx[two]]}
        pairs.append(row)
    lost = [p for p in pairs if p["inB"]]
    print(f"pairs: {len(pairs)} configurations; the union loses exactly one element on "
          + ", ".join(f"[{p['lo']}, {p['hi']})" for p in lost) + f"  [{time.time()-t0:.1f}s]")

    # -- Theorem 1.1 for n <= MAX_N ---------------------------------------------
    f_rows, f_sets = [], {}
    for n in range(1, MAX_N + 1):
        u = U_direct(n)
        assert u == U_jumps(n), n
        class_sum = sum(R(F(n, m)) for m in range(1, n + 1) if gcd(m, 6) == 1)
        loss = class_sum - u
        # upper bound from exhaustive group maxima
        used, upper = set(), 0
        for m in range(1, n + 1):
            if gcd(m, 6) != 1 or m in used:
                continue
            t = F(n, m)
            if in_B(t):
                assert 5 * m <= n and not in_B(F(n, 5 * m)) and not (m % 5 == 0 and in_B(F(n, m // 5)))
                upper += pair_result(breakpoint(t), breakpoint(t / 5))["max"]
                used.add(5 * m)
            else:
                upper += grid_by_s[breakpoint(t)]["R"]
            used.add(m)
        assert upper == u, (n, upper, u)
        # lower bound from the Section 4 construction
        A = construction_set(n)
        assert is_fork_free(A) and len(A) == u and all(8 * v > n for v in A), n
        f_rows.append([u, class_sum, loss])
        if n <= BRUTE_LIMIT:
            f_sets[str(n)] = A
    print(f"f(n) = U(n) pinned for every n <= {MAX_N}; losses appear at n = "
          f"{[n for n in range(1, MAX_N+1) if f_rows[n-1][2]][:1][0]}..{[n for n in range(1, MAX_N+1) if f_rows[n-1][2]][-1]}  [{time.time()-t0:.1f}s]")
    for n in range(1, BRUTE_LIMIT + 1):
        size, values = brute_force_f(n)
        assert size == f_rows[n - 1][0], (n, size, f_rows[n - 1][0])
    print(f"brute force agrees with U(n) for every n <= {BRUTE_LIMIT}  [{time.time()-t0:.1f}s]")

    # -- Theorem 1.2: the constant, two ways ----------------------------------
    M = 10 ** 120
    IE, IB = integral(E_intervals(M)), integral(B_intervals(M))
    c_int = (F(11, 18) + (IE - IB - F(1, M)) / 3, F(11, 18) + (IE - IB + F(1, M)) / 3)
    K = 300
    S4 = sum(F(phi(mantissa(4 ** k, 3)), 4 ** k) for k in range(K + 1))
    S3 = sum(F(psi(mantissa(3 ** k, 4)), 3 ** k) for k in range(K + 1))
    tail = F(26, 4 ** K) + F(30, 3 ** K)
    c_ser = ((32 + S4 + S3 - tail) / 180, (32 + S4 + S3 + tail) / 180)
    assert max(c_int[0], c_ser[0]) <= min(c_int[1], c_ser[1]), "the two enclosures must overlap"
    d_int, d_ser = digits(*c_int), digits(*c_ser)
    common = digits(max(c_int[0], c_ser[0]), min(c_int[1], c_ser[1]))
    assert d_int.startswith(MANUSCRIPT_C) and d_ser.startswith(MANUSCRIPT_C)
    times180 = digits(180 * max(c_int[0], c_ser[0]), 180 * min(c_int[1], c_ser[1]))
    assert times180.startswith("121.13381")
    bint = [[int(a), int(b)] for a, b in B_intervals(10 ** 8)]
    assert bint[:3] == [[270, 320], [65610, 78732], [16777216, 19131876]]
    print(f"c = {common[:40]}... ({len(d_int)-2} digits by (4), {len(d_ser)-2} digits by (5); the manuscript's 66 digits agree)")

    # -- the manuscript's large values ------------------------------------------
    big = {}
    for label, want in MANUSCRIPT_BIG.items():
        n = 10 ** int(label.split("^")[1])
        got = U_jumps(n)
        assert got == want, (label, got, want)
        big[label] = str(got)
    print("U(10^6), U(10^12), U(10^24) reproduce the manuscript's values")

    # -- the shipped Lean body ------------------------------------------------
    lean_path = Path(__file__).with_name("Erdos1062PartII.lean")
    lean = None
    if lean_path.exists():
        data = lean_path.read_bytes()
        sha = hashlib.sha256(data).hexdigest()
        lean = {"file": lean_path.name, "bytes": len(data), "sha256": sha,
                "matchesManuscript": len(data) == MANUSCRIPT_LEAN["bytes"] and sha.startswith(MANUSCRIPT_LEAN["sha256Prefix"])}
        print(f"Lean body: {len(data):,} bytes, SHA-256 {sha[:16]}...; matches Section 8.4: {lean['matchesManuscript']}")

    out = {
        "kind": "finite fork-free certificate",
        "maxN": MAX_N,
        "bruteForceLimit": BRUTE_LIMIT,
        "grids": grids,
        "pairs": pairs,
        "f": f_rows,
        "fSets": f_sets,
        "c": {"manuscript": MANUSCRIPT_C, "digits": common, "integralDigits": len(d_int) - 2,
              "seriesDigits": len(d_ser) - 2, "times180": times180[:12]},
        "bigValues": big,
        "bIntervals": bint[:3],
        "lean": lean,
        "sourcePages": "Theorem 1.1 and the values f(10^k) p.2; Theorem 2.2 pp.3-4; Lemma 3.1 pp.4-5; Section 4 pp.5-7; (4) and (5) pp.7-8; Section 8 pp.13-15.",
        "interaction": "n selects S(n), the union S(n) u 5 S(n/5), and the point n of the ratio plot.",
    }
    path = Path(__file__).with_name("erdos1062-certificate.json")
    path.write_text(json.dumps(out, indent=1), encoding="utf-8")
    print(f"wrote {path.name}  [{time.time()-t0:.1f}s]")


if __name__ == "__main__":
    main()
