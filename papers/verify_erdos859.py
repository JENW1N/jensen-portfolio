"""Reproducible exact certificate for the finite ingredients shown for Erdos 859.

Every density, bound and comparison below is computed with Fraction and integer
arithmetic only. Two independent methods compute d(t) and are required to agree.

This verifies finite instances of Proposition 2.1 and Proposition 2.3. It does
not verify Theorem 1.1, Theorem 3.1, Theorem 4.1 or the Lean development.
"""
from fractions import Fraction as F
from itertools import product as iproduct
from math import gcd, prod
from pathlib import Path
from decimal import Decimal, getcontext
import json

PRIME_SET = (2, 3, 5, 7)
MAX_TARGET = 24
BRUTE_LIMIT = 12          # lcm(1..12) = 27,720; a full period is cheap to scan.

getcontext().prec = 40


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def divisors_upto(m, cap):
    return [d for d in range(1, min(m, cap) + 1) if m % d == 0]


def subset_sums(divs):
    """Bitmask of every sum of a subset of distinct entries of divs."""
    poss = 1
    for d in divs:
        poss |= poss << d
    return poss


def representable(divs, t):
    return (subset_sums(divs) >> t) & 1 == 1


def witness(divs, t):
    """Recover one explicit set of distinct divisors summing to t, or None."""
    reach = [1]
    for d in divs:
        reach.append(reach[-1] | (reach[-1] << d))
    if (reach[-1] >> t) & 1 == 0:
        return None
    out, rem = [], t
    for i in range(len(divs), 0, -1):
        if (reach[i - 1] >> rem) & 1:
            continue                      # reachable without divs[i-1]
        out.append(divs[i - 1])
        rem -= divs[i - 1]
    assert sum(out) == t and len(set(out)) == len(out)
    return sorted(out)


# --- Proposition 2.3: finite prime witnesses give a lower bound on d(t) -------

def subset_law(P):
    """P_P(T) = prod_{p in T} 1/p * prod_{p not in T} (1 - 1/p). Exact.

    Indexed by bitmask: bit k of the index selects P[k]. The visual reads the
    same index as a vertex of the 4-cube, so this ordering is load-bearing.
    """
    rows = []
    for i in range(1 << len(P)):
        T = tuple(p for k, p in enumerate(P) if i >> k & 1)
        w = F(1)
        for p in P:
            w *= F(1, p) if p in T else F(p - 1, p)
        rows.append((T, prod(T) if T else 1, w))
    return rows


def certificate(rows, t):
    total, lit = F(0), []
    for i, (T, nT, w) in enumerate(rows):
        if representable(divisors_upto(nT, t), t):
            total += w
            lit.append(i)
    return total, lit


# --- d(t) by two independent exact routes ------------------------------------

def density_prime_power(t):
    """Exact d(t). Membership in D_t depends on n only through
    min(v_p(n), floor(log_p t)) for primes p <= t, and those are independent."""
    ps = primes_upto(t)
    caps = []
    for p in ps:
        e = 0
        while p ** (e + 1) <= t:
            e += 1
        caps.append(e)
    total = F(0)
    for vec in iproduct(*[range(c + 1) for c in caps]):
        w, m = F(1), 1
        for p, e, cap in zip(ps, vec, caps):
            # P(v_p = e) for e < cap; P(v_p >= cap) at the top.
            w *= F(1, p ** e) if e == cap else F(p - 1, p ** (e + 1))
            m *= p ** e
        if representable(divisors_upto(m, t), t):
            total += w
    return total


def density_period(t):
    """Exact d(t) by Proposition 2.1, scanning one full period."""
    L = 1
    for i in range(1, t + 1):
        L = L * i // gcd(L, i)
    good = sum(1 for a in range(1, L + 1) if representable(divisors_upto(a, t), t))
    return F(good, L)


def dec(q, places=10):
    return str(+(Decimal(q.numerator) / Decimal(q.denominator)).quantize(Decimal(1).scaleb(-places)))


def main():
    rows = subset_law(PRIME_SET)
    assert sum(w for _, _, w in rows) == 1, "P_P is not a probability measure"

    targets = []
    print(f"P = {PRIME_SET};  2^{len(PRIME_SET)} = {len(rows)} divisibility patterns\n")
    print(f"{'t':>3} {'Prop 2.3 bound':>16} {'d(t) exact':>22} {'lit':>6}  checks")
    for t in range(1, MAX_TARGET + 1):
        bound, lit = certificate(rows, t)
        d = density_prime_power(t)

        # Independent confirmation of d(t) over a full period.
        cross = "-"
        if t <= BRUTE_LIMIT:
            assert density_period(t) == d, f"density methods disagree at t={t}"
            cross = "period"

        # Proposition 2.3 must hold.
        assert bound <= d, f"certificate exceeds the true density at t={t}"

        # Lemma 2.2: adding a prime cannot lose a representation, so the
        # witnessing patterns are upward closed in the subset lattice.
        seen = set(lit)
        for i in seen:
            for k in range(len(PRIME_SET)):
                assert i | (1 << k) in seen, f"upward closure fails at t={t}"

        # Most probable witnessing pattern, with an explicit representation.
        best = max(lit, key=lambda i: (rows[i][2], -rows[i][1]))
        T, nT, w = rows[best]
        summands = witness(divisors_upto(nT, t), t)
        assert sum(summands) == t

        print(f"{t:>3} {str(bound):>16} {str(d):>22} {len(lit):>4}/16  ok {cross}")
        targets.append({
            "t": t,
            "lit": lit,
            "bound": [bound.numerator, bound.denominator],
            "boundDecimal": dec(bound),
            "density": [d.numerator, d.denominator],
            "densityDecimal": dec(d),
            "example": {"subset": best, "n": nT, "summands": summands},
        })

    # delta = 1 - (1 + log log 2)/log 2, to 30 digits, by Decimal series.
    ln2 = Decimal(2).ln()
    delta = Decimal(1) - (Decimal(1) + ln2.ln()) / ln2
    lam = Decimal(1) / ln2
    assert Decimal(0) < delta < Decimal(1) and Decimal(1) < lam < Decimal(2)

    data = {
        "kind": "finite divisor-sum density certificate",
        "primeSet": list(PRIME_SET),
        "patternCount": len(rows),
        "maxTarget": MAX_TARGET,
        "bruteForceLimit": BRUTE_LIMIT,
        "delta": str(+delta.quantize(Decimal(1).scaleb(-18))),
        "lambdaStar": str(+lam.quantize(Decimal(1).scaleb(-18))),
        "subsets": [{"primes": list(T), "n": nT,
                     "weight": [w.numerator, w.denominator]} for T, nT, w in rows],
        "targets": targets,
        "sourcePages": "Proposition 2.1 p.3; Proposition 2.3 pp.3-4; delta (1.2) p.1, (5.1) p.24.",
    }
    out = Path(__file__).with_name("erdos859-certificate.json")
    out.write_text(json.dumps(data, indent=1), encoding="utf-8")

    print(f"\ndelta      = {data['delta']}")
    print(f"lambda*    = {data['lambdaStar']}")
    print(f"\nAll {MAX_TARGET} certificates satisfy Proposition 2.3.")
    print(f"d(t) agreed between both exact methods for t <= {BRUTE_LIMIT}.")
    print(f"wrote {out.name}")


if __name__ == "__main__":
    main()
