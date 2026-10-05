#!/usr/bin/env python3
"""Dependency-free exact certificate for a counterexample to OEIS A105720.

Run: python3 verify_a105720.py
All calculations use arbitrary-precision integers. No prime tables, network
access, floating-point arithmetic, or probabilistic primality tests are used.
"""

from math import isqrt


def prime_stats(x):
    """Return (number of primes <= x, sum of primes <= x).

    The decreasing quotient table is closed under v -> floor(v/p).
    Before processing a prime p, C[v] and S[v] count and sum the integers
    2..v that have not been removed by smaller primes. Removing composites
    with least prime factor p gives the two updates below. The primes
    themselves are retained by subtracting C[p-1] and S[p-1]. Descending
    updates read entries from the previous sieve stage.
    """
    if x < 2:
        return 0, 0
    r = isqrt(x)
    values = sorted({x // i for i in range(1, r + 1)} | set(range(1, r + 1)),
                    reverse=True)
    counts = {v: v - 1 for v in values}
    sums = {v: v * (v + 1) // 2 - 1 for v in values}
    for p in range(2, r + 1):
        if counts[p] == counts[p - 1]:
            continue
        before_count, before_sum = counts[p - 1], sums[p - 1]
        p2 = p * p
        for v in values:
            if v < p2:
                break
            counts[v] -= counts[v // p] - before_count
            sums[v] -= p * (sums[v // p] - before_sum)
    return counts[x], sums[x]


def is_prime_trial(n):
    """Deterministic primality by exhaustive trial division."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def verify(n, first, last, root):
    assert is_prime_trial(first), ("lower endpoint not prime", first)
    assert is_prime_trial(last), ("upper endpoint not prime", last)
    c0, s0 = prime_stats(first - 1)
    c1, s1 = prime_stats(last)
    assert c0 == n - 1, ("incorrect lower prime index", c0)
    assert c1 == 2 * n, ("incorrect upper prime index", c1)
    assert s1 - s0 == root * root, ("sum is not the claimed square", s1 - s0)
    print(f"n = {n}")
    print(f"p_n = {first}; p_2n = {last}; both endpoints are prime")
    print(f"pi(p_n - 1) = {c0}; pi(p_2n) = {c1}")
    print(f"sum of primes <= p_n - 1 = {s0}")
    print(f"sum of primes <= p_2n = {s1}")
    print(f"sum from p_n through p_2n = {s1 - s0} = {root}^2")
    print("VERIFIED", flush=True)


def main():
    # Cross-check the quotient sieve against trial division at every small bound.
    count, total = 0, 0
    for x in range(2, 501):
        if is_prime_trial(x):
            count += 1
            total += x
        assert prime_stats(x) == (count, total), ("small check failed", x)
    print("Small checks passed.")
    # The published large square is a check on the indexing convention.
    verify(4072, 38653, 83423, 15735)
    print()
    n = 111008771
    assert n not in (3, 6, 4072)
    verify(n, 2274652151, 4711447171, 622112686)
    print("OEIS A105720 square-uniqueness conjecture is false.")


if __name__ == "__main__":
    main()
