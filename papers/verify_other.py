"""Reproduce the exact finite illustrations in the Other mathematics collection.

Run `python3 papers/verify_other.py` from the portfolio checkout. This verifies
examples, not the general theorems or Lean developments. Only Python's standard
library is required. Central binomial coefficients are evaluated independently
by math.comb and their exact adjacent-coefficient recurrence. Bernoulli numbers
are cross-checked by their recurrence and a Stirling-number sum.
"""
import json
from fractions import Fraction
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path
from verify_a105720 import is_prime_trial, prime_stats


def factorization(n):
    factors = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            factors.append([p, e])
        p += 1
    if n > 1:
        factors.append([n, 1])
    return factors


def eligible(p):
    return factorization(p) == [[p, 1]] and p % 7 in (3, 5, 6)


def carmichael(factors):
    return lcm(*(2 ** (e - 2) if p == 2 and e >= 3
                 else (p - 1) * p ** (e - 1) for p, e in factors))


def cubic_terms(end):
    coefficient = 1
    terms = []
    for k in range(end + 1):
        if k:
            numerator = coefficient * 2 * (2 * k - 1)
            assert numerator % k == 0
            coefficient = numerator // k
        assert coefficient == comb(2 * k, k)
        terms.append(coefficient ** 3)
    return terms


def totient(n):
    return prod(p ** (e - 1) * (p - 1) for p, e in factorization(n))


def valuation(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def rational_determinant(matrix):
    """Exact elimination on the original reciprocal-LCM matrix."""
    rows = [row[:] for row in matrix]
    det = Fraction(1)
    for k in range(len(rows)):
        pivot = next(i for i in range(k, len(rows)) if rows[i][k])
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            det = -det
        value = rows[k][k]
        det *= value
        for i in range(k + 1, len(rows)):
            scale = rows[i][k] / value
            for j in range(k + 1, len(rows)):
                rows[i][j] -= scale * rows[k][j]
            rows[i][k] = Fraction(0)
    return det


def wilson_examples():
    rows, phi_product = [], 1
    fixed = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    weights = [valuation(p - 1, 2) for p in fixed]
    reciprocal_weight = sum((Fraction(e, p) for p, e in zip(fixed, weights)), Fraction(0))
    assert sum(weights) == 21 and reciprocal_weight > Fraction(5, 3)
    assert sum(600 * e // p for p, e in zip(fixed, weights)) == 1004
    for n in range(1, 161):
        phi_product *= totient(n)
        ratio = Fraction(factorial(n) ** 2, phi_product)
        e2 = valuation(ratio.numerator, 2) - valuation(ratio.denominator, 2)
        primes = [p for p in range(2, n + 1) if factorization(p) == [[p, 1]]]
        # An independent expression from the prime-product formula.
        via_primes = (valuation(factorial(n), 2) + n // 2
                      - sum(valuation(p - 1, 2) * (n // p) for p in primes))
        assert e2 == via_primes
        expected = n <= 34 or n in (36, 38)
        assert (ratio.denominator == 1) == expected
        if n >= 39:
            assert e2 < 0
        if n >= 120:
            assert e2 < 20 - Fraction(n, 6)
        if n <= 12:
            matrix = [[Fraction(1, lcm(i, j)) for j in range(1, n + 1)]
                      for i in range(1, n + 1)]
            assert 1 / rational_determinant(matrix) == ratio
        rows.append(dict(n=n, valuation=e2, denominator=str(ratio.denominator),
                         integral=ratio.denominator == 1))
    return dict(maxN=160, rows=rows, fixedPrimes=list(fixed), weights=weights,
                reciprocalWeight=[reciprocal_weight.numerator, reciprocal_weight.denominator])


def bernoulli_numbers(end):
    """Exact recurrence, using B_1 = -1/2 as in the manuscript."""
    values = [Fraction(1)]
    for n in range(1, end + 1):
        values.append(-sum((comb(n + 1, k) * values[k] for k in range(n)),
                           Fraction(0)) / (n + 1))
    return values


def bernoulli_via_stirling(end):
    """Independent formula B_n = sum (-1)^k k! S(n,k)/(k+1)."""
    stirling, values = [1], [Fraction(1)]
    for n in range(1, end + 1):
        stirling = [0] + [k * (stirling[k] if k < len(stirling) else 0)
                          + stirling[k - 1] for k in range(1, n + 1)]
        values.append(sum((Fraction((-1) ** k * factorial(k) * stirling[k], k + 1)
                           for k in range(1, n + 1)), Fraction(0)))
    return values


def sauras_examples():
    primes = (7, 19, 31, 37, 79)
    # These are precisely the manuscript's first five qualifying primes.
    assert [p for p in range(5, 80)
            if factorization(p) == [[p, 1]]
            and factorization(2 * p - 1) == [[2 * p - 1, 1]]] == list(primes)
    bernoulli = bernoulli_numbers(2 * max(primes))
    assert bernoulli == bernoulli_via_stirling(2 * max(primes))
    assert bernoulli[1] == Fraction(-1, 2) and bernoulli[2] == Fraction(1, 6)
    rows = []
    for p in primes:
        q, value = 2 * p - 1, bernoulli[2 * p]
        numerator = value.numerator
        assert p > 3 and value.denominator == 6 and numerator % 6 == 1
        assert numerator % p == 0
        m = numerator // p
        coefficient = value / (2 * p * q)
        assert m % q == 1 and gcd(abs(m), 12 * q) == 1
        assert coefficient == Fraction(m, 12 * q)
        assert coefficient.denominator == 12 * q
        assert coefficient.denominator // 12 == q
        rows.append(dict(p=p, q=q, bernoulliNumerator=str(numerator),
                         bernoulliDenominator=value.denominator, m=str(m),
                         rawDenominator=12 * p * q,
                         denominator=coefficient.denominator, mModQ=m % q))
    return rows


def prime_sieve(limit):
    flags = [True] * (limit + 1)
    flags[0] = flags[1] = False
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            for multiple in range(p * p, limit + 1, p):
                flags[multiple] = False
    return flags


def euler_rows():
    """Finite rows and reduced-form witnesses; not a class-number theorem."""
    max_n = 24
    primes = [p for p, prime in enumerate(prime_sieve(100)) if prime][:max_n]
    assert len(primes) == max_n
    for p in primes:
        assert factorization(p) == [[p, 1]]
    flags = prime_sieve(max_n * (max_n - 1) + primes[-1])
    complete = {1, 2, 3, 5, 7, 13}
    table_one = {1: [2], 2: [3, 5], 3: [5, 7, 11],
                 5: [11, 13, 17, 23, 31],
                 7: [17, 19, 23, 29, 37, 47, 59],
                 13: [41, 43, 47, 53, 61, 71, 83, 97, 113, 131, 151, 173, 197]}
    table_two = {4: (2, 9), 6: (2, 15), 8: (2, 21), 9: (2, 25),
                 10: (3, 35), 11: (2, 33), 12: (2, 39)}
    rows = []
    for n, p in enumerate(primes, 1):
        entries = []
        first_composite = None
        for k in range(1, n + 1):
            value = k * k - k + p
            factors = factorization(value)
            prime = flags[value]
            assert prime == (factors == [[value, 1]])
            entries.append(dict(k=k, value=value, prime=prime))
            if not prime and first_composite is None:
                divisor = factors[0][0]
                first_composite = dict(k=k, value=value, divisor=divisor,
                                       cofactor=value // divisor)
        count = sum(entry['prime'] for entry in entries)
        assert (count == n) == (n in complete)
        if n in table_one:
            assert [entry['value'] for entry in entries] == table_one[n]
        if n in table_two:
            k, value = table_two[n]
            assert entries[k - 1] == dict(k=k, value=value, prime=False)
        disc_size = 4 * p - 1
        disc_factors = factorization(disc_size)
        squarefree = all(e == 1 for _, e in disc_factors)
        form = None
        if n >= 14:
            assert 41 < p <= (n - 1) ** 2 and count < n
            if squarefree:
                # Exhaustive finite search for the displayed certificate only.
                a, b, c = next((a, b, (b * b + disc_size) // (4 * a))
                               for a in range(2, isqrt(disc_size // 3) + 1)
                               for b in range(1, a + 1, 2)
                               if (b * b + disc_size) % (4 * a) == 0
                               and (b * b + disc_size) // (4 * a) >= a)
                assert gcd(gcd(a, b), c) == 1
            else:
                q = next(q for q, e in disc_factors if e >= 2)
                d = disc_size // (q * q)
                assert q % 2 == 1 and d % 4 == 3
                a = b = q
                c = q * ((d + 1) // 4)
            k = (b + 1) // 2
            assert 2 <= a <= c and 1 <= b <= a and b % 2 == 1
            assert 4 * a * c + 1 == b * b + 4 * p
            assert 3 * a * a <= disc_size and 1 <= k <= n
            assert entries[k - 1]['value'] == a * c and not flags[a * c]
            form = dict(A=a, B=b, C=c, k=k, value=a * c)
        rows.append(dict(n=n, p=p, entries=entries, primeCount=count,
                         firstComposite=first_composite, discriminant=-disc_size,
                         squarefree=squarefree, form=form))
    return dict(maxN=max_n, rows=rows)


def matchstick_examples():
    """Fresh exact evaluations of the prime-prefix certificate, including the disproof."""
    flags = prime_sieve(83423)
    primes = [p for p, prime in enumerate(flags) if prime]
    running_count, running_sum = 0, 0
    for x in range(2, 501):
        if flags[x]:
            running_count += 1
            running_sum += x
        assert prime_stats(x) == (running_count, running_sum)
    rows = []
    for n, first, last, root in [(3, 5, 13, 6), (6, 13, 37, 13),
                                (4072, 38653, 83423, 15735),
                                (111008771, 2274652151, 4711447171, 622112686)]:
        assert is_prime_trial(first) and is_prime_trial(last)
        count_before, sum_before = prime_stats(first - 1)
        count_end, sum_end = prime_stats(last)
        total = sum_end - sum_before
        assert count_before == n - 1 and count_end == 2 * n
        assert count_end - count_before == n + 1 and total == root ** 2
        if n <= 4072:
            assert primes[n - 1] == first and primes[2 * n - 1] == last
            assert sum(primes[:n - 1]) == sum_before
            assert sum(primes[:2 * n]) == sum_end
            assert sum(primes[n - 1:2 * n]) == total
        else:
            assert (sum_before, sum_end) == (123000804558174777, 510024998640309373)
            assert total == 387024194082134596 and n not in (3, 6, 4072)
        rows.append(dict(n=n, first=first, last=last, countBefore=count_before,
                         countEnd=count_end, termCount=n + 1, sumBefore=str(sum_before),
                         sumEnd=str(sum_end), total=str(total), root=str(root),
                         counterexample=n not in (3, 6, 4072)))
        print(f'Checked matchstick prime sum n={n}: {total}={root}²', flush=True)
    return rows


def certificate():
    ordowski = []
    for n in (9, 25, 27, 45, 75, 81, 125, 225, 343):
        factors = factorization(n)
        e = max(e for _, e in factors)
        p = next(p for p, power in factors if power == e)
        base, modulus, obstruction = 1 + p, p ** e, p ** (e - 1)
        left, right = pow(base, n, modulus), pow(base, e, modulus)
        lam = carmichael(factors)
        assert n % 2 == 1 and e > 1 and obstruction > e
        assert (n - e) % lam != 0 and left != right
        assert pow(base, n, n) != pow(base, e, n)
        ordowski.append(dict(n=n, factors=factors, e=e, p=p, base=base,
                             modulus=modulus, obstruction=obstruction,
                             carmichael=lam, left=left, right=right))

    bala = []
    for p in (3, 5, 13, 17, 19, 31, 41, 47):
        assert eligible(p)
        modulus = p ** 3
        terms = cubic_terms(p ** 2)
        residues, partial, total = [], [], 0
        for term in terms:
            residues.append(term % modulus)
            total += term
            partial.append(total % modulus)
        tail = p * (p - 1)
        assert partial[p ** 2] == (8 + p ** 2) % modulus
        assert partial[p ** 2 - 1] == partial[tail] == p ** 2
        assert all(term == 0 for term in residues[tail:p ** 2])
        assert all(value == p ** 2 for value in partial[tail:p ** 2])
        assert sum(terms[:(p - 1) // 2 + 1]) % (p ** 2) == 0
        bala.append(dict(p=p, modulus=modulus, tail=tail,
                         terms=residues, partial=partial))

    products = []
    for n in (15, 195, 39, 65, 3, 5, 13, 1, 21, 9, 25, 105):
        factors = factorization(n)
        primes = [p for p, _ in factors if eligible(p)]
        squarefree = all(e == 1 and eligible(p) for p, e in factors)
        divisor, index = prod(p ** 2 for p in primes), (n - 1) // 2
        total = sum(cubic_terms(index))
        assert n > 0 and n % 2 == 1 and total % divisor == 0
        for p in primes:
            assert total % (p ** 2) == 0
        if squarefree:
            assert divisor == n ** 2 and total % (n ** 2) == 0
        products.append(dict(n=n, factors=factors, primes=primes, index=index,
                             divisor=divisor, remainder=total % divisor,
                             nSquaredRemainder=total % (n ** 2),
                             squarefree=squarefree))
    return dict(ordowski=ordowski, bala=bala, products=products,
                wilson=wilson_examples(), sauras=sauras_examples(), eulerRows=euler_rows(),
                matchstick=matchstick_examples())


if __name__ == '__main__':
    data = certificate()
    papers = Path(__file__).resolve().parent
    encoded = json.dumps(data, separators=(',', ':'))
    (papers / 'other-certificate.json').write_text(encoded + '\n', encoding='utf-8')
    (papers.parent / 'other-math-data.js').write_text(
        '// Generated by papers/verify_other.py; exact finite examples only.\n'
        'window.OtherMathData=' + encoded + ';\n', encoding='utf-8')
    print('Verified 9 Ordowski witnesses, 8 prime examples for Bala 1 and 2, '
          '12 squarefree-product or odd-multiple examples for Bala 4, '
          '160 exact Wilson classifications/valuations (12 also by matrix elimination), '
          '5 Sauras Altuzarra denominators (Bernoulli numbers checked two ways), '
          '24 Euler–Rabinowitsch rows (300 entries, 11 reduced-form certificates), '
          'and four matchstick square sums including the full large prime-prefix certificate.')
