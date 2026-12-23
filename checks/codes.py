#!/usr/bin/env python3
"""Finite checks for the Hamming argument in the article.

Run with python3 codes.py. Only the character checks use floating point.
"""

from cmath import exp
from itertools import product
from math import isqrt, pi, prod


def check(condition, details):
    if not condition:
        raise AssertionError(details)


def character_error(k, n, words, weights):
    """Check that the unnormalized Fourier transform diagonalizes adjacency."""
    omega = exp(2j * pi / k)
    g = [(i + 2) ** 2 % 5 for i in range(len(words))]
    ag = []
    for x in words:
        terms = []
        for y, gy in zip(words, g):
            diff = [i for i in range(n) if x[i] != y[i]]
            if len(diff) == 1:
                terms.append(weights[diff[0]] * gy)
        ag.append(sum(terms))
    worst = 0.0
    for x in words:
        row = [omega ** (sum(a * b for a, b in zip(x, y)) % k) for y in words]
        fg = sum(a * b for a, b in zip(row, g))
        fag = sum(a * b for a, b in zip(row, ag))
        zeros = sum(w for w, a in zip(weights, x) if not a)
        worst = max(worst, abs(fag - (k * zeros - sum(weights)) * fg))
    check(worst < 1e-10, ("character error", k, n, worst))
    return worst


def exhaustive(k, n, words, agreements, adjacent):
    """Test every nonempty code with each eligible sphere and ball indicator."""
    tests = []
    for r in range(n + 1):
        for kind in ("sphere", "ball"):
            # At radius zero the two named tests deliberately coincide.
            support = [i for i, x in enumerate(words)
                       if (n - x.count(0) == r if kind == "sphere"
                           else n - x.count(0) <= r)]
            lam = min(sum(adjacent[i][j] for j in support) for i in support)
            tests.append((r, kind, lam, len(support)))

    total = 0
    comparisons = 0
    for mask in range(1, 1 << len(words)):
        indices = [i for i in range(len(words)) if (mask >> i) & 1]
        d = max((agreements[i][j] for i in indices for j in indices if i < j),
                default=0)
        threshold = k * d - n
        for r, kind, lam, size in tests:
            if lam <= threshold:
                continue
            lhs = len(indices) * (lam - threshold)
            rhs = (n * (k - 1) - threshold) * size
            check(lhs <= rhs, ("code", k, n, mask, r, kind, lhs, rhs))
            comparisons += 1
        total += 1
    return total, comparisons


def check_bands():
    """Clear the radicals, then check the stronger componentwise inequalities."""
    count = 0
    for k in range(2, 31):
        for n in range(3, 47):
            for r in range(2, n):
                for length in sorted({1, isqrt(r)}):
                    u = r - length
                    v = (k - 1) * (n - r)
                    # Multiply by sqrt(u*v) / t**(j-u) inside the band.
                    def profile(j):
                        i = j - u
                        return (i+1) * (length+1-i) if 0 <= i <= length else 0
                    for j in range(n + 1):
                        centre = profile(j)
                        up = u * (k - 1) * (n - j) * profile(j + 1)
                        down = j * v * profile(j - 1)
                        check((up + down)*(length+1) >= 2*length*u*v*centre,
                              ("cross", k, n, r, length, j))
                        check((j-u)*(k-2)*centre >= 0, ("diagonal", k, n, r, j))
                        count += 1
    return count


def check_hits():
    # Permit the composite alphabet k=4. Some starts are outside the target
    # logarithmic blocks, which are not needed for this finite check.
    pairs = 0
    for k in (3, 4, 5, 6):
        primes = (7, 11, 13, 17)
        words = {x: tuple((-x) % p for p in primes) for x in range(3000)}
        hit = {x: w for x, w in words.items() if all(1 <= i <= k for i in w)}
        for x, w in hit.items():
            direct = prod(x+i for i in range(1, k+1))
            check(direct % prod(primes) == 0, ("hit", k, x, w))
            for y, z in hit.items():
                if x <= y:
                    continue
                divisor = prod(p for p, i, j in zip(primes, w, z) if i == j)
                check((x-y) % divisor == 0 and w != z, ("divisibility", x, y))
                pairs += 1
        check(len(hit) == sum(prod(x+i for i in range(1, k+1)) % prod(primes) == 0
                              for x in range(3000)), ("exhaustion", k))
    return pairs


def main():
    expected = {(2, 4): (65535, 132890), (3, 2): (511, 1632),
                (4, 2): (65535, 197229)}
    codes = comparisons = 0
    for k, n in (*expected, (6, 2)):
        words = list(product(range(k), repeat=n))
        agreements = [[sum(a == b for a, b in zip(x, y)) for y in words]
                      for x in words]
        adjacent = [[value == n - 1 for value in row] for row in agreements]
        error = max(character_error(k, n, words, w)
                    for w in ([1] * n, list(range(1, n + 1))))
        print(f"k={k}, N={n}, maximum character error={error:.6g}")
        if (k, n) in expected:
            counts = exhaustive(k, n, words, agreements, adjacent)
            check(counts == expected[k, n], ("counts", k, n, counts))
            print(f"  nonempty codes={counts[0]}, comparisons={counts[1]}")
            codes += counts[0]
            comparisons += counts[1]
    layers = check_bands()
    pairs = check_hits()
    print(f"Tested {layers} radial rows and {pairs} pairs of prime hits")
    totals = (codes, comparisons, layers, pairs)
    check(totals == (131581, 331751, 1810760, 33387), ("totals", totals))
    print(f"PASS: {codes} nonempty codes, {comparisons} exact comparisons, "
          f"{layers} radial checks")


if __name__ == "__main__":
    main()
