#!/usr/bin/env python3
"""Exhaustive small translated intervals. Diagnostics for the arithmetic in Section 2."""
from itertools import product, combinations
from math import prod


def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]))


def check(rows, moduli, k, length):
    t = len(rows)
    assert t == len(moduli)+1 and all(len(row) == t for row in rows)
    first, *rest = rows
    assert max(map(abs, first)) <= length
    for p, r in zip(moduli, rest):
        assert max(map(abs, r)) < k
        assert all((u + v) % p == 0 for u, v in zip(first, r))
    z = det(rows)
    assert z % prod(moduli) == 0
    assert z*z <= length**2 * k**(2*(t-1)) * t**t
    assert z*z <= prod(sum(x*x for x in r) for r in rows)
    return z


def main():
    intervals = pairs = minors = nonzero = 0
    ps = [3, 5, 7]
    h = prod(ps)
    k = 2
    for a in product(*(range(p) for p in ps)):
        # Cyclic intervals, including endpoints wrapping around zero.
        col = {n: [(b-n) % p for b, p in zip(a, ps)] for n in range(h)}
        col = {n: v for n, v in col.items() if min(v) >= 1 and max(v) <= k}
        assert len(col) == k**len(ps)
        intervals += 1
        for n, m in combinations(col, 2):
            if m-n <= k:
                continue
            dif = [u-v for u, v in zip(col[n], col[m])]
            D = max(map(abs, dif))
            for z in range(-D, D+1):
                q = prod(p for p, d in zip(ps, dif) if d == z)
                assert (n-m+z) % q == 0 and 0 < abs(n-m+z) <= h+k
            assert h <= (h+k)**(2*D+1)
            pairs += 1
        n0 = min(col)
        others = [n for n in col if n != n0]
        for ns in combinations(others, 4):
            rows = [[n-n0 for n in ns]]
            rows += [[col[n][j]-col[n0][j] for n in ns] for j in range(len(ps))]
            nonzero += int(check(rows, ps, k, h) != 0)
            minors += 1
    assert intervals == 105 and minors == 3675 and pairs > 0 and nonzero > 0
    rows = [[2, 3], [1, 0]]
    assert check(rows, [3], 2, 3) == -3
    assert det([[2, 3], [1, 1]]) % 3
    try:
        check([[2, 3], [1, 1]], [3], 2, 3)
    except AssertionError:
        pass
    else:
        raise AssertionError("altered row accepted")
    print(f"{intervals} choices, {pairs} separated pairs, {minors} minors "
          f"({nonzero} nonzero), altered row rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
