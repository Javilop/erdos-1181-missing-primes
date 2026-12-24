"""Small exact checks for the random sample in Theorem 5. Run with Python 3."""
from itertools import product
from math import prod
from fractions import Fraction


def independence(neighbors, mask):
    """Exact recursion on tiny graphs. Each vertex is its own neighbor."""
    if not mask:
        return 0
    v = mask.bit_length() - 1
    return max(independence(neighbors, mask ^ (1 << v)),
               1 + independence(neighbors, mask & ~neighbors[v]))


def test(k, ps, weights, shifts, starts, h, t):
    # Positive integer weights allow all sample probabilities to be exact.
    assert len(set(ps)) == len(ps) == len(weights) == len(shifts)
    assert all(p > k and w > 0 for p, w in zip(ps, weights))
    assert all(b - a > k for a, b in zip(starts, starts[1:]))
    hit = []
    for n in starts:
        row = [(s - n) % p for p, s in zip(ps, shifts)]
        hit.append([x if 1 <= x <= k else None for x in row])
    W = sum(weights)
    def mass(predicate):
        return sum(w for j, w in enumerate(weights) if predicate(j))
    def close(a, b, j):
        x, y = hit[a][j], hit[b][j]
        return x is not None and y is not None and abs(x - y) <= h
    A = range(len(starts))
    expected_r = sum(mass(lambda j: hit[a][j] is not None)**t for a in A)
    expected_z = sum(mass(lambda j: close(a, b, j))**t for a in A for b in A)
    for a in A:
        for b in A:
            if a == b:
                continue
            for diff in range(-h, h+1):
                factors = [p for j, p in enumerate(ps)
                           if close(a,b,j) and hit[a][j]-hit[b][j] == diff]
                q = starts[a] - starts[b] + diff
                assert q and q % prod(factors) == 0
    total_r = total_z = r2 = probability = samples = bad_diagonal = 0
    for cols in product(range(len(ps)), repeat=t):
        factor = prod(weights[j] for j in cols)
        V = [a for a in A if all(hit[a][j] is not None for j in cols)]
        entries = [tuple(hit[a][j] for j in cols) for a in V]
        adj = [sum(1 << i for i, y in enumerate(entries)
                   if max(abs(u-v) for u, v in zip(x,y)) <= h) for x in entries]
        r, z = len(V), sum(bin(mask).count("1") for mask in adj)
        pack = independence(adj, (1 << r) - 1)
        assert r*r <= pack*z
        bad_diagonal += (r*r > pack*(z-r))
        total_r += factor*r
        total_z += factor*z
        r2 += factor*r*r
        samples += 1
        probability += factor
    assert probability == W**t and total_r == expected_r and total_z == expected_z
    assert total_r**2 <= probability*r2
    return samples, bad_diagonal


def main():
    count = wrong = 0
    for k in (4,5,6):
        ps = [p for p in (5,7,11,13,17,19,23,29,31) if k < p < k*k][:5]
        for offset in range(3):
            starts = [40+offset+i*(k+1) for i in range(9)]
            shifts = [(offset*p**2 + (3+offset)*j + offset) % p for j,p in enumerate(ps)]
            for t in (1,2,3,4):
                tests, failed = test(k, ps, list(range(1,len(ps)+1)), shifts, starts, 1, t)
                count += tests
                wrong += failed
    assert wrong > 0
    print(f"{count} weighted ordered samples checked, {wrong} detect a missing diagonal.")
    for d in range(1,21):
        for j in range(1,21):
            rho = Fraction(j,20)
            c = (33/rho**4)**d*(3*rho**4/32/rho**2)**(2*d)
            assert c == Fraction(297,1024)**d < Fraction(1,2)
    assert 33*Fraction(4,32)**2 > Fraction(1,2)
    print("400 exact coefficient checks. Replacing 3 by 4 fails the uniform half bound at D=1.")


if __name__ == "__main__":
    main()
