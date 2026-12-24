#!/usr/bin/env python3
"""Check axiom sets and altered public signatures after building the Lean package."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = set('''Packing.sample_moment
Packing.sample_coefficient
Packing.sample_count
Packing.prod_dvd_det_of_row_add_mul
Packing.prod_dvd_det_of_row_add
Packing.prod_dvd_det_of_row_sub
Packing.hamming_packing
Packing.weightedAdjacency_ge
Packing.weighted_adjacency_packing
Packing.weighted_hamming_packing
Packing.adjacency_radial
Packing.band_nonneg
Packing.outerCount_pos
Packing.adjacency_band
Packing.band_nonzero
Packing.radial_packing
Packing.primes_dvd
Packing.agreement_product_dvd
Packing.agreement_cap
Packing.prime_hits_bound
Packing.prime_hits_packing
Packing.prime_hits_packing_no_prefix
Packing.volume
Packing.finite_sieve
Packing.weighted_radial
Packing.log_agree
Packing.weighted_sieve
Packing.weighted_prime_hits'''.split())
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")


def run(path):
    return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)


result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(not set(s.split(", ")) <= standard for n, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ('sample_count', 'H ≤ 2 * K', 'H ≤ 1 * K'),
    ('sample_count', 'H ≤ K * N', 'H ≤ K * N + 1'),
    ('det_step', '∣ M.det', '∣ M.det + 1'),
    ('det_step', 'M (some i) j + M none j', 'M (some i) j + 2 * M none j'),
    ('finite_sieve', 't + D + 1', 't + D + 2'),
    ('finite_sieve', '≤ (k : ℝ)^t', '< (k : ℝ)^t'),
    ('finite_sieve', 'D < N', 'D ≤ N'),
    ('finite_sieve', '1 ≤ j ∧ j ≤ k', '1 ≤ j ∧ j ≤ k + 1'),
    ('weighted_sieve', 'f x i = f y i', 'f x i ≠ f y i'),
    ('weighted_sieve', 'm ≤ primeWeight', 'm ≥ primeWeight'),
    ('weighted_sieve', '(S.card : ℝ) ≤ k', '(S.card : ℝ) ≥ k'),
    ('weighted_prime_hits', 'p i ∣ x + j', 'p i ∣ x + 2*j'),
    ('weighted_prime_hits', 'Real.log X ≤ D', 'D ≤ Real.log X'),
    ('weighted_prime_hits', '0 < m', '0 ≤ m'),
]:
    start = source.index(f"theorem {label} ")
    end = source.index("\n\n", start)
    declaration = source[start:end]
    if declaration.count(old) != 1:
        raise SystemExit(f"ambiguous mutation for {label} {old} -> {new}")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        changed = source[:start] + declaration.replace(old, new) + source[end:]
        path.write_text(changed, encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label} {old} -> {new}")
