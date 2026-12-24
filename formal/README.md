# Finite bounds in Lean

Lean and Mathlib v4.36.0. The namespace is `Packing`. All alphabets use `Fin k`. The argument does not require $k$ to be prime.

| File | Main declarations | Mathematical content |
| --- | --- | --- |
| [RankDiv.lean](RankDiv.lean) | `prod_dvd_det_of_row_add` and its extensions | Divisibility of the bordered determinant in Section 2 |
| [Packing.lean](Packing.lean) | `hamming_packing`, `weighted_adjacency_packing`, `weighted_hamming_packing` | Lemma 1. Character expansion, nonnegative Gram sum, support estimate |
| [Radial.lean](Radial.lean) | `adjacency_radial`, `adjacency_band`, `radial_packing` | Neighbour counts and the quadratic profile of Lemma 2 |
| [Arithmetic.lean](Arithmetic.lean) | `agreement_product_dvd`, `agreement_cap`, `prime_hits_bound` | Partition by the first primes, injectivity, and the bound on coincidences |
| [Sieve.lean](Sieve.lean) | `volume`, `finite_sieve` | Support bound of Lemma 2 and the finite estimate of Section 6 for prime hits |
| [Weighted.lean](Weighted.lean) | `weighted_radial`, `log_agree`, `weighted_sieve`, `weighted_prime_hits` | Prime weights and equation (1) for labelled residues and for hits |
| [Sampling.lean](Sampling.lean) | `sample_moment`, `sample_coefficient`, `sample_count` | Finite second moment in Theorem 5 given the expectation and packing estimates |
| [Audit.lean](Audit.lean) | `Interfaces` and 28 axiom reports | Explicit statements at five entry points |

In `finite_sieve`, $t$ is the paper's $s$, the number of primes set aside. The input bound $X$ is strict. The hypothesis $X\le B^{t+D+1}$ gives the cap of $D$ common remaining coordinates. The two weighted statements use an inclusive bound $X$ and a real $D\ge\log X$. For arbitrary residue lists, use any coordinatewise injective labelling of the occupied residues. The hypothesis on `f` in `weighted_sieve` uses natural subtraction for **all ordered pairs**, giving divisibility in the required direction.

In the Lean definition of `lambda`, $V\sqrt{u/V}=\sqrt{uV}$ because $V>0$. The finite proof is unconditional under the displayed finite hypotheses. The Hadamard, dimension, separation, packing by balls and limiting arguments are written in the paper.

In `sample_count`, `S` indexes the possible samples and `w` is a probability mass function. The inputs include a bound for separated selection, a lower bound for expected survivors, an upper bound for expected close pairs and a packing inequality for each outcome. The formal proof does not derive these inputs or the asymptotic conclusion.

## Build and audit

From this directory with Elan installed, run

```sh
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}; $1 == "import" && $2 ~ /^Mathlib\./ {print $2}' *.lean | sort -u)
lake build
bash ci/check.sh
```

The check script requires Python 3. It checks the exact set of 28 reports and allows only `propext`, `Classical.choice` and `Quot.sound`. It compiles the five interfaces, then alters the statements one at a time in temporary copies, requiring a type mismatch for all fourteen changes. These controls check that the supplied proof terms match their intended signatures. They do not prove the altered claims false. Finally, `leanchecker -v --fresh Audit` replays the imported declarations in a fresh environment. Logs are written to `logs/`.
