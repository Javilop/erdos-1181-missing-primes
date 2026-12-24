# Small primes in logarithmic intervals

**Javi Lopez · Revision · 24 December 2026**

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](formal/) · [Public checks](https://github.com/Javilop/erdos-1181-missing-primes/actions/workflows/check.yml) · [Erdős #1181](https://www.erdosproblems.com/1181)

Let $Q(n)$ be the least prime that divides none of the next $\lfloor\log n\rfloor$ integers. The result is a **partial answer**. It bounds how many starting points can violate a proposed estimate. It does not show that there are only finitely many violations.

## Correction and scope

The release of 23 December missed [Yi Yu's coding exponent](https://zenodo.org/records/25095400) and [subpower bound](https://zenodo.org/records/25097915), both published on 11 December. Theorem 1 and its rank, separation and volume argument are due to Yu. Theorems 2–4 adapt these estimates to translated intervals and lists, with a different finite proof for the weighted case. Compare [Yu, Theorems 1 and 11 and Proposition 28](https://zenodo.org/records/25108304). We make no priority claim for these four estimates. [Bitmatico's computational paper, §5](https://zenodo.org/records/25579850) brought the earlier work to our attention.

## Theorem 5 · Different starts can hit different primes

For each prime $k<p<k^2$ fix a translated interval of $k$ residues, the same for all starts. For each integer $n$ in $[e^k,e^{k+1})$, add $\log p$ over the primes for which $n$ belongs to the prescribed interval. Let $H$ count the starts with total at least $\alpha k^2$. If $0<\alpha\le 1$ and $\log(1/\alpha)=o(\log k)$, then

$$
\log(1+H)\le(2+o(1))(\log 33+6\log(1/\alpha))\frac{k}{\log k}.
$$

The set of primes can vary from one start to the next. Sampling with replacement produces a common set of rows for the surviving starts. Counting close pairs in this sample controls the loss. For the natural intervals this gives $X^{o(1)}$ starts up to $X$ for any fixed positive fraction of the prime weight. It still allows isolated exceptions. The statement concerns intervals. The arbitrary-list bounds below require every list constraint to hold.

## Complete coverage

For each fixed $0<c<1$ put $b=1-c$. Write $B_c(X)$ for the number of integers $2\le n\le X$ with $Q(n)\ge b(\log n)^2$. Yu’s estimate is

$$
\log(1+B_c(X))\le \left(2\log(1+2/b)+o(1)\right)\frac{\log X}{\log\log X}.
$$

In particular the count grows more slowly than every positive power of $X$. Theorem 2 gives the interval version. It allows unrelated translations at each prime, and the cutoff in a block may fall to $k^{2-o(1)}$ for $k=\lfloor\log n\rfloor$.

[Berke Can Kıral](https://aixiv.online/abs/2611.03224) obtained exponent $c/2$. [ZeHua Lu, Theorem 1](https://zenodo.org/records/25556706) gives a stronger logarithmic bound for sufficiently small fixed $c>0$, even allowing a prescribed total weight of missed primes. That preprint appeared earlier on 23 December. Yu’s subpower bound applies throughout $0<c<1$.

## How the determinant enters

Make a matrix with one column per start and one row per prime. The entry is the position where the prime divides a number in the interval. Center the rows by subtracting one reference column. After adjoining the row of differences of starts, a large minor containing it has too many prime divisors for its size. This bounds the dimension. The same divisibility, used on pairs of starts, separates the columns. The last step packs disjoint balls in their span.

## Arbitrary lists

If each prime $k<p<bk^2$ allows an arbitrary list of at most $k$ residues, Theorem 3 gives the earlier bound $X^{G(b)+o(1)}$ where $G(b)=(1-\sqrt b)^2$ for $b\ge 1/4$ and $G(b)=1/2-b$ otherwise.

We also treat cutoffs that vary from block to block. For $k<y\le 2k^2$ put

$$
\Delta=\max\left(0,k(k+1)-\sum_{k<p<y}\log p\right).
$$

If $\Delta=o(k^2)$, the count $H$ of integers $e^k\le n<e^{k+1}$ with $Q(n)\ge y$ satisfies

$$
\log(1+H)\ll\log k+\Delta^2/k^3.
$$

The same bound works with arbitrary lists of at most $k$ allowed residues per prime. In particular, if $\Delta=O(k^{3/2}\sqrt{\log k})$, the count is polynomial in $k$. The hypothesis involves the actual prime sum.

## Why codes enter

Write one symbol per prime recording which of the shifts it divides. Equal symbols imply congruence, so the primes at common positions have product at most the difference of the two starts. That limits the number of matches. A test function on consecutive layers of the Hamming graph gives a bound for the number of such words, with explicit dependence on the alphabet size. We combine that estimate with a split according to a fixed set of symbols.

## Verification

[Sampling.lean](formal/Sampling.lean) checks the finite second-moment deduction and the numerical constant in Theorem 5 under the stated bounds on expectations, packing and separated selection. The construction of the probability space, the derivation of those inputs and the asymptotic passage are written proofs. [Sampling tests](checks/sampling.py) enumerate 5,700 small weighted samples and test the effect of deleting the diagonal.

[Lean 4](formal/README.md) proves the determinant divisibility in Section 2, the two finite coding lemmas and the finite prime-hit estimates. Hadamard's inequality, the rank and volume argument, the passage to the asymptotic bounds and the prime number theorem application are written proofs. Examples in [minors.py](checks/minors.py) cover 105 translated interval systems, 2,836 pairs of separated starts and 3,675 minors, with an altered row as a negative control.

From the repository root, using Python 3, Poppler and either Tectonic or pdfLaTeX with the listed packages, run

```sh
sha256sum --check SHA256SUMS
python3 -B checks/codes.py
python3 -B checks/minors.py
python3 -B checks/sampling.py
bash checks/build.sh
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The finite checks enumerate 131,581 nonempty codes, make 331,751 exact bound comparisons, check 1,810,760 radial rows with cleared radicals and test 33,387 pairs of prime hits. Fourier identities on small alphabets use floating point as a diagnostic. The proofs do not depend on these tests.

[GitHub Actions](.github/workflows/check.yml) is configured to build Lean, check 28 axiom reports, reject fourteen altered interfaces and run a fresh kernel replay. See the [runs](https://github.com/Javilop/erdos-1181-missing-primes/actions/workflows/check.yml) for the outcome on each commit.

## Attribution and licensing

Javi Lopez used OpenAI Codex (GPT-6) extensively for mathematical research, proof development, formalization, checks and writing. The paper credits the prior arithmetic and coding results.

[MIT](LICENSE) for original software and Lean files. [CC BY 4.0](LICENSE-DATA) for the paper and original exposition.
