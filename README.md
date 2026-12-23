# Small primes in logarithmic intervals

**Javi Lopez · 23 December 2026**

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](formal/) · [Public checks](https://github.com/Javilop/erdos-1181-missing-primes/actions/workflows/check.yml) · [Erdős #1181](https://www.erdosproblems.com/1181)

Let $Q(n)$ be the least prime that divides none of the next $\lfloor\log n\rfloor$ integers. The result is a **partial answer**. It bounds how many starting points can violate a proposed estimate. It does not show that there are only finitely many violations.

## The estimates

For each fixed $0<c<1$ put $b=1-c$. The number of integers $2\le n\le X$ with $Q(n)\ge b(\log n)^2$ is at most $X^{G(b)+o(1)}$, where

$$
G(b)=\begin{cases}
(1-\sqrt b)^2 & b\ge 1/4, \\
1/2-b & b<1/4.
\end{cases}
$$

This improves the exponent $c/2$ of [Berke Can Kıral](https://aixiv.online/abs/2611.03224). At $c=0.1$ the new exponent is about $0.0026334$.

**Comparison added on 23 December.** [ZeHua Lu, Theorem 1](https://zenodo.org/records/25556706) gives a stronger logarithmic bound for all sufficiently small fixed $c>0$, even allowing a prescribed total weight of missed primes. That preprint appeared earlier on the same day. The contribution here is a bound across the full range $0<c<1$ and a separate estimate for arbitrary residue lists.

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

The [formal guide](formal/README.md) maps the arithmetic statements and the proof of the finite bounds to Lean. The optimization, prime number theorem and asymptotic deductions are in Sections 4 and 5 of the paper. These parts are written proofs.

From the repository root, using Python 3, Poppler and either Tectonic or pdfLaTeX with the listed packages, run

```sh
sha256sum --check SHA256SUMS
python3 -B checks/codes.py
bash checks/build.sh
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The finite checks enumerate 131,581 nonempty codes, make 331,751 exact bound comparisons, check 1,810,760 radial rows with cleared radicals and test 33,387 pairs of prime hits. Fourier identities on small alphabets use floating point as a diagnostic. The proofs do not depend on these tests.

[GitHub Actions](.github/workflows/check.yml) also builds Lean, checks axiom reports, rejects ten altered interfaces and runs a fresh kernel replay.

## Attribution and licensing

Javi Lopez used OpenAI Codex (GPT-6) extensively for mathematical research, proof development, formalization, checks and writing. The paper credits the prior arithmetic and coding results.

[MIT](LICENSE) for original software and Lean files. [CC BY 4.0](LICENSE-DATA) for the paper and original exposition.
