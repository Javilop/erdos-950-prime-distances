# Large sums of reciprocal distances to preceding primes

**Javi Lopez · 22 December 2026** · [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Public checks](https://github.com/Javilop/erdos-950-prime-distances/actions)

For each positive integer $n$, sum $1/(n-p)$ over primes $p<n$. How large can this sum get, and what values does it approach infinitely often?

- **Theorem 1.** At least $cX/(\log X)^{100}$ primes $p$ in every sufficiently large interval $[X,2X)$ satisfy $f(p+1)>2+1/4500$. There is a finite limit point strictly above 2.
- **Theorem 6.** We give a proof of [Ecam70's moment equivalences](https://github.com/Ecam70/erdos-950-notes/blob/504032850a753baa01c1d63f8d2fb76aab7b2e95/erdos-950.pdf), derive convergence in all fixed positive moments under those conditions, and use the criterion in Theorem 9.
- **Theorem 9.** There are infinitely many finite limit points outside the closure of the list $1+1/j$ discussed by [Erdős in 1981, pp. 25–26](https://users.renyi.hu/~p_erdos/1981-09.pdf).

These are partial results on [Erdős #950](https://www.erdosproblems.com/950). The fixed lower bound for the upper limit does not give unboundedness. The proofs of Theorems 1 and 9 use neither a zero hypothesis nor an assumed moment asymptotic.

## Proof map

Choose an admissible tuple of 100 offsets. A multidimensional sieve rewards prime shifts, while an average over earlier primes supplies a second contribution at distances between two fixed powers of $X$. Lemma 2 combines them in the same window and also handles windows without a marked prime. For the further limit points, Section 7 treats regular and irregular short-interval counts separately.

## Check the evidence

First check the release hashes with `sha256sum -c SHA256SUMS` or `shasum -a 256 -c SHA256SUMS`. Run the following in a fresh checkout with Python 3, C++17 and GMP including its C++ headers.

```sh
c++ -std=c++17 -O3 -Wall -Wextra checks/moments.cpp -lgmpxx -lgmp -o /tmp/verify-moments
python3 -B checks/constants.py /tmp/verify-moments
```

The [integer recurrence](checks/moments.cpp) computes 50 simplex moments using exponent partitions. The [checker](checks/constants.py) compares small cases with an independent labelled recurrence, tests [admissibility](checks/offsets.txt), evaluates the [polynomial](checks/polynomial.txt) by exact arithmetic and checks the final margin. Decimals are for display. It also checks all pairs and triples of offsets and includes seven negative controls.

### Lean scope

[Reward.lean](formal/Reward.lean) proves the real finite-set inequality of Lemma 2. Compare [Audit950.finite](formal/Audit.lean) to equation (1) on page 2. The analytic proofs and the arithmetic programs are outside the formalization. Lean and Mathlib are pinned to 4.36.0. With Elan installed, run

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}; $1 == "import" && $2 ~ /^Mathlib\./ {print $2}' *.lean | sort -u)
lake build
bash ci/check.sh
```

The audit checks 17 axiom reports, three exported signatures and seven rejection tests, then replays the audit module and imports in a fresh kernel. See [the workflow](.github/workflows/check.yml) for the public configuration. To rebuild the article and inspect both PDFs from the repository root, run `bash checks/build.sh` with Tectonic or pdfLaTeX and Poppler.

## Attribution and reuse

Section 8 records assistance from Anthropic Claude and OpenAI Codex (GPT-6). Sections 1, 3 and 5 give historical context and dependencies. See [the citation file](CITATION.cff). The article is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), the original code under [MIT](LICENSE), and the numerical data under [the terms here](LICENSE-DATA).
