# Quadratic-phase rank of AND and the Constant Degree Hypothesis

**Status (2026-12-13).** This is a precise partial result. The general Constant Degree Hypothesis of Barrington, Straubing and Thérien remains open, and the bounds here do not contradict it, because they are still exponential. The proofs were written by AI models. An earlier write-up was reviewed by separate AI instances, and this English text was reviewed once by another independent AI instance, which found no mathematical errors. No human mathematician has read the proofs. The explicit identities are checked at every point by two independent programs. There is no Lean formalization and no priority claim. Novelty is unconfirmed: the most relevant literature, on quadratic bent functions, was searched only briefly (see Section 8 of the note).
Tracking issue: [#2074](https://github.com/1337isnot1337/solved-conjectures/issues/2074).

## Definition and normalization

A *quadratic phase* on $`\mathbb F_2^n`$ is a function $`(-1)^{P(x)}`$, where $`P\in\mathbb F_2[x_1,\dots,x_n]`$ has degree at most 2. Let $`\delta_0`$ be the indicator of the point $`0`$. Let $`\tau(n)`$ be the least number $`s`$ of quadratic phases such that $`\delta_0=\sum_{i=1}^{s}a_i(-1)^{P_i}`$ on $`\mathbb F_2^n`$ with coefficients $`a_i`$ in the ring $`\mathbb Z[1/2]`$. Since $`\mathrm{AND}_n(x)=\delta_0(x+1^n)`$ and this substitution preserves degree, $`\tau(n)`$ is also the least number of quadratic phases whose combination is $`\mathrm{AND}_n`$. An identity with coefficients in $`\mathbb Z[1/2]`$ holds over every ring in which 2 is invertible: over $`\mathbb Q`$, $`\mathbb R`$, $`\mathbb C`$, and over $`\mathbb F_q`$ for every odd prime $`q`$. Over $`\mathbb F_q`$ a phase whose coefficient is divisible by $`q`$ drops out, so the $`\mathbb F_q`$-version $`\tau_q`$ satisfies $`\tau_q(n)\le\tau(n)`$. The block construction gives $`\tau(n)\le2^{\lceil n/2\rceil}`$.

The package contains two results of different kinds. Section 1 is an asymptotic upper bound; it rests on proofs written by AI models and not read by a human. Section 2 is a finite list of explicit identities; each one is certified by the two checkers alone and does not depend on any proof in the note.

## 1. Asymptotic upper bound

[The note](and-as-a-combination-of-quadratic-phases-exponent-three-eighths.md) proves (Theorem A)

```math
\tau(8j)\le 3\cdot2^{3j}\qquad\text{for every integer }j\ge1,
```

and, for $`n`$ not divisible by 8, $`\tau(n)\le\tau(8\lceil n/8\rceil)`$. Hence $`\tau(n)\le2^{3n/8+O(1)}`$ for all $`n`$ and $`\lim_{n\to\infty}\log_2\tau(n)/n\le3/8`$.

- **Range of $`j`$.** The bound holds for every $`j\ge1`$, with $`n=8j`$. Before coincident phases are combined, the construction uses $`2\cdot2^{3j}+2^{2j}-2^{j-1}`$. It is below the block construction $`2^{4j}`$ only for $`j\ge2`$: for $`j=1`$ it gives 19 phases on $`n=8`$, against 16.
- **Construction.** A pencil of quadratic forms over $`\mathbb F_{2^e}`$ has a zero set that splits into affine subspaces indexed by slopes. Patches that share a point share a linear phase. The general step (Corollary 8 of the note) needs $`j\mid e`$ with $`e/j`$ odd and gives $`\tau(2e+2j)\le2^e+(2^j+1)(\tau(e+j)-1)+2^{j-1}+1`$. Theorem A is the case $`e=3j`$ with the block construction for $`\tau(4j)`$.
- **Status of the proof.** Complete proofs are in Sections 3 and 4 of the note, about two pages. They were reviewed by independent AI instances only, which also rebuilt the construction by program for $`j\le3`$. The checkers in this folder do not verify Theorem A for general $`j`$.

**Circuits.** For every odd prime $`q`$, the same identities give $`\mathrm{AND}_2\circ\mathrm{MOD}_2\circ\mathrm{MOD}_q`$ circuits for $`\mathrm{AND}_n`$ with at most $`2^{3n/(8(q-1))+o(n)}`$ gates $`\mathrm{MOD}_2`$; for $`q=3`$ that is at most $`2^{0.1875n+o(n)}`$, against $`2^{n/4}`$ from the block construction. For these circuits the Constant Degree Hypothesis is equivalent to exponential growth of $`\tau_q`$ (Section 5 of the note). Theorem A bounds that growth from above and is consistent with the hypothesis.

## 2. Explicit identities and an exact-count conjecture

Each file `data/identity_nXX.json` gives integer weights $`w_k`$, a denominator $`N`$ (a power of 2) and polynomials $`Q_k`$ of degree at most 2 over $`\mathbb F_2`$ such that

```math
\sum_k w_k\,(-1)^{Q_k(x)}=N\cdot[x=0]\qquad\text{for all }x\in\mathbb F_2^n .
```

So the target is $`\delta_0`$, not $`\mathrm{AND}_n`$, and the coefficients are $`a_k=w_k/N\in\mathbb Z[1/2]`$. The substitution $`x\mapsto x+1^n`$ turns each file into an identity for $`\mathrm{AND}_n`$ with the same coefficients. Variables are indexed $`0,\dots,n-1`$; a monomial `[]` is the constant 1. The last column counts the phases whose weight is not divisible by 3, that is, the phases left after reduction to $`\mathbb F_3`$.

| $`n`$ | phases over $`\mathbb Z[1/2]`$ | $`2^{n/2}`$ | coefficient ring | denominator $`N`$ | weights $`w_k`$ | parameters $`(e,j)`$ | phases over $`\mathbb F_3`$ |
| :---: | :---: | :---: | :---: | :---: | :--- | :---: | :---: |
| 6 | 7 | 8 | $`\mathbb Z[1/2]`$ | 8 | 1, 2 | $`(2,1)`$ | 7 |
| 10 | 23 | 32 | $`\mathbb Z[1/2]`$ | 32 | 1, 2, 4 | $`(4,1)`$ | 23 |
| 12 | 45 | 64 | $`\mathbb Z[1/2]`$ | 64 | 1, 2, 8 | $`(5,1)`$ | 45 |
| 14 | 71 | 128 | $`\mathbb Z[1/2]`$ | 128 | 1, 2, 8 | $`(5,2)`$ | 71 |
| 16 | 132 | 256 | $`\mathbb Z[1/2]`$ | 256 | −1, 4, 8, 16 | $`(6,2)`$ | 132 |
| 18 | 209 | 512 | $`\mathbb Z[1/2]`$ | 512 | 1, 4, 8, 16 | $`(7,2)`$ | 209 |
| 20 | 393 | 1024 | $`\mathbb Z[1/2]`$ | 1024 | 1, 4, 8, 20, 24, 32 | $`(8,2)`$ | 391 |
| 24 | 904 | 4096 | $`\mathbb Z[1/2]`$ | 4096 | −1, 8, 16, 32, 80, 128 | $`(9,3)`$ | 904 |

The parameters give the construction in Section 6 of the note that yields this count; for $`n=6`$ the file itself was found by another construction. The files are not instances of Theorem A: most come from the more general Theorem 7 with other parameters, and the count 904 for $`n=24`$ uses a refinement that the note does not prove. For $`n=20`$ two weights equal 24, which is divisible by 3.

**The exact-count conjecture.** Saunders ([arXiv:1810.05603](https://arxiv.org/abs/1810.05603), Conjecture 5.2) records a conjecture, attributed to Tsukiji, that the 2-weight of $`\mathrm{AND}_n`$ over $`\mathbb Z_3`$ is exactly $`2^{n/2}`$. Reduced modulo 3, every nonzero coefficient $`w_k/N`$ is $`\pm1`$, and $`-2^{q}=2^{q+1}`$ in $`\mathbb Z_3`$, so each remaining phase becomes exactly one of his characters. The last column is therefore an upper bound for the 2-weight. Each of the eight identities, the smallest at $`n=6`$ with 7 phases against 8, contradicts the conjecture as stated in Saunders. This is a statement about exact values at fixed $`n`$. It does not use Theorem A, and Theorem A does not use it. We have read only this secondary source, an unpublished student text, not Tsukiji's original formulation. Details are in Section 8 of the note.

## 3. What remains open

- **The exponential lower bound remains open.** Nothing here proves a lower bound on $`\tau`$ or on $`\tau_q`$, and the Constant Degree Hypothesis is untouched. The best lower bound we know for $`\tau`$ is $`\Omega(n^2/\log n)`$ ([Sinha–Lovitz](https://arxiv.org/abs/2610.06819), for complex coefficients, which include $`\mathbb Z[1/2]`$).
- An exponent below $`3/8`$.
- Whether the decomposition is already known in the literature on quadratic vectorial bent functions and partial spreads, which was not searched thoroughly.

## Files

- [`and-as-a-combination-of-quadratic-phases-exponent-three-eighths.md`](and-as-a-combination-of-quadratic-phases-exponent-three-eighths.md): statements, complete proofs, the circuit transfer and the equivalence, the table with constructions, literature, what is not included and open questions.
- [`data/`](data/): the eight identities as integer weights, a denominator and monomial lists.
- [`verify_identities.c`](verify_identities.c) and [`verify_identities.py`](verify_identities.py): two independent exhaustive checkers.

Run both from this folder. The C checker takes a few seconds. OpenMP is optional: drop `-fopenmp` if your compiler rejects it (for example Apple clang). It prints one line ending in `HOLDS` or `FAILS` for each file:

```
cc -O2 -fopenmp -o /tmp/verify_identities verify_identities.c
for f in data/*.json; do /tmp/verify_identities "$f"; done
```

The Python checker needs numpy >= 2.0, checks every file in `data/` by default and takes about one minute; it also prints `HOLDS` or `FAILS` for each file, with `mod3`, the number of phases left over $`\mathbb F_3`$ (last column of the table), and exits with status 1 on any failure:

```
python3 verify_identities.py
```

Both checkers also reject a corrupted file. This changes the weights 2 in the identity for $`n=6`$ to 3, and both print `FAILS`:

```
sed 's/"weight":2/"weight":3/' data/identity_n06.json > /tmp/corrupt.json
/tmp/verify_identities /tmp/corrupt.json; python3 verify_identities.py /tmp/corrupt.json
```

## Credit

Jakub Obara, with Claude (Anthropic). The constructions, proofs and programs were produced in sessions with Claude; the reviews mentioned above were done by separate Claude instances.
