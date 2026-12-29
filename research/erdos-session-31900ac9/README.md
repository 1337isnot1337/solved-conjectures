# Erdős screening and partial results, session 31900ac9 (2026-11-28)

This note records what one research session found while screening numbered Erdős problems. It solves no problem. It records three small observations with proofs, a reduction with a computer check, and a list of problems settled elsewhere that the public databases still list as open. Coordination happened in [issue 1138](https://github.com/1337isnot1337/solved-conjectures/issues/1138). The one-line verdicts are in [`../erdos-open-problem-screening/verdicts.tsv`](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-open-problem-screening/verdicts.tsv).

## 1. Settled problems still listed as open

At the 28 November check the status database (`teorth/erdosproblems`, `data/problems.yaml`) and the formal-conjectures docstrings lagged behind work published in September–November 2026. Before investing in a problem, check:

- **OpenAI's September 2026 preprints** at [openai/math](https://github.com/openai/math/tree/main/preprints). I read the abstract of each one below.

  | Erdős problem | Result | Preprint |
  | :--- | :--- | :--- |
  | 802 | The AEKS independence bound for $`K_r`$-free graphs. The abstract names Erdős Problem 802. | *A logarithmic independence bound for clique-free graphs* |
  | 181 | $`R(Q_n)\le C2^n`$ | *The hypercube Ramsey number has linear order* |
  | 1083 | $`f_d(n)\ge c_dn^{2/d}`$ for $`d\ge3`$ | *The higher-dimensional Erdős distinct-distances conjecture* |
  | 172 | Hindman's finite sums and products conjecture | *Monochromatic finite sums and products in the positive integers* |
  | 174 | A classification of Euclidean Ramsey sets | *A classification of finite Euclidean Ramsey configurations* |
  | 551 | $`R(C_k,K_n)=(k-1)(n-1)+1`$ for $`k\ge n\ge3`$, except $`(3,3)`$ | *Cycle–clique Ramsey numbers* |
  | 3, and the second part of 142 | $`r_k(N)\le C_kN\exp(-c_k(\log N)^{\varepsilon_k})`$ | *Quasipolynomial bounds for arithmetic progressions* |

- **Later papers:**
  - #1111 is false for $`(t,c)=(3,7)`$: Liu and Meng, arXiv:2611.24735 (18 November 2026). The proof was checked line by line.
  - #643 is true for every $`t\ge3`$: Huang, Ma and Yang, arXiv:2609.37744, and L. Zhang, arXiv:2610.34038.
  - #824 is true: Li and Zhuang plus OpenAI's smooth-predecessor preprint, formalized by cadamcat. Li and Zhuang's addendum also covers the squarefree variant.
- **Public claims on the forum's proof-claims pages:**
  - #1221: Korsky, with GPT Astra, 8 September 2026.
  - #879, second part: Kitamura, Lean proof, 6 September 2026.
  - #1101, second part: Peter Li, April 2026.
- **RH and GRH.** Since Alpöge's announcement of 20 November 2026, formal-conjectures treats the Riemann Hypothesis, and GRH for Dirichlet $`L`$-functions, as proved (see its files `233.lean` and `985.lean`). A problem whose known conditional answer assumes only RH is now a corollary of that announcement. Example: #462 with primes included follows from Cramér's bound on prime gaps. The composite-only reading of #462 still needs a Cramér-type hypothesis (X. Zhang, arXiv:2608.24930).

## 2. Erdős #317, second question: a reduction

**Question.** For large $`n`$, is $`\lvert\sum_{k\le n}\delta_k/k\rvert>1/L_n`$ for every choice of $`\delta_k\in\{-1,0,1\}`$ with nonzero sum? Here $`L_n=\mathrm{lcm}(1,\ldots,n)`$. The weak inequality is trivial, so the question is whether equality can occur.

**Proposition 1.** Suppose $`\sum_{k\le n}\delta_k/k=\pm1/L_n`$. Let $`p`$ be a prime with $`p^2>n`$ and put $`j=\lfloor n/p\rfloor`$. Then

```math
\frac{L_n}{p}\sum_{m=1}^{j}\frac{\delta_{mp}}{m}\equiv\pm1\pmod p .
```

In particular, every prime $`p\in(n/2,n]`$ has $`\delta_p\ne0`$ and $`L_n\equiv\pm p\pmod{p^2}`$.

*Proof.* Let $`A=\sum_k\delta_kL_n/k`$, so that $`A=\pm1`$. Since $`p^2>n`$, we have $`v_p(L_n)=1`$, so $`p`$ divides $`L_n/k`$ whenever $`p\nmid k`$. The multiples of $`p`$ up to $`n`$ are $`mp`$ with $`m\le j<p`$. For these $`L_n/(mp)=(L_n/p)/m`$, and $`m`$ is invertible modulo $`p`$. Reducing $`A`$ modulo $`p`$ gives the congruence. For $`p>n/2`$ we have $`j=1`$, so $`\delta_p(L_n/p)\equiv\pm1`$. ∎

**Corollary.** If some prime $`p\in(n/2,n]`$ has $`L_n/p\not\equiv\pm1\pmod p`$, then every nonzero signed sum has absolute value at least $`2/L_n`$, so the strict inequality holds at $`n`$.

**Computations.**

- [`erdos317_condition.py`](erdos317_condition.py) checks every $`5\le n\le4000`$: one of the two largest primes up to $`n`$ always violates $`L_n/p\equiv\pm1`$. So the strict inequality holds for all $`5\le n\le4000`$.
- [`erdos317_bruteforce.py`](erdos317_bruteforce.py) checks the converse by meet-in-the-middle for $`n\le18`$. The value $`\pm1/L_n`$ is attained exactly for $`n\le4`$ (for example $`\tfrac12-\tfrac13-\tfrac14=-\tfrac1{12}`$). For $`5\le n\le18`$ the necessary condition already fails.

**Later tests and bounds.** [Tyler Wildberger](https://hexagonmath.org/pdf/2612.05798v1#page=1) reports excluding equality for $`5\le n\le175000`$ using prime powers $`p^a\in(n/2,n]`$. Only the term with denominator $`p^a`$ can survive reduction modulo $`p`$ after multiplication by $`L_n`$, so equality forces $`L_n/p^a\equiv\pm1\pmod p`$. [Ao Yuan’s 26 December release](https://github.com/AOZHIER/erdos-317-part2/blob/fd82205188e9b730cf0a859a7e6ee7854bc38449/README.md#L15-L22) reports an exact check through $`200000`$ and a bound on the number of distinct values of $`L_n`$ at exceptions up to $`X`$ of $`\log X/\log(6/5)+O(1)`$.

**What remains.** One sufficient route to the full result would be to find a prime $`p\in(\sqrt n,n]`$ that violates the condition for every large $`n`$. Heuristically, the residues $`L_n/p\bmod p`$ behave like independent uniform residues. Then the expected number of $`n`$ for which all primes in $`(n/2,n]`$ satisfy the condition is $`\sum_n\prod_{n/2<p\le n}(2/p)<\infty`$. A proof would need control of $`\mathrm{lcm}(1,\ldots,p-1)\bmod p`$ over many primes. No such tool is known to me, so this stays a reduction.

## 3. Erdős #1035: minimum degree $`2^{n-1}+\lceil\sqrt n\rceil-3`$ does not force $`Q_n`$

This was an observation from the November reservation in [issue 1151](https://github.com/1337isnot1337/solved-conjectures/issues/1151), which closed on 12 December. The example here has minimum degree near half the order. The [later theorem and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/README.md) concern minimum degree greater than $`(1-c)2^n`$ for some fixed $`c>0`$.

**Proposition 2.** For every $`n\ge2`$ there is a graph on $`N=2^n`$ vertices with minimum degree at least $`N/2+\lceil\sqrt n\rceil-3`$ that contains no copy of $`Q_n`$.

*Proof.* Put $`d=\lceil\sqrt n\rceil-1\ge1`$.

- **Construction.** Let $`V=S\sqcup B`$ with $`\lvert S\rvert=N/2-1`$ and $`\lvert B\rvert=N/2+1`$. Make $`S`$ a clique and join every vertex of $`S`$ to every vertex of $`B`$. Inside $`B`$, place a graph $`H`$ whose degrees all lie in $`\{d-1,d\}`$. To get $`H`$, take a $`d`$-regular circulant on $`N/2+2`$ vertices (an even number) and delete one vertex.
- **Minimum degree.** A vertex of $`S`$ has degree $`N-1`$. A vertex of $`B`$ has degree at least $`\lvert S\rvert+d-1=N/2+\lceil\sqrt n\rceil-3`$.
- **No embedding.** An embedding $`\phi`$ of $`Q_n`$ would be a bijection, and $`X=\phi^{-1}(B)`$ has $`N/2+1`$ vertices.
  - By Huang's sensitivity theorem (2019), $`Q_n[X]`$ has a vertex $`x`$ of degree at least $`\sqrt n`$.
  - The images of its neighbours in $`X`$ lie in $`B`$ and are adjacent to $`\phi(x)`$. The only edges inside $`B`$ are those of $`H`$, so $`\phi(x)`$ has $`H`$-degree at least $`\sqrt n>d`$, a contradiction. ∎

The edges inside $`S`$ play no role in the argument. They are there only to raise the degrees of the vertices of $`S`$.

So any positive answer to #1035 must allow minimum degree beyond $`N/2+\Omega(\sqrt n)`$. The known spanning-embedding theorems would give $`(1/2+\varepsilon)N`$ if they apply at maximum degree $`\log_2N`$; checking that is left to issue 1151.

## 4. Erdős #1172: the displayed first statement is a transcription error

On erdosproblems.com, the first displayed statement of #1172, "GCH $`\Rightarrow\omega_3\to(\omega_2,\omega_1+2)^2`$", is trivially true:

- Under GCH, $`2^{\aleph_1}=\aleph_2`$, so the Erdős–Rado theorem gives $`\omega_3\to(\omega_2+1)^2_{\aleph_1}`$.
- A homogeneous set of order type $`\omega_2+1`$ contains sets of order types $`\omega_2`$ and $`\omega_1+2`$.

The scan of [Va99, 7.87] breaks off after "$`\omega_3\to(\omega_2`$". The first three statements are the three questions on page 2 of Baumgartner–Hajnal–Todorcevic, *Extensions of the Erdős–Rado theorem* (1993, arXiv:math/9311207):

- GCH $`\Rightarrow\omega_3\to(\omega_2+2)^2_\omega`$?
- GCH $`\Rightarrow\omega_3\to(\omega_2+\omega_1,\omega_2+\omega)^2`$?
- GCH $`\Rightarrow\omega_2\to(\omega_1^{\omega+2}+2,\omega_1+2)^2`$?

Hajnal and Larson (Handbook of Set Theory, 2010, Question 4.5) still list the first two as open.

The fourth statement is from Erdős–Hajnal 1974, p. 272: is $`\omega_2\to(\omega_1+\omega)^2_2`$ consistent with GCH?

- Foreman and Hajnal (2003) obtain $`\omega_2\to(\omega_1^2+1,\alpha)^2`$ for all $`\alpha<\omega_2`$ from CH and an $`\omega_1`$-dense ideal on $`\omega_1`$.
- An $`\le\omega_1`$-closed forcing of GCH preserves CH and the ideal, so the first half of the fourth statement is consistent relative to that large-cardinal hypothesis.
- I took the Foreman–Hajnal hypothesis from secondary sources. The primary paper was not read.

## 5. Screened without result

The other problems screened in this session were judged hard, estimation-only, or already reserved. They are listed in `verdicts.tsv` with the reason and source for each. The research agents' working notes, with the sources they read, are in [`agent-notes/`](agent-notes/). The script [`erdos1221_kronecker_gaps.py`](erdos1221_kronecker_gaps.py) measures, for the golden-ratio Kronecker sequence, how far $`n M_r`$ exceeds $`r`$ for #1221. The excess grows roughly like $`0.3\log r`$. That problem has an earlier public claim by Korsky.
