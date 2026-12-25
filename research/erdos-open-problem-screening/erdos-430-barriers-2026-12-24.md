# Erdős Problem #430 — Research Notes & Barrier Analysis

## 1. Problem Statement & Exact Equivalences

**Erdős Problem #430** (`https://www.erdosproblems.com/430`, [ErGr80]):
Fix an integer $n$ and define a decreasing sequence in $[1, n)$ by $a_1 = n - 1$ and, for $k \ge 2$, $a_k$ is the greatest integer in $(1, a_{k-1})$ such that all prime factors of $a_k$ are $> n - a_k$ (as long as this is possible). Is it true that, for sufficiently large $n$, not all of this sequence can be prime?

**Exact Equivalences** (for $n \ge 5$, writing $p(m)$ for the least prime factor of $m$):
1. **Least-prime-factor / Erdős #385(i) equivalence** (Adenwalla): Since $p(n - 1) \ge 2 > 1 = n - a_1$, the sequence $(a_1 > a_2 > \dots)$ consists of *all* integers $m \in (1, n)$ with $m + p(m) > n$ in decreasing order. Hence $n$ fails the claim ("$`n`$ is *bad*") if and only if

```math
F(n) := \max_{\substack{m \lt n \\ m \text{ composite}}} (m + p(m)) \le n,
```

   which is the first question of Erdős Problem #385 (`https://www.erdosproblems.com/385`, [Er79d, p. 73], [ErGr80, p. 74]).
2. **Quotient / $q$-roughness reformulation**: Writing a composite $m \lt n$ as $m = q r$ with $q = p(m)$ (so $r \ge q$ and $p(r) \ge q$), the inequality $m \lt n \lt m + q$ holds iff $q \nmid n$, $q \lt \sqrt{n}$, and $r = \lfloor n / q \rfloor$. Hence for $n \ge 5$:

```math
n \text{ is bad} \iff \forall \text{ prime } q \lt \sqrt{n},\quad q \mid n \;\text{ or }\; p(\lfloor n/q \rfloor) \lt q
```

   (and in fact $p(\lfloor n/q \rfloor) \le n \bmod q$ for every prime $q \le n/2$ with $q \nmid n$).
3. **Simultaneous short-interval rough-number reformulation**: Let $`\Phi(x, y) := \#\{1 \le m \le x : p(m) > y\}`$. Then for $n \ge 5$:

```math
n \text{ is bad} \iff \forall h \in [1, \sqrt{n}],\quad \Phi(n - 1, h) - \Phi(n - h, h) = \pi(n - 1) - \pi(n - h).
```

---

## 2. Live Openness & Prior-Art Check (2026-12-25)

Checked:
- `https://www.erdosproblems.com/430` and `/forum/thread/430` and `/forum/thread/430/proof-claims`: Status **OPEN**, 0 comments, 0 proof claims.
- `https://www.erdosproblems.com/385` and `/forum/thread/385` and `/forum/thread/385/proof-claims`: Status **OPEN**, 2 comments (segmented sieve verification up to $1.0011 \times 10^{12}$ confirming only $267672$ and $267680$ are bad in $(10^4, 1.0011 \times 10^{12}]$), 0 proof claims.
- `https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml`: Both #430 and #385 listed `state: "open"`.
- `https://oeis.org/A322293/internal`: Lists all bad $n$ (100 terms $\le 10^8$; largest known $267680$).
- DataCite API (`https://api.datacite.org/dois?query=...`): Only partial 2026 Zenodo preprints on #385 (almost-all lower bounds, Poisson laws for witness counts, primorial multiples); no full proof claim of #430 or #385.
- Repository (`origin/main`, `origin/research`): Neither #430 nor #385 present prior to this note.
- **Key prior analysis**: Terence Tao, *"Erdős problem #385, the parity problem, and Siegel zeroes"* (`https://terrytao.wordpress.com/2024/08/19/erdos-problem-385-the-parity-problem-and-siegel-zeroes/`), plus comment by Will Sawin on the function-field analogue.

---

## 3. Small-Case Computational Sanity Check

A local sieve check up to $N = 300{,}000$ verified all 100 bad integers in $[6, 300{,}000]$, ending with:
`..., 5862, 5880, 5882, 8742, 267672, 267680`.

Observations:
- Every bad $n \ge 5$ is even with $n - 1$ prime; every bad $n \ge 10$ satisfies $n \equiv 0$ or $2 \pmod 6$, and if $n \equiv 2 \pmod 6$ then $(n-3, n-1)$ is a twin prime pair.
- The last known bad numbers are not primorial multiples: $267672 = 2^3 \cdot 3 \cdot 19 \cdot 587$ (56 primes in $[n - 517, n - 1]$ vs expected $41.4$; closest composite miss $267599 = 71 \cdot 3769$ at $d = 73$), and $267680 = 2^5 \cdot 5 \cdot 7 \cdot 239$ (58 primes in $[n - 517, n - 1]$).
- Heuristically, the expected number of witnesses $q \lt \sqrt{n}$ with $q \nmid n$ and $p(\lfloor n/q \rfloor) \ge q$ is $\asymp \sqrt{n} / (\log n)^2$, so bad numbers have heuristic probability $\exp(-c \sqrt{n} / (\log n)^2)$ and the conjecture is overwhelmingly likely to be TRUE.

---

## 4. Mathematical Angles Investigated & Exact Fundamental Barriers

### Angle 1: Disproof / Counterexample Construction
No algebraic or deterministic construction can force $n - d$ to be either prime or have a prime factor $\le d$ for all $d \le \sqrt{n}$. Any infinite family of bad $n$ would imply infinitely many intervals $[n - n^{1/2-\varepsilon}, n]$ devoid of semiprimes $p_1 p_2$ with $p_1, p_2 > n^{1/2-\varepsilon}$, contradicting standard prime/semiprime Cramér heuristics.

### Angle 2: Direct Sieve Comparison $\Phi(n - 1, H) - \Phi(n - H, H) > \pi(n - 1) - \pi(n - H)$
This fails simultaneously on both sides at every scale $H \in (\log n, \sqrt{n}]$:
- **Lower bound (Selberg parity barrier)**: Sieving an interval of length $H$ by primes up to $z = H$ with trivial level of distribution $D = H^{1-\varepsilon}$ gives sieve parameter $s = \frac{\log D}{\log z} \lt 1$, whereas the linear sieve lower bound $f(s)$ vanishes for all $s \le 2$. Even if one sieves only up to $z = H^{1/s}$ ($s > 2$) to obtain $\ge (2 \log(s-1) - o(1)) H/\log H$ rough numbers and subtracts Buchstab upper bounds for primes $p \in (H^{1/s}, H]$, the integral cancels **identically** already at $u = 1/2$:

```math
\int_{1/s}^{1/2} \frac{2\,du}{u(1-u)} = 2\log(s-1).
```

- **Upper bound (Brun–Titchmarsh barrier)**: Unconditionally, Montgomery–Vaughan gives $\pi(n-1) - \pi(n-H) \le \frac{2H}{\log H}$, which is $\approx 3.56\times$ larger than the expected total count $\omega(\frac{\log n}{\log H}) \frac{H}{\log H} \approx 0.561 \frac{H}{\log H}$ of *all* $H$-rough numbers in $(n - H, n]$.
- **Siegel zero obstruction** (Tao 2024): If a quadratic character $\chi \pmod q$ has a Siegel zero, restricting $[1, qH]$ to a quadratic residue class $a \pmod q$ and shifting yields an interval of length $H$ where one residue class per prime $p \le \sqrt{qH} \le H$ leaves $o(H/\log H)$ survivors, blocking any abstract sieve proof without eliminating Siegel zeroes.

### Angle 3: Sieving the Quotient Sequence $`\mathcal{A} = \{\lfloor n/q \rfloor : Q \lt q \le 2Q,\; q \text{ prime}\}`$ via Exponential Sums & Bilinear Forms
To find a $q$-rough element in $\mathcal{A}$, we must sieve $\mathcal{A}$ (of size $\lvert \mathcal{A}\rvert \asymp Q / \log Q$) by all primes up to $z = 2Q$. Breaking the linear-sieve parity threshold $s > 2$ requires level of distribution $D > z^2 = 4Q^2$, giving composite divisor parameter $t = q d \le T \approx Q^3$ (or directly $D > H^2$ on the short interval $(n - H, n]$).
- Writing the error via $`\psi(x) = \{x\} - \frac{1}{2}`$: the single-point sum $\sum_{t \sim T} A(t) \psi(n/t)$ has $L^2$-RMS size $\sqrt{Q D} = Q^{3/2} \gg Q$, so one cannot split $\psi(n/t) - \psi((n-Q)/t)$.
- For the differenced smooth sum $\sum_{d \sim D} (\psi(n/d) - \psi((n-H)/d))$, Vaaler + van der Corput $(\frac{1}{2}, \frac{1}{2})$ gives error $\ll n^{1/2} H^{-1/2} L^{3/2} + H^{1/2} D n^{-1/2} L^{1/2}$, which beats $H$ only for $H \gg n^{1/3} L$ and $D \ll H^{1/2} n^{1/2} L^{-1/2}$. At $H = n^{1/2-\delta}$, this reaches at most $D \approx n^{3/4-\delta/2}$, which still has $s = \frac{\log D}{\log H} \le \frac{3}{2} \lt 2$ (strictly below the parity threshold $D > H^2 = n^{1-2\delta}$).
- **Type II collapse for $H \lt n^{1/2}$**: Even for arbitrary bounded sequences $\alpha_a, \beta_b$ with $a \sim A, b \sim B, AB \asymp n$, at $A = B = n^{1/2}$ only $O(H) = o(n^{1/2})$ values of $a \sim n^{1/2}$ have *any* multiple in $(n - H, n]$. Setting $\alpha_a = 0$ on those $O(H)$ values gives a density-$`(1 - o(1))`$ sequence with zero solutions in $(n - H, n]$, proving that general Type II bilinear estimates fundamentally cannot pass $H = n^{1/2}$.

### Angle 4: Analytic / Mellin / Zero-Density / Semiprime Gaps (Even Assuming RH)
- For $H = n^{\alpha}$ ($`\alpha \in (1/3, 1/2)`$), the existence of a composite $H$-rough number in $(n - H, n]$ is equivalent to a semiprime $`p_1 p_2 \in (n - H, n]`$ with $`p_1, p_2 > H`$.
- Under the **Riemann Hypothesis**, Perron's formula for $`\Lambda^{*k}`$ (primes, semiprimes, or $k$-almost primes) on $(n - H, n]$ has $L^1$ contour error $\asymp \frac{H}{n^{1/2}} \cdot T_0 (\log n)^k = n^{1/2} (\log n)^k$ (with $T_0 = n/H$), failing against the main term $H (\log n)^{k-1}$ precisely at $H = n^{1/2} \log n$. (Shifting $\mathop{\mathrm{Re}}(s) = \sigma$ leaves $n^{\sigma}(PQ)^{-\sigma} = 1$ invariant.)
- Even applying Selberg's RH exceptional-interval bound $\ll Y (\log Y)^2 / L^2$ to unrestricted semiprimes $p_1 p_2 \in (n - H, n]$ with $p_1 \sim P$ ($Y = n/P$, $L = H/P$) requires $\frac{n P}{H^2} \lt P \iff H > n^{1/2}$: $P$ cancels identically.
- As Will Sawin showed in the function-field analogue, even GRH + GUE magnitude heuristics do not suffice without phase-cancellation hypotheses across widely separated $L$-functions.

### Angle 5: Multi-Scale Global Covering Constraints Across All $d \in [1, \sqrt{n}]$
Testing whether the simultaneous constraint across *all* scales $d \in [1, L]$ ($L = \lfloor \sqrt{n} \rfloor$) creates a global combinatorial obstruction:
- Even restricting $r_p = 0$ to $\sum_{r_p = 0} \log p \le 2 \log L$ (the constraint imposed by $n \approx L^2$), greedy choice of $`r_p \in \{1, \dots, p-1\}`$ on dyadic blocks $[H, 2H]$ already covers $[2, L]$: primes $p \le H/2$ leave $\sim e^{-\gamma} H / \log H \approx 0.561 H / \log H$ survivors in $[H, 2H]$, while the $\sim 0.500 H / \log H$ fresh primes $p \in (H/2, H]$ (each able to hit 1–2 survivors, plus up to $H / \log n$ allowed prime survivors) more than suffice to cover $[H, 2H]$.
- Thus any proof must exploit the global arithmetic correlation of $(n \bmod p)_{p \le \sqrt{n}}$ coming from a single integer $n \approx L^2$ rather than abstract residue covering, which brings us directly back to the analytic $H = n^{1/2}$ barrier (Angles 3–4).

---

## 5. Verdict

**Fundamental Mathematical Barrier Encountered — Pivot Recommended.**

Resolving Erdős Problem #430 (= Erdős #385(i)) unconditionally requires overcoming *simultaneously*:
1. The **Selberg parity barrier** ($s \le 2$) and **Siegel zero obstruction** in sieve theory for intervals of length $H \lt n^{1/2}$, AND
2. The **$`H = n^{1/2}`$ square-root barrier** of analytic number theory / Type II sums (which blocks even RH-conditional proofs of semiprime gaps $\lt n^{1/2-\varepsilon}$).

No concrete unconditional mechanism remains to bridge these barriers with current mathematical technology.
