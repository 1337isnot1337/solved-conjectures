# Erdős Problem 912 — Prime-gap equivalence, barrier analysis, and unit-step theorem

**Status: open.** [Erdős Problem 912](https://www.erdosproblems.com/912) asks whether the number $`h(n)`$ of distinct prime-power exponents in the prime factorization of $`n!`$ satisfies

```math
h(n) \sim c \left(\frac{n}{\log n}\right)^{1/2} \qquad (n \to \infty)
```

for some constant $`c \gt 0`$.

This research note records three unconditional results and a live openness check conducted on 24–25 December 2026:

1. **Unconditional Cesàro–gap equivalence (Theorem 2).** The Cesàro average of $`h(n)`$ is unconditionally equivalent to an asymptotic formula for $`M(T) = \#\{r \ge 1 : p_r^2/(p_{r+1}-p_r) \le T\}`$.
2. **Unconditional implication to the $`1/2`$-moment of prime gaps (Theorem 3).** Even the Cesàro average of Problem 912 unconditionally implies $`\sum_{p_r \le X} \sqrt{p_{r+1}-p_r}/p_r \sim (c/\sqrt{2})\sqrt{\log X}`$, fixing $`c = 2\sqrt{2}\,\mathbb{E}[\sqrt{G}]`$ when normalized gaps have limiting law $`G`$. An explicit pseudoprime set $`\mathcal{P}`$ satisfies $`\lvert \pi_{\mathcal{P}}(x) - \mathop{\mathrm{Li}}(x)\rvert \le 2`$ for all $`x \ge 2`$ while $`h_{\mathcal{P}}(n)/\sqrt{n/\log n}`$ oscillates between $`2`$ and $`2\sqrt{2}`$.
3. **Unit-step theorem (Theorem 4).** An unconditional elementary proof of Owmire09's forum conjecture (24 June 2026) that $`h(n+1) - h(n) \in \{-1, 0, 1\}`$ for every integer $`n \ge 1`$.

## Live openness verification (25 December 2026)

Checked live via HTTP and API queries:

- [Problem 912](https://www.erdosproblems.com/912) and [forum thread 912](https://www.erdosproblems.com/forum/thread/912): status `open`, zero proof claims, two comments — Terence Tao (31 August 2025, Cramér heuristic $`c = \sqrt{2\pi}`$ and prime-gap barrier note) and Owmire09 (24 June 2026, multiplicity heuristic and computational check of $`h(n+1)-h(n) \in \{-1,0,1\}`$ through $`10^8`$).
- [`teorth/erdosproblems` `problems.yaml`](https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml): `status: open`, `oeis: ["A071626"]`.
- [`google-deepmind/formal-conjectures` `912.lean`](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/912.lean): `erdos_912` and `erdos_912.variants.tao` marked open.
- [OEIS A071626](https://oeis.org/A071626) and [Gabdullin–Iudelevich (arXiv:2609.25341)](https://arxiv.org/abs/2609.25341): proves a refined expansion for the Cramér random model with probability $`1`$; Problem 912 for actual primes remains open.
- DataCite (`https://api.datacite.org/dois?query=Erdos+912`): Yenni Guirous, "Distinct exponents in n! (Erdos Problem #912): explicit bounds, a Hardy-Littlewood second-order term, and computations up to 10^18", [Zenodo 10.5281/zenodo.24682277](https://zenodo.org/doi/10.5281/zenodo.24682277) (30 November 2026), establishes unconditional bounds $`0.81 \lt \liminf h(n)/(n/\log n)^{1/2} \le \limsup h(n)/(n/\log n)^{1/2} \le 2\sqrt{2}`$ and explicitly notes Problem 912 remains open.
- HexagonMath, Palomar Registry, `lefttosolve2/open-math-agents`, and `solved-conjectures` (`main` and `research`): no resolution or existing file for Problem 912.

## Exact floor and prime-gap representations

Let $`2 = p_1 \lt p_2 \lt \cdots`$ be the sequence of primes and $`d_r := p_{r+1} - p_r`$.

### Proposition 1

For every integer $`n \ge 1`$,

```math
h(n) = \#\left\{\left\lfloor \frac{n}{p} \right\rfloor : p \le n \text{ prime}\right\}
= \sum_{k=1}^{n} \mathbf{1}\!\left(\pi\!\left(\frac{n}{k}\right) - \pi\!\left(\frac{n}{k+1}\right) \ge 1\right)
= \sum_{r=1}^{\infty} \mathbf{1}\!\left(\left\lfloor \frac{n}{p_r} \right\rfloor \gt \left\lfloor \frac{n}{p_{r+1}} \right\rfloor\right).
```

**Proof.** By Legendre's formula, $`v_p(n!) = \sum_{j \ge 1} \lfloor n/p^j \rfloor`$ is non-increasing in $`p`$. For $`1 \le n \le 5`$, direct inspection verifies that $`v_p(n!) = v_q(n!) \iff \lfloor n/p \rfloor = \lfloor n/q \rfloor`$ for all primes $`p \lt q \le n`$. For $`n \ge 6`$ and primes $`p \lt q \le n`$:

- If $`p \gt \sqrt{n}`$, then $`q \gt p \gt \sqrt{n}`$, so $`v_p(n!) = \lfloor n/p \rfloor`$ and $`v_q(n!) = \lfloor n/q \rfloor`$.
- If $`p = 2`$, then $`\frac{n}{2} - \frac{n}{q} \ge \frac{n}{6} \ge 1`$, so $`\lfloor n/2 \rfloor \gt \lfloor n/q \rfloor`$ and $`v_2(n!) \gt v_q(n!)`$.
- If $`3 \le p \le \sqrt{n}`$, then $`q \ge p + 2`$ and $`p^2 \le n`$, so

```math
\frac{n}{p} - \frac{n}{q} \ge \frac{2n}{p(p+2)} \ge \frac{2p^2}{p(p+2)} = \frac{2p}{p+2} \gt 1,
```

whence $`\lfloor n/p \rfloor \gt \lfloor n/q \rfloor`$ and $`v_p(n!) \gt v_q(n!)`$.

Thus $`v_p(n!) = v_q(n!) \iff \lfloor n/p \rfloor = \lfloor n/q \rfloor`$ for all primes $`p \lt q \le n`$, giving the first equality (recovering the identity of Heyman–Miraj). The second equality follows from $`\lfloor n/p \rfloor = k \iff p \in (n/(k+1), n/k]`$. Since $`r \mapsto \lfloor n/p_r \rfloor`$ is non-increasing, positive for $`r \le \pi(n)`$, and zero for $`r \gt \pi(n)`$, each distinct positive value corresponds to a unique strict descent $`\lfloor n/p_r \rfloor \gt \lfloor n/p_{r+1} \rfloor`$.

## Unconditional reduction to prime-gap statistics

Define for each $`r \ge 1`$ the threshold $`t_r := p_r^2 / d_r`$ and its counting function

```math
M(T) := \#\left\{r \ge 1 : \frac{p_r^2}{p_{r+1} - p_r} \le T\right\} \qquad (T \gt 0).
```

By Bertrand's postulate, $`d_r \lt p_r`$ for all $`r \ge 1`$, so $`t_r \gt p_r \ge 2`$ (and $`t_1 = 4`$, hence $`M(T) = 0`$ for $`T \lt 4`$). For any $`Y \gt 0`$, using $`p_{r+1} \lt 2p_r`$,

```math
\#\{r : p_r \gt Y,\ t_r \le T\} \le T \sum_{p_r \gt Y} \frac{d_r}{p_r^2} \le 4T \sum_{p_r \gt Y} \int_{p_r}^{p_{r+1}} \frac{du}{u^2} \le \frac{4T}{Y}.
```

Taking $`Y = \sqrt{T}`$ yields $`M(T) \le 5\sqrt{T}`$, and taking $`Y = \sqrt{T\log T}`$ with Chebyshev's upper bound yields $`M(T) \ll \sqrt{T/\log T}`$.

### Theorem 2 (Exact unconditional Cesàro–gap equivalence)

For every integer $`N \ge 2`$,

```math
S(N) := \sum_{n=1}^{N} h(n) = \frac{1}{2} \int_0^N M(t)\,dt + \frac{N^2}{2} \int_N^\infty \frac{M(t)}{t^2}\,dt + O(N^{4/3}).
```

Consequently, for any constant $`c \gt 0`$, the following two statements are unconditionally equivalent:

1. $`\sum_{n=1}^{N} h(n) \sim \frac{2}{3} c\, N^{3/2} (\log N)^{-1/2}`$ as $`N \to \infty`$ (an immediate consequence of $`h(n) \sim c\sqrt{n/\log n}`$).
2. $`M(T) \sim \frac{c}{2}\sqrt{T/\log T}`$ as $`T \to \infty`$.

**Proof.** By Proposition 1, $`S(N) = \sum_{r=1}^{\infty} \Phi_r(N)`$, where $`\Phi_r(N) := \sum_{n=1}^{N} \mathbf{1}(\lfloor n/p_r \rfloor \gt \lfloor n/p_{r+1} \rfloor)`$. For fixed $`r \ge 1`$, an integer $`n \ge 1`$ satisfies $`\lfloor n/p_r \rfloor \gt \lfloor n/p_{r+1} \rfloor`$ if and only if $`n \in \bigcup_{k=1}^{\infty} [k p_r, k p_{r+1})`$. Set $`k_0 := \lfloor p_r / d_r \rfloor \ge 1`$ and $`a_r := (k_0 + 1)p_r \in (t_r, t_r + p_r]`$. The intervals $`[k p_r, k p_{r+1})`$ are pairwise disjoint for $`1 \le k \le k_0`$ (each containing $`k d_r`$ integers) and cover every integer $`n \ge a_r`$ for $`k \ge k_0 + 1`$.

Define $`\Psi(N, t) := N - t/2`$ for $`t \lt N`$ and $`\Psi(N, t) := N^2/(2t)`$ for $`t \ge N`$. We compare $`\Phi_r(N)`$ with $`\Psi(N, t_r)`$:

- **Case $`p_r \gt N`$:** $`\Phi_r(N) = 0`$ and $`t_r \gt p_r \gt N`$, so $`\lvert \Phi_r(N) - \Psi(N, t_r)\rvert = N^2 d_r / (2 p_r^2)`$. Summing over $`p_r \gt N`$ gives at most $`(N^2/2)(4/N) = 2N`$.
- **Case $`p_r \le N`$ and $`t_r \lt N`$:** Writing $`k_0 = p_r/d_r - \theta_r`$ with $`\theta_r \in [0, 1)`$, if $`N \ge a_r`$ we have the exact identity

```math
\Phi_r(N) = \frac{k_0(k_0+1)}{2} d_r + (N - a_r + 1) = N - \frac{t_r}{2} - \frac{p_r}{2} + 1 - \frac{\theta_r(1-\theta_r)}{2} d_r.
```

If $`t_r \lt N \lt a_r`$, then $`0 \lt N - t_r \lt p_r`$ and $`\Phi_r(N)`$ lies between $`\sum_{k=1}^{k_0-1} k d_r`$ and $`\sum_{k=1}^{k_0} k d_r`$, giving $`\lvert \Phi_r(N) - (N - t_r/2)\rvert \le 2 p_r`$. Summing $`p_r`$ over $`p_r \le N^{2/3}`$ gives at most $`N^{4/3}`$; over $`p_r \gt N^{2/3}`$ with $`t_r \lt N`$, we have $`p_r \lt N d_r / p_r \lt N^{1/3} d_r`$, whose sum is at most $`N^{1/3}\sum_{p_r \le N} d_r \le 2 N^{4/3}`$ (by Bertrand's postulate).
- **Case $`p_r \le N \le t_r`$:** Setting $`K = \lfloor N/p_r \rfloor \le k_0`$, we have $`\frac{(K-1)K}{2} d_r \le \Phi_r(N) \le \frac{K(K+1)}{2} d_r`$, whence $`\lvert \Phi_r(N) - N^2/(2t_r)\rvert \le \frac{3 N d_r}{2 p_r}`$. For $`p_r \le N^{2/3}`$, $`t_r \ge N`$ implies $`N d_r / p_r \le p_r`$, summing to at most $`N^{4/3}`$; for $`p_r \gt N^{2/3}`$, $`N d_r / p_r \lt N^{1/3} d_r`$, summing to at most $`2 N^{4/3}`$.

Combining all cases gives $`S(N) = \sum_{r=1}^{\infty} \Psi(N, t_r) + O(N^{4/3})`$. Integrating by parts (justified since $`M(t) = 0`$ for $`t \lt 4`$ and $`M(t)/t \le 5/\sqrt{t} \to 0`$), the boundary terms $`\pm \frac{N}{2} M(N)`$ at $`t = N`$ cancel identically:

```math
F(N) := \sum_{r=1}^{\infty} \Psi(N, t_r) = \int_0^\infty \Psi(N, t)\,dM(t) = \frac{1}{2}\int_0^N M(t)\,dt + \frac{N^2}{2}\int_N^\infty \frac{M(t)}{t^2}\,dt.
```

For the equivalence: substituting $`M(t) \sim \frac{c}{2}\sqrt{t/\log t}`$ into $`F(N)`$ immediately yields (1). Conversely, assume (1). The function $`F(x)`$ is $`C^1`$ on $`(0, \infty)`$ everywhere (at jump points of $`M`$, the left and right jump contributions $`\pm \frac{1}{2} \Delta M`$ cancel) with $`F'(x) = x G(x)`$, where $`G(x) := \int_x^\infty M(t) t^{-2}\,dt`$ is continuous and strictly decreasing. Fix $`\varepsilon \gt 0`$. Monotonicity of $`G`$ gives

```math
G((1+\varepsilon)x)\frac{(1+\varepsilon)^2 - 1}{2} x^2 \le F((1+\varepsilon)x) - F(x) \le G(x)\frac{(1+\varepsilon)^2 - 1}{2} x^2.
```

Dividing by $`x^{3/2}(\log x)^{-1/2}`$, sending $`x \to \infty`$, and then sending $`\varepsilon \to 0^+`$ yields $`G(x) \sim c / \sqrt{x\log x}`$. Next, fix $`\delta \gt 0`$. Monotonicity of $`M`$ gives

```math
M(x)\frac{\delta}{(1+\delta)x} \le G(x) - G((1+\delta)x) = \int_x^{(1+\delta)x} \frac{M(t)}{t^2}\,dt \le M((1+\delta)x)\frac{\delta}{(1+\delta)x}.
```

Dividing by $`\frac{\delta}{(1+\delta)x}\sqrt{x/\log x}`$, sending $`x \to \infty`$, and then sending $`\delta \to 0^+`$ yields $`M(T) \sim \frac{c}{2}\sqrt{T/\log T}`$.

### Theorem 3 (Unconditional implication to the $`1/2`$-moment of prime gaps)

For every $`X \ge 3`$, setting $`U := X^2 / \log X`$,

```math
\int_2^U M(T)\frac{dT}{2 T^{3/2}} = \sum_{p_r \le X} \frac{\sqrt{p_{r+1} - p_r}}{p_r} + O\!\left(\frac{1}{\sqrt{\log X}}\right).
```

In particular, if Problem 912 holds with constant $`c \gt 0`$ (even in the Cesàro-averaged sense of Theorem 2), then unconditionally

```math
\sum_{p_r \le X} \frac{\sqrt{p_{r+1} - p_r}}{p_r} \sim \frac{c}{\sqrt{2}} \sqrt{\log X} \qquad (X \to \infty),
```

and for every function $`L(X) \to \infty`$ with $`L(X) = o(\log X)`$,

```math
\sum_{X \lt p_r \le X e^{L(X)}} \frac{\sqrt{p_{r+1} - p_r}}{p_r} \sim \frac{c}{2\sqrt{2}} \frac{L(X)}{\sqrt{\log X}} \qquad (X \to \infty).
```

**Proof.** Since $`t_r \ge 4 \gt 2`$, Fubini's theorem gives

```math
\int_2^U M(T)\frac{dT}{2 T^{3/2}} = \sum_{t_r \le U} \left(\frac{1}{\sqrt{t_r}} - \frac{1}{\sqrt{U}}\right) = \sum_{t_r \le U} \frac{\sqrt{d_r}}{p_r} - \frac{M(U)}{\sqrt{U}}.
```

Here $`M(U)/\sqrt{U} \ll (\log U)^{-1/2} \asymp (\log X)^{-1/2}`$. For the symmetric difference between $`\{t_r \le U\}`$ and $`\{p_r \le X\}`$:

- If $`p_r \le X`$ and $`t_r \gt U`$, then $`\sqrt{d_r}/p_r \lt U^{-1/2}`$, contributing at most $`\pi(X)/\sqrt{U} \ll (\log X)^{-1/2}`$.
- If $`p_r \gt X`$ and $`t_r \le U`$, then $`\sqrt{d_r}/p_r \le \sqrt{U}\, d_r / p_r^2`$, contributing at most $`\sqrt{U}\sum_{p_r \gt X} d_r / p_r^2 \le 4\sqrt{U}/X = 4/\sqrt{\log X}`$.

Substituting $`M(T) \sim \frac{c}{2}\sqrt{T/\log T}`$ into $`\int_2^U M(T)\frac{dT}{2T^{3/2}}`$ yields $`\frac{c}{2}\sqrt{\log U} \sim \frac{c}{\sqrt{2}}\sqrt{\log X}`$, and differencing between $`X`$ and $`X e^{L(X)}`$ yields the second display.

## Pseudoprime barrier

If normalized prime gaps $`d_r / \log p_r`$ have limiting distribution $`G`$ with $`\mathbb{E}[G] = 1`$, then Theorem 3 forces $`c = 2\sqrt{2}\,\mathbb{E}[\sqrt{G}]`$. (Under Gallagher's 1976 theorem assuming the Hardy–Littlewood $`k`$-tuples conjecture for all $`k \ge 2`$, $`G \sim \mathrm{Exp}(1)`$ gives $`c = \sqrt{2\pi}`$.)

To demonstrate that single-prime analytic and sieve hypotheses cannot establish even the existence of $`c`$, define a sequence $`\mathcal{P} \subset \mathbb{N}`$ across doubly exponential scales $`X_m = \exp(e^m)`$:

- On even bands $`[X_{2m}, X_{2m+1})`$, place one element at each integer crossing of $`\mathop{\mathrm{Li}}(x)`$ (regular gaps $`d_r \sim \log p_r`$).
- On odd bands $`[X_{2m+1}, X_{2m+2})`$, place twin pairs $`\{q, q+2\}`$ at each even-integer crossing of $`\mathop{\mathrm{Li}}(x)`$ (half the gaps are $`2`$, half are $`\sim 2\log p_r`$).

Then $`\mathcal{P}`$ satisfies $`\lvert \pi_{\mathcal{P}}(x) - \mathop{\mathrm{Li}}(x)\rvert \le 2`$ for all $`x \ge 2`$ (stronger than the Riemann Hypothesis), short-interval PNT for every $`H = \omega(\log x)`$, and $`\sum_{p_r \le X} d_r^2 \ll X\log X`$, yet $`h_{\mathcal{P}}(n)/\sqrt{n/\log n}`$ oscillates indefinitely between $`2`$ and $`2\sqrt{2}`$.

## Unit-step theorem (resolution of Owmire09's forum conjecture)

In [forum thread 912](https://www.erdosproblems.com/forum/thread/912) (24 June 2026), Owmire09 verified through $`n = 10^8`$ that $`h(n+1) - h(n) \in \{-1, 0, 1\}`$.

### Theorem 4

For every integer $`n \ge 1`$, $`h(n+1) - h(n) \in \{-1, 0, 1\}`$.

**Proof.** For $`1 \le n \le 7`$, $`(h(1), \dots, h(8)) = (0, 1, 1, 2, 2, 3, 3, 3)`$, so all differences lie in $`\{0, 1\}`$. Assume now $`n \ge 8`$. By Proposition 1, $`h(m) = \#\{\lfloor m/p \rfloor : p \le m \text{ prime}\}`$. For any prime $`p \le \sqrt{n+1}`$ and any prime $`q \gt p`$:

- If $`p = 2`$, then $`\frac{n}{2} - \frac{n}{q} \ge \frac{n}{6} \gt 1`$.
- If $`p \ge 3`$, then $`q \ge p + 2`$. Since $`n \ge 8`$ implies $`n - 1 \gt 2\sqrt{n+1}`$ (as $`(n-1)^2 - 4(n+1) = n^2 - 6n - 3 \ge 13 \gt 0`$), we have $`2n \gt \sqrt{n+1}(\sqrt{n+1}+2) \ge p(p+2)`$, hence

```math
\frac{n}{p} - \frac{n}{q} \ge \frac{2n}{p(p+2)} \gt 1, \qquad \text{and similarly } \frac{n+1}{p} - \frac{n+1}{q} \gt 1.
```

Thus for both $`m = n`$ and $`m = n+1`$, the $`\pi(\sqrt{n+1})`$ values $`\{\lfloor m/p \rfloor : p \le \sqrt{n+1}\}`$ are pairwise distinct and strictly exceed every element of $`L(m) := \{\lfloor m/q \rfloor : \sqrt{n+1} \lt q \le m\}`$. Therefore $`h(n+1) - h(n) = \# L(n+1) - \# L(n)`$.

At most one prime $`q_0 \gt \sqrt{n+1}`$ can divide $`n+1`$.

- If $`n+1`$ is prime, then every prime $`q \in (\sqrt{n+1}, n]`$ satisfies $`\lfloor (n+1)/q \rfloor = \lfloor n/q \rfloor`$, and $`q_0 = n+1`$ contributes $`\lfloor (n+1)/(n+1) \rfloor = 1`$. For $`n \ge 8`$, Bertrand's postulate supplies a prime $`q \in (n/2, n]`$ with $`q \gt n/2 \gt \sqrt{n+1}`$ and $`\lfloor n/q \rfloor = 1`$, so $`1 \in L(n)`$, whence $`L(n+1) = L(n)`$ and $`h(n+1) - h(n) = 0`$.
- If $`n+1`$ is composite, the prime index set $`(\sqrt{n+1}, n+1] = (\sqrt{n+1}, n]`$ is unchanged, and at most one prime $`q_0`$ increments its value from $`v`$ to $`v+1`$. Changing one entry of a finite multiset changes its number of distinct elements by at most $`1`$, so $`\# L(n+1) - \# L(n) \in \{-1, 0, 1\}`$.

## Reproducible verification

Run `python3 check_erdos_912.py` in this directory (executed remotely on homelab under `nice -n 19 ionice -c3`) to verify:

- Proposition 1 and Theorem 4 exhaustively for all $`1 \le n \le 5000`$;
- Theorem 2 exact equality of $`S(N)`$ and $`\sum_r \Phi_r(N)`$ at $`N = 5000`$ ($`S(5000) = 224539`$) and monotonic decay of $`\lvert S(N) - F(N)\rvert / N^{4/3}`$ through $`N = 5 \times 10^5`$;
- Theorem 3 error $`\Delta(X)\sqrt{\log X}`$ staying bounded near $`-1.0`$ through $`X = 10^6`$.

## Attribution

Research, proofs, and verification script produced by Gemini Neon (XHigh) in a session coordinated for Cinna Davis on 24–25 December 2026. All checks are internal; no external refereeing or Lean formalization has been performed.
