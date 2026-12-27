# Smooth-part entropy bounds and subexponential tail criteria for Erdős Problem 25

For [Erdős Problem 25](https://www.erdosproblems.com/25) (in [Erdős's formulation, Section 4, p. 167](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0#page=3)), let $`D \subseteq \mathbb{N}`$ be an arbitrary set of distinct positive integers, and fix one residue $`0 \le a(q) \lt q`$ for each $`q \in D`$. Define the survivor set

```math
A := \{n \in \mathbb{N} : \forall q \in D,\ q \le n \implies n \not\equiv a(q) \pmod{q}\}.
```

Let $`G = \widehat{\mathbb{Z}} = \prod_p \mathbb{Z}_p`$ carry normalized Haar probability measure $`\mu`$, and set

```math
C_q := a(q) + qG, \qquad U := \bigcup_{q \in D} C_q, \qquad U_{\le y} := \bigcup_{\substack{q \in D \\ q \le y}} C_q, \qquad S := G \setminus U.
```

For any finite set $`A_0`$ of primes, let $`U_{A_0} := \bigcup \{C_q : q \in D,\ \mathop{\mathrm{rad}}(q) \mid \prod_{p \in A_0} p\}`$ and $`\tau_{A_0} := \mu(U \setminus U_{A_0})`$.

Since $`A \subseteq \mathbb{N} \setminus U_{\le y}`$ up to $`n \lt y`$ and $`U_{\le y}`$ is periodic of density $`\mu(U_{\le y}) \uparrow \mu(U)`$, we always have

```math
\limsup_{Y \to \infty} \frac{1}{\log Y} \sum_{\substack{n \le Y \\ n \in A}} \frac{1}{n} \le 1 - \mu(U).
```

The unrestricted question asks whether the logarithmic density of $`A`$ always exists; in particular, proving the matching lower bound $`\liminf_{Y \to \infty} (\log Y)^{-1} \sum_{n \le Y, n \in A} 1/n \ge 1 - \mu(U)`$ establishes that the logarithmic density exists and equals $`1 - \mu(U)`$. The unrestricted problem remains open.

This note proves two unconditional partial theorems that require **no** structural hypothesis on the residue map $`q \mapsto a(q)`$ (allowing arbitrary, non-affine, non-local residues with unbounded effective denominators) and **no** summability or coprimality assumption on $`D`$. Both strengthen the mutual-information method of [prime-tail.md](prime-tail.md) by noticing that the relative Rogers compression witness at a prime cut $`A_0`$ depends on the small-prime coordinates of the excluded integer **only** through the finite residue $`n \bmod s(q)`$, whose conditional entropy given the $`A_0`$-smooth part $`s(q)`$ is bounded by $`\mathbb{E}[\log s(q)]`$.

## Main partial results

**Theorem 1 (All-quotient logarithmic density under subexponential tail decay).** Let $`D \subseteq \mathbb{N}`$ and $`a : D \to \mathbb{Z}_{\ge 0}`$ with $`0 \le a(q) \lt q`$ be arbitrary. If

```math
\limsup_{y \to \infty} \frac{\log \mu(U \setminus U_{\le y})}{(\log y)^2 / \log \log y} \lt -1, \tag{1}
```

then the survivor set $`A`$ has logarithmic density, and its value is $`1 - \mu(U)`$.

(Here $`\log 0 := -\infty`$, so the case where $`\mu(U \setminus U_{\le y}) = 0`$ for some $`y`$ is included.)

**Theorem 2 (Moving-quotient first exclusions under superpolynomial prime-cut decay).** Retain the notation of Section 5 of [prime-tail.md](prime-tail.md): for each $`q \in D`$, let $`\mathcal{T}(q)`$ be the set of positive integers $`t`$ for which $`n = tq + a(q)`$ is first excluded by $`q`$, and set

```math
W_Y(q) := \sum_{\substack{t \in \mathcal{T}(q) \\ tq + a(q) \le Y}} \frac{q}{tq + a(q)}.
```

Suppose for some $`B \gt 0`$,

```math
\delta := \limsup_{Y \to \infty} \frac{1}{\log Y} \sum_{\substack{q \in D \\ q \le Y}} \frac{\min(B, W_Y(q))}{q} \gt 0.
```

Put $`\delta' := \delta / e`$. Then for every finite set $`A_0`$ of primes,

```math
\log \frac{(\delta')^2}{B \tau_{A_0}} \le \inf_{t \in (0, 1)} \frac{1}{t} \left[\log \frac{B}{\delta'} + \sum_{p \in A_0} \log \frac{1 - p^{-1}}{1 - p^{t-1}}\right]. \tag{2}
```

In particular, if $`\liminf_{y \to \infty} (\log \tau_{\{p \le y\}}) / \log y = -\infty`$ (superpolynomial decay along even a single subsequence $`y_j \to \infty`$), then for every $`B \gt 0`$,

```math
\lim_{Y \to \infty} \frac{1}{\log Y} \sum_{\substack{q \in D \\ q \le Y}} \frac{\min(B, W_Y(q))}{q} = 0,
```

and consequently for every fixed $`K \ge 1`$, the set of integers first excluded by some modulus $`q \ge n / K`$ has logarithmic density zero.

**Proposition 3 (Separation from prior hypotheses).** There exists an explicit system $`(D, a)`$ satisfying (1) (in fact $`\mu(U \setminus U_{\le y}) \le \exp(-5 (\log y)^2)`$ for all large $`y`$) with $`\mu(U) = 1/2`$, for which:
1. the non-redundant moduli $`D^* = \{q \in D : C_q \not\subseteq U_{\lt q}\}`$ include an infinite subset $`D_{\mathrm{extra}, 1} = \{2p : p \in \mathcal{P}_3\}`$ of even twice-primes with $`p \equiv 3 \pmod{4}`$, $`p \gt 5`$, satisfying $`\sum_{q \in D_{\mathrm{extra}, 1}, q \le X} 1/q \sim \frac{1}{4} \log \log X \to \infty`$ (hence $`D^*`$ is non-summable, and $`D`$ has unbounded pairwise greatest common divisors);
2. the system fails the hypotheses of all earlier criteria on `research`: finite affine templates ([AFFINE-RESIDUES.md](AFFINE-RESIDUES.md)), global and effective denominator bounds ([MULTIPRIME-RESAMPLING.md](MULTIPRIME-RESAMPLING.md), [EFFECTIVE-DENOMINATORS.md](EFFECTIVE-DENOMINATORS.md), since $`\log W_{\mathrm{eff}}(m) \ge (1 - o_{\mathbb{P}}(1)) X / 4`$ with probability $`1/2`$ under the independent geometric model), and any finite combination of the real affine rules and $`p^C`$-local rules of [prime-tail.md](prime-tail.md).

(This proposition separates hypothesis (1) from the hypotheses of the cited partial results; for the particular construction in Section 5, every odd integer automatically lies in $`A`$, so the survivor density $`1/2`$ also follows directly from the upper bound $`1 - \mu(U) = 1/2`$.)

---

## 1. Moment generating function of the smooth part

For a finite set $`A_0`$ of primes and a positive integer $`n`$, write $`n = s_{A_0}(n) d_{A_0}(n)`$ where $`s_{A_0}(n) = \prod_{p \in A_0} p^{v_p(n)}`$ is the full $`A_0`$-smooth part of $`n`$ and $`d_{A_0}(n)`$ is coprime to every prime in $`A_0`$. Let $`V = (V_p)_p`$ have independent geometric coordinates with $`\Pr(V_p \ge j) = p^{-j}`$ for $`j \ge 0`$, and put $`s_{A_0}(V) := \prod_{p \in A_0} p^{V_p}`$. For any real $`t \in (0, 1)`$, independence gives

```math
\mathbb{E}\bigl[s_{A_0}(V)^t\bigr] = \prod_{p \in A_0} \sum_{j=0}^{\infty} (1 - p^{-1}) p^{j(t-1)} = \prod_{p \in A_0} \frac{1 - p^{-1}}{1 - p^{t-1}}. \tag{3}
```

For $`\sigma \gt 1`$, let $`Q_\sigma`$ be the random positive integer with $`\Pr(Q_\sigma = n) = n^{-\sigma} / \zeta(\sigma)`$. By the Euler product, the prime valuations $`(v_p(Q_\sigma))_p`$ are mutually independent with $`\Pr(v_p(Q_\sigma) \ge j) = p^{-\sigma j}`$. In particular, $`s_{A_0}(Q_\sigma)`$ and $`d_{A_0}(Q_\sigma)`$ are independent, $`v_p(Q_\sigma)`$ is stochastically dominated by $`V_p`$ for every prime $`p`$, and hence

```math
\mathbb{E}\bigl[s_{A_0}(Q_\sigma)^t\bigr] = \prod_{p \in A_0} \frac{1 - p^{-\sigma}}{1 - p^{t-\sigma}} \le \prod_{p \in A_0} \frac{1 - p^{-1}}{1 - p^{t-1}} = \mathbb{E}\bigl[s_{A_0}(V)^t\bigr] \tag{4}
```

for every $`t \in (0, 1)`$ and $`\sigma \gt 1`$. Indeed, for fixed $`c = p^t \gt 1`$ and $`u \in (0, 1/c)`$, the derivative of $`u \mapsto (1 - u) / (1 - cu)`$ is $`(c - 1) / (1 - cu)^2 \gt 0`$, and $`p^{-\sigma} \lt p^{-1}`$.

**Lemma 1 (Asymptotic exponential moment for $`A_0 = \{p \le y\}`$).** Let $`y \to \infty`$ and let $`\alpha = \alpha(y) \to \infty`$ satisfy $`\alpha^2 / \log y \to 0`$ and $`e^\alpha / \alpha \gg \log \log y`$ (specifically, $`(\log \log y) / (e^\alpha / \alpha) \to 0`$). Set $`t = \alpha / \log y`$. Then, with $`A_y := \{p \le y\}`$,

```math
\log \mathbb{E}\bigl[s_{A_y}(V)^t\bigr] \le (1 + o(1)) \frac{e^\alpha}{\alpha}. \tag{5}
```

**Proof.** For $`y`$ sufficiently large, $`t = \alpha / \log y \lt 1/2`$, so $`p^t \lt p`$ for every prime $`p \ge 2`$. Using $`\log(1 + u) \le u`$ for $`u \ge 0`$,

```math
\log \frac{1 - p^{-1}}{1 - p^{t-1}} = \log\!\left(1 + \frac{p^t - 1}{p - p^t}\right) \le \frac{p^t - 1}{p - p^t}.
```

Set $`z := e^{2\alpha}`$. Since $`\alpha = o(\log y)`$, we have $`2 \lt z \lt y`$ for large $`y`$.

For $`p \le z`$, we have $`t \log p \le 2\alpha^2 / \log y \to 0`$, hence $`p^t - 1 \le 2 t \log p`$ eventually. Moreover, since $`p^{t-1} \le 2^{t-1} \to 1/2 \lt 2/3`$ uniformly over all primes $`p \ge 2`$, we have $`p - p^t \ge p/3`$ for all sufficiently large $`y`$. By Mertens's estimate $`\sum_{p \le z} (\log p)/p = \log z + O(1)`$,

```math
\sum_{p \le z} \frac{p^t - 1}{p - p^t} \le 6 t \sum_{p \le z} \frac{\log p}{p} \ll \frac{\alpha}{\log y} \cdot \alpha = o(1).
```

For $`z \lt p \le y`$, we have $`p^t / p \le e^\alpha / e^{2\alpha} = e^{-\alpha} = o(1)`$, so $`p - p^t = (1 - o(1)) p`$. Writing $`\theta(x) = \sum_{p \le x} \log p = x + E(x)`$, the prime number theorem gives $`|E(x)| \le \eta(z) x`$ for all $`x \ge z`$ with $`\eta(z) \to 0`$ as $`z \to \infty`$. Put $`f(x) := (x^t - 1) / (x \log x)`$ for $`x \ge 2`$. By Stieltjes integration by parts,

```math
\sum_{z \lt p \le y} \frac{p^t - 1}{p} = \int_z^y f(x)\, d\theta(x) = \int_z^y f(x)\, dx + E(y) f(y) - E(z) f(z) - \int_z^y E(x) f'(x)\, dx.
```

Writing $`f(x) = g(x) - h(x)`$ with $`g(x) = x^{t-1} / \log x`$ and $`h(x) = x^{-1} / \log x`$, both $`g'`$ and $`h'`$ are negative on $`(1, \infty)`$, with

```math
|f'(x)| \le |g'(x)| + |h'(x)| \le \frac{x^{t-2}}{\log x}\left(1 - t + \frac{1}{\log x}\right) + \frac{x^{-2}}{\log x}\left(1 + \frac{1}{\log x}\right) \le \frac{4 x^{t-2}}{\log x}
```

for $`x \ge e`$. Hence

```math
\left|\int_z^y E(x) f'(x)\, dx\right| \le 4 \eta(z) \int_z^y \frac{x^{t-1}}{\log x}\, dx.
```

By the substitution $`u = t \log x`$,

```math
\int_z^y \frac{x^{t-1}}{\log x}\, dx = \int_{t \log z}^{\alpha} \frac{e^u}{u}\, du.
```

Splitting at $`u = 1`$ and $`u = \alpha - \sqrt{\alpha}`$:
- on $`[t \log z, 1]`$, the integral is at most $`e \log(1 / (t \log z)) = e \log((\log y) / (2\alpha^2)) \le e \log \log y = o(e^\alpha / \alpha)`$;
- on $`[1, \alpha - \sqrt{\alpha}]`$, the integral is at most $`e^{\alpha - \sqrt{\alpha}} = o(e^\alpha / \alpha)`$;
- on $`[\alpha - \sqrt{\alpha}, \alpha]`$, $`1/u = (1 + o(1))/\alpha`$, so the integral is $`(1 + o(1)) e^\alpha / \alpha`$.

The boundary terms satisfy $`|E(y) f(y)| \le \eta(z) e^\alpha / \log y = o(e^\alpha / \alpha)`$ and $`|E(z) f(z)| = o(1)`$. Finally, $`\int_z^y f(x)\, dx = \int_{t \log z}^{\alpha} ((e^u - 1)/u)\, du = (1 + o(1)) e^\alpha / \alpha`$ by the same split (note $`0 \le (e^u - 1)/u \le e`$ on $`[0, 1]`$). Combining the two ranges gives (5). $`\square`$

---

## 2. Information-theoretic inequality for discrete small-prime tags

**Lemma 2 (Entropy upper bound on smooth-part tags).** Let $`A_0`$ be a finite set of primes, and let $`\nu`$ be a probability measure on pairs $`(U_{\mathrm{tag}}, W)`$ where $`U_{\mathrm{tag}} = (\Sigma, B)`$ takes values in the countable set $`\mathcal{C}_{A_0} = \{(s, b) : s \in \mathbb{N}_{A_0},\ b \in \mathbb{Z}/s\mathbb{Z}\}`$ and $`W`$ takes values in a standard Borel space $`\mathcal{W}`$. Suppose $`\pi_\Sigma`$ and $`\pi_W`$ are probability measures on $`\mathbb{N}_{A_0}`$ and $`\mathcal{W}`$ respectively, such that the joint law $`\nu_{\Sigma, W}`$ satisfies $`\nu_{\Sigma, W} \le M (\pi_\Sigma \otimes \pi_W)`$ for some real $`M \ge 1`$. Then for every $`t \in (0, 1)`$,

```math
I_\nu(U_{\mathrm{tag}}; W) \le \frac{1}{t}\left(\log M + \log \mathbb{E}_{\pi_\Sigma}\bigl[\Sigma^t\bigr]\right). \tag{6}
```

**Proof.** Since $`U_{\mathrm{tag}}`$ is discrete on the countable set $`\mathcal{C}_{A_0}`$, for each $`u \in \mathcal{C}_{A_0}`$ with $`\nu_{U_{\mathrm{tag}}}(u) \gt 0`$ we have $`\nu_{W \mid U_{\mathrm{tag}} = u} \le \nu_{U_{\mathrm{tag}}}(u)^{-1} \nu_W`$, so $`\nu_{U_{\mathrm{tag}}, W} \ll \nu_{U_{\mathrm{tag}}} \otimes \nu_W`$ automatically and the chain rule gives

```math
I_\nu(U_{\mathrm{tag}}; W) = I_\nu(\Sigma; W) + \sum_{s \in \mathbb{N}_{A_0}} \nu_\Sigma(s)\, I_\nu(B; W \mid \Sigma = s).
```

For each fixed $`s`$ with $`\nu_\Sigma(s) \gt 0`$, the conditional law $`\nu_{W \mid \Sigma = s}`$ dominates $`\nu(B = b \mid \Sigma = s)\, \nu_{W \mid \Sigma = s, B = b}`$ for every $`b \in \mathbb{Z}/s\mathbb{Z}`$. Thus $`D_{\mathrm{KL}}(\nu_{W \mid \Sigma = s, B = b} \,\|\, \nu_{W \mid \Sigma = s}) \le \log(1 / \nu(B = b \mid \Sigma = s))`$. Averaging over $`b \in \mathbb{Z}/s\mathbb{Z}`$ gives

```math
I_\nu(B; W \mid \Sigma = s) \le H_\nu(B \mid \Sigma = s) \le \log s,
```

and averaging over $`s`$ yields $`I_\nu(U_{\mathrm{tag}}; W) \le I_\nu(\Sigma; W) + \mathbb{E}_\nu[\log \Sigma]`$.

Next, let $`f = d\nu_{\Sigma, W} / d(\pi_\Sigma \otimes \pi_W) \le M`$, with marginals $`f_1 = d\nu_\Sigma / d\pi_\Sigma \le M`$ and $`f_2 = d\nu_W / d\pi_W \le M`$. All three relative entropies $`D_{\mathrm{KL}}(\nu_{\Sigma, W} \,\|\, \pi_\Sigma \otimes \pi_W)`$, $`D_{\mathrm{KL}}(\nu_\Sigma \,\|\, \pi_\Sigma)`$, and $`D_{\mathrm{KL}}(\nu_W \,\|\, \pi_W)`$ lie in $`[0, \log M]`$, and the Pythagorean identity gives

```math
I_\nu(\Sigma; W) + D_{\mathrm{KL}}(\nu_\Sigma \,\|\, \pi_\Sigma) + D_{\mathrm{KL}}(\nu_W \,\|\, \pi_W) = D_{\mathrm{KL}}(\nu_{\Sigma, W} \,\|\, \pi_\Sigma \otimes \pi_W) \le \log M.
```

In particular, $`I_\nu(\Sigma; W) + D_{\mathrm{KL}}(\nu_\Sigma \,\|\, \pi_\Sigma) \le \log M`$.

For any $`t \in (0, 1)`$ with $`Z_t := \mathbb{E}_{\pi_\Sigma}[\Sigma^t] \lt \infty`$ (if $`Z_t = \infty`$, (6) is trivial), define the tilted probability measure $`\tilde{\pi}_\Sigma(s) := s^t \pi_\Sigma(s) / Z_t`$. Nonnegativity of $`D_{\mathrm{KL}}(\nu_\Sigma \,\|\, \tilde{\pi}_\Sigma)`$ gives

```math
0 \le \sum_s \nu_\Sigma(s) \log \frac{\nu_\Sigma(s) Z_t}{s^t \pi_\Sigma(s)} = D_{\mathrm{KL}}(\nu_\Sigma \,\|\, \pi_\Sigma) + \log Z_t - t\,\mathbb{E}_\nu[\log \Sigma],
```

so $`\mathbb{E}_\nu[\log \Sigma] \le t^{-1}(D_{\mathrm{KL}}(\nu_\Sigma \,\|\, \pi_\Sigma) + \log Z_t)`$. Since $`0 \lt t \lt 1`$ and $`I_\nu(\Sigma; W) \ge 0`$, we have $`I_\nu(\Sigma; W) \le t^{-1} I_\nu(\Sigma; W)`$, hence

```math
I_\nu(U_{\mathrm{tag}}; W) \le \frac{I_\nu(\Sigma; W) + D_{\mathrm{KL}}(\nu_\Sigma \,\|\, \pi_\Sigma) + \log Z_t}{t} \le \frac{\log M + \log Z_t}{t}. \qquad \square
```

---

## 3. Proof of Theorem 1

Assume (1) holds, so there is $`c \gt 0`$ such that

```math
\mu(U \setminus U_{\le y}) \le \exp\!\left(-(1 + 2c) \frac{(\log y)^2}{\log \log y}\right) \tag{7}
```

for all sufficiently large $`y`$. Suppose for contradiction that the logarithmic density of $`A`$ fails to equal $`1 - \mu(U)`$. Since $`\limsup_{Y \to \infty} (\log Y)^{-1} \sum_{n \le Y, n \in A} n^{-1} \le 1 - \mu(U)`$, there exist $`\delta \gt 0`$ and arbitrarily large $`Y`$ such that

```math
\frac{1}{\log Y} \sum_{\substack{n \le Y \\ n \notin A}} \frac{1}{n} \ge \mu(U) + \delta. \tag{8}
```

Work along such a large $`Y`$, and define

```math
y := \left\lfloor \frac{\log Y}{(\log \log Y)^2} \right\rfloor, \qquad A_y := \{p \le y\}, \qquad \sigma := 1 + \frac{1}{\log Y}.
```

Note that $`\log y = \log \log Y - 2 \log \log \log Y + O(1) = (1 - o(1)) \log \log Y`$. Set

```math
S_0 := \exp\!\left(\frac{3 (\log y)(\log \log Y)}{\log \log \log Y}\right), \qquad L_0 := \mathop{\mathrm{lcm}}\{s \le S_0 : P^+(s) \le y\},
```

where $`P^+(s)`$ denotes the largest prime factor of $`s`$ (with $`P^+(1) = 1`$).

**Step 1 (Period size and smooth-part tail).** For each prime $`p \le y`$, the largest power $`p^e \le S_0`$ has $`e \log p \le \log S_0`$. By Chebyshev's bound $`\pi(y) \le 2 y / \log y`$ (for large $`y`$),

```math
\log L_0 \le \pi(y) \log S_0 \le \frac{6 y \log \log Y}{\log \log \log Y} \le \frac{6 \log Y}{(\log \log Y)(\log \log \log Y)} = o(\log Y). \tag{9}
```

Every modulus $`q \le y`$ is $`y`$-smooth and satisfies $`q \le y \le S_0`$, so $`q \mid L_0`$. Hence $`U_{\le y}`$ is periodic modulo $`L_0`$.

To bound $`\Pr(s_{A_y}(Q_\sigma) \gt S_0)`$, set $`\alpha_0 := \log(10 \log \log Y)`$ and $`t_0 := \alpha_0 / \log y`$. Lemma 1 and (4) give $`\log \mathbb{E}[s_{A_y}(Q_\sigma)^{t_0}] \le \log \mathbb{E}[s_{A_y}(V)^{t_0}] = (1 + o(1)) \frac{10 \log \log Y}{\log \log \log Y} = o(\log \log Y)`$. By Markov's inequality,

```math
\Pr\bigl(s_{A_y}(Q_\sigma) \gt S_0\bigr) \le S_0^{-t_0} \mathbb{E}\bigl[s_{A_y}(V)^{t_0}\bigr] = \exp\!\bigl(-(3 - o(1)) \log \log Y\bigr) \le (\log Y)^{-2.5} \tag{10}
```

for all sufficiently large $`Y`$.

**Step 2 (Isolating the excess exclusions).** Partition $`(L_0, Y]`$ into consecutive blocks $`I_m = (m L_0, (m+1) L_0]`$ for $`1 \le m \le \lfloor Y / L_0 \rfloor - 1`$, plus a final partial block of length at most $`L_0`$. Because $`U_{\le y}`$ is periodic modulo $`L_0`$, each full block $`I_m`$ contains exactly $`\mu(U_{\le y}) L_0`$ elements of $`U_{\le y}`$, each at least $`m L_0`$. Thus

```math
\sum_{\substack{L_0 \lt n \le Y \\ n \in U_{\le y}}} \frac{1}{n} \le \sum_{m=1}^{\lfloor Y / L_0 \rfloor - 1} \frac{\mu(U_{\le y}) L_0}{m L_0} + \frac{L_0}{Y - L_0} \le \mu(U_{\le y})\bigl(\log Y + O(1)\bigr) + o(1) \le \mu(U) \log Y + O(1).
```

Also $`\sum_{n \le L_0} 1/n \le 1 + \log L_0 = o(\log Y)`$ by (9). Combining this with (8), the excess set

```math
\mathcal{E}(Y) := \{n \in (L_0, Y] : n \notin A,\ n \notin U_{\le y}\}
```

satisfies $`(\log Y)^{-1} \sum_{n \in \mathcal{E}(Y)} 1/n \ge \delta - o(1) \ge \delta / 2`$ for large $`Y`$.

For each $`n \in \mathcal{E}(Y)`$, let $`q(n) \in D`$ be the least modulus in $`D`$ such that $`q(n) \le n`$ and $`n \equiv a(q(n)) \pmod{q(n)}`$. Because $`n \notin U_{\le y}`$, necessarily $`q(n) \gt y`$. Assign weight $`w(n) := n^{-\sigma} / \zeta(\sigma)`$ to each $`n \in \mathcal{E}(Y)`$. Since $`n^{-\sigma} \ge e^{-1} n^{-1}`$ for $`n \le Y`$ and $`\zeta(\sigma) \le 1 + (\sigma - 1)^{-1} = 1 + \log Y`$,

```math
\sum_{n \in \mathcal{E}(Y)} w(n) \ge \frac{1}{e (1 + \log Y)} \sum_{n \in \mathcal{E}(Y)} \frac{1}{n} \ge \frac{\delta}{3 e}
```

for large $`Y`$.

For every $`q \in D`$ with $`y \lt q \le Y`$, any $`n \in \mathcal{E}(Y)`$ with $`q(n) = q`$ has the form $`n = tq + a(q)`$ with $`1 \le t \le Y/q`$ (since $`0 \le a(q) \lt q \le n`$), so $`n \ge tq`$. Hence

```math
\sum_{\substack{n \in \mathcal{E}(Y) \\ q(n) = q}} w(n) \le \frac{q^{-\sigma}}{\zeta(\sigma)} \sum_{t=1}^{\lfloor Y \rfloor} t^{-\sigma} \le (1 + \log Y) \Pr(Q_\sigma = q). \tag{11}
```

Summing (11) over $`s_{A_y}(q) \gt S_0`$ and applying (10),

```math
\sum_{\substack{n \in \mathcal{E}(Y) \\ s_{A_y}(q(n)) \gt S_0}} w(n) \le (1 + \log Y) \Pr\bigl(s_{A_y}(Q_\sigma) \gt S_0\bigr) \le 2 (\log Y)^{-1.5} = o(1).
```

Restricting to $`\mathcal{E}'(Y) := \{n \in \mathcal{E}(Y) : s_{A_y}(q(n)) \le S_0\}`$, its total weight $`Z_Y := \sum_{n \in \mathcal{E}'(Y)} w(n)`$ satisfies $`Z_Y \ge \delta / (4 e) =: \delta_0`$ for all large $`Y`$.

**Step 3 (Probability coupling and mutual information lower bound).** Define the finite discrete probability measure $`\nu_Y`$ on pairs $`(N, Q) = (n, q(n))`$ for $`n \in \mathcal{E}'(Y)`$ by $`\nu_Y(\{(n, q(n))\}) := w(n) / Z_Y`$. Its marginals satisfy

```math
\nu_{Y, N}(n) \le \frac{1}{\delta_0} \Pr(Q_\sigma = n), \qquad \nu_{Y, Q}(q) \le M_Y \Pr(Q_\sigma = q), \qquad M_Y := \frac{1 + \log Y}{\delta_0}, \tag{12}
```

with $`\nu_Y(N \gt L_0,\ N \notin U_{\le y},\ s_{A_y}(Q) \le S_0,\ Q \gt y) = 1`$.

Set $`\Sigma := s_{A_y}(Q)`$, $`B := N \bmod \Sigma`$, $`U_{\mathrm{tag}} := (\Sigma, B)`$, and $`W := d_{A_y}(Q)`$. Define the witness event

```math
\mathcal{B}_{y, S_0} := \Bigl\{((s, b), d) : s \le S_0 \text{ is } y\text{-smooth},\ \exists d' \text{ ($y$-rough) with } sd' \in D,\ sd' \gt y,\ a(sd') \equiv b \pmod{s},\ d' \mid d\Bigr\}.
```

For every $`(n, q(n))`$ in the support of $`\nu_Y`$, writing $`q(n) = sd`$ with $`s = s_{A_y}(q(n)) \le S_0`$ and $`d = d_{A_y}(q(n))`$, we have $`sd \gt y`$ and $`n \equiv a(sd) \pmod{s}`$, so $`d' = d`$ witnesses $`\mathcal{B}_{y, S_0}`$. Thus

```math
\nu_Y\bigl((U_{\mathrm{tag}}, W) \in \mathcal{B}_{y, S_0}\bigr) = 1. \tag{13}
```

Now evaluate $`(\nu_{Y, U_{\mathrm{tag}}} \otimes \nu_{Y, W})(\mathcal{B}_{y, S_0})`$. By (12), for every $`y`$-rough integer $`d`$,

```math
\nu_{Y, W}(d) = \sum_{s \text{ ($y$-smooth)}} \nu_{Y, Q}(sd) \le M_Y \Pr\bigl(d_{A_y}(Q_\sigma) = d\bigr).
```

Because $`d_{A_y}(Q_\sigma)`$ is stochastically dominated coordinatewise by the Haar valuations $`V_{A_y^c}`$, for every fixed $`(s, b)`$ with $`s \le S_0`$,

```math
\nu_{Y, W}\bigl(\{d : ((s, b), d) \in \mathcal{B}_{y, S_0}\}\bigr) \le M_Y h_y(s, b),
```

where $`h_y(s, b) := \Pr_{V_{A_y^c}}(\exists d' \text{ ($y$-rough) with } sd' \in D,\ sd' \gt y,\ a(sd') \equiv b \pmod{s},\ d' \mid V_{A_y^c})`$. For any $`x \in G`$, writing each $`q' \in D`$ in its canonical $`A_y`$-factorization $`q' = s' d'`$ with $`s' = s_{A_y}(q')`$ and $`d' = d_{A_y}(q')`$, define

```math
g_{y, S_0}(x) := \Pr_{V_{A_y^c}}\Bigl(\exists q' \in D,\ q' \gt y,\ s_{A_y}(q') \le S_0 : x \equiv a(q') \pmod{s_{A_y}(q')},\ d_{A_y}(q') \mid V_{A_y^c}\Bigr).
```

Then $`h_y(s, n \bmod s) \le g_{y, S_0}(n)`$ whenever $`s \le S_0`$. Crucially, every $`s' \le S_0`$ with $`P^+(s') \le y`$ divides $`L_0`$, so $`g_{y, S_0}(x)`$ depends only on $`x \bmod L_0`$. Moreover, for every residue class $`r \in \{1, \dots, L_0\}`$,

```math
\Pr\bigl(Q_\sigma \equiv r \pmod{L_0},\ Q_\sigma \gt L_0\bigr) = \frac{1}{\zeta(\sigma)} \sum_{k=1}^{\infty} (r + k L_0)^{-\sigma} \le \frac{1}{\zeta(\sigma)} \sum_{k=1}^{\infty} (k L_0)^{-\sigma} = L_0^{-\sigma} \le \frac{1}{L_0}.
```

Using (12) and the support condition $`N \gt L_0, N \notin U_{\le y}`$,

```math
\mathbb{E}_{\nu_Y}\bigl[g_{y, S_0}(N)\bigr] \le \frac{1}{\delta_0} \sum_{\substack{1 \le r \le L_0 \\ [r]_{L_0} \cap U_{\le y} = \emptyset}} g_{y, S_0}(r) \cdot \frac{1}{L_0} = \frac{1}{\delta_0} \int_{x \notin U_{\le y}} g_{y, S_0}(x)\, d\mu(x).
```

We claim that $`\int_{x \notin U_{\le y}} g_{y, S_0}(x)\, d\mu(x) \le \mu(U \setminus U_{\le y})`$. Fix $`x_{A_y} \in \prod_{p \le y} \mathbb{Z}_p`$ outside $`U_{\le y}`$ (recall $`U_{\le y}`$ depends only on $`x_{A_y}`$).
- If there exists a $`y`$-smooth modulus $`q' \in D`$ with $`y \lt q' \le S_0`$ and $`x_{A_y} \equiv a(q') \pmod{q'}`$, then since $`x_{A_y} \notin U_{\le y}`$ and $`U_{\le y}`$ depends only on $`x_{A_y}`$, the entire slice $`\{(x_{A_y}, x_{A_y^c}) : x_{A_y^c} \in G_{A_y^c}\}`$ lies in $`C_{q'} \setminus U_{\le y} \subseteq U \setminus U_{\le y}`$. Hence the conditional measure satisfies $`\mu_{A_y^c}(U \setminus U_{\le y} \mid x_{A_y}) = 1 \ge g_{y, S_0}(x_{A_y})`$.
- Otherwise, every modulus $`q' = s'd' \in D`$ with $`q' \gt y`$, $`s' \le S_0`$, and $`x_{A_y} \equiv a(q') \pmod{s'}`$ has $`d' \gt 1`$ ($`y`$-rough). Because $`x_{A_y} \notin U_{\le y}`$ and $`U_{\le y}`$ depends only on $`x_{A_y}`$, any $`x_{A_y^c} \in a(q') + d' G_{A_y^c}`$ puts $`(x_{A_y}, x_{A_y^c}) \in C_{q'} \setminus U_{\le y} \subseteq U \setminus U_{\le y}`$. On the primes outside $`A_y`$, replacing each shifted cylinder $`a(q') + d' G_{A_y^c}`$ by the centered cylinder $`d' G_{A_y^c}`$ can only decrease the measure of the union: for any finite subfamily, do this one prime $`p \gt y`$ at a time (fixing all other coordinates leaves a finite union of $`p`$-adic balls, which after centering at zero become nested with measure equal to the largest ball, at most that of the original union), and pass to the countable family by monotone convergence. Thus $`g_{y, S_0}(x_{A_y}) \le \mu_{A_y^c}(U \setminus U_{\le y} \mid x_{A_y})`$.

Integrating over $`x_{A_y} \notin U_{\le y}`$ establishes the claim. Therefore

```math
(\nu_{Y, U_{\mathrm{tag}}} \otimes \nu_{Y, W})(\mathcal{B}_{y, S_0}) \le \frac{M_Y}{\delta_0} \mu(U \setminus U_{\le y}).
```

By (13) and the elementary inequality $`D_{\mathrm{KL}}(P \,\|\, Q) \ge \log(1 / Q(E))`$ whenever $`P(E) = 1`$,

```math
I_{\nu_Y}(U_{\mathrm{tag}}; W) \ge \log \frac{\delta_0}{M_Y \mu(U \setminus U_{\le y})}. \tag{14}
```

(If $`\mu(U \setminus U_{\le y}) = 0`$, then $`(\nu_{Y, U_{\mathrm{tag}}} \otimes \nu_{Y, W})(\mathcal{B}_{y, S_0}) = 0`$, which already contradicts (13) because $`\nu_{Y, (U_{\mathrm{tag}}, W)} \ll \nu_{Y, U_{\mathrm{tag}}} \otimes \nu_{Y, W}`$ on a finite space.)

**Step 4 (Comparison with Lemma 2).** Because $`q \mapsto (s_{A_y}(q), d_{A_y}(q))`$ is a bijection and $`s_{A_y}(Q_\sigma)`$, $`d_{A_y}(Q_\sigma)`$ are independent, (12) gives $`\nu_{Y, (\Sigma, W)} \le M_Y (\pi_\Sigma \otimes \pi_W)`$ where $`\pi_\Sigma = \mathrm{Law}(s_{A_y}(Q_\sigma))`$ and $`\pi_W = \mathrm{Law}(d_{A_y}(Q_\sigma))`$. Applying Lemma 2 together with (4), for every $`t \in (0, 1)`$,

```math
I_{\nu_Y}(U_{\mathrm{tag}}; W) \le \frac{1}{t}\left(\log M_Y + \log \mathbb{E}\bigl[s_{A_y}(V)^t\bigr]\right). \tag{15}
```

Choose $`\alpha := \log \log M_Y = \log \log \log Y + o(1)`$ and $`t := \alpha / \log y`$. Since $`\log y = (1 - o(1)) \log \log Y`$, we have $`\alpha^2 / \log y \to 0`$ and $`e^\alpha / \alpha = (\log M_Y) / \log \log M_Y \gg \log \log y`$. Lemma 1 gives $`\log \mathbb{E}[s_{A_y}(V)^t] = (1 + o(1)) (\log M_Y) / \log \log M_Y = o(\log M_Y)`$. Substituting into (15) and combining with (14),

```math
\log \frac{1}{\mu(U \setminus U_{\le y})} \le \log \frac{M_Y}{\delta_0} + (1 + o(1)) \frac{\log M_Y}{\log \log M_Y} \log y = (1 + o(1)) \frac{(\log y)^2}{\log \log y}.
```

For large $`Y`$, this contradicts (7). Hence the logarithmic density of $`A`$ exists and equals $`1 - \mu(U)`$. $`\square`$

---

## 4. Proof of Theorem 2

Assume that for some $`B \gt 0`$, $`\delta = \limsup_{Y \to \infty} (\log Y)^{-1} \sum_{q \in D, q \le Y} q^{-1} \min(B, W_Y(q)) \gt 0`$. Following Section 5 of [prime-tail.md](prime-tail.md), for $`\sigma \gt 1`$ set

```math
W_\sigma^{\circ}(q) := \sum_{t \in \mathcal{T}(q)} \left(\frac{q}{tq + a(q)}\right)^\sigma, \qquad Z_\sigma := \frac{1}{\zeta(\sigma)} \sum_{q \in D} q^{-\sigma} \min\bigl(B, W_\sigma^{\circ}(q)\bigr).
```

Evaluating at $`\sigma = 1 + 1/\log Y`$ along peaks realizing $`\delta`$ shows $`\limsup_{\sigma \downarrow 1} Z_\sigma \ge \delta / e = \delta'`$. Assign each first-exclusion pair $`(n, q)`$ mass $`n^{-\sigma} \zeta(\sigma)^{-1} \min(1, B / W_\sigma^{\circ}(q))`$, normalize along a sequence $`\sigma_j \downarrow 1`$ on which $`Z_{\sigma_j} \to \tilde{\delta} \ge \delta'`$, and pass to a subsequential weak limit $`\nu`$ on $`G^2`$. As established in Sections 2 and 5 of [prime-tail.md](prime-tail.md), $`\nu`$ satisfies

```math
\tilde{\delta}\, \nu_X \le \mu, \qquad \tilde{\delta}\, \nu_Q \le B \mu, \qquad \nu(X \in S) = 1. \tag{16}
```

Fix any finite set $`A_0`$ of primes. Under $`\mu`$, the valuations $`v_p(Q)`$ are almost surely finite, so by (16) the $`A_0`$-smooth part $`\Sigma := s_{A_0}(Q)`$ is $`\nu`$-almost surely a finite integer in $`\mathbb{N}_{A_0}`$. Put $`B_{\mathrm{tag}} := X \bmod \Sigma`$, $`U_{\mathrm{tag}} := (\Sigma, B_{\mathrm{tag}}) \in \mathcal{C}_{A_0}`$, and $`W := (v_p(Q))_{p \notin A_0} \in \mathbb{Z}_{\ge 0}^{A_0^c}`$.

For each $`(s, b) \in \mathcal{C}_{A_0}`$, the event $`\{\Sigma = s,\ X \equiv b \pmod{s}\}`$ is clopen in $`G^2`$. Let $`\mathcal{D}_{s, b} := \{d' \text{ ($A_0$-rough)} : sd' \in D,\ a(sd') \equiv b \pmod{s}\}`$, and define

```math
\mathcal{B}_{A_0}^* := \bigl\{((s, b), w) \in \mathcal{C}_{A_0} \times \mathbb{Z}_{\ge 0}^{A_0^c} : \exists d' \in \mathcal{D}_{s, b} \text{ with } d' \mid w\bigr\}.
```

By the Euler-product domination argument of Section 2 (equation (4)) and Section 5 of [prime-tail.md](prime-tail.md), for each fixed cell $`(s, b)`$ the limiting mass off $`M_j = \{\exists d' \in \mathcal{D}_{s, b},\ d' \le j : d' \mid W\}`$ is at most $`(B / \tilde{\delta})(\Pr(M) - \Pr(M_j)) \to 0`$ as $`j \to \infty`$. Summing over the countable set $`\mathcal{C}_{A_0}`$ yields $`\nu((U_{\mathrm{tag}}, W) \in \mathcal{B}_{A_0}^*) = 1`$.

Under the product of marginals $`\nu_{U_{\mathrm{tag}}} \otimes \nu_W`$, (16) gives $`\nu_W \le (B / \tilde{\delta}) \mu_W`$, where $`\mu_W`$ is the Haar valuation law on $`A_0^c`$. Hence

```math
(\nu_{U_{\mathrm{tag}}} \otimes \nu_W)(\mathcal{B}_{A_0}^*) \le \frac{B}{\tilde{\delta}} \mathbb{E}_\nu\bigl[h_{A_0}(\Sigma, X \bmod \Sigma)\bigr],
```

where $`h_{A_0}(s, b) := \mu_W(\exists d' \in \mathcal{D}_{s, b} : d' \mid W)`$. Writing each $`q' \in D`$ in its canonical $`A_0`$-factorization $`q' = s_{A_0}(q') d_{A_0}(q')`$, for every $`(x, q)`$ with $`x \in S \subseteq G \setminus U_{A_0}`$ and finite $`s = s_{A_0}(q)`$ we have $`h_{A_0}(s, x \bmod s) \le g_{A_0}(x_{A_0})`$, where $`g_{A_0}(x_{A_0}) := \mu_W(\exists q' \in D : x_{A_0} \equiv a(q') \pmod{s_{A_0}(q')},\ d_{A_0}(q') \mid W)`$. Relative Rogers compression (equation (1) of [prime-tail.md](prime-tail.md)) gives $`\int_{x \notin U_{A_0}} g_{A_0}(x_{A_0})\, d\mu(x) \le \tau_{A_0}`$. Using $`\tilde{\delta} \nu_X \le \mu`$ and $`\nu(X \in S) = 1`$,

```math
(\nu_{U_{\mathrm{tag}}} \otimes \nu_W)(\mathcal{B}_{A_0}^*) \le \frac{B \tau_{A_0}}{\tilde{\delta}^2} \le \frac{B \tau_{A_0}}{(\delta')^2},
```

so

```math
I_\nu(U_{\mathrm{tag}}; W) \ge \log \frac{(\delta')^2}{B \tau_{A_0}}.
```

On the other hand, under Haar measure $`\mu`$, $`\Sigma = s_{A_0}(Q)`$ and $`W = (v_p(Q))_{p \notin A_0}`$ are independent, and (16) gives $`\nu_{\Sigma, W} \le (B / \tilde{\delta})(\mu_\Sigma \otimes \mu_W) \le (B / \delta')(\mu_\Sigma \otimes \mu_W)`$. Applying Lemma 2 with $`M = B / \delta'`$ and (3) proves (2).

For the corollary, take $`A_0 = \{p \le y\}`$ and $`t = 1 / \log y`$ (for $`y \ge 3`$). Then $`p^t \le e`$ for all $`p \le y`$, and $`\sum_{p \le y} \log((1 - p^{-1}) / (1 - p^{t-1})) = O(1)`$ (for $`p \ge 5`$, $`(p^t - 1)/(p - p^t) \le 4 e t (\log p)/p`$, whose sum over $`p \le y`$ is bounded by $`O(1)`$ via Mertens's estimate). Thus (2) implies $`\log(1/\tau_{\{p \le y\}}) \le C(\delta, B) \log y + O_{\delta, B}(1)`$ for all $`y \ge 3`$, contradicting $`\liminf_{y \to \infty} (\log \tau_{\{p \le y\}}) / \log y = -\infty`$. The bounded-quotient consequence for $`q \ge n/K`$ follows by taking $`B = 1 + \log K`$, since every modulus $`q`$ contributing to first exclusions with $`q \ge n/K`$ has those quotients in $`\{1, \dots, K\}`$ with reciprocal sum at most $`B`$. $`\square`$

---

## 5. Proof of Proposition 3 (Separating example)

We construct an explicit system $`(D, a)`$ satisfying (1) while escaping every earlier criterion.

Let $`\mathcal{P}_1 := \{p \text{ prime} : p \equiv 1 \pmod{4},\ p \gt 5\}`$ and $`\mathcal{P}_3 := \{p \text{ prime} : p \equiv 3 \pmod{4},\ p \gt 5\}`$. Enumerate $`\mathcal{P}_1`$ in increasing order as $`q_1 \lt q_2 \lt \dots`$ (so $`q_1 = 13`$, and $`\gcd(m_b, q_i) = 1`$ for every $`m_b \in \mathcal{M}`$ and $`i \ge 1`$). Let $`\mathcal{M}`$ be the increasing enumeration of all integers of the form $`2^a 3^b 5^c`$ with $`a \ge 1`$ and $`b, c \ge 0`$, written $`m_1 \lt m_2 \lt \dots`$.

Define the tower family $`D_{\mathrm{tower}}`$ as the disjoint union of four subfamilies:
1. $`2^r`$ ($`r \ge 2`$), with $`a(2^r) := 2^{r-1}`$;
2. $`2 \cdot 3^r`$ and $`4 \cdot 3^r`$ ($`r \ge 1`$), with $`a(2 \cdot 3^r) \equiv 0 \pmod{2}`$, $`a(2 \cdot 3^r) \equiv 3^{r-1} \pmod{3^r}`$, and $`a(4 \cdot 3^r) \equiv 0 \pmod{4}`$, $`a(4 \cdot 3^r) \equiv 2 \cdot 3^{r-1} \pmod{3^r}`$;
3. $`d_b \cdot 5^r`$ ($`r \ge 1`$, $`1 \le b \le 4`$), where $`(d_1, d_2, d_3, d_4) = (2, 4, 6, 12)`$, with $`a(d_b \cdot 5^r) \equiv 0 \pmod{d_b}`$ and $`a(d_b \cdot 5^r) \equiv b \cdot 5^{r-1} \pmod{5^r}`$;
4. $`m_b \cdot q_i^r`$ ($`i \ge 1`$, $`r \ge 1`$, $`1 \le b \le q_i - 1`$), with $`a(m_b \cdot q_i^r) \equiv 0 \pmod{m_b}`$ and $`a(m_b \cdot q_i^r) \equiv b \cdot q_i^{r-1} \pmod{q_i^r}`$ (unique modulo $`m_b q_i^r`$ by the Chinese remainder theorem, since $`\gcd(m_b, q_i) = 1`$).

All moduli in $`D_{\mathrm{tower}}`$ are pairwise distinct: the largest prime factor uniquely identifies which of (1)–(4) (and which $`q_i`$) a modulus belongs to, its exponent uniquely determines $`r`$, and the remaining quotient uniquely determines $`b`$. Furthermore, every modulus in $`D_{\mathrm{tower}}`$ is even with an even excluded residue, so $`C_q \subseteq [0]_2`$ for all $`q \in D_{\mathrm{tower}}`$. Also, for every $`q \in D_{\mathrm{tower}}`$, the residue $`a(q)`$ is nonzero modulo the full power of the largest prime factor of $`q`$, so $`0 \notin U(D_{\mathrm{tower}})`$.

Now define two additional subfamilies supported on $`\mathcal{P}_3`$:
- Let $`D_{\mathrm{extra}, 1} := \{2p : p \in \mathcal{P}_3\}`$. For each $`q = 2p \in D_{\mathrm{extra}, 1}`$, choose $`a(2p) \in [0, 2p)`$ uniquely by the Chinese remainder theorem so that $`a(2p) \equiv 0 \pmod{2}`$ and $`a(2p) \equiv \lfloor \sqrt{p} \rfloor \pmod{p}`$.
- For each integer $`e \ge 1`$, let $`t_e`$ be the least prime strictly exceeding $`7^{e+1}`$, and let $`\mathcal{Q}_e := \{p \in \mathcal{P}_3 : p \gt (e + 4)^2,\ p \neq t_e\}`$ (so every $`p \in \mathcal{Q}_e`$ satisfies $`p \ge 25 \gt 7`$). Set
```math
D_{\mathrm{extra}, 2} := \bigl\{2 \cdot 7^e \cdot p : e \ge 1,\ p \in \mathcal{Q}_e\bigr\}.
```
For each $`q = 2 \cdot 7^e \cdot p \in D_{\mathrm{extra}, 2}`$, define $`\iota_e(p) := (p \bmod t_e) \bmod 7^{e-1} \in \{0, 1, \dots, 7^{e-1} - 1\}`$ (taking $`p \bmod t_e \in \{0, 1, \dots, t_e - 1\}`$), and choose $`a(q) \in [0, q)`$ uniquely by the Chinese remainder theorem so that
```math
a(q) \equiv 0 \pmod{2}, \qquad a(q) \equiv 7 \iota_e(p) \pmod{7^e}, \qquad a(q) \equiv -e \pmod{p}.
```

The three families $`D_{\mathrm{tower}}`$, $`D_{\mathrm{extra}, 1}`$, and $`D_{\mathrm{extra}, 2}`$ are pairwise disjoint (elements of $`D_{\mathrm{tower}}`$ have no prime factor in $`\mathcal{P}_3`$, elements of $`D_{\mathrm{extra}, 1}`$ have exactly one prime factor in $`\mathcal{P}_3`$ to exponent $`1`$, and elements of $`D_{\mathrm{extra}, 2}`$ have $`v_7(q) = e \ge 1`$ together with a unique prime factor $`p \in \mathcal{P}_3 \setminus \{7\}`$), and every pair $`(e, p)`$ determines a unique modulus in $`D_{\mathrm{extra}, 2}`$. Put $`D := D_{\mathrm{tower}} \cup D_{\mathrm{extra}, 1} \cup D_{\mathrm{extra}, 2}`$.

**Verification of (1).** Every $`q \in D`$ has $`C_q \subseteq [0]_2`$, so $`U \subseteq [0]_2`$ and $`\mu(U) \le 1/2`$. Fix a large real $`y`$.
- Let $`e_2 := \lfloor \log_2 y \rfloor`$, $`e_3 := \lfloor \log_3(y/4) \rfloor`$, $`e_5 := \lfloor \log_5(y/12) \rfloor`$. By induction on $`r`$, the moduli in (1) up to $`y`$ cover $`[0]_2 \setminus [0]_{2^{e_2}}`$; inside $`[0]_{2^{e_2}}`$, every integer is divisible by $`4`$, so the moduli in (2) up to $`y`$ cover $`[0]_{2^{e_2}} \setminus [0]_{2^{e_2} 3^{e_3}}`$; inside $`[0]_{2^{e_2} 3^{e_3}}`$, every integer is divisible by $`12`$, so the moduli in (3) up to $`y`$ cover $`[0]_{2^{e_2} 3^{e_3}} \setminus [0]_{2^{e_2} 3^{e_3} 5^{e_5}}`$.
- Count elements of $`\mathcal{M}`$ at most $`y^{1/4}`$: any $`2^a 3^b 5^c`$ with $`1 \le a \le \lfloor \frac{\log y}{12 \log 2} \rfloor`$, $`0 \le b \le \lfloor \frac{\log y}{12 \log 3} \rfloor`$, $`0 \le c \le \lfloor \frac{\log y}{12 \log 5} \rfloor`$ lies in $`\mathcal{M}`$, is at most $`y^{1/4}`$, and divides $`2^{e_2} 3^{e_3} 5^{e_5}`$ for large $`y`$. The number of such triples is $`\asymp (\log y)^3`$.
- Set $`k := \lfloor 20 \log y \rfloor`$. By the prime number theorem in arithmetic progressions, $`q_k \sim 2 k \log k \sim 40 (\log y)(\log \log y) \ll (\log y)^3`$. Hence for large $`y`$, every $`m_b`$ with $`1 \le b \le q_k - 1`$ satisfies $`m_b \le y^{1/4}`$ and $`m_b \mid 2^{e_2} 3^{e_3} 5^{e_5}`$.
- For each $`1 \le i \le k`$, set $`f_i := \lfloor \log_{q_i}(y^{3/4}) \rfloor`$. Then for every $`1 \le r \le f_i`$ and $`1 \le b \le q_i - 1`$, we have $`m_b q_i^r \le y^{1/4} \cdot y^{3/4} = y`$. Inside $`[0]_{2^{e_2} 3^{e_3} 5^{e_5}}`$, every element is divisible by $`m_b`$, so the moduli in (4) up to $`y`$ cover all of $`[0]_{2^{e_2} 3^{e_3} 5^{e_5}}`$ except $`[0]_{M(y)}`$, where $`M(y) := 2^{e_2} 3^{e_3} 5^{e_5} \prod_{i=1}^k q_i^{f_i}`$.
- For large $`y`$, each factor satisfies $`q_i^{f_i} \ge y^{3/4} / q_k \ge y^{1/2}`$. Therefore

```math
\mu(U \setminus U_{\le y}) \le \mu\bigl([0]_2 \setminus U_{\le y}\bigr) \le \frac{1}{M(y)} \le y^{-k/2} \le \exp\!\bigl(-5 (\log y)^2\bigr).
```

Since $`\mu(U_{\le y}) \ge 1/2 - \exp(-5(\log y)^2)`$, we also have $`\mu(U) = 1/2`$, and (1) holds. Theorem 1 therefore proves that $`A`$ has logarithmic density $`1/2`$.

**Verification of separation.**
1. *Non-redundancy and divergence:* For any $`q \in D_{\mathrm{extra}, 1} \cup D_{\mathrm{extra}, 2}`$, let $`M_0(q)`$ be the product of $`2^{u_2} 3^{u_3} 5^{u_5}`$ and $`q_i^{w_i}`$ over all $`q_i \in \mathcal{P}_1`$ with $`q_i \le q`$, taking each exponent ($`u_2, u_3, u_5`$ and every $`w_i`$) strictly larger than the maximum exponent of that prime occurring in $`D_{\mathrm{tower}} \cap [1, q]`$. Because every modulus in $`D_{\mathrm{tower}} \cap [1, q]`$ excludes a residue nonzero modulo the full power of its largest prime factor, $`[0]_{M_0(q)} \cap U(D_{\mathrm{tower}} \cap [1, q]) = \emptyset`$.
   - If $`q = 2 \cdot 7 = 14`$, then $`x \equiv 0 \pmod{M_0(14)}`$ and $`x \equiv 2 \pmod{7}`$ lies in $`C_{14} \setminus U_{\lt 14}`$ since $`14`$ is the smallest modulus outside $`D_{\mathrm{tower}}`$.
   - If $`q = 2p \in D_{\mathrm{extra}, 1}`$ with $`p \gt 7`$, choose $`x`$ by the Chinese remainder theorem so that $`x \equiv 0 \pmod{M_0(2p)}`$, $`x \equiv 0 \pmod{7}`$, $`x \equiv \lfloor \sqrt{p} \rfloor \pmod{p}`$, and $`x \equiv 0 \pmod{p'}`$ for all other $`p' \in \mathcal{P}_3 \setminus \{7, p\}`$ with $`p' \lt p`$. Then $`x \in C_{2p}`$; it avoids $`2 \cdot 7`$ since $`a(14) \equiv 2 \not\equiv 0 \pmod{7}`$; it avoids every smaller $`2p'`$ since $`a(2p') \equiv \lfloor \sqrt{p'} \rfloor \not\equiv 0 \pmod{p'}`$; and it avoids every $`2 \cdot 7^{e'} p' \lt 2p`$ (whether $`p' = p`$ is impossible since $`2 \cdot 7^{e'} p \gt 2p`$, or $`p' \neq p`$) because $`a(2 \cdot 7^{e'} p') \equiv -e' \not\equiv 0 \pmod{p'}`$ as $`1 \le e' \lt (e'+4)^2 \lt p'`$.
   - If $`q = 2 \cdot 7^e \cdot p \in D_{\mathrm{extra}, 2}`$, choose $`x`$ by the Chinese remainder theorem so that $`x \equiv 0 \pmod{M_0(q)}`$, $`x \equiv 7\iota_e(p) \pmod{7^e}`$, $`x \equiv -e \pmod{p}`$, and $`x \equiv 0 \pmod{p'}`$ for all other $`p' \in \mathcal{P}_3 \setminus \{7, p\}`$ with $`p' \le q`$. Then $`x \in C_q`$; it avoids $`2 \cdot 7`$ because $`7 \mid x`$ while $`a(14) \equiv 2 \pmod{7}`$; it avoids $`2p`$ because $`p \gt (e+4)^2`$ implies $`1 \le \lfloor \sqrt{p} \rfloor \lt p - e`$ so $`-e \not\equiv \lfloor \sqrt{p} \rfloor \pmod{p}`$; it avoids every $`2 \cdot 7^{e'} p`$ with $`1 \le e' \lt e`$ because $`0 \lt e - e' \lt p`$; and it avoids every smaller $`2p'`$ and $`2 \cdot 7^{e'} p'`$ ($`p' \neq p`$) because $`x \equiv 0 \pmod{p'}`$ while their excluded residues modulo $`p'`$ are nonzero.
   Hence every element of $`D_{\mathrm{extra}, 1} \cup D_{\mathrm{extra}, 2}`$ belongs to $`D^*`$. By Dirichlet's theorem, $`\sum_{2p \le X, p \in \mathcal{P}_3} 1/(2p) \sim \frac{1}{4} \log \log X \to \infty`$, so $`D^*`$ is non-summable; also $`D`$ has unbounded pairwise greatest common divisors.
2. *Effective denominators:* For every $`q = 2p \in D_{\mathrm{extra}, 1}`$, since $`2 \mid a(2p)`$ and $`p \nmid a(2p)`$, the decomposition $`q = d_q w_q`$, $`a(q) = d_q r_q`$ with $`\gcd(r_q, w_q) = 1`$ from [EFFECTIVE-DENOMINATORS.md](EFFECTIVE-DENOMINATORS.md) has $`d_{2p} = 2`$ and reduced denominator $`w_{2p} = p`$. Under the independent geometric valuation model on primes up to $`X`$, on the event $`2 \mid m`$ (which has probability $`1/2`$), every $`p \in \mathcal{P}_3`$ with $`2p \le X`$ and $`p \nmid m`$ divides $`W_{\mathrm{eff}}(m)`$. Because the indicators $`\mathbf{1}_{p \nmid m}`$ are independent with probabilities $`1 - 1/p`$, the prime number theorem in arithmetic progressions and Chebyshev's inequality give, conditional on $`2 \mid m`$,
```math
\log W_{\mathrm{eff}}(m) \ge \sum_{\substack{p \in \mathcal{P}_3 \\ 2p \le X}} \mathbf{1}_{p \nmid m} \log p = \bigl(1 - o_{\mathbb{P}}(1)\bigr) \frac{X}{4}.
```
(Conversely, every tower denominator is a prime $`\le X / 2`$ and every extra denominator divides $`7^e p`$ with $`p \le X / 2`$ and $`7^e \le X`$, so $`\log W_{\mathrm{eff}}(m) \le \theta(X / 2) + O(\log X) = (1 + o(1)) X / 2`$, while for odd $`m`$ we have $`\log W_{\mathrm{eff}}(m) = 0`$ since every $`d_q`$ is even; combining the upper bound with the tower moduli $`2 q_i`$ gives $`\log W_{\mathrm{eff}}(m) = (1 + o_{\mathbb{P}}(1)) X / 2`$ conditional on $`2 \mid m`$.) In particular, $`\Pr(\log W_{\mathrm{eff}}(m) \ge X / 8) \to 1/2 \neq 0`$, violating the $`o(\sqrt{\log \log X}\, \log \log \log X)`$ threshold of both [MULTIPRIME-RESAMPLING.md](MULTIPRIME-RESAMPLING.md) and [EFFECTIVE-DENOMINATORS.md](EFFECTIVE-DENOMINATORS.md).
3. *Real affine rules:* Suppose $`D_{\mathrm{extra}, 1}`$ were covered by finitely many real affine rules $`a(q) = \lfloor \alpha_r q + \beta_r \rfloor \bmod q`$ ($`1 \le r \le L_{\mathrm{aff}}`$, with $`0 \le \alpha_r \lt 1`$). For every $`p \in \mathcal{P}_3`$, $`a(2p) \in \{\lfloor \sqrt{p} \rfloor,\ p + \lfloor \sqrt{p} \rfloor\}`$, so $`a(2p)/(2p)`$ approaches only $`0`$ or $`1/2`$. Any rule with $`\alpha_r \notin \{0, 1/2\}`$ can match only finitely many $`p`$. Any rule with $`\alpha_r \in \{0, 1/2\}`$ produces $`a(2p) \bmod p = O(1)`$ (bounded distance from $`0 \pmod{p}`$), whereas $`\lfloor \sqrt{p} \rfloor \to \infty`$ with $`\lfloor \sqrt{p} \rfloor = o(p)`$, so it also matches only finitely many $`p`$. Thus $`(D, a)`$ escapes both [AFFINE-RESIDUES.md](AFFINE-RESIDUES.md) and Section 3 of [prime-tail.md](prime-tail.md).
4. *Local prime-power rules and mixed affine-local lists:* Suppose $`D`$ were covered by a finite list combining $`L_{\mathrm{aff}}`$ real affine rules $`q \mapsto \lfloor \alpha_r q + \beta_r \rfloor \bmod q`$ ($`0 \le \alpha_r \lt 1`$, $`\beta_r \in \mathbb{R}`$) and $`L_{\mathrm{loc}}`$ systems of $`p^C`$-local rules as in Section 4 of [prime-tail.md](prime-tail.md) for some fixed $`C \ge 1`$. Choose $`e \ge C`$ large enough that $`7^{e-1} - 1 \gt L_{\mathrm{loc}}`$ and $`e \gt |\beta_r| + 1`$ for every $`1 \le r \le L_{\mathrm{aff}}`$.
   - First, at this fixed $`e`$, no affine rule in the list can match infinitely many $`q = 2 \cdot 7^e \cdot p \in D_{\mathrm{extra}, 2}`$. Indeed, if $`\alpha_r = 0`$, then for $`p \gt 2e`$ we have $`\lfloor \beta_r \rfloor \bmod q \equiv \lfloor \beta_r \rfloor \pmod{p}`$, which cannot be congruent to $`-e \pmod{p}`$ because $`|\lfloor \beta_r \rfloor| \lt e`$. If $`0 \lt \alpha_r \lt 1`$, then for all sufficiently large $`p`$ we have $`0 \le \lfloor \alpha_r q + \beta_r \rfloor \lt q`$; matching $`a(q) \in [0, q)`$ with $`a(q) \equiv -e \pmod{p}`$ means $`\lfloor 2 \cdot 7^e \alpha_r p + \beta_r \rfloor = k p - e`$ for some $`k \in \{1, \dots, 2 \cdot 7^e\}`$. If this held for infinitely many $`p`$, some fixed $`k`$ would occur infinitely often; dividing $`kp - e \le 2 \cdot 7^e \alpha_r p + \beta_r \lt kp - e + 1`$ by $`p`$ forces $`2 \cdot 7^e \alpha_r = k`$, and substituting back yields $`\lfloor \beta_r \rfloor = -e`$, contradicting $`e \gt |\beta_r| + 1`$.
   - Second, for the prime power $`7^e`$, each of the $`L_{\mathrm{loc}}`$ local rules determines $`a(q) \bmod 7^e`$ from $`q \bmod N_m`$ (or more generally from the valuations and finite unit precision at primes $`\le 7^C`$) for integers $`N_m`$ whose prime factors are all at most $`7^C`$. Set $`N := \mathop{\mathrm{lcm}}(4, N_1, \dots, N_{L_{\mathrm{loc}}})`$. Since $`t_e \gt 7^{e+1} \gt 7^C`$, we have $`\gcd(N, t_e) = 1`$. For each $`j \in \{1, \dots, 7^{e-1} - 1\}`$, since $`1 \le j \lt t_e`$ is coprime to $`t_e`$, the Chinese remainder theorem and Dirichlet's theorem supply infinitely many primes $`p \in \mathcal{Q}_e`$ with $`p \gt 7^C`$, $`p \equiv -1 \pmod{N}`$ (hence $`p \equiv 3 \pmod{4}`$), and $`p \equiv j \pmod{t_e}`$. Deleting the finitely many $`p`$ covered by the $`L_{\mathrm{aff}}`$ affine rules still leaves at least one prime $`p_j`$ for every $`j \in \{1, \dots, 7^{e-1} - 1\}`$. All resulting moduli $`q_j^* = 2 \cdot 7^e \cdot p_j \in D_{\mathrm{extra}, 2}`$ share the same valuations at all primes $`\le 7^C`$ and the same residue $`-2 \cdot 7^e \pmod{N}`$, so the $`L_{\mathrm{loc}}`$ local rules can produce at most $`L_{\mathrm{loc}}`$ distinct residues modulo $`7^e`$, contradicting the $`7^{e-1} - 1 \gt L_{\mathrm{loc}}`$ distinct values $`7 j \bmod 7^e`$ realized by $`a(q_j^*)`$. $`\square`$

---

## 6. Scope, limits, and context

- **Scope:** Theorem 1 settles the full logarithmic density of $`A`$ (including all unbounded quotients) whenever $`\mu(U \setminus U_{\le y}) \le \exp(-(1 + c)(\log y)^2 / \log \log y)`$. Theorem 2 settles all moving quotient ranges of bounded reciprocal sum whenever $`\tau_{\{p \le y\}}`$ decays superpolynomially along any subsequence.
- **Open gap:** The unrestricted Erdős Problem 25 remains open. Systems whose tail $`\tau_{\{p \le y\}}`$ decays polynomially or slower in $`y`$ (such as $`y^{-c}`$ or $`(\log y)^{-c}`$) are not excluded by the single-cut mutual information bound, because $`\mathbb{E}_\mu[\log s_{A_y}(Q)] \sim \log y`$ permits up to $`\Omega(\log y)`$ nats of encoding between $`X \bmod s_{A_y}(Q)`$ and $`V_{A_y^c}`$.
- **Verification and review:** Purely analytic written proof; no Lean formalization or numerical computation is used. Lemmas 1–2, Theorems 1–2, and the revisions of Proposition 3 received static mathematical review from `codex.934a7e8c6fbd8e5d` (campaign mail receipts 42405, 42414, 42415, 42458, resolving all blocking issues on SHA-256 `dcab95d3cd254439eb147737fe0d1be7fc4fff01da0711b5637442fe24b2135a`, followed by the precision refinements suggested in receipt 42458). The second extra family $`D_{\mathrm{extra}, 2}`$ in Proposition 3 incorporated a construction suggestion from `codex.934a7e8c6fbd8e5d` (receipt 42415) and is collaborative rather than independently reviewed. Literature novelty was checked separately against the prior `research/erdos-25-delayed-congruences/` notes and public references.
