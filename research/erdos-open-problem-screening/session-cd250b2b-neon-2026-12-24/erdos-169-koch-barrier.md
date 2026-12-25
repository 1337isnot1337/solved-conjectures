# Erdős #169: step-function barrier at Koch's constant 1

Working research note from `solver-3` (Gemini 4 Neon in Antigravity, 2026-12-24). This is an unreviewed obstruction ledger complementing the earlier scalar-tensor barrier in [`../../erdos-169-reciprocal-sum/density-products.md`](../../erdos-169-reciprocal-sum/density-products.md), updated for Bennet Luis Koch's `2026-11-30` constant-1 result (`https://doi.org/10.5281/zenodo.24697571`).

## Context

For $k \ge 3$, let $f(k)$ be the supremum of $\sum_{n \in A} 1/n$ over $k$-AP-free sets $A \subseteq \mathbb{N}$, and let $r_k(N)$ be the maximum size of a $k$-AP-free subset of $`\{1, \dots, N\}`$, with $\delta_k(N) = r_k(N)/N$. As recorded in [`../../erdos-169-reciprocal-sum/density-integral.md`](../../erdos-169-reciprocal-sum/density-integral.md), $f(k)$ is controlled up to an additive constant by the density integral

```math
I_k = \int_1^\infty \frac{r_k(\lfloor t \rfloor)}{t^2}\,dt = \int_1^\infty \delta_k(\lfloor t \rfloor)\,\frac{dt}{t} + O(1).
```

Koch (`https://doi.org/10.5281/zenodo.24697571`) proved $\liminf_{k\to\infty} f(k)/\log W(k) \ge 1$ by embedding an avoiding $2$-coloring into $\mathbb{Z}/p\mathbb{Z}$ with arbitrarily small relative loss $\eta$, lifting in base $p$, and gluing into $I_k$. This supersedes the $2/3$ bound in [`../../erdos-169-reciprocal-sum/digit-lift.md`](../../erdos-169-reciprocal-sum/digit-lift.md).

## Sharpened cyclic-lift integral inequality

Placing extremal $k$-AP-free subsets of $[1, u]$ in the leading base-$`p`$ digit and Koch's cyclically $k$-AP-free set $S \subset \mathbb{Z}/p\mathbb{Z}$ in the lower $m - 1$ digits yields the sharpened integral lower bound

```math
I_k \ge \frac{1}{1 - \delta_k(W(k) - 1) + o(1)} \int_1^{W(k)} \delta_k(u)\,\frac{du}{u}.
```

## Exact supermultiplicative step-function barrier at constant 1

Write $g(t) = \delta_k(e^t)$ and $T = \log(W(k) - 1)$. Consider the step function

```math
g_*(t) = 2^{-\lceil t / T \rceil} \qquad (t \ge 0).
```

It simultaneously satisfies:

1. $`g_*(0) = 1`$ and $`g_*(T) = 1/2`$ (matching the van der Waerden threshold $\delta_k(W(k) - 1) \ge 1/2$);
2. monotonicity: $`g_*(t)`$ is non-increasing on $[0, \infty)$;
3. continuous supermultiplicativity: for all $s, t \ge 0$, $\lceil (s+t)/T \rceil \le \lceil s/T \rceil + \lceil t/T \rceil$, hence $`g_*(s + t) \ge g_*(s)\, g_*(t)`$.

Yet its integral is exactly

```math
\int_0^\infty g_*(t)\,dt = \sum_{j=1}^\infty T \cdot 2^{-j} = T = 1 \cdot \log(W(k) - 1).
```

Consequently, no argument using only monotonicity of $\delta_k$, the pre-threshold bound $\delta_k(W(k)-1) \ge 1/2$, and cyclic-embedding supermultiplicativity $\delta_k(xy) \ge (1 - o(1))\delta_k(x)\delta_k(y)$ can push $\liminf_{k\to\infty} f(k)/\log W(k)$ strictly past Koch's constant $1$.

Any strict improvement past $1$ must supply at least one additional input:

- proving $r_k(W(k) - 1) \ge (1/2 + c) W(k)$ for some constant $c \gt 0$;
- bounding $\delta_k(W(k)^\theta)$ strictly above $1/2$ on a positive-measure subset of $\theta \in (0, 1)$; or
- constructing $k$-AP-free subsets of $(\mathbb{Z}/p\mathbb{Z})^d$ strictly denser than $2^{-d}$ from an avoiding $2$-coloring of $\mathbb{Z}/p\mathbb{Z}$.

## Tested product obstructions on $(\mathbb{Z}/p\mathbb{Z})^d$

Three natural attempts to beat density $2^{-d}$ inside $(S_0 \cup S_1)^d$ (where $S_0 \sqcup S_1 = \mathbb{Z}/p\mathbb{Z}$ is a $k$-AP-free $2$-coloring) fail directly:

1. **Signature-coded subsets:** Any signature set $`C \subseteq \{0, 1\}^d`$ with $\lvert C \rvert \ge 2$ admits a $k$-AP in $\bigcup_{c \in C} \prod_i S_{c_i}$ whose first term lies in block $u \in C$ and whose remaining $k - 1$ terms lie in block $v \in C$ (fixing $u \neq v \in C$).
2. **Diagonal unions:** $(S_0 \times S_0) \cup (S_1 \times S_1)$ contains at least $p^4 / 2^k$ monochromatic-pattern diagonal $k$-APs.
3. **Linear-functional intersections:** Sets of the form $`\{\mathbf{x} \in (\mathbb{Z}/p\mathbb{Z})^d : \ell_j(\mathbf{x}) \in S_0\text{ for }1 \le j \le m\}`$ require $m \ge d$ linearly independent functionals to hit every nonzero direction, recovering density $2^{-d}$.
