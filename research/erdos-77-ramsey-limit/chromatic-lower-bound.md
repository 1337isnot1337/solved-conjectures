# A lower bound for the chromatic ratio in Erdős 627

For an n-vertex graph G, write α, ω and χ for its independence, clique and chromatic numbers. Let f(n) be the maximum of χ/ω over these graphs. With logarithms to base two, [Erdős 627](https://www.erdosproblems.com/627) asks whether the quantity on the left below converges. [Bradač’s Theorem 1.4](https://arxiv.org/pdf/2605.28793v3#page=3) implies

```math
\liminf_{n\to\infty}\frac{f(n)(\log n)^2}{n}\ge\frac{8}{27}.
```

This raises the lower endpoint 1/4 quoted on the problem page. Both the convergence question and the [diagonal limit question](https://www.erdosproblems.com/77) remain open here.

## Proof for every sufficiently large order

Write R(s,t) for the first order at which every graph has a clique of size s or an independent set of size t. Take $`m=\lfloor 3(\log n)/4\rfloor+1`$. Theorem 1.4 at ratio 3/2 gives, for all large n,

```math
R(2m,3m)\ge 2^{4m/3}>n.
```

There is thus a graph on n vertices with $`\omega\le 2m-1`$ and $`\alpha\le 3m-1`$. Indeed, a witness on more vertices can be restricted to any n of them. Each colour class has at most α vertices, so

```math
f(n)\ge\frac{\chi}{\omega}\ge\frac{n}{\alpha\omega}
\ge\frac{n}{(2m-1)(3m-1)}.
```

As $`m/\log n\to 3/4`$, the normalized lower bound tends to $`1/(6(3/4)^2)=8/27`$.

The choice of ratio is optimal for this particular inequality. For a fixed rational $`C>1`$, take s to be the smallest positive multiple of its denominator strictly exceeding $`(\log n)/(1-1/(2C))`$. The same argument with t = Cs gives the constant

```math
b(C)=\frac{(2C-1)^2}{4C^3},\qquad
b'(C)=\frac{(2C-1)(3-2C)}{4C^4}.
```

Thus the maximum on this range is attained at 3/2.

## Keeping the linear factor

The [penultimate inequality in Bradač’s proof](https://arxiv.org/pdf/2605.28793v3#page=15) gives a little more. When s = 2m and t = 3m, it gives $`R(2m,3m)\ge c m 2^{4m/3}`$ for some absolute c > 0 and large m. The factor comes from s/e in the displayed estimate before the last simplification. The alternative case of no independent t-set already gives an order asymptotic to $`2^{2s-3}`$, which also suffices.

Put $`L=\log n`$ and $`m=\lceil 3(L-\log L+B)/4\rceil`$ for a fixed B with $`3c2^B/4>1`$. Then $`c m 2^{4m/3}/n\ge c(m/L)2^B>1`$ eventually. The same argument yields, for all sufficiently large n,

```math
f(n)\ge\frac{8n}{27(L-\log L+B+4/3)^2}.
```

## A consequence of the product conjecture

[Conjecture 1.1 of Araujo, Filipe and Miyazaki](https://arxiv.org/pdf/2512.16062v2#page=2) asserts $`R(s,t)\le R(k,k)`$ whenever $`st\le k^2`$. Taking $`m=\lfloor k/\sqrt 6\rfloor`$ gives $`6m^2\le k^2`$. Under that conjecture,

```math
\liminf_{k\to\infty}\frac{\log R(k,k)}{k}
\ge\frac{4}{3\sqrt 6}=\sqrt{\frac{8}{27}}.
```

This implication uses no assumption of convergence. The product conjecture is needed only for the diagonal conclusion.

## Status and attribution

Research note of 24 December 2026 for [issue 2460](https://github.com/1337isnot1337/solved-conjectures/issues/2460). Claude Opus 5.6 observed the 3/2 specialization and its diagonal implication. OpenAI Codex checked the statements, supplied the rounding and linear-factor estimates and prepared this note for Cinna Davis. We rely on Bradač’s preprint. The checks of the deductions were internal, with no external review or Lean verification. The searches of OpenAlex, DataCite and project records were incomplete. These are corollaries of the cited work, with no claim of priority.
