# G1. Integral test for sites with a prescribed number of visits

Use independent fair bits indexed by $`\mathbb N=\{0,1,\ldots\}`$ with their product probability measure. Start the integer walk at $`S_0=0`$. Bit $`i`$ gives the increment from time $`i`$ to $`i+1`$, with true giving $`+1`$ and false giving $`-1`$. Write $`C_n(k)`$ for the number of distinct sites visited exactly $`k`$ times among $`S_0,\ldots,S_n`$, including both endpoints.

For every $`g:\mathbb R\to\mathbb R`$ for which there exist reals $`a,b>0`$ and $`T\ge3`$ such that $`g`$ is nondecreasing on $`[T,\infty)`$ and
```math
a\log\log t\le g(t)\le b\log\log t\qquad(t\in\mathbb R,\ t\ge T),
```
for every real constant $`C\ge0`$, and for every sequence $`r:\mathbb N\to\mathbb N`$ with $`r(n)\ge1`$ for **every** $`n`$, including zero, the following three implications hold together. The logarithms are natural.

Let $`F`$ mean that for some real $`T'\ge3`$, the function
```math
t\longmapsto \frac{g(t)\sqrt{g(t)}\exp(-g(t)/2)}{t}
```
is Lebesgue integrable on $`[T',\infty)`$ with respect to $`dt`$. This requires almost everywhere strong measurability and absolute integrability there. The cutoff may differ from $`T`$.

Use the following two conditions on the deterministic sequence, with natural numbers interpreted as reals in the inequalities.

**Below.** There exists $`N_b\in\mathbb N`$ such that every integer $`n\ge N_b`$ satisfies
```math
  r(n)\le\sqrt{n g(n)}+C\sqrt{n/g(n)}.
```

**Above.** There exists $`N_a\in\mathbb N`$ such that every integer $`n\ge N_a`$ satisfies
```math
  \sqrt{n g(n)}-C\sqrt{n/g(n)}\le r(n).
```

The assertions are as follows.

**1.** If $`F`$ fails and **Below** holds, then almost surely, for every $`m,N\in\mathbb N`$ there exists $`n\in\mathbb N`$ with $`n\ge N`$ and $`C_n(r(n))\ge m`$.

**2.** If $`F`$ holds and **Above** holds, then almost surely there exists $`N\in\mathbb N`$ such that for every $`n\ge N`$, $`C_n(r(n))=0`$.

**3.** If both **Below** and **Above** hold for the given $`C`$, then almost surely, for every $`N\in\mathbb N`$ there exists $`n\in\mathbb N`$ with $`n\ge N`$ and $`C_n(r(n))=0`$. This implication has no integral hypothesis.

Each almost-sure assertion uses the fair-bit product measure for the fixed parameters. The exceptional null set may depend on those parameters. The time witnesses in the conclusions may depend on the path and on the preceding integer quantifiers.
