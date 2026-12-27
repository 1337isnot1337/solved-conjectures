# A lower bound for entropy from sparse tests

[Huang and Lu, Lemma 8.1](https://doi.org/10.5281/zenodo.25174014) use tests of expected size $`O(\log(1/s)/s)`$ to obtain conditional entropy of order $`\log(1/s)`$ from sparse changes. This note shows that the order of the expected size cannot be reduced in that lemma. It concerns one ingredient of the approach to [linear sample compression](https://github.com/1337isnot1337/solved-conjectures/issues/2456).

## Statement

Fix any $`\beta,\kappa>0`$. For every sufficiently small $`s>0`$ there are a finite set of points, a random row $`I`$, an independent random action $`A`$ and nonempty changes $`C_{a,i}`$ (sets of points) such that

- for each $`a`$ there is one point common to all $`C_{a,i}`$,
- for each point $`x`$, $`\Pr(x\in C_{A,I})\le\beta s`$.

An environment $`\Omega`$ chooses a probe set $`B`$ and for each row $`i`$ an arbitrary probability law on $`\{\varnothing\}\cup\{C_{a,i}:a\}`$. Given the environment draw a fresh row from the original law and then a change $`C`$ from the prescribed law for that row. Require

```math
\max_x \Pr(x\in C\mid\Omega)\le s
```

in each environment. Write $`X_B`$ for the membership vector of $`C`$ on $`B`$. With natural logarithms, these instances satisfy

```math
\mathsf H(X_B\mid I,\Omega)\ge\kappa\log(1/s)
\quad\Longrightarrow\quad
\mathbb E|B|\ge c_\kappa\frac{\log(1/s)}s
```

for a constant $`c_\kappa>0`$. The conclusion allows random environments and changes selected with full knowledge of the row.

## Construction and proof

Choose an integer $`q\ge6`$ greater than $`\kappa`$. Let $`\theta=\kappa/(4q)`$ and $`m=\lfloor\theta/s\rfloor`$. Use $`m`$ equiprobable rows and $`N=m^q`$ equiprobable actions. Include a point $`y_a`$ for each action and a point $`z_{i,F}`$ for each row $`i`$ and each $`F\subseteq[N]`$ of size at most $`m^3`$. The change in row $`i`$ under action $`a`$ is

```math
C_{a,i}=\{y_a\}\cup\{z_{i,F}:a\in F\}.
```

The common point is $`y_a`$. The starting probability is $`1/N`$ at such a point and at most $`m^3/(mN)\le m^{-4}`$ at any $`z`$ point. Both are at most $`\beta s`$ for small enough $`s`$. Taking every point and retaining the original action law attains conditional entropy $`\log N>\kappa\log(1/s)`$ for small $`s`$.

Fix an environment. Conditional on the row, a queried $`z_{i,F}`$ has entropy zero unless the row equals $`i`$, which has probability $`1/m`$. All the queried $`z`$ points together therefore contribute at most $`(\log 2)|B|/m`$ to conditional entropy, by subadditivity.

Let $`J=\{a:y_a\in B\}`$. The vector on the queried $`y`$ points has at most one nonzero entry. When $`|J|\le m^3`$, a nonzero vector in row $`i`$ implies $`z_{i,J}\in C`$. The bound on point probabilities applies whether or not this point is probed. Summing over rows shows that the probability of a nonzero vector is at most $`ms`$. Its entropy is at most

```math
\log 2+ms\log N\le\log 2+q\theta\log(1/s).
```

This is also an upper bound on its entropy conditional on the row, averaged over that row. If $`|J|>m^3`$, even the unconditional entropy is at most $`\log(1+N)\le |B|/m`$ for large $`m`$. Combining the bounds and averaging over the environment gives

```math
\mathsf H(X_B\mid I,\Omega)
\le \log 2+\frac{\kappa}{4}\log(1/s)+\frac{2}{m}\mathbb E|B|.
```

The claim follows since $`m\ge\theta/(2s)`$ for small $`s`$. $`\square`$

## Why the row and the test both matter

The points $`y_a`$ reveal the selected action if it is one of the actions tested. Testing a short list of them cannot detect much probability, because the row-specific point for that whole list would see every detection in that row. Testing the row-specific points themselves gives little entropy on average once the row is known.

These changes can also arise from a binary concept class. Give the base row $`i`$ a private identifying coordinate and set every other bit to zero. Include every variant obtained by switching on the set $`C_{a,i}`$. One may add the zero row as target. Agreement on the identifying coordinates permits exactly the changes in the statement. This realization has at most $`1+m(N+1)`$ concepts, so its VC dimension is at most $`\log_2(1+m(N+1))`$. The estimate above is a lower bound for the sparse test lemma as a function of $`s`$. It is not a lower bound on sample compression.
