# Uniform density of the good depths in Komornik’s problem

OpenAI Codex and Cinna Davis, 27 December 2026.

Let $`1\lt q\lt \varphi=(1+\sqrt5)/2`$, $`R=1/(q-1)`$ and

```math
P_n=\left\{\sum_{i=0}^{n-1} a_iq^i:a_i\in\{0,1\}\right\},
\qquad
E_n(x)=(q^n x-P_n)\cap[0,R].
```

The set $`E_n(x)`$ consists of the possible remainders after exactly $`n`$ digits of a binary expansion of $`x`$. Indeed each inverse digit map $`t\mapsto(t+a)/q`$ preserves $`[0,R]`$, so an allowed endpoint suffices. Call a set $`\epsilon`$-dense if every point of $`[0,R]`$ is within $`\epsilon`$ of some point of the set.

**Theorem.** Suppose that for some $`C\gt 0`$ and arbitrarily large $`k`$, different binary words of length $`k`$ have sums separated by at least $`e^{-Ck}`$. For every compact $`J\subset(0,R)`$ and every $`\epsilon\gt 0`$,

```math
\lim_{N\to\infty}
\sup_{\substack{x\in J\\l\in\mathbb Z_{\ge0}}}
\frac1N\#\{n\in[l,l+N)\cap\mathbb Z:E_n(x)
  \text{ is not }\epsilon\text{-dense}\}=0 .
\tag{1}
```

This includes every algebraic $`q`$ without exact overlaps and every $`q`$ outside a set of Hausdorff dimension zero. Even allowing exact overlaps, (1) holds for every algebraic $`q`$ which is not a Perron unit or has another real conjugate of modulus greater than one.

In particular the distance from $`q^n x`$ to $`P_n`$ tends to zero in upper Banach density, uniformly in $`x`$ on compact subsets of the interior. The [earlier universal expansion proof](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/universal-expansions.md) gave a bounded wait to hit each fixed open interval without exact overlaps. Here even a prescribed finite list of consecutive depths works, with an arbitrarily small prescribed error, outside a set of starting depths of upper Banach density zero. This follows by a finite union bound in (1).

This is partial progress on [Akiyama and Komornik, Section 7, Question (2)](https://arxiv.org/pdf/1103.4508v1#page=14). Equation (1) allows isolated missed depths and does not imply a bound at every sufficiently large depth.

## The endpoint hypothesis

Take $`h\gt 0`$ sufficiently small and put $`I=[h,R-h]`$ and $`I'=[qh,R-qh]`$. We use the following hypothesis for arbitrarily small such $`h`$. There are $`c,C\gt 0`$ and arbitrarily large $`k`$ such that **every** $`x\in I`$ has at least $`e^{ck}`$ endpoints in $`E_k(x)\cap I'`$ with mutual distances at least $`e^{-Ck}`$. The set of lengths $`k`$ is common to all $`x`$.

For the separated words in the theorem, this is immediate from uniform branching. In the coordinate $`y=2x-R`$ the moves are $`qy\pm1`$. The smaller absolute value choice sends $`|y|`$ to $`\lvert q\lvert y\rvert-1\rvert`$ and takes $`I`$ into $`I'`$ for sufficiently small $`h`$. Choose $`1/(q+1)\lt u\lt (R-1)/q`$. On $`[u,R-2h]`$ the decrease is uniformly positive, and at $`|y|\le u`$ both choices give points in $`I'`$ when $`h`$ is small. Thus in a fixed number $`m`$ of steps there are at least two different words ending in $`I'`$, including padding by the smaller choice. Repetition and padding give $`2^{\lfloor k/m\rfloor}`$ words. Their endpoints are separated by assumption.

For any algebraic $`q`$, distinct **values** in $`P_k`$ have separation at least $`e^{-Ck}`$ for some $`C`$. If the minimal polynomial has leading coefficient $`b\gt 0`$ and roots $`q=q_1,\dots,q_d`$, then for a difference polynomial $`p`$ nonzero at $`q`$, the absolute resultant is at least one. Hence

```math
1\le b^{\deg p}|p(q)|\prod_{i=2}^d |p(q_i)|
\le b^k |p(q)| k^{d-1}\prod_{i=2}^d\max(1,|q_i|)^k .
```

With an exact overlap $`q`$ is an algebraic unit, since after removing any initial zero coefficients a difference polynomial has extreme coefficients $`\pm1`$. For the additional algebraic cases of the theorem use [the conjugate restrictions, Sections 1–3](https://github.com/1337isnot1337/solved-conjectures/blob/3bda05c8eb92e4a735640f188226665d488d476e/research/komornik-upper-gaps/conjugates.md). There the existence of even one interior point whose infinite interior paths have a common address value $`\sum_{i\ge1}a_i\xi^{-i}`$ at each expanding conjugate $`\xi`$ forces $`q`$ to be Perron and rules out all other expanding real conjugates. In the cases here every point of $`I`$ therefore has two paths differing in value at some expanding conjugate. Take prefixes long enough that all continuations remain separated there by the geometric tail bound. Extend them to end strictly inside $`I'`$ by the smaller choice and pad to a common length. These choices work on an open neighborhood. A finite cover of $`I`$ and padding give a uniform length $`m`$. Iterating gives $`2^j`$ distinct endpoints at $`k=jm`$. If two merged, cancelling the identical initial blocks would give equality of the two remaining finite sums at $`q`$ and hence at the conjugate separating the first different block, contradicting separation after appending a common tail. The resultant estimate now suffices.

## A stationary family of closed sets

Let $`\mathcal K`$ consist of sequences $`(K_t)_{t\ge0}`$ of nonempty compact subsets of $`I`$ such that for all $`t,j\ge0`$,

```math
(q^j K_t-P_j)\cap\mathop{\mathrm{int}} I\subseteq K_{t+j}.
\tag{2}
```

This is a compact metric space with the product of the Hausdorff metric topologies. The inclusion is closed since the interval on its left is open. The left shift preserves $`\mathcal K`$. If $`K_t=I`$ then $`K_{t+1}=I`$. Indeed take $`h`$ small enough that $`qh\lt 1`$ and $`2qh\lt R`$. Then the two images $`qI`$ and $`qI-1`$ overlap and cover $`I`$. Use (2) and closedness.

We will prove that the only shift-invariant probability on $`\mathcal K`$ is concentrated on the constant sequence $`I`$. This yields (1). Choose $`h`$ also smaller than $`\epsilon/4`$ with $`J\subset I`$. For a starting point $`x\in J`$ the sequence $`K_t=E_t(x)\cap I`$ lies in $`\mathcal K`$, by the smaller choice and concatenation of digits. Failure of $`\epsilon`$-density implies

```math
\max_{z\in I}\mathop{\mathrm{dist}}(z,K_t)\ge\epsilon/2 .
```

This defines a closed event at coordinate $`t`$. If (1) fails, take blocks of lengths tending to infinity and starting points for which the event has frequency bounded below by a positive constant. Average the point masses on the shifts of the corresponding sequences over these blocks. A weak subsequential limit exists by compactness. It is shift-invariant by telescoping and gives positive mass to the closed event at zero, contrary to the assertion.

Suppose then that some invariant probability is not concentrated on the constant sequence $`I`$. By stationarity the events $`K_t=I`$ are equal up to null sets since they are increasing in $`t`$. Condition on their common complement to have $`K_t\ne I`$ almost surely at every time. For any $`\delta\gt 0`$ we may choose $`a\gt 0`$, $`a\lt 1`$, so that with probability at least $`1-\delta`$ the set $`K_t`$ misses an open interval of length $`a`$ in $`\mathop{\mathrm{int}} I`$. This uses only the properness and compactness of $`K_t`$. Call the remaining times bad. We will choose $`\delta`$ independently of $`a`$.

## Translations at selected scales

Fix $`k`$ as in the endpoint hypothesis. Take any finite set $`B\subset I'`$ of at least $`e^{ck}`$ points separated by $`e^{-Ck}`$. We construct a binary tree on a subset of $`B`$. Start with an interval of length $`R`$. At a node of interval length $`L`$ with at least two points, cut at some position between $`0.4L`$ and $`0.6L`$ from its left end. Discard points within $`\eta L`$ of the cut, with $`\eta\gt 0`$ small. The cut can be chosen to discard at most a fraction $`10\eta`$ by averaging. Recurse on the two closed subintervals retaining the remaining points, omitting empty nodes. At a split the differences of right and left descendants lie in $`[2\eta L,L]`$. Each length drops by a factor at most $`0.6`$, so the depth is at most $`C_1 k`$ with $`C_1`$ independent of $`\eta,a,\delta`$ and $`B`$. Indeed every internal interval has length at least $`e^{-Ck}`$. Choose $`\eta`$ so small that the number of leaves is at least

```math
(1-10\eta)^{C_1 k}e^{ck}\ge e^{ck/2}.
```

For a split of length $`L\le a/4`$ attach the index

```math
j(L)=\left\lfloor\log_q\frac{a}{4L}\right\rfloor .
```

Along any path these indices strictly increase because $`0.6q\lt 1`$. They lie between zero and $`\lfloor Ck/\log q\rfloor`$. At a time $`t`$ let $`W_t(k)`$ be the number of bad times among $`t+j`$ in this range. At any split for which $`t+j(L)`$ is bad, prune to one child. We can keep at least

```math
\exp(ck/2)2^{-W_t(k)}
\tag{3}
```

leaves. For example, choose either child with equal probability at each such split. The expected number kept is at least (3). Suppress unary nodes.

For a compact set $`K`$ put $`K_r=K+[-r,r]`$, using $`(K_t)_r`$ when there is a time index. Let $`A`$ be any Borel subset of a translate of $`(K_t)_r`$, $`0\lt r\lt e^{-Ck}/10`$. There is an integer $`M`$ independent of $`k,t,B,r`$ such that no retained split of length $`L`$ admits a sequence in $`A`$ with $`M`$ successive increments in $`[2\eta L,L]`$.

Indeed take $`2\eta M\gt 16qR/a`$. For $`L\gt a/4`$ the span exceeds $`R+2r`$. Otherwise the span exceeds $`16qRL/a`$. Take a point of the sequence within $`L`$ of the midpoint of its span. Undo the translation and choose a point of $`K_t`$ within $`r`$ of that point. At $`j=j(L)`$ some word of length $`j`$ sends this point of $`K_t`$ into $`[0,R]`$. The inverse image of $`[0,R]`$ under that word has length $`Rq^{-j}\lt 4qRL/a`$, so after restoring the translation it lies inside the span. By (2) the inverse image of the missing interval at $`t+j`$ misses $`K_t`$. It has length $`aq^{-j}\ge4L`$. Shortening it by $`r`$ at each end leaves a translated hole longer than $`L`$ missing $`A`$, impossible for the sequence.

Use the cutting argument in [Section 1 of the earlier proof](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/universal-expansions.md). Its only input at a split is the absence of paths of $`M`$ increments among the cross differences. Explicitly, for a subtree with $`m`$ leaves forming $`S`$ we have $`\lambda(A+S)\ge m^{1/M}\lambda(A)`$, with $`\lambda`$ denoting length. This holds at leaves. At a split with leaf sets $`S_0,S_1`$, order the children so $`u=|S_0|^{1/M}\ge v=|S_1|^{1/M}`$. Give $`b\in A`$ the maximum length of a path in $`A`$ ending there with increments in $`S_1-S_0`$. All steps have one sign, so heights are below $`M`$ even when the children are reversed. Height classes are Borel since the step set is finite. For $`\lambda(A)\gt 0`$ let $`p_i`$ be the fraction of length at heights at most $`i`$. Put $`p_{-1}=0`$. The low set of heights at most $`i`$ translated by $`S_0`$ is disjoint from the high set of heights at least $`i`$ translated by $`S_1`$, as an intersection would force a step from high to low. Induction gives

```math
U=\lambda(A+S)/\lambda(A)\ge u p_i+v(1-p_{i-1}).
```

Iterate with $`w=v/u`$ up to $`p_{M-1}=1`$ to get

```math
U/u\ge w+(1+w+\dots+w^{M-1})^{-1}
\ge 1+w^M/M\ge(1+w^M)^{1/M}.
```

This proves the induction, with zero length automatic. Applying it to the root and using (3) gives

```math
\lambda(A+B)\ge
\exp\big((ck/2-W_t(k)\log 2)/M\big)\lambda(A).
\tag{4}
```

## Averaging the covering estimate

Put $`P_t(r)=\lambda((K_t)_r)/r`$ and $`f(n)=\mathbb E\log P_t(q^{-n})`$, independent of $`t`$. The function $`f(n)`$ is nonnegative and at most $`n\log q+O(1)`$. The neighborhood length is measurable, for example by integrating the indicator that distance to the compact set is at most $`r`$.

As in the earlier covering proof, intersect $`K_t`$ with closed grid intervals of length $`\tfrac12\min(1,(q-1)h)q^{-k}`$. There are at most $`C_2 P_t(q^{-k})`$ nonempty compact pieces, since each occupied interval lies in $`(K_t)_{q^{-k}}`$ and their interiors are disjoint. In each piece $`F`$ pick $`x\in F`$ and take its separated endpoints $`B`$ at depth $`k`$. For every $`z\in F`$ these same words end at $`q^k(z-x)+B`$ strictly inside $`I`$ by the margin of $`I'`$. Thus with $`A=(q^k(F-x))_r`$ we have $`A+B\subset(K_{t+k})_r`$. In particular $`A`$ lies in a translate of $`(K_{t+k})_r`$. Apply (4) at time $`t+k`$ to all pieces and sum. For $`r=q^{-n}\lt e^{-Ck}/10`$ we obtain

```math
P_t(q^{-n-k})
\le C_2 P_t(q^{-k})P_{t+k}(q^{-n})
  \exp\big((-ck/2+W_{t+k}(k)\log 2)/M\big).
```

Here $`\lambda(A)/r=\lambda(F_{r q^{-k}})/(r q^{-k})`$. The estimate is pointwise and requires no measurable selection of the words.

Choose $`\delta\gt 0`$ so small that $`\delta(1+C/\log q)\log 2\lt c/4`$, before choosing $`a`$ and $`M`$. By stationarity $`\mathbb E W_{t+k}(k)\le\delta(1+Ck/\log q)`$. Taking logarithms and expectations gives for each available $`k`$ and all sufficiently large $`n`$,

```math
f(n+k)\le f(n)+f(k)+\log C_2-ck/(4M).
```

For fixed $`k`$ iterate in each residue class modulo $`k`$. With $`d=\limsup_{n\to\infty}f(n)/n`$, this gives $`d\le(f(k)+\log C_2)/k-c/(4M)`$. Taking the upper limit over available $`k`$ yields $`d\le d-c/(4M)`$, a contradiction. This proves the stationary assertion and (1).

## Size of the parameter exception

For completeness, pass to $`z=1/q`$ on any compact interval inside $`(0,1)`$. A difference of distinct words divided by its signed leading term is a polynomial $`g(z)=1+\sum_{i=1}^{k-1}b_i z^i`$ with $`b_i\in\{-1,0,1\}`$. There are constants $`D\ge1,\rho\gt 0`$ such that at every point some derivative of order $`0\le j\le D`$ of $`g`$ has absolute value at least $`2\rho`$. Otherwise a convergent sequence of points and a diagonal subsequence of coefficient strings give a power series with constant term one vanishing to infinite order at an interior point. Convergence of all fixed derivatives is uniform there by the geometric series bounds.

A fixed finite partition into sufficiently short intervals therefore gives on each interval a derivative order $`j\le D`$ with absolute value at least $`\rho`$ throughout, using the uniform bounds on derivatives through order $`D+1`$. The order may depend on the polynomial. For $`s\lt \rho`$, the set $`|g|\lt s`$ in such an interval is empty for $`j=0`$, and otherwise is covered by $`j`$ intervals of length $`O(s^{1/j})`$. Indeed $`j+1`$ points at pairwise distance at least $`A s^{1/j}`$ would give a divided difference of absolute value at most $`(j+1)A^{-j}`$, contradicting the mean value formula for large $`A`$. Take a maximal separated set.

Failure of separation by $`e^{-Ck}`$ at infinitely many $`k`$ is thus covered, starting arbitrarily late, by $`O(3^k)`$ intervals of length $`O(e^{-Ck/D})`$ per $`k`$. Division by the leading power can only decrease a difference at $`q\gt 1`$. The Hausdorff dimension is at most $`D\log(3)/C`$ by summing the powers of these lengths. Failure of the theorem’s separation assumption implies such failures for every $`C`$. Let $`C`$ grow, exhaust by compact intervals and return to $`q`$ by the locally Lipschitz reciprocal map. This gives dimension zero as claimed.
