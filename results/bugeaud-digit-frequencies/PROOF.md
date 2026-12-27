# Bad approximation and prescribed digit frequencies

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3257)

**Question.** [Bugeaud, Problem 10.41](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238) asks for the Hausdorff dimension of the badly approximable numbers having prescribed digit frequencies. We use [Definition 4.1](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=96). Fix an integer base $`b\ge2`$ and a probability vector $`p=(p_0,\ldots,p_{b-1})`$. Write $`A_i(n,x)`$ for the number of occurrences of digit $`i`$ among the first $`n`$ digits of $`x\in[0,1)`$ in that base, using the expansion that does not end in an infinite string of $`b-1`$. Write

```math
\begin{aligned}
 F(p)&=\{x:A_i(n,x)/n\to p_i\text{ for every }i\},
 \\ B(c)&=\{x:q|qx-a|\ge c\text{ for every }a\in\mathbb Z,\ q\in\mathbb N,\ q\ge1\},
 \\ B&=\bigcup_{c>0} B(c),\qquad
 H(p)=-\sum_{i:p_i>0} p_i\log p_i .
\end{aligned}
```

All logarithms without an indicated base are natural. Allowing arbitrary integer parts gives the same dimension by translation.

**Theorem 1.** For every $`p`$,

```math
 \boxed{\dim_H(B\cap F(p))=\frac{H(p)}{\log b}.}
```

If at least two digits have positive weight, one gets this dimension even after imposing both of the following conditions.

* Digits of weight zero never appear.
* For some finite $`C`$ one has $`|A_i(n,x)-np_i|\le C`$ for all $`i,n`$.

More precisely, for every sufficiently large integer $`k`$ there is a compact set with these two properties, with $`C=k+b`$, lying in $`B(b^{-2k}/4)`$ and having dimension at least

```math
 \frac{H(p)}{\log b}-O_{b,p}\left(\frac{\log k}{k}\right).
```

If $`p_d=1`$, the dimension is zero. There are still uncountably many badly approximable examples. The minimum possible order of the number of exceptions to digit $`d`$ is sharp up to a bounded additive error. Every $`x\in B`$ satisfies

```math
 n-A_d(n,x)\ \ge\ \log_2 n-O_{x,b}(1)
```

and the examples satisfy equality up to $`O_b(1)`$.

The proof uses only counting, separation of fractions and continued fractions. Its estimate for specified constants leaves room for a much sharper asymptotic.

## Upper bound

Write $`p(x,n)=(A_i(n,x)/n)_i`$. For a possible value $`u`$ of this vector, every corresponding word of length $`n`$ has probability $`\exp(-nH(u))`$ under independent digits with law $`u`$. Hence there are at most $`\exp(nH(u))`$ such words. There are at most $`(n+1)^b`$ choices of $`u`$.

For $`\eta>0`$ choose an open neighborhood of $`p`$ in the simplex on which $`H(u)\le H(p)+\eta`$, by continuity at zero as well as in the interior. The words whose frequencies are in this neighborhood cover, by intervals of length $`b^{-n}`$, all points satisfying the frequency test at time $`n`$. For $`s>(H(p)+\eta)/\log b`$, the sum of the $`s`$-powers of these lengths over all $`n`$ converges. Its tails cover all points that pass the test infinitely often. Letting $`\eta\downarrow0`$ proves the upper bound, even with $`p`$ required only as an accumulation point.

## Lower bound with bounded count errors

Fix a positive coordinate $`p_d`$. For $`i\ne d`$ prescribe the following counts in block $`j`$ of length $`k`$, starting with $`j=1`$.

```math
 m_i(j)=\lfloor jkp_i\rfloor-\lfloor(j-1)kp_i\rfloor,\qquad
 m_d(j)=k-\sum_{i\ne d}m_i(j).
```

These are nonnegative for large $`k`$. Each count differs from its mean by at most $`b-1`$, and a zero-weight digit has count zero. Telescoping gives the same error bound for cumulative counts at block endpoints. Inside a block the error in any count increases by at most $`k`$ in absolute value.

At each node admit every ordering of the next prescribed multiset. Let $`M_k`$ be the minimum number of such orderings over all blocks. Stirling’s estimate, applied on the positive support, gives

```math
 \log M_k=kH(p)+O_{b,p}(\log k).
```

Indeed the positive proportions differ from $`p_i`$ by $`O_b(1/k)`$ and eventually exceed $`p_i/2`$, where the derivative of $`-t\log t`$ is bounded for fixed $`p_i`$.

Now take $`c=b^{-2k}/4`$. At block $`j`$ the parent is a closed base-$`b`$ interval of length $`\Delta=b^{-(j-1)k}`$. Its children have length $`\delta=b^{-jk}`$. We test the reduced fractions in the range

```math
 b^{(j-2)k/2}\le q\lt b^{(j-1)k/2}.
```

The first range is empty. Every positive denominator is eventually tested. Distinct centers in this range are separated by more than $`\Delta`$, since their distance is at least the reciprocal of the product of their denominators. The forbidden interval about each center $`a/q`$ has radius $`c/q^2\le\delta/4`$. At most two centers can affect the parent, since they must lie in an interval of length $`\Delta+\delta/2\lt2\Delta`$. Each forbidden interval meets at most two closed children. Delete all children it meets.

When $`H(p)>0`$ we may keep exactly $`M_k-4\ge2`$ children per node, for all large $`k`$. Every limit point avoids the forbidden intervals of every reduced fraction and hence also those of unreduced fractions. It is irrational, so shared endpoints cause no ambiguity. The intersection of the nested finite unions is compact.

Give all retained children equal conditional mass. An interval of length between $`b^{-(j+1)k}`$ and $`b^{-jk}`$ meets at most three level-$`j`$ intervals, so its mass is at most $`3(M_k-4)^{-j}`$. The mass distribution principle gives dimension at least $`\log(M_k-4)/(k\log b)`$. Let $`k`$ tend to infinity. This proves all the positive-entropy assertions.

## A distribution on one digit

First let $`x\in B(c)`$. It cannot be eventually constant in base $`b`$, so there are infinitely many positions $`m_1\lt m_2\lt\cdots`$ where its digit differs from $`d`$. Replace the digits after position $`m_j`$ by the constant digit $`d`$. The resulting number is rational with denominator dividing $`(b-1)b^{m_j}`$. Agreement up to position $`m_{j+1}-1`$ implies

```math
 \frac{c}{(b-1)^2 b^{2m_j}}\le b^{1-m_{j+1}}.
```

Thus $`m_{j+1}\le2m_j+O_{b,c}(1)`$, whence $`m_j=O_{x,b}(2^j)`$. This gives the asserted lower bound for the number of exceptions.

For the matching examples we use the classical folding construction. Compare [Bugeaud, Theorem D.3](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=261) and [Theorem 7.21](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=176). The version we need follows immediately from the continued fraction determinant. For a reduced $`P/Q=[0;a_1,\ldots,a_h]`$ with $`a_h\ge2`$ and an integer $`t\ge2`$, append

```math
 t-1,\ 1,\ a_h-1,\ a_{h-1},\ldots,a_1
```

where the part after $`a_h-1`$ is empty for $`h=1`$. The appended complete quotient equals $`t-Q'/Q`$, since $`Q'/Q=[0;a_h,\ldots,a_1]`$ for the preceding denominator $`Q'`$. Writing $`P'/Q'`$ for the preceding convergent, the continued fraction takes the value $`(P(t-Q'/Q)+P')/(Q(t-Q'/Q)+Q')`$. Clearing denominators gives

```math
 \frac{PtQ+P'Q-PQ'}{tQ^2}=\frac PQ+\frac{(-1)^h}{tQ^2}.
```

The new numerator is coprime to $`tQ^2`$. The new length is $`2h+2`$.

Start with $`[0;b^2]`$, put $`n_0=2`$, and independently choose $`e_j\in\{1,2\}`$ and $`n_{j+1}=2n_j+e_j`$ for $`j\ge0`$. At step $`j`$ take $`t=b^{e_j}`$. After the first step the final quotient is $`b^2-1`$, and after all later steps it is $`b^2`$. All partial quotients are at most $`b^2`$ and the continued fractions extend one another. The irrational limit

```math
 b^{-n_0}-b^{-n_1}+\sum_{j\ge2}b^{-n_j}
```

is badly approximable by the bounded partial quotient criterion. Reflection and translation by a rational preserve bad approximability. Indeed, a translation by $`r/s`$ costs at most a factor $`s^2`$ in the constant by clearing denominators. Thus the numbers

```math
 \frac d{b-1}+\epsilon\sum_{j\ge2}b^{-n_j},
 \qquad \epsilon=1\ \text{if }d\lt b-1,\quad
 \epsilon=-1\ \text{if }d=b-1
```

are badly approximable. Their digits are $`d`$ except at the indicated positions, where they are $`d+\epsilon`$. No carry or borrow is needed. Since $`2\cdot2^j\le n_j\le4\cdot2^j`$, the number of exceptions is $`\log_2 n+O(1)`$. Fixing $`e_0,e_1`$ and varying the remaining choices gives uncountably many different expansions. This proves Theorem 1.
