# A non-jump below one third for triples

[Main result](README.md) · [Interval construction](PROOF.md) · [Certificate](chain_check.py) · [Audit](REVIEW.md) · [Issue 1546](https://github.com/1337isnot1337/solved-conjectures/issues/1546)

**Theorem.** Some number strictly between $`0.33025`$ and $`0.331`$ is a non-jump for simple 3-uniform hypergraphs.

This gives a second, stronger upper bound on the smallest non-jump in the question of [Liu and Mubayi, Conjecture 1.2](https://arxiv.org/pdf/2605.13567v1#page=3). The argument uses a sequence of finite 3-graphs. Its key step is to prove that the maximum decreases strictly every time the chain is extended. The finite polynomial inequalities used below have an exact [Bernstein certificate](#6-checking-the-seven-polynomial-inequalities).

## 1. The chain

Write $`P`$ for the sum over all edges of the products of the three weights. The weights are nonnegative, of sum one, and $`\lambda`$ denotes the maximum of $`P`$. We use a vertex name for its weight when convenient.

**The end.** Start with one vertex and no edges. Three times, take three disjoint copies of the current graph, keep all their edges and include all triples meeting all three copies. The resulting 27-vertex graph $`B`$ satisfies

```math
\lambda(B)=c=\frac{91}{2187}.
```

Indeed at each step the maximum changes from $`b`$ to $`1/27+b/9`$. For masses $`i+j+k=1`$ the expression to maximize is $`ijk+b(i^3+j^3+k^3)`$. At $`b=0`$ the equal split maximizes this by AM–GM. At $`b=1/24`$ it does so by $`24ijk+i^3+j^3+k^3\le1`$, since the sum of the six terms of type $`i^2 j`$ is at least $`6ijk`$. Interpolate between these cases. The values starting from zero are $`1/27,10/243,91/2187`$.

Replace each vertex of $`B`$ by two clones, one on each side of a bipartition, lifting each old edge to all eight choices. Add a distinguished vertex $`y`$ with all edges through it and a pair from opposite sides, including opposite clones of the same old vertex. This is $`T_0`$. At fixed $`y=t`$ its maximum is

```math
H(t)=\frac{t(1-t)^2}4+c(1-t)^3 .
```

The first term follows from balancing sides, the second by collapsing clones. An optimal weighting of $`B`$ divided equally between clones attains both bounds.

**One step.** To form $`T_{j+1}`$ from $`T_j`$, retain its edges, write $`a`$ for its distinguished vertex and add two vertices $`x,y`$. Add all triples

* on $`x,y`$ and one old vertex,
* on $`x,a`$ and one old vertex other than $`a`$.

Now $`y`$ is distinguished. In particular the vertex carried forward as distinguished is the one that occurs only in the **first** rule.

**The top.** Take $`T_{n+1}`$ for $`n\ge0`$, with outer vertices $`x_1,y_1`$. Add three vertices $`X,Y,Z`$, all triples on $`X`$, one of $`Y,Z`$ and one vertex of $`T_{n+1}`$, all triples on $`X,y_1`$ and a different vertex of $`T_{n+1}`$, and the single edge $`YZx_1`$. Write $`G_n`$ for this graph and $`M_n=\lambda(G_n)`$. All the rules use distinct vertices and the lists of triples are disjoint.

## 2. An upper bound at a fixed distinguished weight

Put

```math
g=\frac{11}{200},\quad L=\frac{1321}{24000},\quad U=\frac{331}{6000},
\qquad h(t)=t(1-t).
```

Define $`A(t)`$ to be $`g`$ on $`[0,1/5]`$, linear between $`(1/5,g)`$ and $`(1/4,H(1/4))`$, and $`H(t)`$ on $`[1/4,1]`$. We have $`A\le g`$ because $`H(1/4)\lt g`$ and $`H`$ is decreasing on the last interval by differentiation.

We claim that for every $`T_j`$, the polynomial at $`y=t`$ is at most $`A(t)`$. If $`j\ge1`$ and $`1/4\le t\lt1`$ it is **strictly less** than $`H(t)`$.

In one step put $`x=(1-t)r`$ and let the old graph have mass $`(1-t)(1-r)`$. Write $`u`$ for the old distinguished fraction and $`p`$ for the normalized old polynomial. Fractions on zero masses can be chosen arbitrarily. The two edge rules give the exact new value

```math
I(t,r,h(u),p)=(1-t)^2\left(
t h(r)+(1-t)\left[r(1-r)^2h(u)+(1-r)^3p\right]\right).
```

The first inequality in Section 6 is $`H\le A`$ for the base case. Assume inductively $`p\le A(u)`$. For $`t\le1/4`$ use the second inequality, $`I(t,r,h(u),A(u))\le A(t)`$. For $`t\ge1/4`$ the difference $`H(t)-I(t,r,h(u),A(u))`$ is $`(1-t)^2`$ times the affine expression

```math
D(t,r,u)=t/4+(1-t)c-t h(r)
-(1-t)\left[r(1-r)^2h(u)+(1-r)^3A(u)\right].
```

At $`t=1/4`$ this is strictly positive by the third inequality. At $`t=1`$ it is nonnegative by $`h(r)\le1/4`$. This proves the claim, including the strict comparison.

## 3. The top forces mass into the chain

Let $`s`$ be the mass of $`T_{n+1}`$ and write $`X=(1-s)q`$. Within $`T_{n+1}`$ use the normalized fractions $`t,r`$ from Section 2 and let its normalized value be $`p`$. Thus $`y_1=st`$ and $`x_1=s(1-t)r`$. Equalizing $`Y,Z`$ can only help. The resulting value is

```math
O(s,q,t,r,p)=s(1-s)^2\left[h(q)+\frac{(1-q)^2(1-t)r}4\right]
+q(1-s)s^2 h(t)+s^3p .
```

We claim that

```math
L\lt M_n\lt U,\qquad
s(1-t)>0,\qquad 1/5\lt r\lt 1
```

at every maximum. For the lower bound take $`s=13/25`$, $`q=29/48`$, $`t=21/50`$, $`r=1/2`$, and use $`u=9/20`$ in $`T_n`$. At this last fraction a value at least $`u(1-u)^2/4`$ is available, by $`H`$ or by splitting the remaining mass equally between the new $`x`$ and the old graph. Thus

```math
M_n\ge O\left(s,q,t,r,I(t,r,h(u),u(1-u)^2/4)\right)
=\frac{27523557628697}{500000000000000}>L .
```

For $`s\ge3/4`$ we have $`O\le O(s,q,t,1,A(t))\lt L`$ by the fourth inequality in Section 6. For $`s\le3/4`$, use the upper bound

```math
W(s,q,t,r)=O(s,q,t,r,I(t,r,1/4,g))
```

by $`h(u)\le1/4`$ and Section 2. The last three inequalities there give $`W\lt U`$ everywhere in this range and $`W\lt L`$ if $`r\le1/5`$ or $`r=1`$. Also $`s=0`$ gives zero, and at $`t=1`$ the value is at most $`s(1-s)^2/4\le1/27`$. This proves the claim.

## 4. Propagation

When a copy of $`T_j`$ of mass $`m>0`$ is inside the next step, the only terms outside it that depend on its internal proportions are from the parent's second edge rule. These contribute $`x_{\rm parent}m^2 h(t)`$, with $`t`$ now the normalized distinguished weight of this copy. All higher levels see only its total. This also holds inside the top, starting at $`T_n`$, since redistributing $`T_n`$ preserves $`x_1,y_1`$. At a global maximum the normalized objective inside the copy must therefore maximize

```math
P_{T_j}+\kappa h(t),\qquad \kappa=x_{\rm parent}/m .
```

For $`T_n`$ the initial ratio is $`r/(1-r)>1/4`$ by Section 3.

Suppose $`j\ge1`$ and $`\kappa\ge1/4`$. At $`t=2/5`$ take $`r=1/2`$ and old distinguished fraction $`1/2`$. The first two terms give at least $`(2/5)(3/5)^2/4+(3/5)^3/32`$ internally. Compared with $`g+3\kappa/16`$ this test, including the external term, has advantage at least $`7/8000`$. Hence the maximizing $`t`$ lies strictly between $`1/4`$ and $`3/4`$.

At this fixed $`t`$, the test $`r=1/2`$ and old fraction $`1/2`$ gives internal value divided by $`(1-t)^2`$ at least

```math
t/4+(1-t)(1/32+1/256)
```

since the old graph attains at least $`1/32`$ at distinguished fraction $`1/2`$. For $`r\le1/5`$ the corresponding upper bound is $`4t/25+(1-t)/16`$. Indeed

```math
\max_{0\le r\le1}\left(r(1-r)^2/4+g(1-r)^3\right)
=\frac1{27(1-4g)^2}=\frac{2500}{41067}\lt\frac1{16}
```

by differentiation. The test wins strictly for $`t\ge1/4`$, while $`r=1`$ gives zero internally. Consequently $`1/5\lt r\lt1`$. The old graph has positive mass, and its ratio from the parent is again greater than $`1/4`$. This proves propagation to every remaining step.

## 5. Strict decrease and the non-jump

At a maximum in $`G_{n+1}`$, propagation reaches the innermost $`T_1`$ with positive mass and distinguished fraction strictly between $`1/4`$ and $`3/4`$. Replace this $`T_1`$ by $`T_0`$ at the same mass and distinguished fraction, using the weights attaining $`H(t)`$. This gives a weighting of $`G_n`$. Nothing outside the replacement changes. The strict comparison in Section 2 gives $`M_n>M_{n+1}`$.

Let $`\alpha=6\lim_n M_n`$. Section 3 gives $`0.33025\le\alpha\lt0.331`$. In fact the explicit test there gives the strict lower inequality. For any proposed jump size $`\delta>0`$, choose $`n`$ with $`\alpha\lt 6M_n\lt\alpha+\delta`$. Blow up $`G_n`$ in the proportions of a maximizing weighting. These graphs exceed $`\alpha`$ in density by a fixed positive amount for all sufficiently large sizes. Any $`k`$ vertices span at most $`k^3M_n`$ edges by their class proportions. Fix $`k`$ large enough that $`k^3M_n/\binom k3\lt\alpha+\delta`$. This excludes the required witness and proves the theorem. $`\square`$

## 6. Checking the seven polynomial inequalities

This section specifies the finite arithmetic used in Sections 2 and 3. The [Python certificate](chain_check.py) executes it with rational and integer arithmetic. The two interval proofs in [the companion paper](PROOF.md) are independent of this certificate.

Write $`J=[0,1]`$ and $`\mathcal B=([0,1/5],[1/5,1/4],[1/4,1])`$. Use $`\mathcal B^-`$ for the first two intervals and $`S=[0,3/4]`$. Each occurrence of a list in a domain means to run over its intervals separately. The last columns give the number of final boxes and largest bisection depth, starting at zero.

| Polynomial | Variables | Domain | Sign | Boxes | Depth |
| --- | --- | --- | --- | ---: | ---: |
| $`A(t)-H(t)`$ | $`t`$ | $`\mathcal B`$ | $`\ge0`$ | 3 | 0 |
| $`A(t)-I(t,r,h(u),A(u))`$ | $`t,r,u`$ | $`\mathcal B^-\times J\times\mathcal B`$ | $`\ge0`$ | 140 | 11 |
| $`D(1/4,r,u)`$ | $`r,u`$ | $`J\times\mathcal B`$ | $`>0`$ | 20 | 7 |
| $`L-O(s,q,t,1,A(t))`$ | $`s,q,t`$ | $`[3/4,1]\times J\times\mathcal B`$ | $`>0`$ | 28 | 9 |
| $`U-W(s,q,t,r)`$ | $`s,q,t,r`$ | $`S\times J^3`$ | $`>0`$ | 181 | 19 |
| $`L-W(s,q,t,r)`$ | $`s,q,t,r`$ | $`S\times J^2\times[0,1/5]`$ | $`>0`$ | 25 | 7 |
| $`L-W(s,q,t,1)`$ | $`s,q,t`$ | $`S\times J^2`$ | $`>0`$ | 14 | 6 |

Here are replication details. Every polynomial on each starting box has degree at most three **in each variable**. Map the box affinely from the unit cube and use the product Bernstein basis of degree three, with factors $`\binom3j z^j(1-z)^{3-j}`$. These are nonnegative and sum to one. Thus a sign shared by all the coefficients holds throughout the box.

Form the array of values on the product grid with coordinates $`0,1/3,2/3,1`$. Along each axis in turn, send each line $`(a,b,c,d)`$ to

```math
(6a,-5a+18b-9c+2d,\ 2a-9b+18c-5d,\ 6d).
```

Substitution into the basis shows that this gives the four coefficients multiplied by six. The product transformation therefore gives the coefficients up to a common positive factor.

If they have the desired sign, record a final box. Otherwise bisect the first axis, moving it to the end of the axis order in both children. For a line of coefficients $`(a,b,c,d)`$ on that axis write $`z=a+3b+3c+d`$. Use the following two lines in the children.

```math
(8a,4(a+b),2(a+2b+c),z),\qquad
(z,2(b+2c+d),4(c+d),8d).
```

These are the coefficients on the two halves multiplied by eight, by substituting $`x/2`$ and $`(1+x)/2`$. Repeat on both children. This gives the finite checks in the table. All signs in the last five rows are strict, including at box boundaries.
