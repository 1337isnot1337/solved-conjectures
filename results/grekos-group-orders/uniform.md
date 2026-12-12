# Uniform growth for every translatable semigroup

Let $`T`$ be an infinite cancellative abelian semigroup such that $`T\setminus(x+T)`$ is finite for every $`x\in T`$. Following [Bienvenu, Girard and Lê, Sections 1.3–1.4](https://ems.press/content/serial-article-files/37164?nt=1#page=9), let $`S_T(h)`$ be the least bound on the exact order after all but finitely many singleton deletions, valid for every basis of order at most $`h`$. All sums allow repetitions. Order means the least positive length at which the sumset is cofinite in $`T`$, and is infinite if no such length exists.

**Theorem.** For $`h\ge8`$ let $`k`$ be the least integer at least two with $`h-k\le (k+1)2^{k-1}`$. Then

```math
2h-3k\ \le\ S_T(h)\ \le\ 2h-1.
```

Taking $`\lceil\log_2 h\rceil`$ in the defining inequality shows $`k\le\lceil\log_2 h\rceil`$. In particular $`S_T(h)=2h+O(\log h)`$ uniformly in $`T`$. For this limit the published upper bound $`2h`$ of [Bienvenu, Girard and Lê, Theorem 9](https://arxiv.org/pdf/2002.03919v3#page=6) already suffices. The sharper upper bound is the [earlier project theorem on translatable semigroups](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/extension.md) with its [array argument](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/upper.md).

## Reduction to a vector space

First take an infinite abelian group $`G`$. If every positive integral dilate has the size of $`G`$, the [symmetric construction](proof.md) gives the stronger lower bound $`2h-1`$. Otherwise some dilate $`d\cdot G=\{dg:g\in G\}`$ has infinite index. There must be a prime $`p`$ with $`G/(p\cdot G)`$ infinite. Indeed, factor $`d`$ into primes with multiplicities and take the chain of dilates given by successive partial products. The factor at a step multiplying by $`p`$ is a quotient of $`G/(p\cdot G)`$, by multiplication by the preceding product.

Thus $`G`$ maps onto the countably infinite vector space $`V=\bigoplus_{i\ge1}\mathbb F_p`$ with infinite kernel. Use a basis of the infinite vector space $`G/(p\cdot G)`$, send a countable sequence of its distinct members to the standard basis of $`V`$ and infinitely many other members to zero, sending all remaining members to zero as well. Write $`\pi`$ for the resulting map.

We shall construct $`A\subset V`$ with infinitely many distinct **marks** $`b_i\in A`$ and associated **omissions** $`n_i\in V`$, one per mark. Put

```math
m=h-k,\qquad w=m-k-1,\qquad D=m+w.
```

We need the following two assertions.

1. Every $`z\in V`$ is a sum of $`h`$ elements of $`A`$, at least one of them unmarked.
2. For each $`i`$, $`n_i\notin D(A\setminus\{b_i\})`$.

Lift each unmarked element to its entire fiber under $`\pi`$, and each mark to one representative. The unmarked summand allows arbitrary adjustment in the kernel, giving a basis of order at most $`h`$. Removing the representative at any mark loses the whole infinite fiber of $`n_i`$ at length $`D`$. Cofiniteness at a shorter length would persist by translation. Thus $`S_G(h)\ge D+1=2h-3k`$.

## Finite-stage conditions

We have $`h\ge3k`$. This is immediate at $`k=2`$, and for $`k\ge3`$ minimality gives $`h\ge k+k2^{k-2}`$. Thus $`m\ge4`$, $`w\ge0`$ and $`w+k=m-1`$. Start with $`E=\{0\}`$. Zero remains unmarked and can be used as padding. Write $`B`$ for the current marks **together with zero**, $`N`$ for the distinct omissions, and $`0E=\{0\}`$. Maintain three conditions.

* **Uniqueness.** Equal sums of at most $`m-1`$ terms each have the same multiplicity modulo $`p`$ at every nonzero element of $`E`$. The two lists need not have equal lengths.
* **Omissions.** For each current index $`i`$, $`n_i\notin D(E\setminus\{b_i\})`$.
* **Incidences.** The following bound holds for every $`z\in V`$ and $`0\le t\le w`$.

```math
\#\big(N\cap(z+tE-kB)\big)\le F(m-t),\qquad F(d)=1+\log_2\frac{m}{d}.
```

Here $`tE-kB`$ consists of a sum of $`t`$ terms of $`E`$ minus a sum of $`k`$ terms of $`B`$. Keeping the negative terms confined to the marks and zero will be important. At $`t=w`$ the bound is $`F(k+1)\le k`$ by the defining inequality.

To add a mark take a vector outside the span of the current set and omissions. Uniqueness and the old omissions persist by independence, with zeros available for padding. In the incidence test choose an expression for each point counted. Subtract any two of the expressions. The new mark must have the same net coefficient modulo $`p`$ in all of them. Removing its occurrences and shifting $`z`$ by this common contribution reduces to the old test. Now take a new omission outside the enlarged span. It cannot occur with any old omission in the same test since the difference would be in that span. A singleton satisfies the bound. This also gives the required new omission property.

## How to choose the compulsory marks

Take a target $`z`$ without a representation by $`h`$ terms containing an unmarked term. In particular $`z\notin(h-1)E`$ by padding with zero. There are at most $`k`$ indices with

```math
n_i-z=P-Q,\qquad P\in wE,\quad Q\in kB.
```

For each such index, the net multiplicity of its own mark $`b_i`$ in $`P-Q`$ is well defined modulo $`p`$. Indeed two expressions give equal positive sums of length $`w+k\le m-1`$ after moving the negative lists across. Choose the set $`R`$ of exactly those marks for which this net multiplicity is zero. Each mark has just one index.

Set $`L=h-|R|\ge m`$ and $`s=z-\sum_{b\in R} b`$. We have $`s\notin (L-1)E`$. Adjoin as unmarked elements $`x_1,\ldots,x_L`$ of sum $`s`$. Choose the first $`L-1`$ linearly independent modulo the span of $`E,N,z`$ and determine the last from the sum. In any relation on the new elements with value in that old span, all their coefficients are equal modulo $`p`$. This follows by substituting for $`x_L`$. In particular the new elements are distinct and outside the old span, since $`L\ge m\ge3`$. The chosen marks and this block now represent $`z`$ as required.

## Preservation under a block

**Uniqueness.** In a putative collision cancel common new elements and remove multiples of $`p`$ copies of any new element on either side. The new coefficient vector must be constant modulo $`p`$. A zero constant leaves only an old collision. A nonzero constant must be $`1`$ or $`-1`$ because the total number of positions is at most $`2m-2\lt2L`$. Interchange the two sides if needed. For common residue one, each new element now occurs once on the left or $`p-1`$ times on the right. Say $`v`$ are of the latter kind. Write $`P,Q`$ for the sums of the remaining old terms on the left and right. Then $`s=Q-P`$. Realizing each old negative term by $`p-1`$ copies shows that $`s`$ is an old sum of length at most

```math
m-1-(p-1)v+(p-1)\big(m-1-(L-v)\big)
=m-1-(p-1)(L-m+1)\lt L.
```

This is impossible. The argument also works in characteristic two.

**Omissions.** Suppose $`n_i`$ is now represented by $`D`$ terms avoiding $`b_i`$. Reduce new multiplicities modulo $`p`$. Since $`D=m+w\lt2L`$, either they all vanish, giving an old violation after padding, or they are all one. In the latter case the old terms sum to some $`P`$ of length at most $`D-L\le w`$. Hence

```math
n_i-z=P-\sum_{b\in R} b.
```

The net multiplicity of $`b_i`$ in this expression is zero if the mark was not chosen and minus one if it was. Both contradict the rule for $`R`$.

**Incidences.** In one test at $`z'`$ and $`t`$, choose one expression for each point counted. Only the positive list can use new elements. Record their reduced multiplicities as a vector in $`\{0,\ldots,p-1\}^L`$. The difference of any two vectors is constant modulo $`p`$, since subtracting the expressions cancels $`z'`$ and leaves an old value. Thus two distinct vectors differ at every coordinate. There cannot be three distinct vectors. Their entries would sum to at least three in each coordinate, whereas each vector has sum at most $`t\lt L`$.

All points with the same vector of entry sum $`u`$ lie in a single translate of $`(t-u)E-kB`$ using the old sets. This follows by absorbing the vector's contribution into the translate and padding with zeros. So their number is at most $`F(m-t+u)\le F(m-t)`$. If there are two vectors with sums $`u,v`$, then $`u+v\ge L\ge m`$ and each is at most $`t`$. Both are therefore at least $`d=m-t`$. We have

```math
(d+u)(d+v)=(u-d)(v-d)+2d(u+v)\ \ge\ 2dm.
```

It follows that

```math
F(d+u)+F(d+v)=2+\log_2\frac{m^2}{(d+u)(d+v)}
\ \le\ 1+\log_2\frac{m}{d}=F(d).
```

This proves the incidence bound.

Enumerate $`V`$. At each stage add one new mark and its omission, then supply the next target if needed. All sets at a finite stage are finite. Earlier unmarked elements stay unmarked. The union has both required properties since any violation at a particular mark would occur at a finite stage.

## Semigroups which are not groups

By [Bienvenu, Girard and Lê, Proposition 32, Appendix A](https://arxiv.org/pdf/2002.03919v3#page=26), inside its group of differences such a $`T`$ differs by a finite set from $`C\oplus x\mathbb N_0`$ with $`C`$ a finite subgroup and $`x`$ of infinite order. We use the [one-sided result from issue 1597](https://github.com/1337isnot1337/solved-conjectures/tree/5ab5faeeb25c85b70f0e3bec98460e4b4659fbe9/research/grekos-order-growth). At order $`h-1`$ it supplies a basis in $`\mathbb N_0`$ with infinitely many singleton deletions of order $`2h-4`$. Leave at least one element $`a`$ unmarked by retaining just an infinite subfamily of these marks.

Transfer the set to the progression, shifting every index by a common constant so large that all fibers used lie in $`T`$. Take full $`C`$-fibers except for one representative over each retained mark. The old $`h-1`$ summands and one extra copy at the index of $`a`$ cover a cofinite subset at length $`h`$, since this last fiber supplies any group coordinate. After deleting a mark representative, projection onto the progression index loses infinitely many indices at length $`2h-5`$, just as in the one-sided set after a fixed translation. Thus $`S_T(h)\ge2h-4`$, which suffices.

This finishes the proof. In particular the leading constant follows without knowing the exact one-sided formula or the exact values for all bounded exponents.
