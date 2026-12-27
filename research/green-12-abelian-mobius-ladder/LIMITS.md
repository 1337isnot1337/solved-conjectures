# A sparse equivalent of the full inequality

[Green 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9) asks for $`L\ge p^{15}N^{10}`$ in any finite abelian group of order $`N`$, for any subset of density $`p=m/N`$. As usual, $`L`$ counts labelled tuples satisfying $`x_i+y_j\in A`$ at all fifteen positions $`j-i=0,1,2`$ modulo five. Let $`L^\circ`$ count just the tuples in which the five rows are not all equal and the five columns are not all equal. Thus

```math
 L=L^\circ+N(2m^5-m).
```

**Theorem.** Green's full inequality is equivalent to the following assertion. There is a fixed $`\eta>0`$ such that for every sufficiently large $`N`$ and every subset of a finite abelian group of order $`N`$ satisfying

```math
\begin{aligned}
 m&=\lfloor 2N^{3/5}\rfloor,
 \\ |A\cap(A+h)|&\le N^{1/5}\log N &&(h\ne0),
 \\ |A\cap(A+h)\cap(A+k)|&\le70 &&(0,h,k\ \text{distinct}),
\end{aligned}
```

we have $`L^\circ\ge\eta Nm^5`$. We may additionally require that the group contain a cyclic subgroup of prime order at least $`N/\log N`$.

For the forward implication the ratio of Green's target to $`Nm^5`$ tends to $`2^{10}`$. Thus, for instance, $`\eta=1`$ would work. The converse will use the [random count](https://github.com/1337isnot1337/solved-conjectures/blob/ddfe7194767c4563d04eaf4dbebe27d7910ab853/research/green-12-abelian-mobius-ladder/COUNT.md) to remove tuples with repeated edge labels from a sampling argument. The theorem does not establish the asserted positive lower bound.

## Diluting a fixed set

Fix a finite abelian group $`H`$ and a nonempty subset $`B`$ with density $`\rho`$. Write $`D(B)`$ for its count divided by $`\rho^{15}|H|^{10}`$. Fix $`c>0`$, let $`P`$ tend to infinity through primes and put

```math
 G=H\times\mathbb Z/P\mathbb Z,\qquad N=|H|P,\qquad
 m=\lfloor cN^{3/5}\rfloor .
```

Choose $`A`$ uniformly among $`m`$-subsets of $`B\times\mathbb Z/P\mathbb Z`$. We claim that with probability tending to one the two intersection bounds above hold, and

```math
 \frac{L^\circ(A)}{(m/N)^{15}N^{10}}=D(B)+o(1).
```

The constants implicit in the proof may depend on the fixed data. The order of limits will matter.

### Distinct edge labels

Call the fifteen sums the edge labels. On the support $`B\times\mathbb Z/P\mathbb Z`$ there are exactly $`\rho^{15}D(B)N^{10}`$ tuples before sampling, by counting the two coordinates separately. Of these, $`O(N^9)`$ have two edge labels equal. For any given pair of different edges, fixing all variables except one appearing in just one of the two sums determines the last variable. Tuples with all labels distinct belong to the count $`L^\circ`$.

Put $`q=m/(\rho N)`$. A prescribed list of $`j`$ distinct points on the support is kept with probability $`(m)_j/(\rho N)_j\sim q^j`$ for each fixed $`j`$, where the subscripts denote falling factorials. This probability is at most $`q^j`$. Thus the expected number of retained distinct-label tuples is asymptotic to $`D(B)(m/N)^{15}N^{10}`$.

The count concentrates by the same forest argument used for overlaps of labels in [the earlier fourth-trace example, Section 4](https://github.com/GaryHaoyuLiu/green-12/blob/44746c01779e37bc6073c5ad88e73d5c6dc2fb18/research/green-axis.md). Disjoint lists have nonpositive covariance by sampling without replacement. For lists with $`j>0`$ common labels, fix the first tuple and the matching between common labels. In the second tuple the $`j`$ corresponding edges form a simple graph on the variables they use. Let $`r`$ be the number of edges in a spanning forest. The number of choices of the second tuple is at most $`N^{10-r}`$. Indeed along a tree, the root and the edge sums determine everything else in any abelian group.

We have $`r>2j/5`$. A component with two vertices contributes one to each of $`r,j`$. A component with $`v\ge3`$ vertices has at most $`3v/2`$ edges, while $`v-1>3v/5`$. Dividing by the squared expected count, the contribution of any such matching to the variance bound is

```math
 O(N^{-r}q^{-j})=o(1).
```

There are only finitely many matchings. This proves concentration. The same proof works for independent inclusion with probability $`q`$, when disjoint lists have zero covariance.

### The other tuples

Take an independent random set $`U`$ on the *whole* group with inclusion probability $`2q`$. Its size $`u`$ is asymptotic in probability to $`2qN`$. From the sparse count we have

```math
 L(U)=(u/N)^{15}N^{10}+2Nu^5+o(N^4)
```

with probability tending to one. By the distinct-label calculation for the full support, its distinct-label tuples alone number $`(u/N)^{15}N^{10}+o(N^4)`$. The two constant families together number $`2Nu^5-Nu`$. These classes are disjoint. Consequently there are $`o(N^4)`$ tuples in $`L^\circ(U)`$ with a repeated label.

The intersection of $`U`$ with the chosen support has mean size $`2m`$, hence has at least $`m`$ points with probability tending to one. On that event sample $`A`$ uniformly from this intersection, taking an independent uniform $`m`$-set of the support on failure. The law is the desired one by symmetry. Every repeated-label tuple in $`L^\circ(A)`$ on success is also counted in the corresponding class for $`U`$. Since $`(m/N)^{15}N^{10}\sim c^{15}N^4`$, this proves the claim about $`L^\circ(A)`$.

### Intersections

It suffices to prove the stated bounds on $`U`$. For a fixed nonzero shift, a directed pair intersects at most three directed pairs of that shift, including itself. If the number exceeds $`N^{1/5}\log N`$, there are at least $`j=\lfloor N^{1/5}\log N/3\rfloor`$ disjoint pairs. The probability for any shift to do this is at most

```math
 N\binom Nj(2q)^{2j}\le N\big(eN(2q)^2/j\big)^j=o(1).
```

For fixed distinct $`0,h,k`$, a translate of $`\{0,-h,-k\}`$ meets translates with at most seven possible starting points including its own, by taking pairwise differences. This counts starting points even when two translates coincide. Thus 71 starting points would give at least eleven disjoint triples. The probability that some pair of shifts permits this is at most

```math
 N^2\binom N{11}(2q)^{33}=O(N^{-1/5}).
```

This completes the sampling argument.

## Amplification

Suppose some set $`B_0`$ violates Green's inequality, so $`D(B_0)<1`$. For any proposed $`\eta>0`$, first take a fixed Cartesian power $`B=B_0^s`$ in the corresponding product group $`H`$ so large that $`2^{10}D(B_0)^s<\eta`$. Both the labelled count and its normalization multiply in products. Now apply the sampling argument to this fixed set with $`c=2`$. For arbitrarily large primes $`P`$ it gives a set satisfying both intersection bounds and

```math
 \frac{L^\circ(A)}{Nm^5}=2^{10}D(B_0)^s+o(1)<\eta .
```

Also $`|H|\le\log N`$ eventually, which gives the claimed cyclic subgroup. This proves the converse. The same reasoning works with any fixed $`c>2^{1/10}`$ in place of two.
