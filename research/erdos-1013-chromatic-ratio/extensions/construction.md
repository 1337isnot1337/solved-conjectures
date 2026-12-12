# Building the independent tests

[Theorem and notation](README.md) · [Lower bound](lower.md)

We work in the parameter range of (1), allowing also $`1\le Q\lt2Cr`$. Put

```math
 \begin{aligned}
 q&=4r,\qquad s=\lceil64(\log k)/C\rceil,\qquad
 \rho=k^{-128/C},\qquad \lambda=\exp(-C/16),
 \\ M&=\lceil r^2 k^{640/C}\rceil,\qquad
 t=\lceil 500\lambda^{-1} k(\log k)/r\rceil .
 \end{aligned}
```

We use $`t`$ disjoint graphs on $`M`$ vertices. Since $`C^2\le\log k`$, we have $`\lambda^{-1}\le k^{1/(16C)}`$ and $`\log k=o(k^{1/C})`$. Thus $`Mt\le kr\,k^{642/C}`$ for large $`k`$. All estimates below are uniform in the displayed range for fixed $`\delta`$. In particular $`s=O(\log k)`$, $`\rho r\ge k^{\delta-128/C}`$ and $`\lambda r\ge k^{\delta-o(1)}`$.

## 1. A graph staying highly chromatic after deletions

In each graph give each vertex an independent uniform $`s`$-subset of $`[q]`$, called its membership set. Permit an edge only for two disjoint membership sets. With probability tending to one the following facts hold simultaneously in all graphs.

1. Any set of at most $`2r`$ indices is avoided by at least $`4\rho M`$ vertices.
2. Every pair of distinct indices occurs together in at most $`2Ms^2/q^2`$ membership sets.

Indeed, the first avoidance probability is at least $`4^{-s}`$ since $`s=o(r)`$, and $`4^{-s}/\rho\to\infty`$. The second inclusion probability is at most $`s^2/q^2`$. The elementary binomial tail bounds give failure probabilities at most $`\exp(-\Omega(\rho M))`$ and $`\exp(-\Omega(Ms^2/q^2))`$ per choice, respectively. These cover $`t2^q`$ and $`tq^2`$ choices since $`\rho M/r\to\infty`$ and $`Ms^2/q^2\gg k^{640/C}`$.

Fix any memberships satisfying these two facts in one graph. We can choose permitted edges forming a triangle-free graph which **cannot be colored with $`2r`$ colors even after deleting up to $`\rho M`$ vertices**. To see this, consider any proposed deletion and coloring. Ignore classes of size less than $`\rho M/(2r)`$, which contain in total at most $`\rho M`$ vertices. Within any other class of size $`a`$, call a vertex good if fewer than $`a/(2(s+1))`$ members have membership sets disjoint from its own.

All good vertices of that class share an index. Otherwise take one good set $`U`$ and for each $`i\in U`$ a good set $`U_i`$ missing $`i`$. More than half the class meets all $`s+1`$ chosen sets, by goodness. Every such member contains a pair $`i,j`$ with $`i\in U`$ and $`j\in U_i`$, necessarily distinct. By fact 2 the number of such members is at most

```math
 s^2\frac{2Ms^2}{q^2}=o(\rho M/r)=o(a),
```

a contradiction. This use of intersecting families adapts the [earlier disjoint-pair argument](../cycles.md#many-disjoint-pairs-in-any-proposed-coloring).

Select one common index from each retained class with good vertices. By fact 1 at least $`2\rho M`$ vertices avoid those indices even after the deletions and ignored classes. They are all bad. If a retained class has $`b`$ bad vertices, it has at least $`ba/(4(s+1))`$ unordered pairs eligible for edges, since each pair is counted at most twice. Summing and using $`a\ge b`$ and Cauchy–Schwarz gives at least

```math
 \frac{(2\rho M)^2}{8r(s+1)}
```

eligible monochromatic pairs.

Apply the [triangle-free sampling bound](../linear.md#two-costs) with edge probability $`1/(2\sqrt M)`$, conditioned on triangle-freeness. A specified collection of $`b'`$ eligible pairs is entirely missed with probability at most $`\exp(-b'/(4\sqrt M))`$. The negative exponent in absolute value, divided by $`M`$, is therefore at least

```math
 \frac{\rho^2\sqrt M}{8r(s+1)}
 \ge \frac{k^{64/C}}{8(s+1)}\gg\log(2r+1),
```

with the ratio tending to infinity. There are at most $`(2r+1)^M`$ proposals including the deletion choice. This proves the asserted existence for any such memberships.

## 2. Spreading omissions across the graphs

For $`j\in[t]`$ take an independent uniformly random map $`\phi_j:[Q]\to[q]`$. In graph $`j`$, test $`i`$ takes **all** vertices whose membership set contains $`\phi_j(i)`$. Every test is independent. If $`Q\lt Cr`$ the conclusion follows already from the chromatic number, as every color misses fewer than $`Cr`$ tests. Assume $`Q\ge Cr`$.

Call a set $`H`$ of $`Cr`$ test indices poorly spread in graph $`j`$ when its image misses more than $`\lambda q`$ indices. Put $`b=\lceil\lambda q\rceil`$. For fixed $`H,j`$ the probability is at most

```math
 \binom qb (1-b/q)^{Cr}
 \le \exp\bigl(b(1+C/16-C/4)\bigr)
 \le \exp(-C\lambda r/2).
```

Set $`\ell=\lceil rt/(4k)\rceil`$. The probability that any $`H`$ is poorly spread in at least $`\ell`$ graphs is at most

```math
 k^{3Cr}\binom t\ell \exp(-C\lambda r\ell/2)=o(1).
```

Indeed $`\log(et/\ell)=O(\log k)=o(C\lambda r)`$ and $`\ell\ge125\lambda^{-1}\log k`$. Fix maps avoiding that event.

## 3. Simultaneous obstruction to all colorings

A proposal chooses for each label $`c\in[k]`$ either no restriction or a set $`H_c`$ of $`Cr`$ tests to be missed by that label. We now show that the random memberships in step 1 can be chosen to defeat every proposal with fewer than $`r`$ unrestricted labels.

Fix a proposal. For a graph $`j`$ mark a vertex if, for some restricted label $`c`$ whose $`H_c`$ has at most $`\lambda q`$ indices missing from its image there, its membership set avoids $`\phi_j(H_c)`$. For any vertex the marking probability is at most

```math
 k\lambda^s\le k^{-3}.
```

Markings are independent across all $`Mt`$ vertices for the fixed proposal. By a binomial tail bound the probability of at least $`\rho Mt/2`$ marked vertices is at most

```math
 (2e k^{-3}/\rho)^{\rho Mt/2}.
```

There are at most $`(1+k^{3Cr})^k`$ proposals. Since $`\rho Mt/(Ckr)\to\infty`$ and $`\log(\rho k^3)\gg\log k`$, the union bound tends to zero. We can therefore fix memberships satisfying both facts in step 1 and this bound on markings simultaneously. Choose the edges supplied by step 1.

For each proposal, the number of poorly spread incidences of restricted labels with graphs is less than $`rt/4`$, since each label has fewer than $`\ell`$ failures. More than half the graphs have fewer than $`r/2`$ such labels. At least one of those graphs has at most $`\rho M`$ marked vertices. After deleting its marked vertices, every restricted label whose image misses at most $`\lambda q`$ indices is impossible everywhere in the graph. Indeed, each remaining vertex belongs to one of the tests the label must miss. The unrestricted labels and poorly spread labels together number fewer than $`2r`$. This contradicts step 1.

If a coloring violated the required property we could leave its fewer than $`r`$ qualifying labels unrestricted and choose $`Cr`$ missed tests for every other label. That is a defeated proposal. This proves the upper bound.
