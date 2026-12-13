# Prime costs and overlaps

We prove the [prime-sum estimate](README.md#stronger-estimates). Throughout $`k\ge2`$ is fixed. Write $`w=1/k`$, $`\rho=\rho_k`$, $`\delta=\delta_k`$ and

```math
H(s)=\rho\sum_{i=1}^s p_i^w,\qquad V=V_k(h).
```

We use the [diameter estimate](diameter.md)

```math
\rho N^w-k\le D_k(N)\le\rho N^w+O_k(N^{w-\delta})\qquad(N>k).
```

By the prime number theorem, $`p_s\sim s\log s`$, so $`H(s)\asymp_k s^{1+w}(\log s)^w`$ for large $`s`$. In particular $`h\asymp_k V^{1+w}(\log V)^w`$ and $`V\to\infty`$.

## A prime for each essential set

Let $`A`$ be an integer basis of order at most $`h`$. Thus $`hA`$ is cofinite, since translating a cofinite set by a fixed positive integer preserves cofiniteness. For a finite set $`Y\subset A`$ put $`B=A\setminus Y`$. The Erdős–Graham criterion says that $`B`$ is a basis if and only if the gcd of $`B-B`$ is one. Here is the argument for this application.

A proper congruence class for $`B`$ would confine every fixed sumset to one residue. Conversely, if the gcd is one, take $`b_0\in B`$. For each $`y\in Y`$ write

```math
y=b_0+\sum_{j=1}^{t_y}(b_{yj}-b'_{yj}),\qquad b_{yj},b'_{yj}\in B.
```

Indeed the differences generate the integers and allow both signs. Add the fixed number $`h\sum_{y,j}b'_{yj}`$ to each element of $`hA`$. There are enough copies of every subtracted term for all occurrences of every deleted term. Replacing each occurrence together with its subtracted terms preserves length. The translate is contained in $`(h+h\sum_y t_y)B`$, which is therefore cofinite.

For each essential set $`Y`$, choose a prime $`p(Y)`$ dividing the gcd after deletion. All members of $`A`$ except those in $`Y`$ have one residue modulo this prime. Every member of $`Y`$ must have a different residue from that common one, since otherwise a proper subset would suffice. Hence the prime determines the set. Distinct essential sets have distinct chosen primes.

For any finite family of these sets, subtract one common element of $`A`$ outside their union from the whole basis. In each prime coordinate exactly the corresponding set has nonzero image. All statements about representing residue vectors now refer to the translated basis. Every vector in the product of the prime groups is represented at length $`h`$ by the Chinese remainder theorem and cofiniteness. Moreover, it has a representation using at least one term outside the finite union, since sums wholly in the union form a finite set. Thus at most $`h-1`$ terms from the union suffice.

## How many sets can overlap?

Consider any finite family of distinct essential sets of size at most $`k`$. Call a member crowded if it meets another member. Let $`b`$ count these members and let $`m`$ be the size of their union. Put $`a=k-1/2`$. We have $`m\le ab`$. Indeed, each crowded member has at least one incidence with an element lying in at least two members. At an element with $`r\ge2`$ incidences, passing from incidence count to union size saves $`r-1\ge r/2`$.

Project onto the chosen primes for just the crowded members. Counting multisets of at most $`h`$ terms from their union gives

```math
b!\le \prod_Y p(Y)\le\binom{h+m}{m}.
```

If $`b>0`$, taking logs and using $`b!\ge(b/\mathrm e)^b`$ gives

```math
b\log(b/\mathrm e)
\le m\log\big(\mathrm e(1+h/m)\big)
\le ab\log\big(\mathrm e(1+h/(ab))\big).
```

The last function of the size parameter is increasing, as follows by differentiation. Consequently $`b^{1/a}\ll_k 1+h/b`$, and hence

```math
b\ll_k h^{a/(a+1)}
=h^{(2k-1)/(2k+1)}.
```

In terms of $`V`$ the exponent of $`V`$ in this bound, apart from powers of $`\log V`$, is $`1-1/(k(2k+1))`$. Since $`k(2k+1)\lt4(k^2-1)`$ for $`k\ge2`$, this gives $`b=O_k(V^{1-\delta})`$.

## The disjoint part

Discard the crowded sets and the at most $`k`$ sets with chosen prime at most $`k`$. Suppose $`s`$ sets remain. In each retained prime coordinate $`p`$, at most $`k`$ different nonzero residues occur. Some target residue needs at least $`D_k(p)`$ occurrences of these residues. Indeed, even augmenting the available residues to exactly $`k`$ cannot give smaller diameter than this minimum.

Use all the chosen targets simultaneously. Their required numbers of terms now add, because the sets are pairwise disjoint. It follows that

```math
h-1\ge\sum_Y D_k(p(Y))
\ge H(s)-ks.
```

This first implies $`s=O_k(V)`$, since $`H(s)/s`$ tends to infinity and $`H(V+1)>h`$. If $`s>V+1`$, then

```math
(s-V-1)\rho p_{V+1}^w\le H(s)-H(V+1)\le ks.
```

This gives $`s\le V+O_k(V^{1-w})`$. Together with the discarded sets this proves the desired upper estimate. The bound holds for arbitrary finite subfamilies, so no finiteness assumption about the family is needed.

## Lower bound at every exact order

Take the first $`s`$ primes greater than $`k`$, denoted by $`q_1,\ldots,q_s`$. We can take

```math
s=\left\lfloor V-C_k V^{1-\delta}\right\rfloor,\qquad
\sum_{i=1}^s D_k(q_i)\le h-1
```

for a sufficiently large constant $`C_k`$ and sufficiently large $`h`$. To check this, put $`l=\#\{p:p\le k,\ p\text{ prime}\}`$. The sum is bounded above by

```math
H(s+l)+O_k\left(V(V\log V)^{w-\delta}\right).
```

The gap from $`H(s+l)`$ to $`H(V)`$ is at least a constant times $`C_k V^{1-\delta}(V\log V)^w`$ for large $`V`$, by the prime number theorem. This absorbs the error and one more term in the order budget.

For each $`q_i`$ choose $`k`$ nonzero residues attaining the minimum diameter. Put $`t=h-1-\sum_iD_k(q_i)`$. If $`t>0`$, use one additional prime $`q`$ larger than all these primes and with $`q-1>t^2`$. In this coordinate take the residues from one through $`r=\lceil(q-1)/t\rceil`$. Their directed diameter is exactly $`t`$ because

```math
(t-1)r\lt q-1\le tr.
```

For $`t=0`$ omit this coordinate.

Let $`P`$ be the product of all the primes used. Take one positive representative of each chosen nonzero residue on its own coordinate with all other coordinates zero, and adjoin **all positive multiples of $`P`$**. The minimum number of nonzero-coordinate terms needed for a residue vector is the sum of its individual distances, since every such term affects just one coordinate. Thus the largest distance is exactly $`h-1`$.

Every sufficiently large integer is a sum of exactly $`h`$ terms. Choose a shortest residue representation, then split the positive multiple of $`P`$ left over into the required number of positive multiples. There are only finitely many chosen representations, so a single threshold works. In a farthest residue class every sum of $`h-1`$ terms would have to use only the finitely many representatives. Such sums cannot cover that class cofinitely. Hence the order is exactly $`h`$.

The $`k`$ terms on each of the first $`s`$ coordinates are essential as a set. Deleting them confines all survivors to zero in that coordinate. After deleting a proper subset, at least one nonzero entry remains there, which generates the prime group. All other coordinates remain generated independently. The resulting finite diameter and full set of positive multiples again give a basis. This proves the lower estimate for size exactly $`k`$ and order exactly $`h`$, completing the proof for all four conventions.
