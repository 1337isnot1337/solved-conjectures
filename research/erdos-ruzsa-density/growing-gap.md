# The modular comparisons fail if the gap bound can grow

OpenAI Codex and Cinna Davis

The [finite obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/db681ef04d28da40115b188a1f52db081c4c1c09/research/erdos-ruzsa-density/finite-obstruction.md) already rules out both [proposed universal inequalities](https://github.com/1337isnot1337/solved-conjectures/issues/1813#issuecomment-8112386227). Here we give the deduction. It matters how the quantifiers on the gap bound are ordered.

Let $`S`$ be the total of a strictly increasing finite list of positive integers, $`A`$ its subset sums including zero, and

```math
c=\max_i\left(a_i-\sum_{j<i}a_j\right),\quad L=S+c,\quad H=1-|A|/L .
```

**Proposition.** Given any function $`w:\mathbb N\to\mathbb R`$ tending to infinity, there are lists as above and integers $`y\to\infty`$ such that

```math
 c\le w(y),\qquad c=o(y),\qquad
 \max_i a_i=o(y),\qquad y=o(L),\qquad H\to\tfrac12.
```

Uniformly over all integer moduli $`b`$ with $`y/2\le e=L-b\le y`$ these lists satisfy

```math
 \frac{|A|}{L}-\frac{|A\bmod b|}{b}
     =\left(\tfrac12+o(1)\right)\frac{e}{b}.
```

In particular the proposed inequality $`|A|b\le L|A\bmod b|`$ fails, as does the stronger comparison by paired cutoffs. Even adjoining any one of the indicated labels decreases the normalized density. That decrease is asymptotic to $`e/(2(L+b))`$.

**Proof.** In Section 4 of the finite obstruction fix an even square $`m`$, put $`n=m^8`$ and $`\delta=m^{-1/2}`$, and choose the modulus $`D`$ and the initial lifts with total $`F\ge D`$ there. Now choose $`p`$ and put $`U=(2^p-1)D`$. The sorted list consists of these lifts, the binary weights $`D,2D,\ldots,2^{p-1}D`$, and $`n`$ weights $`U+c_i`$ with $`0\le c_i<D`$. The original lifts have distinct positive values and nonzero residues modulo $`D`$. The $`c_i`$ are distinct. Require $`(F+nD)/U\le1/m`$.

The lifts are individually at most $`F`$. A binary weight has all its smaller binary weights before it, leaving overshoot at most $`D`$. A last weight is at most $`U+F`$, already present in total weight. Thus $`c\le F`$ **independently of $`p`$**. Choose $`p`$ still larger if necessary so that

```math
 y=\lfloor\delta n/4\rfloor U,\qquad w(y)\ge F.
```

As $`m`$ grows we have $`S=(n+1)U+O(U/m)`$ and $`\max_i a_i<U+D`$. These give the scale assertions. The two density estimates of the finite obstruction give $`H=1/2+o(1)`$ and $`|[0,y)\setminus A|=o(y)`$. Replacing $`S+1`$ by $`S+c`$ in the first estimate costs $`o(1)`$.

For each modulus in the band we have $`S/2<b\le S`$ for large $`m`$. Put $`r=S-b=e-c`$. The number of identifications when folding modulo $`b`$ is

```math
 |A\cap(A+b)|=|A\cap(r-A)|
 \ge r+1-2|[0,y)\setminus A|=e-o(e),
```

by reflection about $`S/2`$ and $`e\ge y/2`$. The count is at most $`e`$. Substitution into the [two loss identities](https://github.com/1337isnot1337/solved-conjectures/blob/9ead8d42fcb1858564cd4cb53c95185129825d1d/research/erdos-ruzsa-density/modular-implication.md) gives the assertions on the densities. For the paired assertion, some interval of length $`e`$ in $`[0,L)`$ contains at most $`(1/2+o(1))e`$ sums by partitioning into full intervals and a remainder. This violates the [equivalent reflection comparison](https://github.com/1337isnot1337/solved-conjectures/blob/9ead8d42fcb1858564cd4cb53c95185129825d1d/research/erdos-ruzsa-density/hole-ratio.md#why-reflection-would-suffice).

The lists are finite and vary with $`m`$. The proof supplies no common bound on $`c`$. It leaves open the sufficient condition in which one first fixes $`c`$, then allows a positive comparison constant depending on $`c`$ and takes a limit. It also leaves open [Erdős’s question](https://www.impan.pl/shop/publication/transaction/download/product/107061#page=1) about one infinite list.
