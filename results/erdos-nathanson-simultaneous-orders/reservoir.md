# A sparse Sidon set with many disjoint representations

Fix an integer $`w\ge4`$. Choose $`\alpha`$ so that

```math
1 \lt w\alpha,\qquad (w-1)\alpha\lt1,\qquad (w+3)\alpha\lt2 .
```

This is possible with $`\alpha`$ arbitrarily close to $`1/w`$, since $`w\gt3`$. A Sidon set has unique unordered pair sums, including doubles.

## Lemma

There is an infinite Sidon set $`R`$ of positive integers with the following properties.

**1. Growth.** $`|R\cap[1,X]|=O(X^\alpha)`$.

**2. Short linear forms.** Fix $`1\le j\le w-1`$ and nonzero integer coefficients $`c_1,\ldots,c_j`$. The number of ordered solutions of

```math
\sum_{i=1}^j c_i x_i=t
```

in **distinct** elements of $`R`$ is bounded independently of the integer $`t`$. The number of $`t`$ in $`[-X,X]`$ admitting such a solution is $`o(X)`$.

**3. Sums with prescribed residues.** For any fixed modulus $`q\ge1`$ and residue list $`r_1,\ldots,r_w`$, every sufficiently large $`z\equiv\sum r_i\pmod q`$ has at least $`(\log z)^3/3`$ pairwise disjoint representations

```math
z=x_1+\cdots+x_w,\qquad
x_i\in R,\quad x_i\equiv r_i\pmod q,\quad
\frac{z}{2w}\le x_i\le\frac{2z}{w}.
```

All $`w`$ entries in a representation are distinct. Disjointness means no integer occurs in two of the representations.

The properties persist on deleting a finite set. For the second property one can group equal variables, omit any zero coefficients and include the value zero separately when considering the **set of values** of a form with repetitions. This observation makes no assertion about the count of solutions with canceling terms.

## Sparse linear forms

Independently include each positive integer $`x`$ in $`S`$ with probability $`x^{\alpha-1}`$. The expectation and variance of $`|S\cap[1,X]|`$ are $`O(X^\alpha)`$. Chebyshev's inequality on powers of two and the first Borel–Cantelli lemma give property 1 almost surely.

For a fixed coefficient list as in property 2, the expected number of solutions at $`t`$ is

```math
O\big((1+|t|)^{j\alpha-1}\big).
```

Indeed, group solutions by a largest coordinate in $`[D,2D)`$ for dyadic $`D`$. Once its index and the other entries are chosen it is determined, with probability weight at most $`D^{\alpha-1}`$. Distinctness permits multiplication of weights. Summing the other weights gives $`O(D^{(j-1)\alpha})`$, and $`D\ge |t|/(2\sum |c_i|)`$. The geometric sum converges since $`j\alpha\lt1`$.

Consequently the expected number of represented integers of absolute value at most $`X`$ is $`O(X^{j\alpha})`$. Markov's inequality at dyadic $`X`$ with threshold $`X^{(1+j\alpha)/2}`$ proves the assertion about the set of values.

If the expected number of solutions is $`\mu`$, the probability of $`k`$ solutions with pairwise disjoint supports is at most $`\mu^k`$. Sum the products of the probabilities over disjoint choices, then drop the disjointness restriction on that sum of products. Choose $`k`$ with $`k(1-j\alpha)\gt1`$. Borel–Cantelli over $`t\in\mathbb Z`$ gives a uniform bound on disjoint families almost surely, since the exceptional finitely many $`t`$ each have finitely many solutions by the expectation estimate.

To bound *all* solutions, take a maximal disjoint family. Its union meets every solution and has bounded size. Fix an element of the union and its position in a solution. Induction on $`j`$ bounds the number of completions uniformly in the remaining right hand side, starting with one coordinate. All of this holds simultaneously for the countably many coefficient lists.

## Disjoint representations before enforcing the Sidon condition

Fix $`q`$ and the residue list. For admissible large $`z`$ there are $`\gg z^{w-1}`$ ordered, distinct, balanced candidate tuples in the specified progressions. Choose the first $`w-1`$ entries within $`z/(4w^2)`$ of $`z/w`$, then use the sum to fix the last one. Equalities between two positions exclude only $`O(z^{w-2})`$ choices each. Excluding any $`O((\log z)^3)`$ integers from all positions still leaves $`\gg z^{w-1}`$ candidates.

For this $`z`$ alone, take $`L=\lceil(\log z)^3\rceil`$ independent samples, each with independent inclusion probabilities $`x^{\alpha-1}/L`$. Their union is stochastically contained in $`S`$ since its indicators are independent and their probabilities are at most $`x^{\alpha-1}`$. In successive samples seek one representation avoiding all the earlier chosen entries. Conditional on any past, the expected count in the new sample is

```math
\mu\gg z^{w\alpha-1}/L^w .
```

For two tuples sharing exactly $`k`$ entries with $`1\le k\lt w`$, there are $`O(z^{2w-k-2})`$ choices. The two sum equations each determine one unshared entry. The joint probability is $`O((z^{\alpha-1}/L)^{2w-k})`$. Sharing all entries costs at most $`w!`$ copies per tuple, while disjoint tuples are independent. The variance divided by $`\mu^2`$ is thus at most

```math
O\left(\mu^{-1}+\sum_{k=1}^{w-1}(Lz^{-\alpha})^k\right)=o(1).
```

Each conditional failure probability is at most $`1/8`$ for large $`z`$. By a union bound over sets of failed trials, the probability of fewer than $`L/2`$ successes is at most $`2^L(1/8)^{L/2}`$. This bound applies also to the failure of $`S`$ to contain $`L/2`$ disjoint representations. It is summable over $`z`$. No joint coupling for different $`z`$ is required.

## Removing pair collisions

Delete from $`S`$ the largest element of every nontrivial equality of two pair sums in $`S`$. Call the result $`R`$. Any collision left in $`R`$ would already have lost its largest entry, so $`R`$ is Sidon. We show that only a bounded number of members of **any disjoint family** of balanced $`w`$-term representations of $`z`$ can be damaged by this deletion, uniformly for all sufficiently large $`z`$.

For each damaged tuple attach a witnessing collision. Its largest element is one of the tuple entries. There is no common term on both sides of a nontrivial pair collision. After identifying repeated entries, the witness uses the $`w`$ distinct main variables, plus at most three further distinct auxiliary variables, all at most $`2z/w`$. There are finitely many patterns specifying the four positions of the collision in these variables.

Fix a pattern. The main variables satisfy both a sum equation and the collision equation with the auxiliary terms moved to the other side. The coefficients on the main variables in the collision are nonconstant. At least one is nonzero and neither sign can occur in more than two distinct positions. Two main variables with different coefficients are therefore uniquely determined by all the other variables.

Fix **any subset** of the auxiliary positions to arbitrary integer values in the stated range, called roots. In counting a completion require membership in $`S`$ for all unassigned variables and ignore membership of the roots. The expected number of completions is at most

```math
C z^{2(\alpha-1)} z^{(w-2+3)\alpha}
= C z^{-\eta},\qquad \eta=2-(w+3)\alpha\gt0 .
```

The two determined main variables are balanced, and each other free variable contributes a sum of weights $`O(z^\alpha)`$. This estimate holds for every root assignment.

Choose a fixed $`k`$ with $`k\eta\gt4`$. The probability of $`k`$ completions disjoint outside the roots is at most $`(Cz^{-\eta})^k`$ by the disjoint-support bound. There are $`O(z^3)`$ choices of pattern, root positions and root values. Summing over $`z`$ shows that almost surely, for all sufficiently large $`z`$, **every** such choice has fewer than $`k`$ completions disjoint outside the roots.

Now consider any family with disjoint main tuples, allowing arbitrary overlap in auxiliary entries. A maximal collection of completions disjoint outside the roots supplies at most $`(k-1)(w+3)`$ nonroot entries meeting all completions. Each of these entries occurs as a main variable in at most one member of the family. In all remaining members at least one of these entries is an auxiliary variable. Split according to that entry and its auxiliary position and include it among the roots. Induction on the number of free auxiliary positions gives a uniform bound on the size of the family. When there are none left, the main tuples themselves are disjoint outside the roots.

Summing over patterns costs a constant. Thus at least $`L/2-O(1)`$ disjoint representations survive. This eventually exceeds $`(\log z)^3/3`$. Intersect the probability-one events for all choices of modulus and residue list and fix a realization. This proves the lemma.

[Construction using the lemma](construction.md) · [Statement and scope](README.md)
