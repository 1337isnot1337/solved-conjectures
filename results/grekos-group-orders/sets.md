# Typical and maximal orders after deleting a finite set

We use the two functions of [Bienvenu, Girard and Lê, Sections 1.2 and 1.4](https://ems.press/content/serial-article-files/37164?nt=1#page=9). Fix an infinite translatable semigroup $`T`$, with group of differences $`G`$. The [order](README.md#statement) of a subset is defined by cofiniteness, using exactly the specified number of terms with repetitions allowed. A finite set $`F\subset A`$ is regular if $`A\setminus F`$ still has finite order. For bases $`A\subseteq T`$ of order at most $`h`$, write

* $`X_T(h,k)`$ for the largest order after any regular deletion of size $`k`$,
* $`S_T(h,k)`$ for the least bound on the orders after all but finitely many regular deletions of size $`k`$ in each basis.

We abbreviate these by $`X(h,k),S(h,k)`$. In particular $`S(h,1)=S_T(h)`$ from the [singleton theorem](uniform.md). At $`h=1`$ both functions are identically one, so take $`h\ge2`$.

## Theorems

**Comparison.** For every $`k\ge2`$,

```math
X(h,k-1)\ \le\ S(h,k)\ \le\ X(h,k-1)+h-1.
```

There is a bound depending only on $`h,k`$ for the number of regular deletions exceeding the displayed upper bound in any one basis.

**Growth.** Put $`M(h,k)=\binom{h+k-1}{k}`$. For all $`k\ge1`$,

```math
X(h,k)\le 2hM(h,k).
```

If $`G`$ has unbounded exponent, then

```math
\begin{aligned}
X(h,k)&\asymp_k h^{k+1},\qquad S(h,k)\asymp_k h^k
&&\text{as }h\to\infty\text{ for fixed }k,
\\ X(h,k)&\asymp_h k^{h-1},\qquad S(h,k)\asymp_h k^{h-1}
&&\text{as }k\to\infty\text{ for fixed }h.
\end{aligned}
```

The constants are independent of $`T`$. Thus for every fixed $`k`$ the typical order is strictly smaller than the maximum for all sufficiently large $`h`$, with ratio of order $`1/h`$. For fixed $`k\ge2`$ one also has $`S(h,k)\sim X(h,k-1)`$. A [joint estimate](#when-both-parameters-vary) gives the logarithms up to relative error tending to zero even when both parameters vary.

If $`G`$ has finite exponent $`e`$, then uniformly for $`h\ge2,k\ge1`$,

```math
X(h,k)\asymp_e S(h,k)\asymp_e h\big(1+\log(1+k/h)\big).
```

In fact put $`r=\min\{a\ge1:\{ag:g\in G\}\text{ is finite}\}`$. For each fixed group, as $`k/h\to\infty`$,

```math
S(h,k)\sim X(h,k)\sim(r-1)(h-1)\log_r(k/h).
```

The [bounded-exponent proof](bounded.md) uses entropy on coefficient vectors and gives a sharp leading bound on the positive diameter of finite abelian groups of bounded exponent. For either class of groups $`S(h,k)\sim X(h,k-1)`$ at fixed $`h`$ as $`k\to\infty`$.

**Strictness.** The inequality $`S(h,k)\le X(h,k)`$ in the question before Theorem 10 need **not** be strict, even for $`h\ge2`$. For every infinite group of finite exponent and every fixed $`h\ge2`$, among $`2\le k\le K`$ there are at most $`O_{e,h}(\log K)`$ strict inequalities. Indeed $`X(h,k)`$ is nondecreasing in $`k`$, as shown [below](#the-common-intersection-of-bad-deletions). Every strict inequality forces a jump of at least one from $`X(h,k-1)`$ to $`X(h,k)`$ by the comparison. These jumps sum to at most $`X(h,K)=O_{e,h}(\log K)`$. Thus equality holds on a set of deletion sizes of natural density one. Together with strictness for unbounded exponent at fixed $`k`$ and large $`h`$, this shows that both behaviors occur. We do not decide every individual parameter.

**Relation to the source.** These results extend the Nash–Nathanson growth bounds to general groups. The fixed-$`h`$ assertion of [Theorem 7, page 7](https://ems.press/content/serial-article-files/37164?nt=1#page=7) conflicts with the upper bound above. We give the issue with the quotient construction and an explicit counterexample to Proposition 30 [below](#the-quotient-lift-at-fixed-order). The other assertion, for fixed $`k`$, follows with stronger quantifiers from our lower bound.

## A finite cover

The group $`G`$ contains $`T`$ and $`(T+g)\mathbin{\triangle}T`$ is finite for every $`g\in G`$ by translatability. We may therefore shift a basis by any fixed group element when testing whether its sumset covers all but finitely many elements of $`T`$. A fixed translation also suffices to pass from a shorter to any longer positive length.

Let $`F`$ be a regular deletion of size $`k`$ from $`A`$. Translate $`A,F`$ together so that $`B=A\setminus F`$ contains zero. Write $`0F=\{0\}`$ and

```math
D=hB,\qquad P=\bigcup_{j=0}^{h-1}jF,\qquad |P|\le M(h,k).
```

Except for the finite set $`hF`$, every sum in $`hA`$ uses at least one term of $`B`$. Hence $`D+P`$ covers all but finitely many elements of $`T`$. The count of $`P`$ is the multiset count in [Nash and Nathanson, proof of Theorem 4, pp. 370–371](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1985-51.pdf#page=8).

Fix a translation-invariant finitely additive probability $`\mu`$ on $`G`$ giving $`T`$ measure one, as in [Bienvenu, Girard and Lê, Section 2.4](https://arxiv.org/pdf/2002.03919v3). Equivalently use an invariant mean on $`T`$ on restrictions of functions from $`G`$. Invariance extends to differences of elements of $`T`$. Finite sets have measure zero. Thus $`\mu(D)\ge1/M(h,k)`$.

## A bound on the maximal order

Let $`d^*`$ be upper Banach density, the supremum over translation-invariant means on $`G`$. We use [Griesmer, Theorem 1.10](https://arxiv.org/pdf/2602.19014#page=5), for discrete abelian groups of any cardinality. If $`d^*(U+V)\lt d^*(U)+d^*(V)`$ for two nonempty sets, then for some subgroup $`K`$ of finite index,

```math
d^*(U+V)=d^*(U+V+K).
```

Put $`M=M(h,k)`$. We claim that for all $`j\ge1`$,

```math
d^*(jD)\ge\min\left(1,\frac{j+1}{2M}\right).
```

This holds at one by the finite cover. If $`d^*(jD)\ge d^*((j-1)D)+d^*(D)`$ the step follows by induction. Otherwise apply the cited theorem to $`(j-1)D,D`$. Let $`H`$ be the stabilizer of $`jD+K`$, which contains $`K`$. Write $`R`$ for the image of $`D`$ in $`G/H`$ and $`n=[G:H]`$. We have

```math
d^*(jD)=\frac{|jR|}{n},\qquad n\le M|R|.
```

Indeed every coset has $`\mu`$-measure $`1/n`$, so the cover $`D+P`$ meets every coset. The density identity follows because all invariant means agree on unions of cosets. If $`n=1`$ we are done. Otherwise $`|R|\ge2`$, since $`D`$ contains $`B`$ and zero and some multiple sum of $`B`$ meets every coset by regularity. By construction $`jR`$ has trivial stabilizer. Each earlier sumset also has trivial stabilizer since a period would persist under addition. Applying [Kneser's addition theorem](https://arxiv.org/abs/1303.3539) at each step gives

```math
\frac{|jR|}{n}\ge\frac{j(|R|-1)+1}{M|R|}
\ge\frac{j+1}{2M}.
```

This proves the claim.

In particular $`d^*((2M-1)D)=1`$. Choose a mean giving this set measure greater than $`1-1/|P|`$. Intersecting its translates by $`-p`$, $`p\in P`$, gives some $`x`$ with $`x+P\subseteq(2M-1)D`$. For all but finitely many $`t\in T`$ we have $`t-x\in D+P`$, so $`t\in(2M)D`$. This last step is needed because upper Banach density one by itself does not imply cofiniteness. We have proved $`X(h,k)\le 2hM`$.

## The common intersection of bad deletions

Every finite regular deletion can be enlarged by one element in infinitely many ways while staying regular. Apply [Bienvenu, Girard and Lê, Theorem 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9) to the remaining basis, using cofiniteness directly at order one. Its order cannot decrease on further deletion. Consequently $`X(h,k)`$ is nondecreasing in $`k`$ and $`S(h,k)\ge X(h,k-1)`$ for $`k\ge2`$.

Put $`Q=X(h,k-1)`$. We have $`Q\ge h+1`$ since $`X(h,1)\ge S(h,1)`$ and the [singleton bounds](uniform.md) give this lower bound also at two. Keep $`M=M(h,k)`$ and set $`l=M(M-1)(Q-1)`$.

Suppose more than $`k!l^k`$ regular deletions give order greater than $`Q+h-1`$. By the sunflower lemma, $`l+1`$ of them are of the form $`F_i=C\cup P_i`$ with the $`P_i`$ nonempty, disjoint from $`C`$ and mutually disjoint. For completeness, if there are no $`l+1`$ disjoint sets, a maximal disjoint family has union of size at most $`kl`$ meeting all sets. Some element lies in more than $`(k-1)!l^{k-1}`$ sets. Remove it from these sets and use induction, then restore it in the common intersection. The assertion at size one is immediate.

The core $`C`$ is regular and has size at most $`k-1`$, so $`B=A\setminus C`$ has order at most $`Q`$. This also holds for the empty core. Translate once so zero lies in all $`B_i=B\setminus P_i`$. By the finite cover, $`\mu(hB_i)\ge1/M`$ for each $`i`$.

For all but finitely many $`t\in T`$ pick a representation by $`Q`$ terms of $`B`$. We may exclude the finite sumset $`Q(\bigcup_i P_i)`$. At most $`Q-1`$ petals can meet this representation. Integrating the resulting pointwise inequality gives

```math
\sum_i\big(1-\mu(QB_i)\big)\le Q-1.
```

Choose $`i`$ with $`1-\mu(QB_i)\lt1/(M(M-1))`$. There are at most $`M-1`$ nonempty sums $`p`$ of at most $`h-1`$ terms from $`F_i`$. We may therefore choose $`x\in hB_i`$ for which $`x+p\in QB_i`$ for all these sums at once. Indeed the union of the excluded translates has measure less than $`1/M`$.

For all but finitely many $`t\in T`$, represent $`t-x`$ by $`h`$ terms of $`A`$ with at least one from $`B_i`$. If all are from $`B_i`$, then $`t\in2hB_i`$. If $`j\ge1`$ of the terms belong to $`F_i`$, use $`x+p`$ for their sum $`p`$ together with $`x`$. This costs $`Q+h-j`$ terms overall. Both bounds are at most $`Q+h-1`$. Padding by zero gives the contradiction.

## The quotient lift at fixed order

[Proposition 30 on page 37 of the published paper](https://ems.press/content/serial-article-files/37164?nt=1#page=37) states $`X_G(h,k)\ge X^*_{G/H}(h,k)`$ for an infinite subgroup $`H`$ of an infinite abelian group $`G`$. The starred function uses full sumset coverage in the quotient, including for finite groups. Its proposed lift chooses one representative for each deleted element and takes whole fibers for the rest. A residue with only all-deleted representations then has only finitely many representatives in the sumset upstairs. The claim of order at most $`h`$ fails in general.

Indeed take $`G=\mathbb Z`$, $`H=64\mathbb Z`$ and

```math
A=\{0,1,\ldots,7\}\cup\{8,16,\ldots,56\}
\quad\text{in }\mathbb Z/64\mathbb Z.
```

Every residue has a two-digit base-eight expansion, so $`2A`$ is full. Delete the thirteen elements other than zero and one. The remaining set has order 63. The only unordered pair for 18 before deletion is 2 and 16, both deleted. More decisively, the maximal-order bound gives

```math
X_{\mathbb Z}(2,13)\le 4\binom{14}{13}=56\lt63
\le X^*_{\mathbb Z/64\mathbb Z}(2,13).
```

Thus the inequality itself fails. The argument works if every quotient element has a representation at the given length using a surviving term. One can always get this condition at length $`h+1`$ by reserving a surviving term and representing the difference. This change of order matters in the fixed-$`h`$ part of Theorem 7. The bound $`X(h,k)\le2hM(h,k)=O_h(k^{h-1})`$ precludes the asserted growth of at least a constant times $`k^h`$ along any unbounded sequence. The next argument supplies matching lower bounds with a free term built in.

## Lower bounds for unbounded exponent

Suppose $`G`$ has unbounded exponent. There is a homomorphism $`\chi:G\to\mathbb R/\mathbb Z`$ with dense image. Indeed the character group is a compact subgroup of the product of circles indexed by $`G`$. If every character had finite image, this group would be a countable union of its closed subgroups killed by each positive integer. By Baire's theorem some such subgroup has interior, hence is open and of finite index. Thus the entire character group would have bounded exponent. Characters separate points, since a nonzero character value on a given nonzero element can be prescribed on its cyclic subgroup and extended by divisibility of the circle. Indeed, given a character on a subgroup, its value on a new generator is unrestricted if no positive multiple lies in that subgroup. Otherwise take a root of the prescribed value at the first such multiple. A maximal extension exists by the union of chains and must be defined everywhere. This contradicts the hypothesis. An infinite subgroup of the circle is dense.

Every nonempty open arc has infinitely many preimages in $`T`$. Finitely many translates of the arc by character values cover the circle by compactness. The corresponding shifts of any $`t\in T`$ belong to $`T`$ with finitely many exceptions, and at least one hits the arc. Removing finitely many terms from $`T`$ does not affect this conclusion.

**Circle lemma.** Suppose every residue modulo $`m\ge2`$ is a sum of at most $`h-s`$ terms of a given list of at most $`k`$ residues, where $`1\le s\le h-1`$. Then

```math
X(h,k)\ge sm.
```

Choose $`1/(sm)\lt\delta\lt1/(sm-1)`$ and let $`I=(0,\delta)`$ on the circle. The open arcs $`j/m+sI`$ cover the circle. Choose distinct marks in $`T`$ with images sufficiently close to the listed fractions that the translates of $`sI`$ by the corresponding marked sums still cover. This is possible by compactness, using one prescribed sum for each residue.

Take $`B`$ to be the preimage in $`T`$ of $`I`$, omitting the marks. Use $`h-j`$ terms of $`B`$ with a marked sum of length $`j`$. Indeed $`(h-j)I`$ contains $`sI`$ for $`j\le h-s`$ since these arcs are the projections of open real intervals starting at zero. Using density in $`I`$, fix all but one of those $`B`$ terms, allowing all possible such choices. Their images together with the marked sum translate $`I`$ to an open cover. Take a finite subcover. Now any $`t\in T`$ outside a finite set can be represented by $`h`$ terms. Subtract the fixed terms of a covering arc for $`\chi(t)`$. The remainder belongs to $`T`$ by translatability outside finitely many exceptions, has image in $`I`$ and avoids the finite set of marks outside finitely many more exceptions.

The same argument with no marks gives finite order for $`B`$ at any length $`r`$ with $`r\delta>1`$. But $`(sm-1)I`$ misses an open arc, so $`B`$ has order at least $`sm`$. This proves the lemma by monotonicity in the deletion size.

For fixed $`k`$ and large $`h`$, let $`a=\lfloor h/(k+1)\rfloor`$ and $`m=(a+1)^k`$. Use the $`k`$ place values in base $`a+1`$. At most $`ka`$ terms are needed, so we may take $`s=a`$. This gives $`X(h,k)\gg_k h^{k+1}`$.

For fixed $`h`$ and large $`k`$, let $`a=\lfloor k/(h-1)\rfloor+1`$ and $`m=a^{h-1}`$. List the $`a-1`$ nonzero digits times each of the $`h-1`$ place values. This uses at most $`k`$ residues and at most $`h-1`$ terms in each representation. With $`s=1`$ it gives $`X(h,k)\gg_h k^{h-1}`$.

Together with the maximal-order upper bound, the comparison and the singleton theorem these prove the claimed growth in each parameter.

### When both parameters vary

For unbounded exponent, uniformly as $`h+k\to\infty`$,

```math
\log X(h,k)\sim\log\big(hM(h,k)\big),\qquad
\log S(h,k)\sim\log\big(hM(h,k-1)\big).
```

For $`X`$ write $`n=h-1`$. If $`k/n\to\infty`$, the digit list in the second construction gives $`\log X\ge n\log(k/n)`$. On the other hand $`\log(hM)\le\log h+n\log(\mathrm e(1+k/n))`$. If $`n/k\to\infty`$, the first construction gives $`\log X\ge(k+1)\log(n/k)-O(k+1)`$ while $`\log(hM)\le\log h+k\log(\mathrm e(1+n/k))`$. Both comparisons give the asserted equivalent.

Suppose $`n,k`$ tend to infinity with ratio bounded above and below by positive constants. Put $`t=\lceil\log_2(n+k+1)\rceil`$ and $`L=\binom{n+k-2t}{k-t}`$. Choose a prime $`m`$ between $`L/4`$ and $`L/2`$ by Bertrand's postulate. For large parameters $`m>n`$. Choose $`k-t`$ independent uniform residues modulo $`m`$. Among the $`L`$ nonnegative coefficient vectors of total at most $`n-t`$, the expected number of ordered pairs producing the same sum is

```math
L+L(L-1)/m.
```

Indeed each nonzero difference of vectors has a nonzero coefficient modulo $`m`$. By Cauchy–Schwarz some list covers more than half the residues. For a covered set $`U`$ with missing fraction $`\rho`$, some shift $`a`$ makes the missing fraction of $`U\cup(U+a)`$ at most $`\rho^2`$, by averaging. Include that shift once as an additional available term. After $`t`$ such steps fewer than $`m2^{-2^t}\lt1`$ residues are missing, so the circle lemma gives $`X(h,k)\ge m`$. Removing $`t`$ from both parameters costs $`O(t)`$ in the logarithm of the binomial coefficient by the bounds on their ratio. This is negligible since $`\log M`$ is of order $`n+k`$. The three cases cover all sequences by taking subsequences of the ratio. For $`S`$ use the comparison, $`X(h,k-1)\ge h`$ and the singleton bounds.
