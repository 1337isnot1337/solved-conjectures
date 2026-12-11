# A three-term basis with infinitely many deletions of order five

We construct a set $`A\subseteq\mathbb N_0`$ with $`3A`$ cofinite and infinitely many $`b\in A`$ for which $`4(A\setminus\{b\})`$ is not cofinite. Here $`jX`$ allows repetitions. By the [upper bound](upper.md), all but at most two of these deletions give least order five.

## Strategy

We single out an increasing collection of elements, called marks. Whenever $`x`$ is a mark, we impose the following condition on the present set $`B`$.

```math
x+a=u+v,\qquad a,u,v\in B
\quad\Longrightarrow\quad x\in\{u,v\}.
```

We include $`a=x`$. Call this **uniqueness at $`x`$**. It places no restriction on the number of representations of sums that have no representation involving a mark. In particular, a whole residue class can supply many pairs. This distinction is important at order three.

At any time only a finite initial segment of the basis has been fixed. We also have an infinite set available for continuing it, in one residue class. Two of its elements and one fixed element can cover all sufficiently large integers. We will repeatedly change the residue class, make a gap after deleting a chosen mark, and move the end of the fixed segment past the gap. The threshold for three-term coverage will never change.

## Pairs in a residue class

Say that $`V`$ is **rich in class $`d`$ modulo $`m`$** if $`V\subseteq\mathbb N_0`$ is in that class and has the property below for some positive multiple $`D`$ of $`m`$. For every positive integer $`k`$ coprime to $`D`$ and every two classes $`i,j`$ modulo $`k`$, each sufficiently large integer

```math
s\equiv 2d\pmod m,\qquad s\equiv i+j\pmod k
```

has at least $`\delta s`$ unordered representations as a sum of two **distinct** elements of $`V`$ with residues $`i,j`$ modulo $`k`$, for some $`\delta\gt0`$. Both $`\delta`$ and the threshold can depend on $`V,m,k,i,j`$. This includes $`k=1`$. Finitely many changes within the class do not affect richness. A full class has the property by the Chinese remainder theorem, counting the first entry in $`[0,s]`$ and allowing for at most two orientations and one diagonal. Distinct unordered pairs with a given sum are automatically disjoint.

## Data fixed at each step

* We have a cutoff $`M`$, finite sets $`C\subseteq E\subseteq[0,M]\cap\mathbb Z`$, and a set $`V`$ above $`M`$ rich in class $`d`$ modulo an odd prime power $`m\gt 8(|C|+2)`$.
* The set $`E`$ meets every class modulo $`m`$. No $`x\in C`$ is in class $`d`$. We have uniqueness at every $`x\in C`$ in $`E\cup V`$.
* The set $`3(E\cup V)`$ contains all integers at least $`N`$, for one fixed $`N`$.

Initially take $`m=19`$, $`M=18`$, $`E=\{0,\ldots,18\}`$, $`C=\varnothing`$ and $`V`$ the multiples of $`19`$ above $`M`$. For every residue choose one member of $`E`$ and use two terms of $`V`$. This gives an initial $`N`$.

### Adding a mark

First add one new mark $`a`$ above $`M`$, chosen in any class different from $`d`$. To see that this is possible, apply the [thinning lemma](pairs.md) with finite set $`F=E\cup\{a\}`$, marks $`C\cup\{a\}`$, tail $`V`$ and no four-term restriction. Choose the two cutoffs $`L,J`$ of that lemma first, with $`L\ge 2M+2`$. Choose $`a\gt 2J+2M`$. Sums of two elements of $`E\cup(V\cap[0,J])\cup\{a\}`$ with zero, one or two occurrences of $`a`$ are in disjoint ranges. Thus the required finite uniqueness holds.

Write $`V'`$ for the resulting tail. Up through $`L`$ coverage is preserved. For $`g\gt L`$ choose $`p\in E`$ so that $`g-p\equiv2d\pmod m`$. The lemma gives a pair in $`V'`$ summing to $`g-p`$ unless $`g-p=x+f`$ with $`x\in C\cup\{a\}`$, $`f\in F`$. In that case $`g=p+x+f`$ already has three terms. Absorb everything through $`a`$ into the fixed segment and keep the rest of $`V'`$ as the new tail. Write $`E,C,M,V`$ for these updated data. We still have $`m\gt 8(|C|+1)`$.

### Choosing the mark for the gap

Choose any $`b\in C`$. By the [change of modulus](pairs.md#changing-the-modulus) we can replace the current set by $`O\cup T`$, unchanged up to $`M`$, with the following properties.

1. The new modulus $`q\gt8(|C|+2)`$ is a power of a prime greater than three. The finite set $`O\supseteq E`$ meets every class modulo $`q`$ and $`b`$ is alone in its class. The set $`T`$ is disjoint from $`O`$ and rich in class $`c`$ modulo $`q`$.
2. No mark is in class $`c`$ or $`r=(b+c)/2`$ modulo $`q`$. In particular $`b\not\equiv c`$.
3. Uniqueness holds at all marks and $`3(O\cup T)`$ still covers every integer from $`N`$ onward.

The [gap construction](gap.md) changes this set only above $`M`$. It gives a finite $`F\supseteq O`$, a rich tail $`T'\subseteq T`$ in the same class, and an integer $`n\gt M`$ such that for $`B=F\cup T'`$ we have

```math
[N,\infty)\cap\mathbb Z\subseteq3B,\qquad
n\notin4(B\setminus\{b\}),
```

with uniqueness at all marks. Set $`M'=\max(F\cup\{n\})`$. The next data are $`E'=B\cap[0,M']`$, the same marks $`C`$, the tail $`B\cap(M',\infty)`$ and $`q,c`$ in place of $`m,d`$. All requirements are restored.

## Passing to the limit

Number the marks in order of introduction. At step $`j`$ use the mark of index $`1+\nu_2(j)`$, where $`\nu_2(j)`$ is the exponent of two in $`j`$. Its index is at most $`j`$ and each index recurs infinitely often. Let $`A`$ be the union of the fixed segments. The cutoffs strictly increase and all later changes are above them.

For each $`g\ge N`$ a fixed segment eventually reaches $`g`$. Nonnegativity ensures the three terms representing $`g`$ already lie in that segment. The same reasoning makes every four-term omission permanent. Each mark thus has infinitely many omissions after its deletion.

For completeness, $`A`$ has least order exactly three. Take a mark $`b`$ with a four-term gap $`n`$ as large as desired, a different mark $`d`$, and $`e\in A\setminus\{b,d\}`$. If $`2A`$ were cofinite then both $`n-2d`$ and $`n-d-e`$ would be sums of two terms, necessarily using $`b`$. Thus $`n-b-d=d+x=e+y`$ for $`x,y\in A`$ larger than $`b,d,e`$, contrary to uniqueness at $`d`$. Cofiniteness at order one also implies it at order two. This proves the assertion.
