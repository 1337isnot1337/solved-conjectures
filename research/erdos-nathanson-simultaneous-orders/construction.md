# Iterating the construction

Fix $`h\ge4`$ and $`\varepsilon\gt0`$, and set $`w=h-1`$. We use $`jX`$ for sums of $`j`$ terms of $`X`$ with repetition and $`j^{\wedge}X`$ for sums of $`j`$ distinct terms. A fixed infinite set of primes $`\mathcal P`$ gives the admissible moduli, those with all prime factors in $`\mathcal P`$.

Start with an infinite Sidon set $`R_0`$ satisfying the [sparse-set requirements](sets.md). In brief, it has counting function $`O(X^\alpha)`$ with $`1/w\lt\alpha\lt\min(1/(w-1),1/w+\varepsilon)`$, bounded counts for sums of at most $`w-1`$ terms, and many disjoint $`w`$-term representations in any prescribed admissible residue classes. At $`w=3`$ the last property comes from a [refinement of Pilatte's proof](pilatte.md).

## The stage lemma

Here is the step that will be repeated. It both creates an omission and arranges the exact order after finite deletions.

Let $`O`$ be a finite nonnegative set disjoint from a set $`R`$ with the sparse-set properties, with $`O\cup R`$ Sidon. Let $`Q\ge7`$ be admissible and $`O`$ represent all its residue classes. Suppose $`b\in O`$ is alone in its class. Choose $`c\not\equiv b\pmod Q`$. With $`T`$ the members of $`R`$ in class $`c`$, suppose $`h^{\wedge}(O\cup T)`$ contains all integers from $`N`$ onward.

Given any cutoff $`M`$, there are arbitrarily large targets $`n\gt\max(M,\max O)`$, a finite set $`W`$ of new labels above $`M`$ outside $`O\cup R`$ and a subset $`R^*\subset R`$ unchanged up to $`M`$, with the following conclusions.

1. $`O\cup W\cup R^*`$ is Sidon and $`R^*`$ retains the sparse-set properties. The size of $`W`$ is bounded in terms of $`h,Q,|O|`$ alone.
2. Put $`B=O\cup W\cup(T\cap R^*)`$. Then $`h^{\wedge}B`$ still contains all integers from $`N`$ onward but $`n\notin(h+1)(B\setminus\{b\})`$.
3. Two distinct $`a_1,a_2\in W`$ exceed $`n`$. For every nonempty $`I\subseteq O\cup\{a_1,a_2\}`$ with $`|I|\le h`$, the set $`W`$ contains $`h+1`$ pairwise disjoint subsets of size $`|I|+2`$ with sum $`a_1+a_2+\sum_{x\in I}x`$.

The [proof of one stage](stage.md) first chooses the finite labels, then uses a [bounded-degree deletion argument](thinning.md) to protect all future choices. The two extra summands in conclusion 3 will be a single shift that works for every possible intersection of a representation with an old deletion set.

## Invariant and initialization

Maintain a cutoff $`M`$, a finite set $`E\subseteq[0,M]`$, and a subset $`R\subset R_0`$ above $`M`$ with the sparse-set properties, such that $`E\cup R`$ is Sidon. Maintain also an admissible modulus $`m`$ and a residue $`d`$. The finite set $`E`$ represents all classes modulo $`m`$. With $`V=\{t\in R:t\equiv d\pmod m\}`$, require $`h^{\wedge}(E\cup V)`$ to contain all integers from a **fixed** $`N`$ onward.

Start with $`M=\min R_0`$, $`E=\{M\}`$, $`R=R_0\setminus E`$ and $`m=1`$. The disjoint-representation property gives $`N`$ by adding $`M`$ to $`w`$ distinct terms from $`R`$. We translate the resulting basis to have minimum zero only at the end.

## Changing the distinguished element

We can arrange the hypotheses of the [stage lemma](stage.md) for **any** $`b\in E`$ while keeping every element up to $`M`$ fixed. There is no restriction on the position of $`b`$ in the ordered set $`E`$.

Choose a prime $`r\in\mathcal P`$ with $`r\ge3`$ coprime to $`m`$. First restrict $`V`$ to $`V^*=\{v\in V:v\not\equiv b\pmod r\}`$. The set $`h^{\wedge}(E\cup V^*)`$ still contains a tail. For a large integer $`g`$ choose $`x\in E`$ congruent to $`g-wd\pmod m`$. Modulo $`r`$, any residue is a sum of $`w`$ residues avoiding $`b`$, since any two sets of size $`r-1`$ in this group have sizes summing to more than $`r`$. Combine these residues with $`d`$ modulo $`m`$ by the Chinese remainder theorem. The disjoint-representation property then represents $`g-x`$ by $`w`$ distinct entries of $`V^*`$. Only finitely many residue lists occur, so one threshold works for all $`g`$.

Choose $`J\ge M`$ above that threshold. Keep $`E`$ and all of $`V\cap[1,J]`$. Let $`Q\ge7`$ be a power of $`r`$ larger than $`J`$. No element kept so far other than $`b`$ is congruent to $`b`$ modulo $`Q`$. Neither is any member of $`V^*`$. Choose one more member of $`R`$ above $`J`$ in each missing residue modulo $`Q`$, using the infinite supply in each class. Call the resulting finite set $`E_1`$. Then $`h^{\wedge}(E_1\cup V^*)`$ contains every integer at least $`N`$, using the original representations up to $`J`$.

Choose $`c\not\equiv b\pmod Q`$. The set $`E_1`$ together with just the members of $`R\setminus E_1`$ congruent to $`c\pmod Q`$ gives all sufficiently large integers as sums of $`h`$ distinct terms. Again use one representative from $`E_1`$ and the disjoint-representation property. Choose a finite threshold $`J'`$ above which this holds and set

```math
O=E_1\cup(V^*\cap[1,J']),\qquad R'=R\setminus O,\qquad
T=\{t\in R':t\equiv c\pmod Q\}.
```

All integers from $`N`$ through $`J'`$ are covered by $`O`$. Above $`J'`$ the just established representations remain available in $`O\cup T`$, since terms moved into $`O`$ are still available. Also $`O\cup R'=E\cup R`$, and $`b`$ is alone in its class in $`O`$. All moduli used are admissible. The data satisfy the hypotheses of the stage lemma, with $`R'`$ in place of $`R`$.

## Securing the next finite part

Use the stage lemma just stated. Let $`M^+`$ be the largest of $`n`$ and the entries of $`O\cup W`$. Replace

```math
(M,E,R,m,d)\quad\text{by}\quad
(M^+,\ B\cap[0,M^+],\ R^*\cap(M^+,\infty),\ Q,\ c).
```

Here $`R^*`$ is obtained by thinning $`R'`$. The new finite set and the new infinite part in class $`c`$ together give exactly $`B`$. The Sidon condition holds even with the unrestricted new infinite set. Restricting above $`M^+`$ is only a finite deletion from $`R^*`$. Up to the old cutoff the set has not changed, as all the added elements are larger than that cutoff. This permanently secures every previous omission by nonnegativity.

We impose two further size conditions. Number stages $`i=1,2,\ldots`$.

* Once $`O,Q`$ are known, take the cutoff requested **in the stage lemma** at least $`M`$ and so large that its $`\alpha`$-th power bounds the total number of labels $`W`$ introduced through stage $`i`$. This uses the a priori bound in conclusion 1. The old $`R'`$ may have entries below this larger cutoff, which the lemma preserves.
* Among $`w`$-term sums from $`B`$ at most $`n`$, those using only class $`c`$ occupy at most $`n/Q+1`$ integers. All others use at least one term from $`O\cup W`$. Their number is $`O_{h,Q,|O|,R_0}((1+n^\alpha)^{w-1})=o(n)`$ because the other terms come from the bounded set or $`R_0`$. Take $`n`$ large enough that this last count is at most $`n/i`$.

## The limit

Schedule all nonnegative integers infinitely often, for instance by concatenating the lists $`0,1,\ldots,j`$ for increasing $`j`$. At stage $`i`$ take the scheduled integer as $`b`$ if it belongs to $`E`$ and otherwise use $`\min E`$. Let $`A`$ be the union of the increasing finite sets $`E`$.

Every fixed interval ultimately lies below a cutoff. Hence $`A`$ is Sidon and $`h^{\wedge}A`$ contains all integers from $`N`$ onward. For each $`b\in A`$ infinitely many stages choose $`b`$ and hence give strictly increasing targets outside $`(h+1)(A\setminus\{b\})`$. The set $`(h+1)A`$ is cofinite by adding one fixed element of $`A`$. If $`h(A\setminus\{b\})`$ were cofinite then so would be $`(h+1)(A\setminus\{b\})`$ by adding any remaining element. Thus $`A`$ is minimal at both orders.

For a nonempty finite $`D\subset A`$ choose a stage starting with $`D\subseteq E`$, and use its $`a_1,a_2`$. For $`g\ge N+a_1+a_2`$ represent $`g-a_1-a_2`$ by $`h`$ distinct entries of $`A`$. Let $`I`$ be the set of those entries in $`D\cup\{a_1,a_2\}`$. If $`I`$ is empty, append $`a_1,a_2`$. Otherwise remove $`I`$ and use one of the groups of size $`|I|+2`$ prepared for $`I`$, since $`D\subseteq O`$. Every group avoids $`D`$ and at least one of the $`h+1`$ disjoint groups avoids all remaining entries of the representation. This expresses $`g`$ by $`h+2`$ distinct summands from $`A\setminus D`$. Deleting even one member of $`D`$ destroys order $`h+1`$, so the new least order is exactly $`h+2`$.

The second size condition and $`Q\gt M`$ imply, along the sequence of targets,

```math
\frac{|wA\cap[0,n]|}{n}\le\frac1Q+\frac1n+\frac1i\longrightarrow0 .
```

This proves that $`h`$ is the least order. Also $`A`$ lies in $`R_0`$ together with all sets $`W`$. For any $`X`$ use the last stage with a new label at most $`X`$, if any. The cutoff requested there is smaller than $`X`$, so at most $`X^\alpha`$ labels have appeared through that stage. This gives $`|A\cap[0,X]|=O(X^\alpha)`$.

Finally translate $`A`$ by $`-\min A`$. A sumset of any given length is simply translated by that length times the shift. The deletion statements, distinctness, Sidon property, growth and lower density conclusion all persist. This proves the [theorem](README.md).
