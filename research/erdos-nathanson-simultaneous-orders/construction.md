# Iterating the construction

Fix $`h\ge5`$ and $`\varepsilon\gt0`$. Write $`w=h-1`$. In the [sparse Sidon lemma](reservoir.md) take $`1/w\lt\alpha\lt1/w+\varepsilon`$ satisfying both upper bounds, and fix the resulting $`R_0`$. We use $`jE`$ for sums of exactly $`j`$ elements with repetition and $`j^{\wedge}E`$ for sums with distinct entries.

## Maintaining coverage

At any stage we have the following data.

* A cutoff $`M`$ and a finite set $`E\subset[0,M]`$ containing zero.
* A cofinite subset $`R`$ of $`R_0`$ consisting of integers above $`M`$, with $`E\cup R`$ Sidon.
* A modulus $`m\ge1`$ and a residue $`d`$. The finite set $`E`$ represents every class modulo $`m`$. With $`V=\{t\in R:t\equiv d\pmod m\}`$, every integer at least a **fixed** $`N`$ belongs to $`h^{\wedge}(E\cup V)`$.

Initially use $`E=\{0\}`$, $`m=1`$. To ensure $`\{0\}\cup R`$ is Sidon delete all entries involved in nontrivial collisions with zero. There are only finitely many. Such collisions reduce to $`x+y=z`$ with positive entries, allowing $`x=y`$, and property 2 applies after grouping. Take $`M=1`$ and delete the entries up to $`M`$ as well. Choose $`N`$ using property 3 with $`w`$ distinct summands and adjoin zero as the last summand.

## Changing the distinguished element

We can arrange the hypotheses of the [stage lemma](stage.md) for **any** $`b\in E`$ while keeping every element up to $`M`$ fixed. This includes $`b=0`$.

Choose a prime $`r\ge3`$ coprime to $`m`$. First restrict $`V`$ to $`V^*=\{v\in V:v\not\equiv b\pmod r\}`$. The set $`h^{\wedge}(E\cup V^*)`$ still contains a tail. For a large integer $`g`$ choose $`x\in E`$ congruent to $`g-wd\pmod m`$. Modulo $`r`$, any residue is a sum of $`w`$ residues avoiding $`b`$, since any two sets of size $`r-1`$ in this group have sizes summing to more than $`r`$. Combine these residues with $`d`$ modulo $`m`$ by the Chinese remainder theorem. Property 3 of the sparse Sidon lemma then represents $`g-x`$ by $`w`$ distinct entries of $`V^*`$. Only finitely many residue lists occur, so one threshold works for all $`g`$.

Choose $`J\ge M`$ above that threshold. Keep $`E`$ and all of $`V\cap[1,J]`$. Let $`Q\ge5`$ be a multiple of $`r`$ larger than $`J`$. No element kept so far other than $`b`$ is congruent to $`b`$ modulo $`Q`$. Neither is any member of $`V^*`$. Choose one more member of $`R`$ above $`J`$ in each missing residue modulo $`Q`$, using property 3. Call the resulting finite set $`E_1`$. Then $`h^{\wedge}(E_1\cup V^*)`$ contains every integer at least $`N`$, using the original representations up to $`J`$.

Choose $`c\not\equiv b\pmod Q`$. The set $`E_1`$ together with just the members of $`R\setminus E_1`$ congruent to $`c\pmod Q`$ gives all sufficiently large integers as sums of $`h`$ distinct terms. Again use one representative from $`E_1`$ and property 3. Choose a finite threshold $`J'`$ above which this holds and set

```math
O=E_1\cup(V^*\cap[1,J']),\qquad R'=R\setminus O,\qquad
T=\{t\in R':t\equiv c\pmod Q\}.
```

All integers from $`N`$ through $`J'`$ are covered by $`O`$. Above $`J'`$ the just established representations remain available in $`O\cup T`$, since terms moved into $`O`$ are still available. Also $`O\cup R'=E\cup R`$, and $`b`$ is alone in its class in $`O`$. The new data now satisfy the hypotheses of the stage lemma, with $`R'`$ in place of $`R`$.

## A matching upper bound after every finite deletion

Apply the stage lemma with cutoff $`M`$. Take $`n`$ larger than $`M`$ and all of $`O\cup U`$, where $`U`$ is the fixed auxiliary set in the lemma. We obtain $`B`$ containing $`E`$, with all the required $`h`$-term representations and with $`n\notin(h+1)(B\setminus\{b\})`$. Its members above $`n`$ are precisely the members of $`R'`$ in class $`c`$ above $`n`$.

We now add finitely many points above $`n`$. These additions will ensure that deleting **any** subset of the original finite set $`E`$ leaves a basis of order at most $`h+2`$. Choose distinct $`u,v\in B`$ both larger than $`10(h+2)n`$, using the infinite part. For each nonempty subset $`I\subseteq E\cup\{u,v\}`$ of size $`j\le h`$, adjoin $`h+1`$ pairwise disjoint groups of $`j+2`$ new entries apiece, each group having sum

```math
u+v+\sum_{a\in I}a .
```

Make all these new entries distinct, larger than $`n`$ and outside $`O\cup R'\cup P`$, where $`P`$ consists of the prescribed labels of the stage lemma. Require the union with $`O\cup R'\cup P`$ to remain Sidon.

Here is why these choices are possible. The number of groups is bounded in terms of $`|E|,h`$. Put $`W=u+v`$. For a group of size $`k=j+2`$ and sum $`s`$, we have $`W\le s\le 2W+hM`$. Sample its first $`k-1`$ entries independently and uniformly among the integers within $`W/(4k^2)`$ of $`s/k`$ and fix the last by the sum. Use independent free choices across the groups. Each entry exceeds $`n`$ and is $`O_h(W)`$. Any equality of two different labels or any nontrivial pair collision involving a new label after cancellation gives a nonconstant expression in the free choices. A constant would require the same net coefficient on every member of some whole group, but the group has at least three members and each side has at most two slots.

The old set is $`R'`$ plus a bounded number of points. For each pattern the old terms can therefore contribute only $`o(W)`$ possible signed sums of absolute value $`O_h(W)`$, by property 2 of the lemma on $`R_0`$. Indeed the boundedly many extra points are at most $`n`$, and at most three terms of $`R'`$ occur. The same estimate excludes membership of any new label in the old set. Conditioning on all but one free choice bounds the failure probability for each pattern by $`o(1)`$. Taking $`u,v`$ sufficiently large proves the claim. Denote these additional labels by $`P^+`$.

## Fixing longer initial segments

Let $`M^+`$ be the largest of $`n,u,v`$ and the new entries in $`P^+`$. Replace

```math
(M,E,R,m,d)\quad\text{by}\quad
(M^+,\ (B\cup P^+)\cap[0,M^+],\ R'\cap(M^+,\infty),\ Q,\ c).
```

The new finite and infinite parts together give exactly $`B\cup P^+`$. The stronger Sidon condition with the unrestricted new infinite set holds by construction. All elements up to the old cutoff are unchanged, and the additions above $`n`$ do not affect its omission. Nonnegativity is essential here.

We impose two further size conditions when choosing $`n`$. Number the stages $`i=1,2,\ldots`$. First require the total number of labels in all sets $`P,P^+`$ through stage $`i`$ to be at most $`(n/(2w))^\alpha`$. This is possible since both label counts have bounds known before $`n`$ is fixed. Second, among $`w`$-term sums at most $`n`$, those formed entirely of terms in class $`c`$ occupy at most $`n/Q+1`$ integers. All other sums use at least one term of the fixed finite set $`F=O\cup U`$. Their number is

```math
O_F\left((1+n^\alpha)^{w-1}\right)=o(n),
```

since members of $`B`$ up to $`n`$ come from $`F`$, the sparse set and boundedly many labels. Require this last count to be at most $`n/i`$. Both choices are possible since all sufficiently large eligible $`n`$ satisfy them.

## Passing to the limit

Take any sequence of nonnegative integers listing every integer infinitely often, for instance the concatenation of $`0,1,\ldots,j`$ for successive $`j`$ starting at zero. At stage $`i`$ choose the scheduled number as $`b`$ if it belongs to $`E`$, and choose zero otherwise. Let $`A`$ be the union of the increasing finite sets $`E`$.

Every fixed interval eventually lies below the cutoff. Hence $`A`$ is Sidon and $`h^{\wedge}A`$ contains all integers at least $`N`$. For every $`b\in A`$ infinitely many stages select $`b`$. Their strictly increasing targets are all absent from $`(h+1)(A\setminus\{b\})`$. On the other hand $`(h+1)A`$ is cofinite by adding zero. If $`h(A\setminus\{b\})`$ were cofinite, adding any remaining element would give cofiniteness at order $`h+1`$ as well. Thus $`A`$ is minimal at both orders.

Let $`D\subset A`$ be nonempty and finite. Choose a stage starting with $`D\subseteq E`$, and use its $`u,v`$. For any $`g\ge N+u+v`$ take an $`h`$-term representation of $`g-u-v`$ with distinct entries in $`A`$. Let $`I`$ be the subset of its entries in $`D\cup\{u,v\}`$. If $`I`$ is empty, append $`u,v`$. Otherwise remove $`I`$ and use one of the groups of size $`|I|+2`$ prepared for $`I`$. All its members avoid $`D`$ because they exceed the old cutoff. At least one of the $`h+1`$ disjoint groups also avoids all the remaining entries of the representation. This gives $`h+2`$ distinct summands from $`A\setminus D`$ with sum $`g`$. Since deleting even one member of $`D`$ destroys order $`h+1`$, the new least order is exactly $`h+2`$.

The second size choice and $`Q\gt M`$ at every stage give

```math
\liminf_{X\to\infty}\frac{|wA\cap[0,X]|}{X}=0.
```

This proves that $`h`$ is the least order. Finally $`A`$ is contained in $`R_0`$ together with zero and the prescribed labels. If any label is at most $`X`$, use the last stage adding one at most $`X`$. Its target satisfies $`n/(2w)\lt X`$, so at most $`X^\alpha`$ labels have appeared through that stage. Therefore $`|A\cap[0,X]|=O(X^\alpha)`$, as claimed.

[Statement and scope](README.md) · [One stage](stage.md) · [The sparse Sidon lemma](reservoir.md)
