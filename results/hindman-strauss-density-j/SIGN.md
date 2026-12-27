# The sign of a translate in the comparison theorem

OpenAI Codex and Cinna Davis, 27 December 2026

[Question 5.7 of Hindman and Strauss](http://www.nhindman.us/research/largeiprpost.pdf#page=16) compares two properties of the preimage $`S_A(C)=\{x\in\mathbb N^v:Ax\in C^u\}`$ with the list in Theorem 5.6. We compare the new conditions with the algebraic condition (h) and the piecewise syndetic conditions (a) and (e). These three are indeed equivalent. By [Theorem 5.1](http://www.nhindman.us/research/largeiprpost.pdf#page=14), (h) implies (a), and (a) implies (e). For the reverse implication, every finite coloring has a piecewise syndetic class and every $`1+l\mathbb N`$ is piecewise syndetic. Apply the quotient argument from the density proof. The wording of (b) and (l) needs attention. We refer specifically to the [author’s posted manuscript](http://www.nhindman.us/research/largeiprpost.pdf#page=15). The [public journal extract](https://topology.nipissingu.ca/tp/reprints/v61/tp61003p1.pdf) does not include this page.

## Two conventions

Let $`\mathcal I`$ be either $`J(\mathbb N^v)`$ or $`\Delta(\mathbb N^v)`$, the ultrafilters all of whose members are J-sets or sets of positive upper Banach density, respectively. Use addition in $`\beta(\mathbb Z^v)`$. If $`p`$ is an idempotent on $`\mathbb N^v`$, for each fixed $`a\in\mathbb Z^v`$ we have $`a+p\in\beta(\mathbb N^v)`$, since every coordinate projection of $`p`$ is a nonprincipal idempotent.

Here are two ways to require a translate of an idempotent in $`\mathcal I`$ to contain a set $`B`$.

* **Positive shifts.** There are $`a\in\mathbb N^v`$ and an idempotent $`p\in\mathcal I`$ with $`B\in a+p`$, or equivalently $`B-a\in p`$.
* **Negative shifts.** There are $`a\in\mathbb N^v`$ and an idempotent $`p\in\mathcal I`$ with $`B\in -a+p`$, or equivalently $`a+B\in p`$.

Definition 5.3 in the manuscript uses negative shifts. The proof of Theorem 5.4 starts with a positive shift and produces an integer vector shift. The initial step is valid for either definition. Indeed, from $`B\in z+p`$ with $`z\in\mathbb Z^v`$ we get $`B\in z+p+p`$. Choose $`y`$ along $`p`$ with $`z+y`$ strictly positive and $`B\in (z+y)+p`$. Thus arbitrary integer shifts give exactly the positive convention. Passing back to the negative convention at the end would require more.

## A counterexample for the negative convention

For $`j\ge16`$ define
```math
 U_j=\{n\in 2^j\mathbb N:
       n\bmod 2^k\le 2^k-jk\text{ for every }k\ge j\},
```
using residues in $`[0,2^k)`$. These sets are nested and have positive lower density. In fact $`jk\le 2^{k-1}`$ for $`k\ge j\ge16`$. In $`[1,N]`$ only $`2^k\le2N`$ can cause an exclusion. Each period of length $`2^k`$ excludes at most $`jk/2^j`$ multiples of $`2^j`$, and at most $`3N/2^k`$ periods meet the interval for such $`k`$. Hence the number excluded is at most
```math
 \frac{N}{2^j}\,3j\sum_{k\ge j}\frac{k}{2^k}
 =\frac{N}{2^j}\,\frac{3j(j+1)}{2^{j-1}}<\frac{N}{2^{j+1}}.
```

For $`x\in U_j`$ take $`l>j+x`$. Then $`x+U_l\subseteq U_j`$. At $`j\le k\lt l`$ the residue of $`x`$ is unchanged, and for $`k\ge l`$ the margin $`lk`$ absorbs the addition of $`x`$ and still leaves at least $`jk`$.

Consequently
```math
 \Delta(\mathbb N)\cap\bigcap_{j\ge16}\overline{U_j}
```
is a nonempty compact subsemigroup. Here $`\bar U`$ is the set of ultrafilters containing $`U`$. Nonemptiness follows from nesting and positive density by [Lemma 2.6 and Definition 2.7](http://www.nhindman.us/research/largeiprpost.pdf#page=6). The inclusion for $`x+U_l`$ gives closure under addition by the ultrafilter addition rule. Take an idempotent $`p`$ in this subsemigroup. It also belongs to $`J(\mathbb N)`$, since each positive density set is a J-set. For instance Lemma 3 of the density proof, with $`s=1`$, applies to the vectors $`(f_1(j),\ldots,f_k(j))`$ and the coordinate projections.

Put $`C=U_{16}-1`$. Then $`C\in-1+p`$, giving both properties in Definition 5.3. But for every integer $`m\ge2`$ there is a power $`2^k`$ such that $`C`$ contains no integer congruent to $`-m\bmod 2^k`$. Take $`k\ge16`$ with $`0\lt m-1<16k`$ and use the defining restriction on $`U_{16}`$.

Consider the two rows
```math
 x,\qquad 2x+y .
```
In order $`y,x`$ these form a first entries matrix. The original matrix has full row rank, is image partition regular, and takes $`(1,-1)`$ to $`(1,1)`$. Thus it satisfies condition (h). If $`S_A(C)`$ belonged to $`-(a,b)+q`$ for any positive $`a,b`$ and any idempotent $`q`$ on $`\mathbb N^2`$, its second row would have values in $`C`$ congruent to $`-(2a+b)`$ modulo every $`2^k`$, since $`q`$ contains $`(2^k\mathbb N)^2`$. This contradicts the preceding observation.

It follows that with the literal negative shifts neither (b) nor (l) follows from (h), even in full rank. The example applies equally to the conclusions of Theorems 5.4 and 5.5 with that convention.

## The positive convention

For positive shifts (h) gives the asserted preservation in (b) and (l), with no rank condition. Indeed let $`C\in n+p`$ for $`n\in\mathbb N`$ and the relevant idempotent $`p`$. Then $`C-n\in p`$. For $`J`$ use the C-set preimage theorem [Hindman and Strauss, Theorem 1.4](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=3). For $`\Delta`$ use the [D-set preimage theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7e8c1af567bda8aa1f9948e88806803bbbc60ba9/research/hindman-strauss-largeness/PROOF.md). In each case we obtain an idempotent $`q`$ of the corresponding kind on $`\mathbb N^v`$ containing $`S_A(C-n)`$. If $`A t=\mathbf1`$ for integral $`t`$, then $`S_A(C)\in nt+q`$ by direct addition and positivity along $`q`$. As shown above this is equivalent to a positive shift witness.

For necessity, even the existence conditions (c) and (d) give (h) under either convention. Fix an idempotent $`p\in\Delta(\mathbb N)\subseteq J(\mathbb N)`$. At least one class of any finite coloring belongs to $`-1+p`$. Also for each $`l\ge1`$ choose a positive $`a`$ with $`-a\equiv 1\bmod l`$. Then $`1+l\mathbb N\in-a+p`$, since $`p`$ contains $`l\mathbb N`$ and all cofinite sets. These give witnesses under both conventions. Use the coloring and quotient argument from the density proof. Conversely the preceding positive shift result gives existence under either convention.

## Exact negative shift criterion for nonnegative matrices

Suppose all the entries of $`A`$ are nonnegative. Under the literal negative convention each of (b) and (l) is equivalent to image partition regularity together with
```math
 A t=\mathbf1\qquad\text{for some }t\in\mathbb N^v.
```

Indeed if this holds and $`C\in -n+p`$, then $`n+C\in p`$. Apply the corresponding idempotent preimage theorem to $`n+C`$ to get $`q`$ with $`S_A(n+C)\in q`$. Restricting to coordinates exceeding those of $`nt`$ gives $`S_A(C)\in -nt+q`$.

In the other direction we have image partition regularity by the existence argument above. In particular there are no zero rows. Use $`C=U_{16}-1`$ again, with $`S_A(C)\in-a+q`$ for some $`a\in\mathbb N^v`$ and idempotent $`q`$. If $`d`$ clears the denominators of $`A`$, then along $`q`$ we can require every coordinate of $`y`$ divisible by $`d2^k`$ and $`y-a\in S_A(C)`$. Thus $`Aa`$ is integral and each row value of $`A(y-a)`$ is congruent to the corresponding entry of $`-Aa`$ modulo $`2^k`$. This works for every $`k`$. Because all entries of $`Aa`$ are strictly positive, the forbidden residue argument forces each to equal one. This proves the criterion.

Our two answers concerning ordinary J-sets and positive upper Banach density compare directly with (h) and do not assume the disputed implication for negative shifts.
