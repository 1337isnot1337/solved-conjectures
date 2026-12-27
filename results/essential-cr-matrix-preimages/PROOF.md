# Matrices preserving essential combinatorial richness

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`S`$ be $`\mathbb N=\{1,2,\ldots\}`$ or $`\mathbb Z`$. For a rational $`u\times v`$ matrix $`A`$, with $`u,v\ge1`$, and $`C\subseteq S`$, write
```math
 S_A(C)=\{x\in S^v:Ax\in C^u\}.
```
In particular, the outputs have to be integral. Write $`\mathbf1`$ for the vector of $`u`$ ones.

A subset $`B`$ of a commutative additive semigroup $`G`$ is **combinatorially rich** (CR) if for each $`k\ge1`$ there is an $`R\ge1`$ such that every $`R\times k`$ array $`(x_{ij})`$ in $`G`$ admits $`b\in G`$ and a nonempty $`H\subseteq\{1,\ldots,R\}`$ with
```math
 b+\sum_{i\in H}x_{ij}\in B\qquad(1\le j\le k).
\tag{1}
```
It is **essential CR** if it belongs to an additive idempotent ultrafilter all of whose members are CR. A finite matrix is **image partition regular over $`\mathbb N`$** if every finite coloring of $`\mathbb N`$ has a color class $`C`$ with $`S_A(C)\ne\varnothing`$ for $`S=\mathbb N`$.

**Theorem.** The following are equivalent.

1. $`S_A(C)`$ is CR for every essential CR set $`C\subseteq S`$.
2. $`S_A(C)`$ is essential CR for every essential CR set $`C\subseteq S`$.
3. There exists $`z\in\mathbb Q^v`$ with $`Az=\mathbf1`$, and in the case $`S=\mathbb N`$ the matrix is also image partition regular over $`\mathbb N`$.

The entries of $`z`$ need not be positive. For $`S=\mathbb Z`$ we also have
```math
 S_A(C)\text{ is CR for every CR set }C
 \quad\Longleftrightarrow\quad
 \mathbf1\in A\mathbb Z^v .
\tag{2}
```

For [Debnath, Question 1.9](https://arxiv.org/pdf/2402.14732v2#page=2), take $`S=\mathbb N`$ and the forms $`x,y,x+y`$. These are image partition regular by Schur's theorem. They cannot simultaneously equal one. Thus there is an essential CR set $`C`$ such that the pairs $`(x,y)`$ with $`x,y,x+y\in C`$ fail (1), even for $`k=2`$ as we show below. The pairs still form a C-set by [Hindman and Strauss, Theorem 1.4](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=3).

The question as printed asks only that $`C`$ be CR. Then even the odd numbers work. They are CR by equal prefix sums modulo two in $`2^k`$ rows followed by an odd shift, yet the indicated pairs form the empty set. This also contradicts the implication from (a) to (b) of Theorem 1.8 as printed in that preprint. One can use the three forms on three variables, ignoring the last variable, to avoid the dimension mismatch in the printed notation. Projecting a CR set onto its first two coordinates preserves (1), by lifting arrays with an arbitrary third coordinate. The stronger essential hypothesis is suggested by Definition 1.7 and the paragraph preceding Theorem 1.8.

## 1. Preliminaries

For the definition (1) see [Hindman, Hosseini, Strauss and Tootkaboni, Definitions 1.1–1.2 and Lemma 1.3](http://www.nhindman.us/research/CRsets.pdf#page=2). We use two facts.

* The ultrafilters on $`G`$ all of whose members are CR form a nonempty compact subsemigroup $`\mathrm{CR}(G)`$ of $`\beta G`$, meeting the closure $`\overline B=\{p:B\in p\}`$ of each CR set $`B`$. See [Theorem 2.6](http://www.nhindman.us/research/CRsets.pdf#page=6) and [Corollary 2.7](http://www.nhindman.us/research/CRsets.pdf#page=7). All semigroups used here are infinite. We use the Ellis–Numakura theorem that a nonempty compact right topological semigroup contains an idempotent.
* Every CR set is a J-set, since it passes the same tests on arbitrary infinite arrays. A member of an idempotent all of whose members are J-sets is called a C-set. See [the discussion after Definition 3.2](http://www.nhindman.us/research/CRsets.pdf#page=8). By [Hindman and Strauss, Theorem 1.4](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=3), if $`A`$ is image partition regular over $`\mathbb N`$ and $`P`$ is a C-set in $`\mathbb N`$, then $`S_A(P)`$ is a C-set in $`\mathbb N^v`$. In particular it has points with all coordinates arbitrarily large, by applying the J-set test to just one constant sequence with all entries large.

Write $`-x+B=\{y\in G:x+y\in B\}`$. The rule for addition is
```math
 B\in p+q\quad\Longleftrightarrow\quad
 \{x:-x+B\in q\}\in p.
```
In particular if $`C\in p=p+p`$ then $`C^*=\{t\in C:-t+C\in p\}`$ belongs to $`p`$. On either $`S`$, such an idempotent contains the multiples of every positive integer, since its residue in each finite cyclic group is idempotent and therefore zero.

## 2. The positive direction

Suppose condition 3 holds, and choose $`z_0\in\mathbb Z^v`$ and $`q\ge1`$ with $`Az_0=q\mathbf1`$. Let $`C\in p=p+p`$ with $`p\in\mathrm{CR}(S)`$. Put
```math
 B=C^*\cap q\mathbb Z .
```
This belongs to $`p`$, hence is CR.

Fix $`k`$ and let $`L`$ be the row bound in (1) for $`B`$ and $`uk`$ columns. Choose a positive integer $`d`$ clearing every denominator of $`A`$. Start with $`L(dq)^{vk}`$ rows and $`k`$ columns of arbitrary vectors in $`S^v`$. In each of $`L`$ successive groups of $`(dq)^{vk}`$ rows choose a nonempty consecutive subinterval on which the sum in each column has every coordinate divisible by $`dq`$. This is possible by comparing the prefix sums, including the empty prefix, modulo $`dq`$ in all $`vk`$ coordinates. Write $`X_{ij}`$ for these vector sums, $`1\le i\le L`$, $`1\le j\le k`$.

Each vector $`AX_{ij}`$ has coordinates in $`q\mathbb Z`$. Choose a positive multiple $`c_i`$ of $`q`$ large enough that all entries of $`c_i\mathbf1+AX_{ij}`$ are positive for every $`j`$. Apply (1) for $`B`$ to these $`uk`$ scalar columns. We get a nonempty set of groups $`H`$ and $`a\in S`$ with
```math
 t\mathbf1+AX_j\in B^u,\qquad
 t=a+\sum_{i\in H}c_i,\qquad X_j=\sum_{i\in H}X_{ij}
 \quad(1\le j\le k).
\tag{3}
```
Then $`q`$ divides $`t`$. In $`\mathbb Z^v`$, the shift $`(t/q)z_0`$ works, by (3). In $`\mathbb N^v`$ it may have negative entries.

To correct those entries, take the intersection $`P`$ of $`-b+C`$ over the coordinates $`b`$ of all the vectors in (3). By the choice of $`B`$, we have $`P\in p`$. In particular $`P`$ is a C-set. For $`S=\mathbb N`$, choose $`y\in\mathbb N^v`$ with $`Ay\in P^u`$ and all coordinates large enough that
```math
 w=y+(t/q)z_0\in\mathbb N^v .
```
Section 1 supplies such a $`y`$. Then $`A(w+X_j)=Ay+t\mathbf1+AX_j\in C^u`$ for every $`j`$. This proves (1) for the preimage, taking the union of the selected subintervals for groups in $`H`$. The correction was made after fixing the indices and costs no extra rows.

For (2), if $`S=\mathbb Z`$ and $`Az_0=\mathbf1`$ with integral $`z_0`$, the same proof through (3) uses $`q=1`$ and $`B=C`$ with $`C`$ any CR set. This direction is also [Debnath, Corollary 2.5](https://arxiv.org/pdf/2402.14732v2#page=4).

To obtain condition 2 from condition 1, take $`p`$ as above. The compact set
```math
 \mathrm{CR}(S^v)\cap\bigcap_{P\in p}\overline{S_A(P)}
\tag{4}
```
is nonempty. Indeed every finite intersection contains the corresponding set obtained by using the intersection of the finitely many $`P`$'s, whose preimage is CR by condition 1. It is a subsemigroup. Given $`r,s`$ in (4) and $`P\in p`$, take $`x\in S_A(P^*)`$. For every coordinate $`b`$ of $`Ax`$ we have $`-b+P\in p`$. Intersect these sets to obtain $`Q\in p`$. Then $`S_A(Q)\subseteq -x+S_A(P)`$, so $`-x+S_A(P)\in s`$. Since $`S_A(P^*)\in r`$, this gives $`S_A(P)\in r+s`$. Thus (4) contains an idempotent witnessing condition 2. The converse is immediate.

## 3. Localizing both endpoints of selected differences

Write $`\|x\|_{\mathbb T}`$ for the distance from $`x`$ to the nearest integer.

**Lemma.** Given a real $`\theta`$ and $`0\lt \eta\lt 1/10`$, there are an essential CR set $`C\subseteq\mathbb N`$ and positive integers $`M_j,p_j`$ for $`j\ge1`$ with the following property. Put
```math
 D_j=\{M_j,2M_j,\ldots,jM_j\}.
```
If $`x,y\in C`$ and $`|x-y|\in D_j`$, then
```math
 \|x/p_j-\theta\|_{\mathbb T}\lt 3\eta,\qquad
 \|y/p_j-\theta\|_{\mathbb T}\lt 3\eta.
\tag{5}
```

*Proof.* Set $`M_1=16`$. Choose successively primes $`p_j>\max(10M_j,j/\eta)`$ and put $`M_{j+1}=M_jp_j`$. In particular the primes are distinct. Put $`D=\bigcup_jD_j`$. If $`d,e,d+e\in D`$, all three lie in the same $`D_j`$. Indeed the sum of two members of bands up to $`j`$ is less than $`M_{j+1}`$, and adding an element of an earlier band to a member of $`D_j`$ destroys divisibility by $`M_j`$.

**Patterns.** For $`h\ge1`$ use nonempty sets $`P`$ of at most $`h`$ nonnegative multiples of $`M_h`$, with $`\min P=0`$. Call $`j\ge h`$ active for $`P`$ if two of its elements differ by a member of $`D_j`$. Use just the patterns satisfying
```math
 \|b/p_j\|_{\mathbb T}\lt \eta
 \qquad (b\in P,\ j\text{ active for }P).
\tag{6}
```
Enumerate all such pairs $`(h,P)`$, each infinitely often. Build $`C`$ by adjoining one finite block at each step. If $`B`$ is the union of the earlier blocks, adjoin
```math
 T+P+U,\qquad U=\{0\}\cup(B\cap[1,h]).
\tag{7}
```
Choose $`T`$ a positive multiple of $`M_h`$ with
```math
 \|T/p_j-\theta\|_{\mathbb T}\lt \eta
 \quad(j\text{ active for }P),\qquad
 [T-\max B,T+\max P+h]\cap D=\varnothing,\quad T>\max B ,
\tag{8}
```
where $`\max\varnothing=0`$. For the first requirement choose a nearest residue to $`p_j\theta`$ for each of the finitely many active indices. The moduli $`p_j`$ for these indices and $`M_h`$ are pairwise coprime, so the Chinese remainder theorem gives an arithmetic progression of choices. The gaps between the bands in $`D`$ tend to infinity. Thus the rest of (8) can be met in this progression.

**Proof of (5).** By (8), $`C`$ avoids $`D`$ and no two points of different blocks differ by a member of $`D`$. In one block write $`x=T+b+u`$ and $`y=T+b'+u'`$. Suppose $`|x-y|\in D_j`$.

If $`h\le j`$, divisibility by $`M_h`$ gives $`u=u'`$ since the offsets are between zero and $`h\lt M_h`$. Thus $`j`$ is active. Apply (6), (8) and $`h/p_j\lt \eta`$ to get (5).

If $`h>j`$, then $`jM_j\lt M_h-h`$ by the growth of $`M_h`$. Different members of $`P`$ are at least $`M_h`$ apart, so $`b=b'`$. Both offsets are positive since $`B`$ avoids $`D`$. Apply (5) inductively to $`u,u'\in B`$ and note that $`T+b`$ is divisible by $`p_j`$. This proves (5) without any accumulation of errors.

**Why the accepted patterns are rich enough.** Fix $`h`$. The points $`T+P`$ alone at steps of weight $`h`$ pass (1) for $`h`$ columns. We give the uniform row bound.

Choose an integer $`m>2/\eta`$ and let $`r=m^h`$. Choose $`L`$ so that in every coloring of the nonempty subsets of $`\{1,\ldots,L\}`$ with $`h^2`$ colors, some $`r`$ disjoint nonempty subsets have all their nonempty unions of one color. This follows by compactness from the [finite unions theorem](https://people.dm.unipi.it/dinasso/ULTRABIBLIO/Baumgartner%20-%20A%20short%20proof%20of%20Hindman%27s%20Theorem%20%281974%29.pdf#page=1). Otherwise the finitely branching tree of bad partial colorings would have an infinite branch.

Start with $`L M_h^h`$ rows of $`h`$ positive integers each. As in Section 2 choose a nonempty subinterval in each of the $`L`$ groups of $`M_h^h`$ rows, making all column sums divisible by $`M_h`$. For a nonempty set $`H`$ of groups, write $`s_i(H)`$ for the sum in column $`i`$ over their chosen subintervals. Let $`P(H)`$ be the set of these sums after subtracting their minimum. If (6) holds, take a step using $`(h,P(H))`$ with $`T`$ larger than the subtracted minimum. Their difference is a positive shift in (1).

Suppose instead that every $`H`$ fails (6). Color $`H`$ by an ordered pair of columns $`(a,b)`$ such that
```math
 s_a(H)-s_b(H)\in D_j
```
for some active $`j`$ for which (6) fails. Take the $`r`$ disjoint sets and their unions as above. Their common color makes the displayed positive differences additive on disjoint unions. By the addition property of $`D`$, the index $`j`$ is the same for all of them. Indeed any two individual sets have the same band as their union, and induction gives this for larger unions.

Order the $`r`$ sets and form the $`r+1`$ prefix sums of their vectors $`(s_i/p_j)_{i=1}^h`$ modulo one, including the zero prefix. Two prefixes are in the same one of the $`m^h`$ equal boxes of side $`1/m`$. For the intervening union $`H`$, each $`s_i(H)/p_j`$ is within $`1/m`$ of an integer. Subtracting the minimum puts every $`b'/p_j`$, $`b'\in P(H)`$, within $`2/m\lt \eta`$ of an integer. This contradicts failure at the common index $`j`$.

**Idempotence.** Index the steps by $`i`$, with parameters $`h_i,T_i,P_i`$. For each $`\ell\ge1`$ let $`V_\ell`$ consist of all sums
```math
 x_1+\cdots+x_n,\qquad n\ge1,\quad i_1\lt \cdots\lt i_n,\quad
 x_a\in T_{i_a}+P_{i_a},\qquad
 h_{i_a}\ge\ell+\sum_{b\lt a}x_b .
```
These sums belong to $`C`$ by (7), since each earlier partial sum is an available offset at the next step. Each $`V_\ell`$ is CR, since it contains all the basic points $`T_i+P_i`$ of each weight $`h\ge\ell`$. To test $`k`$ columns take $`h\ge\max(k,\ell)`$ and repeat columns if necessary. The sets decrease with $`\ell`$. For $`x\in V_\ell`$ choose a representation and take $`s\ge\ell+x`$ larger than all the weights through its last step. Concatenation gives $`x+V_s\subseteq V_\ell`$.

Consequently $`\mathrm{CR}(\mathbb N)\cap\bigcap_{\ell\ge1}\overline{V_\ell}`$ is nonempty by compactness and nesting. It is a subsemigroup since $`-x+V_\ell`$ contains some $`V_s`$ for every $`x\in V_\ell`$. An idempotent in it witnesses that $`C`$ is essential CR. This proves the lemma. $`\square`$

## 4. Necessity

First, when $`S=\mathbb N`$, condition 1 implies image partition regularity. In every finite coloring a cell belongs to a fixed idempotent in $`\mathrm{CR}(\mathbb N)`$, and a CR preimage is nonempty.

The example from Section 3 is essential CR also as a subset of $`\mathbb Z`$. Indeed, every CR subset of $`\mathbb N`$ is CR in $`\mathbb Z`$, since one can make each input row positive by adding a common integer and absorb these adjustments into the final shift. The inclusion takes the witnessing idempotent to an idempotent on $`\mathbb Z`$ by the addition rule, and all its members are CR by upward closure.

Suppose $`\mathbf1\notin A\mathbb Q^v`$. Then there is $`c\in\mathbb Z^u`$ with
```math
 c^{\mathsf T}A=0,\qquad s=\sum_i c_i>0,
```
by rational linear algebra. In the lemma take $`\theta=1/(2s)`$ and $`0\lt \eta\lt 1/(10\sum_i|c_i|)`$. If $`A`$ has a zero row the preimage of $`C`$ is empty. Otherwise choose $`w\in\mathbb Z^v`$ such that $`b=Aw`$ has nonzero integer entries. A finite union of proper rational hyperplanes does not cover $`\mathbb Q^v`$, and we can clear denominators.

For each proposed row bound $`R`$ choose $`j\ge R\max_i|b_i|`$. Test (1) with two columns, every row equal to
```math
 (t,\ t+M_jw)
```
where the vector $`t`$ is so large coordinatewise that both entries are in $`\mathbb N^v`$. If (1) holds for $`S_A(C)`$, it gives two inputs differing by $`|H|M_jw`$. Their outputs $`y,y'\in C^u`$ have $`|y_i-y'_i|\in D_j`$ for every $`i`$. By (5),
```math
 \left\|\frac{c^{\mathsf T}y}{p_j}-s\theta\right\|_{\mathbb T}
 \lt 3\eta\sum_i|c_i|\lt \frac12.
```
But $`c^{\mathsf T}y=0`$ and $`s\theta=1/2`$. This proves necessity, and the claimed two-column failure for the Schur matrix.

Finally, suppose $`\mathbf1\notin A\mathbb Z^v`$ and put $`\Gamma=A\mathbb Z^v\cap\mathbb Z^u`$. Then $`\mathbf1\notin\Gamma+d\mathbb Z^u`$ for some positive integer $`d`$. Indeed the nonzero class of $`\mathbf1`$ in the finitely generated abelian group $`\mathbb Z^u/\Gamma`$ survives modulo some $`d`$, by its decomposition into cyclic groups. The set $`1+d\mathbb Z`$ is CR by comparing prefix sums modulo $`d`$ and shifting by one. Its preimage in $`\mathbb Z^v`$ is empty. This proves (2). $`\square`$
