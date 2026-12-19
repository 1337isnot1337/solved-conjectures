# The cost of separating sumsets of different lengths

We prove Conjectures 28 and 2 of [Alain Plagne, Annales de l’Institut Fourier 54 (2004), 1717–1767](https://doi.org/10.5802/aif.2064). Page and result numbers refer to [that paper](https://aif.centre-mersenne.org/item/10.5802/aif.2064.pdf).

Write $`s_j=j(j+1)/2`$, $`S=s_h`$ and $`N=S+1`$. The sumset $`iA`$ allows repetition and $`0A=\{0\}`$. Representations are ordered tuples, as on p. 1722. A set is periodic if it is invariant under a nonzero subgroup. In particular the whole group is periodic in every group considered below.

## The finite theorem

**Conjecture 28, pp. 1762–1763.** Suppose $`h,n\ge3`$, $`G=\mathbb Z/n\mathbb Z`$ and $`A\subseteq G`$ has size $`c\ge3`$. Assume that some positive multiple of $`A`$ equals $`G`$, that

```math
G=\bigcup_{i=1}^{h} iA,
```

and that $`A`$ is Vosperian. This means $`|A+X|\ge\min(n-1,c+|X|)`$ whenever $`|X|\ge2`$. Then $`NA`$ is periodic and every element of $`NA`$ has at least two representations.

Plagne proves the cases through six in Lemma 24 and Section 5.3. Take $`h\ge7`$ and suppose the conclusion fails. Our two constraints will be that the layer sizes grow almost linearly and that disjoint layers yield a much larger packing by taking differences.

### Growth under failure

Put $`a_i=|iA|`$, $`b_i=a_i-1`$, so $`b_0=0`$. If $`a_S+c\ge n+2`$, then $`SA`$ meets every translate of $`-A`$ in at least two points, proving both conclusions. Hence

```math
b_S\le n-c,\qquad a_S\le n-2.
```

Since $`a_i`$ is nondecreasing, the Vosper condition gives $`b_{i+1}\ge b_i+c`$ for $`1\le i<S`$. In particular $`b_i\ge ic-1`$ for $`1\le i\le S`$.

For $`i+j\le N`$ we have both inequalities

```math
|iA+jA|\ge b_i+b_j+1,\qquad |iA-jA|\ge b_i+b_j+1.
```

Indeed, zero lengths are immediate. If either bound fails, let $`H`$ be the stabilizer of the offending signed sum. Kneser’s theorem (Theorem 7) gives

```math
(|iA+H|-a_i)+(|jA+H|-a_j)\le |H|-2.
```

Thus $`H`$ is nontrivial. For each pair of occupied cosets the two fibers together have size at least $`|H|+2`$. Adding them with **positive** signs fills their entire sum coset at least twice, by the same intersection count. It follows that $`(i+j)A`$ is $`H`$-periodic with multiplicity at least two throughout. Both properties persist on adding any further copies of $`A`$, a contradiction.

In particular $`b`$ is superadditive up to $`N`$. At least one $`i\le h`$ satisfies $`b_i\ge ic`$, since otherwise the cover gives $`n\le cS`$ while $`n\ge b_S+c\ge cS+c-1`$. Growing from such an index gives $`b_S\ge cS`$. More generally, for **every** partition of $`S`$ into parts $`i`$ between 1 and $`h`$,

```math
b_S\ge\sum_{\text{parts } i}\max(b_i,ic).
```

Combine the parts with $`b_i\ge ic`$ by superadditivity, then add each remaining copy of $`A`$ individually by Vosper growth. If there are no such parts use $`b_S\ge cS`$.

Write $`T=\sum_{i=1}^{h}a_i-n`$ for the excess in the cover and $`D=h-c-T`$. Applying the partition inequality to $`1,2,\ldots,h`$ gives

```math
D\ge\sum_{i=1}^h \max(0,ic-b_i)\ge 1.
```

The part 1 always costs one. When $`c=3`$, the part 2 costs another since $`a_2\le6`$.

### A packing using both signs

Let $`m`$ be maximal with $`0A,1A,\ldots,mA`$ pairwise disjoint. Since the positive layers cover zero, $`m<h`$. Put $`r=h-m`$. Let $`z=1`$ if $`(m+1)A`$ meets only $`0A`$ among earlier layers, and $`z=0`$ otherwise. Then

```math
T\ge T_0=c\binom r2+1-z.
```

In fact choose a collision at length $`m+1`$ with an earlier positive length if possible. Translate the colliding element by all of $`jA`$ for $`1\le j\le r-1`$. This gives at least $`jc`$ points already seen in an earlier positive layer when layer $`m+1+j`$ is added. These contributions are charged to distinct new layers. The initial collision itself contributes one if $`z=0`$.

For $`e\in\{0,\ldots,z\}`$ take positive integers $`p,q`$ with $`p+q=m+e`$. Use the following two lists of sets.

```math
iA-qA\quad(0\le i\le p),\qquad
pA-jA\quad(e\le j\lt q).
```

All are disjoint. Indeed the cells $`(u,v)`$ indexing $`uA-vA`$ have distinct values of $`u-v`$. An intersection for two cells gives a collision of distinct lengths $`u+v'`$ and $`u'+v`$, each at most $`m+e`$. For $`e=1`$ both lengths are positive, excluding the only allowed collision at $`m+1`$.

Summing the signed lower bounds, with $`B_j=\sum_{i=1}^j b_i`$, gives the packing inequality

```math
n\ge B_p+B_q+q b_p+p b_q+p+q+1-e(b_p+1).
```

### How close the growth is to linear

Let $`L=\max_{1\le i\le h} b_i/i`$, and let $`k`$ be the first index attaining it. We have $`L\ge c`$ and $`k\ge2`$. Define $`\delta_i=iL-b_i`$ for $`0\le i\le h`$, $`\Delta_j=\sum_{i=1}^j\delta_i`$ and $`t=S\bmod k`$. The deficits are nonnegative and subadditive where defined. Packing copies of $`k`$ and the remainder into $`S`$ gives

```math
SL-\delta_t\le b_S\le n-c=SL-\Delta_h+D.
```

Consequently $`\Delta_h-\delta_t\le D`$. We also have

```math
\Delta_h\le 3D,\qquad \delta_u\le\frac{2D}{u-3}\quad(4\le u\le h).
```

For the first bound, $`t=0`$ is immediate. If $`t\ge2`$, use $`\delta_t\le\delta_1+\delta_{t-1}\le2D`$. For $`t=1`$, replace one part $`k`$ and the remainder by the parts $`2,k-1`$ if $`k\ge3`$, or by the part 3 if $`k=2`$. This bounds $`\Delta_h`$ by $`D`$ plus at most two deficits whose indices differ from 1. For the second bound, sum $`\delta_u\le\delta_i+\delta_{u-i}`$ over $`1\le i<u`$ omitting $`i=t`$ and $`u-i=t`$. At least $`u-3`$ inequalities remain and the right sides total at most $`2D`$.

Set $`W=pq+s_{p+q}-S-ep`$. Substituting $`b_i=iL-\delta_i`$ and $`n=SL-\Delta_h+h-T`$ into the packing inequality gives

```math
WL+1-r+T\le\Delta_p+\Delta_q-\Delta_h+(q-e)\delta_p+p\delta_q.
```

In particular for $`q\ge p\ge4`$ and $`W\ge0`$ we must have

```math
Wc+1-r+T_0\le
\left(3+\frac{2(q-e)}{p-3}+\frac{2p}{q-3}\right)(h-c-T_0).
```

For $`h\ge48`$ this is impossible. Indeed $`r\le h/8`$, trivially for $`r\le6`$ and otherwise because $`h\ge 3+3\binom r2\ge8r`$. Use $`e=0`$, $`p=\lfloor m/2\rfloor`$, $`q=m-p`$. Then $`p\ge21`$, the parenthesis is less than 8, and

```math
W\ge\frac{(7h/8)^2-1}{4}-rh\ge\frac{17h^2}{256}-\frac14.
```

The left side is at least $`3(17h^2/256-1/4)+1-h/8>8h`$, whereas the right side is at most $`8h`$.

### Exact finite check

The remaining calculation is in [verify.py](verify.py), using only integer and rational arithmetic. It is part of the proof. Here is the full enumeration rule.

1. Take $`7\le h\le47`$, $`3\le c<h`$, $`1\le r\le h`$ and both values of $`z`$. Use $`D_0=h-c-T_0`$ in place of $`D`$ as an upper bound. Discard parameters if this budget is too small for parts 1 and 2 or the last displayed scalar constraint fails for a balanced cut ($`q=p`$ or $`q=p+1`$) for any allowed $`e`$. This leaves 67 parameter choices.
2. Put $`C_i=\binom{c+i-1}{i}-1`$. Clearly $`b_i\le C_i`$ by counting multisets. For each $`2\le k\le h`$, take $`j=1`$ unless $`t=1`$, in which case take $`j=2`$. Enumerate the integer $`u=b_k`$ from $`kc`$ through $`\min(C_k,\lfloor k(D_0+C_j)/j\rfloor)`$. This upper bound follows from $`\delta_j\le D_0`$.
3. Starting with $`b_0=0,b_1=c-1`$, extend in index order, using the multiset cap, Vosper growth, superadditivity, $`b_k=u`$, $`kb_i\le iu`$ with strict inequality before $`k`$ for positive indices, and the total budget $`\sum_{1\le i\le h,\ i\ne t}(iu-kb_i)\le kD_0`$. Every discarded prefix violates a necessary inequality.
4. Let $`U=B_h+h-T_0`$. Require the balanced packing lower bounds to be at most $`U`$. Compute $`f_0=0`$ and $`f_s=\max_{1\le i\le\min(s,h)}(f_{s-i}+\max(b_i,ic))`$ through $`S`$. This maximizes the partition bound by choosing the last part. Keep every integer $`f_S+c\le n\le U`$. There are 14 profiles with nonempty intervals, giving 20 cases including the modulus.
5. Translate a set to contain zero and multiply by a unit so a second point is a positive proper divisor $`d`$ of $`n`$. Indeed a nonzero residue $`x`$ can be carried to $`d=\gcd(x,n)`$ by choosing an inverse of $`x/d`$ modulo $`n/d`$ and requiring the multiplier to be 1 modulo the primes of $`n`$ absent from $`n/d`$. These conditions are compatible by the Chinese remainder theorem. Enumerate the other $`c-2`$ points. Exact generation requires that the normalized residues together with $`n`$ have gcd one. Test all layer sizes by cyclic shifts of a bitset. These sizes survive translation and scaling. **Restore every translation** before testing the cover, since translating by $`a`$ shifts the $`i`$th layer by $`ia`$.

There are 24 matches counting the choices of $`d`$ and profile, and 5,998 translations. None gives a cover. This completes the finite theorem.

## From the finite theorem to exact bases

Here are the details of the implication indicated by Plagne in Section 5.3. We only need $`h\ge7`$.

First let $`A`$ be any exact generating subset of a cyclic group of order $`n\ge2`$ covered by its first $`h`$ positive sumsets. We claim $`NA`$ is periodic. For $`|A|>n/2`$, already $`2A=G`$. For an arithmetic progression the step generates $`G`$ by exact generation, so $`|iA|=\min(n,i(|A|-1)+1)`$. For $`n>h`$, Plagne’s Lemma 17 gives $`S(|A|-1)\ge n-1`$ after scaling the step to 1, as in (4.3). For $`n\le h`$ this inequality holds directly. Thus $`SA=G`$ and each element of $`NA`$ has at least two representations. This includes all exact generating pairs. For a Vosperian set of size at least three apply the finite theorem.

In the remaining case translate to contain zero for the purpose of applying Plagne’s Theorem 12. The translate generates, has size at most $`n/2`$, and failure of the Vosper condition supplies a set $`X`$ of size at least two whose sum with the translate has size at most $`\min(n-2,|X|+|A|-1)`$. This gives 2-separability and second isoperimetric number at most $`|A|-1`$. The theorem supplies a nontrivial proper subgroup $`H`$ with

```math
|A+H|-|H|\le |A|-1
```

such that the image of $`A`$ is a progression or Vosperian. Both properties survive undoing the translation. Use the **original** image, which inherits the cover and exact generation. It has at least two points. By the progression argument or the finite theorem, every element in its $`N`$th sumset has at least two ordered representations.

Across the occupied $`H`$-cosets of $`A`$ there are at most $`|H|-1`$ missing points. Any two distinct fibers therefore fill their sum coset, and so do two copies of any fiber of size greater than $`|H|/2`$. There is at most one smaller or equal fiber. Of the two quotient representations, at most one uses only this exceptional fiber. The other contains a pair filling its sum coset. Lifting the remaining summands arbitrarily shows that $`NA`$ is a union of full $`H`$-cosets, as claimed.

**Conjecture 2, p. 1720.** Let $`P`$ be a set of integers bounded below, of exact asymptotic order $`h`$. Remove one element so that the remainder is still an exact asymptotic basis. Then its order is at most $`S+1`$ for $`h\ge2`$.

Translate the deleted element to zero and write $`B`$ for the remainder. By Plagne’s Lemma 27 with $`\ell=1`$, there exists a least positive $`g`$ such that $`NB`$ agrees up to finitely many exceptions with $`NB+g\mathbb N_0`$. If $`g>1`$, the image $`A`$ of $`B`$ modulo $`g`$ is an exact generating set because $`B`$ is a basis. Its first $`h`$ positive sumsets cover the quotient since $`h(B\cup\{0\})`$ contains all large integers. By the preceding argument $`NA`$ is periodic. Thus the residue set of $`NB`$ modulo $`g`$ consists of full classes modulo some proper divisor of $`g`$. The same eventual description of $`NB`$ holds with that divisor, contradicting minimality. Hence $`g=1`$ and $`NB`$ contains every sufficiently large integer.

The cases $`2\le h\le6`$ follow from Plagne’s Theorem 1 and (1.7). For order one the original set and the remainder are cofinite in a ray. Since the bound increases with $`h`$, taking the maximum over orders at most $`h`$ gives

```math
X(h)\le \frac{h(h+1)}{2}+1\qquad(h\ge2).
```
