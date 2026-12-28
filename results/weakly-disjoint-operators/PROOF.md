# Two questions of Li, Liao and Ruan on weakly disjoint operators

Source: J. Li, Q. Liao and Y. Ruan, *Weak disjointness of hypercyclic operators*,
arXiv:2512.08519v2 (8 September 2026), to appear in Ergodic Theory Dynam. Systems.

- **Question 3.16.** Is each mildly mixing operator $`\Delta^*_{ip}`$-transitive?
  **No.** Theorem 1 gives a weighted backward shift on $`c_0(\mathbb N_0)`$ and on every
  $`\ell^p(\mathbb N_0)`$, $`1\le p<\infty`$.
- **Question 4.9.** Is there a family $`\mathcal F`$ such that an operator is
  $`\mathcal F`$-transitive if and only if it is weakly disjoint from all
  $`\mathcal F`$-transitive operators? **Yes.** By Theorem 2 every maximal shift-invariant
  filter has this property.

## Conventions

These are the conventions of the paper. An operator is a continuous linear map of an
infinite-dimensional separable Fréchet space to itself. For non-empty open $`U,V`$ put
$`N_T(U,V)=\{n\in\mathbb N_0: T^nU\cap V\ne\emptyset\}`$. Operators $`T,S`$ are weakly disjoint if
$`T\oplus S`$ is hypercyclic, equivalently if $`N_T(U,V)\cap N_S(U',V')\neq\emptyset`$ for all
non-empty open sets. $`T`$ is mildly mixing if it is weakly disjoint from every hypercyclic
operator.

A family is a non-empty, upward closed collection of subsets of $`\mathbb N_0`$ that does not
contain $`\emptyset`$. $`T`$ is $`\mathcal F`$-transitive if every $`N_T(U,V)`$ is in $`\mathcal F`$. The
dual $`\mathcal F^*`$ consists of the sets meeting every member of $`\mathcal F`$. A family is
shift-invariant if $`(F+i)\cap\mathbb N_0\in\mathcal F`$ for all $`F\in\mathcal F`$, $`i\in\mathbb Z`$.
An IP-set is a set containing all finite sums over distinct indices of some sequence in
$`\mathbb N_0`$ with infinitely many non-zero terms, and $`\Delta_{ip}`$ consists of the sets
$`(F-F)\cap\mathbb N_0`$ with $`F`$ an IP-set, where $`F-F=\{m-n:m\ne n\in F\}`$.

## A shift attached to a set

Let $`D\subset\mathbb Z`$ contain $`0`$ and put $`d(n)=\mathop{\mathrm{dist}}(n,D)`$ for $`n\ge 0`$. Since
$`|d(n)-d(n-1)|\le 1`$, the weights $`w_n=2^{d(n)-d(n-1)}`$, $`n\ge1`$, lie in $`\{1/2,1,2\}`$. Let
$`T_D`$ be the backward shift $`(x_0,x_1,\dots)\mapsto(w_1x_1,w_2x_2,\dots)`$ on $`X=c_0(\mathbb N_0)`$ or
$`\ell^p(\mathbb N_0)`$, $`1\le p<\infty`$. As $`d(0)=0`$, $`w_1w_2\cdots w_n=2^{d(n)}`$.

**Lemma 1.**
(a) For all non-empty open $`U,V\subset X`$ there is $`k`$ with
$`\{n\ge0: d(n)\ge k\}\subset N_{T_D}(U,V)`$.
(b) For $`U_0=\{x:\|x\|<1/2\}`$ and $`V_0=\{y:|y_0|>1/2\}`$ we have
$`N_{T_D}(U_0,V_0)\cap D=\emptyset`$.

*Proof.* (a) Choose $`x\in U`$, $`y\in V`$ supported in $`[0,J]`$. For $`n>J`$ let
$`z_n=x+\sum_{j\le J}y_j(w_{j+1}\cdots w_{j+n})^{-1}e_{j+n}`$. Then $`T_D^nz_n=y`$, and
$`w_{j+1}\cdots w_{j+n}=2^{d(j+n)-d(j)}\ge2^{d(n)-j-d(j)}`$, so
$`\|z_n-x\|\le C2^{-d(n)}`$ with $`C`$ depending only on $`y`$. Hence $`n\in N_{T_D}(U,V)`$ once $`n>J`$
and $`d(n)`$ is large. As $`0\in D`$, $`d(n)\le n`$, so $`d(n)>J`$ forces $`n>J`$.

(b) If $`n\in D`$, $`n\ge 0`$ and $`x\in U_0`$, then $`(T_D^nx)_0=2^{d(n)}x_n=x_n`$, which has absolute
value less than $`1/2`$. So $`T_D^nx\notin V_0`$. $`\square`$

## Theorem 1 (Question 3.16)

**Lemma 2.** If every $`N_T(U,V)`$ contains an infinite arithmetic progression
$`r+m\mathbb N_0`$, then $`T`$ is mildly mixing.

*Proof.* Let $`S`$ be hypercyclic on $`Y`$, let $`U',V'\subset Y`$ be non-empty and open, and let
$`r+m\mathbb N_0\subset N_T(U,V)`$. By Ansari's theorem $`S^m`$ is hypercyclic. $`S^r`$ has dense
range, so $`S^{-r}V'`$ is non-empty and open, and there is $`k\ge0`$ with
$`S^{mk}U'\cap S^{-r}V'\ne\emptyset`$. Then $`r+mk\in N_S(U',V')\cap N_T(U,V)`$. $`\square`$

Let $`D=\{\sum_{i\ge1}\varepsilon_i4^i:\varepsilon_i\in\{-1,0,1\},\ \text{almost all }0\}`$ and let
$`P`$ be the set of all finite sums of distinct elements of $`\{4^i:i\ge1\}`$, an IP-set.

**Theorem 1.** $`T_D`$ is mildly mixing and is not $`\Delta^*_{ip}`$-transitive.

*Proof.* Fix $`k\ge0`$. Modulo $`4^i`$ the set $`D+[-k,k]`$ meets at most $`(2k+1)3^{i-1}`$ residue
classes, since the terms $`\varepsilon_j4^j`$ with $`j\ge i`$ vanish modulo $`4^i`$. For $`i`$ large this is less than $`4^i`$. So some class $`r+4^i\mathbb Z`$, $`0\le r<4^i`$, is
disjoint from $`D+[-k,k]`$, which means $`d(n)>k`$ for all $`n\in r+4^i\mathbb N_0`$. With Lemma 1(a)
every $`N_{T_D}(U,V)`$ contains an infinite arithmetic progression. By Lemma 2, $`T_D`$ is mildly
mixing.

The set $`(P-P)\cap\mathbb N_0`$ is in $`\Delta_{ip}`$ and is contained in $`D`$. By Lemma 1(b) it is
disjoint from $`N_{T_D}(U_0,V_0)`$. So $`N_{T_D}(U_0,V_0)\notin\Delta^*_{ip}`$. $`\square`$

For compact systems mild mixing does imply $`\Delta^*_{ip}`$-transitivity (Glasner, Huang and Ye).
Ansari's theorem is what fails there: a transitive compact system can have a
non-transitive power.

## Theorem 2 (Question 4.9)

Shift-invariant filters containing all cofinite sets exist (the cofinite sets form one), and
the union of a chain of them is again one. By Zorn's lemma there is a maximal one. Fix such an
$`\mathcal F`$. If $`F\in\mathcal F`$ and $`k\ge0`$, then
$`\{n\ge k:[n-k,n+k]\subset F\}\in\mathcal F`$, as a finite intersection of shifts of $`F`$ and a
cofinite set. In particular every member of $`\mathcal F`$ contains arbitrarily long intervals.

**Theorem 2.** An operator $`T`$ is $`\mathcal F`$-transitive if and only if it is weakly disjoint
from all $`\mathcal F`$-transitive operators.

*Proof.* If $`T,S`$ are $`\mathcal F`$-transitive, then $`N_T(U,V)\cap N_S(U',V')\in\mathcal F`$ is
non-empty, so $`T`$ and $`S`$ are weakly disjoint.

Conversely let $`T`$ be weakly disjoint from all $`\mathcal F`$-transitive operators.

*Step 1: every $`N_T(U,V)`$ is in $`\mathcal F^*`$.* (This is also Theorem 4.3 of the paper.) Let
$`F\in\mathcal F`$. Removing $`0`$ from $`F`$, we may assume $`0\notin F`$. Let
$`D=\mathbb Z\setminus F`$, which contains $`0`$ and all negative integers. For each $`k`$,
$`\{n\geq 0:d(n)\ge k\}\supset\{n\ge k:[n-k,n+k]\subset F\}\in\mathcal F`$, so by Lemma 1(a) $`T_D`$ is
$`\mathcal F`$-transitive. By Lemma 1(b) $`N_{T_D}(U_0,V_0)\subset F`$. As $`T\oplus T_D`$ is
hypercyclic, $`N_T(U,V)\cap F\supset N_T(U,V)\cap N_{T_D}(U_0,V_0)\ne\emptyset`$.

*Step 2: $`T`$ is weakly mixing.* By the Blow up/Collapse criterion (Theorem 2.21 of the paper)
it suffices that $`N_T(U,W)\cap N_T(W,V)\ne\emptyset`$ for all non-empty open $`U,V`$ and open
neighbourhoods $`W`$ of $`0`$. Let $`A=\mathbb N_0\setminus N_T(W,V)`$.

Suppose first that $`F\cap A`$ contains arbitrarily long intervals for every $`F\in\mathcal F`$. Put
$`B_k=\{n\ge k:[n-k,n+k]\subset A\}`$. Then $`F\cap B_k\neq\emptyset`$ for all $`F\in\mathcal F`$ and
$`k\ge0`$, and $`(F\cap B_k)\cap(F'\cap B_l)=(F\cap F')\cap B_{\max(k,l)}`$. Also
$`B_{k+|i|}\subset B_k+i`$ for $`i\in\mathbb Z`$, so
$`((F+i)\cap\mathbb N_0)\cap B_{k+|i|}\subset(F\cap B_k)+i`$. Hence the supersets of the sets
$`F\cap B_k`$ form a shift-invariant filter that contains $`\mathcal F`$ and $`B_0=A`$. By maximality
$`A\in\mathcal F`$. This contradicts $`N_T(W,V)\in\mathcal F^*`$.

So there are $`F\in\mathcal F`$ and $`k\ge0`$ such that every interval of $`k+1`$ consecutive integers
contained in $`F`$ meets $`N_T(W,V)`$. The set $`W'=\bigcap_{j=0}^kT^{-j}W`$ is an open neighbourhood of
$`0`$, and $`F'=\{n\geq 0:[n,n+k]\subset F\}\in\mathcal F`$. By Step 1 there is
$`n\in N_T(U,W')\cap F'`$. Then $`T^nu\in W'`$ for some $`u\in U`$, so $`T^{n+j}u\in W`$ for $`0\le j\le k`$
and $`[n,n+k]\subset N_T(U,W)\cap F`$. This interval meets $`N_T(W,V)`$, as required.

*Step 3.* As $`T`$ is weakly mixing, the supersets of the sets $`N_T(U,V)`$ form a shift-invariant
filter $`\mathcal N_T`$ (Propositions 2.5 and 2.6 of the paper). By Step 1 each member of
$`\mathcal N_T`$ meets each member of $`\mathcal F`$. So the supersets of the sets $`F\cap N`$ with
$`F\in\mathcal F`$, $`N\in\mathcal N_T`$ form a shift-invariant filter containing $`\mathcal F`$ and
$`\mathcal N_T`$. By maximality $`\mathcal N_T\subset\mathcal F`$, that is, $`T`$ is
$`\mathcal F`$-transitive. $`\square`$

The paper notes that no family has this property for compact dynamical systems. Step 2 is where
linearity enters, through the Blow up/Collapse criterion.

## Scope

Theorem 2 uses Zorn's lemma and gives no explicit family. Question 3.22 of the paper (is every
power of a mildly mixing operator mildly mixing?) and Question 4.8 are not answered here. The
operator of Theorem 1 does not decide Question 3.22. If every return set of $`T`$ contains an
infinite arithmetic progression, then $`T`$ is mildly and hence weakly mixing, so some
$`N_T(U',V')`$ lies in $`\bigcap_{j\lt p}(N_T(U,V)-j)`$. A progression $`r+m\mathbb N_0`$ in it gives
$`r+j+m\mathbb N_0\subset N_T(U,V)`$ for $`0\le j\lt p`$, and for one $`j`$ the number $`r+j`$ is divisible
by $`p`$. So the return sets of $`T^p`$ contain infinite arithmetic progressions too.
