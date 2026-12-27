# Finite subsums and sliding integer coefficients

OpenAI Codex and Cinna Davis, 27 December 2026

## The theorem

Write $`\mathbb N=\{1,2,\ldots\}`$. Call a vector of integers a row if it is indexed by $`\mathbb N`$, is nonzero and has finite support. Its endpoints are its first and last nonzero entries.

**Theorem.** Let $`\mathcal A`$ be a family of rows such that both endpoints of every row are one. Suppose that for each $`i`$ only finitely many rows in $`\mathcal A`$ start at $`i`$. Given any finite coloring of $`\mathbb N`$, there is a strictly increasing sequence $`y_1,y_2,\ldots`$ of positive integers for which all of
```math
\sum_{i\in F} y_i
\quad (F\subset\mathbb N\text{ finite and nonempty}),
\qquad
\sum_i a_i y_i
\quad (a\in\mathcal A)
```
are positive and have one common color. In fact, they can all be required to lie in any prescribed central set in $`\mathbb N`$.

Taking the shifts of $`(1,2,1)`$ answers [Hindman, Leader and Strauss, Question 3.5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=11) affirmatively. More generally, for the matrix of all shifts of a fixed integer word of length at least two with nonzero first and last terms, the theorem gives the converse to their [Theorem 3.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=12). Their necessity holds even if only singletons and two-term subsums are included. Thus adjoining all the shifts to the finite sums matrix preserves image partition regularity exactly when the two end coefficients are one.

The idea is to let neighboring terms use different coordinates of a shared tuple. Each form then splits into a succession of linear forms on single tuples. Before a chosen stage these have last coefficient one, and afterwards they have first coefficient one. We arrange that their ultrafilters add to the same idempotent.

## Two semigroup facts

For a discrete additive semigroup $`S`$, let $`\beta S`$ be the space of ultrafilters on $`S`$. The sets $`\{p:D\in p\}`$ for $`D\subseteq S`$ form a clopen base. The space is compact Hausdorff, for instance by viewing the ultrafilter axioms as closed conditions on membership indicators in $`\{0,1\}^{\mathcal P(S)}`$. Write
```math
D-x=\{y\in S:x+y\in D\},\qquad
D\in p+r\quad\Longleftrightarrow\quad
\{x\in S:D-x\in r\}\in p.
\tag{1}
```
This gives an associative operation, as is seen by expanding three nested membership tests in order. For fixed $`r`$ the map $`p\mapsto p+r`$ is continuous. An additive map $`f:S\to S'`$ induces a homomorphism $`f_*:\beta S\to\beta S'`$ by taking inverse images in the membership test. We view $`\beta\mathbb N`$ inside $`\beta\mathbb Z`$ by inclusion. The principal ultrafilter at zero is the identity of $`\beta\mathbb Z`$.

In a nonempty compact Hausdorff semigroup $`K`$ with all maps $`x\mapsto x+r`$ continuous, every nonempty compact left ideal contains a minimal left ideal. Indeed, take a minimal nonempty compact left ideal $`L`$ inside it by compactness and Zorn's lemma. For $`x\in L`$ the nonempty compact left ideal $`K+x`$ is contained in $`L`$ and hence equals $`L`$. This gives minimality even among left ideals without a closedness condition.

Every nonempty compact subsemigroup contains an idempotent. To see this take a minimal nonempty compact subsemigroup $`B`$ inside it. For $`s\in B`$ we have $`B+s=B`$ by minimality. Then $`\{t\in B:t+s=s\}`$ is a nonempty compact subsemigroup and is all of $`B`$. In particular $`s+s=s`$.

**Lemma 1.** For every $`t\in K`$ there is an idempotent $`p`$ with
```math
 p\in(K+t)\cap(t+K).
```
Choose a minimal left ideal $`L\subseteq K+t`$ and an idempotent $`u\in L`$. Put $`z=t+u\in L`$. Since $`L+z`$ is a nonempty left ideal inside $`L`$, there is $`r\in L`$ with $`r+z=u`$. Set $`p=z+r`$. It belongs to $`t+K`$ by the definition of $`z`$, and to $`L`$ because $`r\in L`$. Also
```math
p+p=z+(r+z)+r=z+u+r=z+r=p.
```
This proof does not require $`t+K`$ to be closed.

Now choose an idempotent $`e`$ in a minimal left ideal of $`\beta\mathbb N`$. A set is central if it belongs to some such $`e`$. A prescribed central set can therefore be used as $`C\in e`$, or for a finite coloring we take the color class $`C\in e`$. The ultrafilter $`e`$ is nonprincipal, since there is no positive integer $`n`$ with $`n+n=n`$.

**Lemma 2.** For every idempotent $`v\in\beta\mathbb Z`$ we have
```math
 v+e=v\ \Longrightarrow\ e+v=e,
 \qquad
 e+v=v\ \Longrightarrow\ v+e=e.
\tag{2}
```
For any $`w\in\beta\mathbb Z`$ the sum $`w+e`$ lies in $`\beta\mathbb N`$, since for every integer $`x`$ the set $`\mathbb N-x`$ contains a positive tail. If $`v+e=v`$, then $`v`$ is in the minimal left ideal $`\beta\mathbb N+e`$. Hence $`e=b+v`$ for some $`b\in\beta\mathbb N`$ and $`e+v=e`$. If $`e+v=v`$, put $`w=v+e`$. Then $`w+w=v+(e+v)+e=w`$, and $`w+e=w`$. The first implication gives $`e+w=e`$, while $`e+w=(e+v)+e=w`$. This proves the second implication too.

## Choosing a tuple ultrafilter

For each $`d\ge1`$ take $`K=\beta(\mathbb N^d)`$ under coordinatewise addition extended by (1). Let $`t\in K`$ be the ordered tensor product of $`d`$ copies of $`e`$. A set of tuples belongs to $`t`$ if successively testing membership in $`e`$ in the coordinates $`x_1,\ldots,x_d`$, with $`x_1`$ outermost and $`x_d`$ innermost, gives true. For instance, at $`d=2`$ the test for $`D`$ is
```math
\{x_1:\{x_2:(x_1,x_2)\in D\}\in e\}\in e.
```
Take $`p_d`$ given by Lemma 1 for this $`t`$. For a nonzero integer linear form $`f(x)=\sum_{j=1}^d b_j x_j`$, write $`v=f_*p_d`$. This is an idempotent of $`\beta\mathbb Z`$. Expanding the tensor test by (1) gives
```math
f_*t=D_{b_1}e+\cdots+D_{b_d}e,
```
where $`D_b`$ is pushforward under multiplication by $`b`$. In particular $`D_1e=e`$ and $`D_0e`$ is the identity. Dilation here is a map on the underlying integers.

If the last nonzero $`b_j`$ equals one, then $`(f_*t)+e=f_*t`$. Since $`p_d\in K+t`$, we get $`v+e=v`$ and thus $`e+v=e`$ by (2). If the first nonzero $`b_j`$ equals one, use $`p_d\in t+K`$ to obtain $`e+v=v`$, hence $`v+e=e`$. We have proved
```math
\begin{aligned}
\text{last nonzero coefficient one} &\quad\Longrightarrow\quad e+v=e,
\\ \text{first nonzero coefficient one} &\quad\Longrightarrow\quad v+e=e.
\end{aligned}
\tag{3}
```
When both hold, $`v=e`$, since we obtained both $`v+e=v`$ and $`v+e=e`$. This applies in particular to every nonempty sum of distinct coordinates of one tuple. The same $`p_d`$ works for all the forms.

## How the tuples overlap

Choose a strictly increasing integer function $`h(i)\ge i`$ so that each row starting at $`i`$ ends by $`h(i)+1`$. The finiteness hypothesis ensures this is possible. At stage $`n`$ put
```math
I_n=\{i:i\le n\le h(i)\}.
```
This finite set contains $`n`$. Use a tuple $`x_n=(x_{n,i})_{i\in I_n}`$ of positive integers with its indices in **decreasing** order, and put $`P_n=p_{|I_n|}`$ in this order. The proposed sequence is
```math
y_i=\sum_{n=i}^{h(i)}x_{n,i}.
\tag{4}
```

For a row $`a`$ with first index $`m`$ and last index $`k`$, define
```math
f_{a,n}(x_n)=\sum_{i\in I_n}a_i x_{n,i},
\qquad
v_{a,n}=(f_{a,n})_*P_n
\qquad(m\le n\le h(k)).
```
The row evaluated on (4) is the sum of these forms, since the component intervals for all its indices lie in $`[m,h(k)]`$. The order of coordinates now gives two products.

* For $`m\le n\lt k`$ the index $`m`$ occurs in $`I_n`$ because $`k-1\le h(m)`$. It gives the last nonzero coefficient, equal to one. If $`m\lt k`$, at $`n=m`$ only the index $`m`$ contributes, so $`v_{a,m}=e`$. By (3), adding the remaining terms through $`k-1`$ successively on the right leaves $`e`$.
* For $`k\le n\le h(k)`$ the index $`k`$ occurs and gives the first nonzero coefficient, equal to one. At $`n=h(k)`$ only $`k`$ contributes, since $`h`$ is strictly increasing. Hence $`v_{a,h(k)}=e`$. By (3), adding the preceding terms back through $`k`$ successively on the left leaves $`e`$.

The second product is always present. The first is present if $`m\lt k`$. Since $`e+e=e`$, in every case
```math
v_{a,m}+\cdots+v_{a,h(k)}=e.
\tag{5}
```

For the shifts of $`(1,2,1)`$ take $`h(i)=i+1`$ and write $`y_i=u_i+w_{i+1}`$, with the tuple at stage $`n\ge2`$ ordered as $`(u_n,w_n)`$. The four contributions to one triple are
```math
u_i,\qquad 2u_{i+1}+w_{i+1},\qquad
u_{i+2}+2w_{i+2},\qquad w_{i+3}.
```
The second is absorbed by the first in (5), the third by the fourth.

## Selecting the tuples

We choose the tuples one by one. For each row $`a`$ already started and not yet finished, impose at stage $`n`$ the condition
```math
C-\sum_{\ell=m}^{n-1} f_{a,\ell}(x_\ell)
   \ \in\ v_{a,n}+\cdots+v_{a,h(k)}.
\tag{6}
```
Here $`C`$ is viewed as a subset of $`\mathbb Z`$. For a new row (6) holds by (5). By (1) and pushforward, a set of $`x_n`$ belonging to $`P_n`$ makes (6) hold at the next stage, or puts the completed sum in $`C`$ if $`n=h(k)`$. At each stage there are only finitely many rows to consider, since only finitely many start at each $`m\le n`$.

We also make every nonempty finite subsum of the tuple coordinates belong to $`C`$. Put
```math
C^*=\{s\in C:C-s\in e\}.
```
Then $`C^*\in e`$ by $`e+e=e`$. For each $`s\in C^*`$ we have $`C^*-s\in e`$ by applying the same observation to $`C-s`$. Keep all previously formed nonempty subsums in $`C^*`$. For each nonempty sum $`g`$ of distinct coordinates of $`x_n`$, ask that $`g(x_n)`$ and its translates by all the previous subsums belong to $`C^*`$. These finitely many requirements belong to $`P_n`$ because $`g_*P_n=e`$. They preserve the stated condition on subsums.

Finally require each coordinate of $`x_n`$ to exceed the sum of all coordinates from earlier stages. Each such condition belongs to $`P_n`$ because its coordinate projection is the nonprincipal $`e`$. The finite intersection of all conditions belongs to $`P_n`$, so a tuple can be chosen.

Since $`h`$ is strictly increasing, the last component of $`y_{i+1}`$ alone exceeds $`y_i`$. The sets of coordinates used in (4) for distinct indices are disjoint. Thus all required finite subsums lie in $`C`$, and each row sum lies in $`C`$ by (6). This completes the proof.
