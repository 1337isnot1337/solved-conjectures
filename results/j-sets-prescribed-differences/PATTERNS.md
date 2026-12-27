# When can the differences come from an idempotent?

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`\mathbb N`$ start at one and put $`\partial A=\{b-a:a,b\in A,\ b>a\}`$. The companion proof characterizes the thick subsets of $`\mathbb N`$ that occur as $`\partial A`$ for a J-set or a combinatorially rich set. Here we give a criterion for the corresponding idempotent classes. We will also give a thick $`\mathrm{IP}_2^*`$ set which occurs as the exact difference set of a combinatorially rich set yet contains no $`\partial A`$ for any C-set $`A`$.

## 1. An extension condition on finite patterns

Take $`\mathcal L`$ to be either the class of J-sets or the class of combinatorially rich sets (CR sets). Call a set **essential** for $`\mathcal L`$ if it belongs to an additive idempotent ultrafilter on $`\mathbb N`$ all of whose members belong to $`\mathcal L`$. For J-sets this is the definition of a C-set in ultrafilter terms. For CR sets it gives essential CR sets.

Let $`D\subseteq\mathbb N`$. Consider a nonempty collection $`\mathcal K`$ of finite nonempty subsets of $`\mathbb Z`$ closed under integer translation and passage to nonempty subsets. We ask for three properties.

1. Every $`P\in\mathcal K`$ has $`\partial P\subseteq D`$.
2. For any $`U,V\in\mathcal K`$ there is an integer $`t`$ with $`U\cup(t+V)\in\mathcal K`$.
3. For any $`U\in\mathcal K`$ and any finite list of sequences $`f_1,\ldots,f_k:\mathbb N\to\mathbb N`$ there is a finite nonempty set $`H\subseteq\mathbb N`$ with
```math
 U+\left\{\sum_{i\in H}f_j(i):1\le j\le k\right\}\in\mathcal K .
\tag{1}
```
For CR sets require in addition a bound on $`\max H`$ depending only on $`U,k`$ and the collection.

**Theorem.** Such a collection exists if and only if $`\partial A\subseteq D`$ for some set $`A`$ essential for $`\mathcal L`$. When $`D`$ is thick one may then achieve $`\partial A=D`$. In all cases one may require $`A\subseteq D`$ and
```math
 \sum_{a\in A}w(a)\lt \varepsilon
```
for any given $`\varepsilon>0`$ and any nonnegative weight $`w`$ tending to zero.

Thus the criterion uses only a family of finite configurations and extensions within it. In particular the second property does not require us to prescribe where a copy is placed.

## 2. Necessity and placement of patterns

Suppose $`A`$ belongs to an idempotent $`p`$ as in the definition. For $`x\in\mathbb N`$ write $`-x+A=\{y\in\mathbb N:x+y\in A\}`$. Put
```math
 W=\{x\in A:-x+A\in p\}.
```
Then $`W\in p`$ and $`-x+W\in p`$ for each $`x\in W`$. Indeed for every $`B\in p=p+p`$ the set $`\{y:-y+B\in p\}`$ belongs to $`p`$. Apply this first to $`A`$ and then to $`-x+A`$.

Take all finite nonempty patterns admitting a translate into $`W`$. This collection has the first two properties, since any two may be translated into the same set $`W`$. For $`u+U\subseteq W`$ the finite intersection
```math
 \bigcap_{z\in u+U}(-z+W)
```
belongs to $`p`$ and hence to $`\mathcal L`$. Testing the given sequences in this intersection gives (1) up to translation, with the required uniformity for CR. Here one can fix one choice of $`u`$ for each $`U`$.

Conversely, in any collection with the three properties, the positive values of $`t`$ in property 2 have bounded gaps. First take any permitted $`t_0`$ and apply (1) to $`U\cup(t_0+V)`$ with the two sequences $`1`$ and $`1+d_i`$, for arbitrary $`d_i\in\mathbb N`$. Keeping the first copy of $`U`$ and the second copy of $`V`$ and translating back, we see that
```math
 U\cup\left(t_0+\sum_{i\in H}d_i+V\right)\in\mathcal K .
```
Consequently the set of positive $`d`$ with $`U\cup(t_0+d+V)\in\mathcal K`$ meets every infinite finite-sums set. Such a set has bounded gaps. Otherwise its complement contains arbitrarily long intervals, so one can construct an infinite sequence with all nonempty finite sums in that complement. At each step translate the finite set of earlier sums including zero into a sufficiently long interval of the complement. This proves the assertion, including when $`t_0`$ is negative.

## 3. Constructing the set

Maintain two finite sets $`B\subseteq A_0`$ of positive integers, both initially empty. Maintain $`\{0\}\cup B\in\mathcal K`$. The set $`B`$ records the points used for the idempotent. When $`D`$ is thick we also add extra points to $`A_0`$ for exact realization of every difference. Maintain $`A_0\cup\partial A_0\subseteq D`$.

List all pairs $`(h,P)`$ of a positive integer and a finite nonempty set of nonnegative integers with minimum zero, repeating each pair infinitely often. At the corresponding step put
```math
 U=\{0\}\cup(B\cap[1,h]),\qquad V=U+P.
```
Skip this step if $`V\notin\mathcal K`$. Otherwise add $`T+V`$ to both $`B`$ and $`A_0`$, choosing $`T>\max(A_0\cup\{0\})`$ with
```math
 (\{0\}\cup B)\cup(T+V)\in\mathcal K .
\tag{2}
```
There are arbitrarily large such $`T`$ by Section 2. When $`D`$ is thick, we also require
```math
 [T-\max(A_0\cup\{0\}),\,T+\max V]\subseteq D .
\tag{3}
```
This is possible since the allowed shifts in (2) have bounded gaps and the shifts meeting (3) contain arbitrarily long intervals. The new differences within a block belong to $`D`$ by property 1. Between blocks use (3) in the thick case and (2) otherwise, since then $`B=A_0`$. Including zero ensures that the elements themselves belong to $`D`$.

When $`D`$ is thick, interleave one step for each $`d\in D`$, adding $`T+\{0,d\}`$ to $`A_0`$ alone. Use (3) with $`V=\{0,d\}`$ at this step. This preserves the stated requirements. In every step $`i\ge1`$ take $`T`$ large enough to keep the sum of the new weights below $`2^{-i}\varepsilon`$. Let $`A`$ be the increasing union of the sets $`A_0`$. This gives all the claims on its elements, differences and weight.

On successful steps of the first kind write $`h_i,T_i,P_i`$ for the data. For $`m\ge1`$ let $`V_m`$ consist of all sums
```math
 x_1+\cdots+x_l,\quad l\ge1,\quad
 i_1\lt\cdots\lt i_l,\quad x_j\in T_{i_j}+P_{i_j},\quad
 h_{i_j}\ge m+\sum_{a\lt j} x_a.
```
These sums are in the union of the sets $`B`$. Every earlier partial sum is included in $`U`$ when the next term is added. For $`x\in V_m`$ fix a representation and take $`n\ge m+x`$ larger than the $`h_i`$ through its final step. Then $`x+V_n\subseteq V_m`$ by concatenation.

Each $`V_m`$ belongs to $`\mathcal L`$. Indeed, the set $`U`$ at steps with $`h=m`$ eventually stabilizes to some $`U_m\in\mathcal K`$. Apply (1) with this $`U_m`$ and the sequences in a J-set or CR test. Normalize their sums by subtracting the minimum, obtaining $`P`$. Then $`U_m+P\in\mathcal K`$. Arbitrarily late steps use $`(m,P)`$ and include $`T_i+P`$ in $`V_m`$. Taking $`T_i`$ greater than the subtracted minimum gives the required positive shift. The bound in (1) carries over unchanged for CR.

The decreasing $`V_m`$ and the concatenation property give a C-set in the first case by [Hindman, Hosseini, Strauss and Tootkaboni, Definition 3.2 and the paragraph following it](http://www.nhindman.us/research/CRsets.pdf#page=8). In the second case, by their [Theorem 2.6](http://www.nhindman.us/research/CRsets.pdf#page=6) and [Corollary 2.7](http://www.nhindman.us/research/CRsets.pdf#page=7), the ultrafilters all of whose members are CR form a compact subsemigroup meeting the closure of every $`V_m`$ in $`\beta\mathbb N`$. Its intersection with all these closures is nonempty by nesting, and a subsemigroup since for $`p,q`$ in the intersection and $`x\in V_m`$ one has $`-x+V_m\in q`$, hence $`V_m\in p+q`$. The Ellis idempotent theorem gives the required idempotent. This proves the theorem. $`\square`$

## 4. An obstruction even for very short sums

We construct a sum-free set $`E\subseteq\mathbb N`$ such that for **each** $`d\ge1`$ there is an infinite sequence $`z`$ with
```math
 d+\mathrm{FS}(z)\subseteq E .
\tag{4}
```
Here sum-free means $`x,y,x+y`$ cannot all be in $`E`$, even if $`x=y`$.

Partition the positive exponents into the sets $`I_d=\{2^{d-1}(2j-1):j\ge1\}`$. Since $`4^{\min I_d}\ge4d`$, the set
```math
 E=\bigcup_{d\ge1}\left(d+\mathrm{FS}\big((4^i)_{i\in I_d}\big)\right)
```
lies in the union of the intervals $`[4^m,(19/12)4^m)`$, according to the largest exponent $`m`$ in the sum. Indeed the powers add to less than $`(4/3)4^m`$, and $`d\le4^m/4`$. The largest exponent determines $`d`$ uniquely.

Suppose $`x,y,x+y\in E`$ with $`x\le y`$. If $`y`$ has largest exponent $`m`$, then $`x+y\lt 4^{m+1}`$, so $`x+y`$ has the same largest exponent and the same $`d`$. Subtracting gives $`x`$ as a nonzero signed sum of distinct powers with indices in $`I_d`$. If $`r`$ is the largest remaining exponent, then
```math
 \tfrac23\,4^r \lt  x \lt  \tfrac43\,4^r .
```
The only possible interval for $`x`$ in the above union has index $`r`$. Hence $`x`$ itself uses the shift $`d`$, giving $`x\equiv d\pmod{4^{\min I_d}}`$. The signed sum is divisible by $`4^{\min I_d}`$, a contradiction.

Thus $`D=\mathbb N\setminus E`$ is thick and meets every finite-sums set of length two. By the companion theorem it is the exact difference set of a CR set. But it contains no $`\partial A`$ for a C-set $`A`$. Otherwise take the collection in Section 1 for J-sets. By (1) with $`U=\{0\}`$ and the two constant columns one and two, it contains a pair $`\{0,d\}`$ for some $`d>0`$. Apply (1) to this pair with the columns $`1,1+z_i`$ from (4). The new pattern has a positive difference $`d+\sum_{i\in H}z_i\in E`$, contradicting property 1.

In particular the CR set just realized contains no translate of any C-set, since translating preserves differences. $`\square`$
