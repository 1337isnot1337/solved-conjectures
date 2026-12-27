# Metrizable spaces whose completions all have larger small inductive dimension

Claude and Cinna Davis · 27 December 2026

Let $`I=[0,1]`$ and $`\mathbb N=\{0,1,2,\dots\}`$. Closures and boundaries of subsets of $`I^n`$ are taken in $`I^n`$. A space is *completely metrizable* if its topology is given by a complete metric.

**Theorem 1.** *For every $`n\ge1`$ there is a metrizable space $`Y_n`$ with $`\mathop{\mathrm{ind}}Y_n=0`$ such that every completely metrizable space that contains $`Y_n`$ as a subspace contains a copy of the cube $`I^n`$. Moreover $`\dim Y_n=n`$.*

**Corollary 2.** *There is a metrizable space $`Y`$ with $`\mathop{\mathrm{ind}}Y=0`$ such that no completion of $`Y`$ has finite small inductive dimension. Every completion of $`Y`$ contains a copy of every finite-dimensional separable metrizable space.*

Both statements are proved in ZFC. In particular $`Y_1`$ has no completion that preserves ind. This answers Question 2 of Kulesza in [KLM] in the affirmative.

*Proof of Corollary 2.* Let $`Y`$ be the discrete sum of the spaces $`Y_n`$, $`n\ge1`$. It is metrizable and has a base of clopen sets. A completely metrizable space $`Z\supset Y`$ contains every $`Y_n`$, so it contains a copy of every $`I^n`$. Since ind is monotone and $`\mathop{\mathrm{ind}}I^n=n`$, the dimension $`\mathop{\mathrm{ind}}Z`$ is not finite. A separable metrizable space of dimension $`d`$ embeds in $`I^{2d+1}`$. ∎

The rest of this note proves Theorem 1. Fix $`n\ge1`$ and put $`m=2n`$.

## 1. Cuts in the cube

**Lemma 1.** *There are open sets $`U^k_i\subset I^n`$ for $`1\le k\le m`$ and $`i\in\mathbb N`$ with the following properties.*

1. *$`\overline{U^k_i}\cap\partial U^k_j=\emptyset`$ whenever $`j<i`$.*
2. *If $`x\ne y`$ are points of $`I^n`$, then there are $`k,i`$ and a set $`W\subset U^k_i`$ that is open and closed in $`U^k_i`$, with $`x\in W`$ and $`y\notin\overline W`$.*

*Proof.* First let $`n=1`$. Let $`J_0,J_1,\dots`$ be the open intervals in $`I`$ with rational end points. We construct finite sets $`R_i,S_i\subset I`$ with $`R_i\cap S_i=\emptyset`$, starting with $`R_{-1}=S_{-1}=\emptyset`$. At stage $`i\ge0`$ choose two different points $`r_i,s_i\in J_i\setminus(R_{i-1}\cup S_{i-1})`$. The finite sets $`R_{i-1}\cup\{r_i\}`$ and $`S_{i-1}\cup\{s_i\}`$ are disjoint. So there are disjoint sets $`K_i,L_i\subset I`$, each a finite union of closed intervals, such that the interior of $`K_i`$ in $`I`$ contains the first set and the interior of $`L_i`$ contains the second. Put

```math
U^1_i=I\setminus K_i,\qquad U^2_i=I\setminus L_i,\qquad R_i=R_{i-1}\cup\partial K_i,\qquad S_i=S_{i-1}\cup\partial L_i .
```

Since $`R_i\subset K_i`$ and $`S_i\subset L_i`$, the sets $`R_i`$ and $`S_i`$ are disjoint. For $`j<i`$ we have $`\partial U^1_j=\partial K_j\subset R_{i-1}`$, and this set lies in the interior of $`K_i`$, which is disjoint from $`\overline{U^1_i}`$. The same argument applies to the sets $`U^2_i`$. This proves (1).

Let $`x\ne y`$. Choose $`i`$ such that $`J_i`$ lies strictly between $`x`$ and $`y`$. Since $`K_i\cap L_i=\emptyset`$, the point $`x`$ lies in $`U^1_i`$ or in $`U^2_i`$. Suppose $`x\in U^1_i`$. The point $`r_i`$ is not in $`U^1_i`$ and lies strictly between $`x`$ and $`y`$. Let $`W`$ be the set of all points of $`U^1_i`$ on the same side of $`r_i`$ as $`x`$. It is open and closed in $`U^1_i`$, and $`y\notin\overline W`$. If $`x\in U^2_i`$, use $`s_i`$ in the same way.

For general $`n`$ take the sets $`\{x\in I^n:x_l\in U^1_i\}`$ and $`\{x\in I^n:x_l\in U^2_i\}`$ for $`l=1,\dots,n`$. This gives $`2n`$ sequences. Preimages under a coordinate projection $`I^n\to I`$ commute with closures and boundaries, so (1) holds. For (2) use a coordinate $`l`$ with $`x_l\ne y_l`$. ∎

## 2. Labels

For a set $`D`$ with the discrete topology, $`C=D^{\mathbb N}`$ has the product topology.

**Lemma 2.** *Let $`P`$ be a nonempty set. There are a discrete space $`D`$ and a set $`B\subset C=D^{\mathbb N}`$ with $`\emptyset\ne B\ne C`$ and the following property. Let $`(R_p)_{p\in P}`$ be a family of closed subsets of $`C\times C^{\mathbb N}`$ such that no $`R_p`$ contains a pair $`(b,t)`$ with $`b\in B`$. Then there is $`c\in C\setminus B`$ such that no $`R_p`$ contains a pair $`(c,t)`$.*

*Proof.* Let $`\lambda_0=|P|+\aleph_0`$, $`\lambda_{i+1}=2^{\lambda_i}`$ and $`\kappa=\sup_i\lambda_i`$. A subset of $`\kappa`$ is determined by its intersections with the $`\lambda_i`$, so $`2^\kappa\le\prod_i2^{\lambda_i}=\prod_i\lambda_{i+1}\le\kappa^{\aleph_0}\le2^\kappa`$. Let $`|D|=\kappa`$. Then $`|C|=\kappa^{\aleph_0}=2^\kappa`$. The space $`C\times C^{\mathbb N}`$ has weight $`\kappa`$, so it has at most $`2^\kappa`$ closed subsets. The number of families $`R=(R_p)_{p\in P}`$ of closed subsets is at most $`(2^\kappa)^{|P|}=2^\kappa=|C|`$. So there is an injective map $`R\mapsto c_R`$ from the set of all these families to $`C`$. For a family $`R`$ let $`H_R`$ be the set of all $`c\in C`$ such that some $`R_p`$ contains a pair $`(c,t)`$. Put

```math
B=\{c_R:c_R\in H_R\}.
```

Suppose $`H_R\cap B=\emptyset`$. If $`c_R\in H_R`$, then $`c_R\in B`$, a contradiction. So $`c_R\notin H_R`$. If $`c_R\in B`$, then $`c_R=c_{R'}`$ for some $`R'`$ with $`c_{R'}\in H_{R'}`$. By injectivity $`R'=R`$ and $`c_R\in H_R`$, a contradiction. So $`c=c_R`$ has the required property. The family with all $`R_p=C\times C^{\mathbb N}`$ shows that $`B\ne\emptyset`$, and the family with all $`R_p=\emptyset`$ shows that $`B\ne C`$. ∎

## 3. The space

For a set $`C`$ let $`H(C)`$ be the hedgehog with spines indexed by $`C`$. Its points are $`t\cdot c`$ with $`t\in[0,1]`$ and $`c\in C`$, where all points $`0\cdot c`$ are identified to one point $`0`$. The distance of $`t\cdot c`$ and $`t'\cdot c'`$ is $`|t-t'|`$ if $`c=c'`$ and $`t+t'`$ if $`c\ne c'`$. This is a complete metric space. For $`c\in C`$ the set $`\{t\cdot c:t>0\}`$ is open.

Take the sets $`U^k_i`$ of Lemma 1. Let $`d^k_i:I^n\to[0,1]`$ be a continuous function that is positive exactly on $`U^k_i`$.

For $`k=1,\dots,m`$ choose recursively $`D_k`$, $`C_k=D_k^{\mathbb N}`$ and $`B_k\subset C_k`$ by Lemma 2 for the index set

```math
P_k=I^n\times C_1^{\mathbb N}\times\dots\times C_{k-1}^{\mathbb N}\times\mathbb N .
```

The space

```math
E=I^n\times\prod_{k=1}^m\bigl(C_k^{\mathbb N}\times H(C_k)^{\mathbb N}\bigr)
```

is completely metrizable. For $`x\in I^n`$ and $`a=(a^1,\dots,a^m)`$ with $`a^k=(a^k_i)_{i\in\mathbb N}\in C_k^{\mathbb N}`$ let

```math
s(x,a)=\bigl(x,\;(a^k,\,(d^k_i(x)\cdot a^k_i)_{i\in\mathbb N})_{1\le k\le m}\bigr)\in E .
```

For fixed $`a`$ the map $`x\mapsto s(x,a)`$ is continuous, and the projection $`E\to I^n`$ inverts it. So $`s(I^n,a)`$ is a copy of $`I^n`$.

Call a pair $`(x,a^k)\in I^n\times C_k^{\mathbb N}`$ *admissible* if for every $`i\in\mathbb N`$

- $`x\in U^k_i`$ implies $`a^k_i\notin B_k`$, and
- $`x\in\partial U^k_i`$ implies $`a^k_i\in B_k`$.

Let $`Y`$ be the subspace of all points $`s(x,a)`$ of $`E`$ such that $`(x,a^k)`$ is admissible for every $`k\le m`$. Since $`U^k_i\cap\partial U^k_i=\emptyset`$ and $`\emptyset\ne B_k\ne C_k`$, there are such points for every $`x`$. Let $`p:Y\to I^n`$ be the projection. We show that $`Y_n=Y`$ has the properties in Theorem 1.

## 4. The space has a base of clopen sets

For $`c\in C_k\setminus B_k`$ let $`T^k_i(c)`$ be the set of all $`s(x,a)\in Y`$ with $`x\in U^k_i`$ and $`a^k_i=c`$.

**Lemma 3.** *Let $`c\in C_k\setminus B_k`$, and let $`W\subset U^k_i`$ be open and closed in $`U^k_i`$. Then $`T^k_i(c)\cap p^{-1}(W)`$ is clopen in $`Y`$.*

*Proof.* A point $`s(x,a)\in Y`$ lies in $`T^k_i(c)`$ if and only if its coordinate $`d^k_i(x)\cdot a^k_i`$ lies in the open set $`\{t\cdot c:t>0\}`$. So $`T^k_i(c)`$ is open, and $`p^{-1}(W)`$ is open because $`W`$ is open in $`I^n`$.

Let $`s(x,a)\in Y`$ be the limit of a sequence of points $`s(x_j,a_j)`$ of $`T^k_i(c)\cap p^{-1}(W)`$. All these points have the label $`c`$ in the coordinate with index $`k,i`$, so $`a^k_i=c\notin B_k`$. Also $`x\in\overline{U^k_i}`$. Since $`(x,a^k)`$ is admissible, $`x\notin\partial U^k_i`$. So $`x\in U^k_i`$ and $`s(x,a)\in T^k_i(c)`$. Since $`W`$ is closed in $`U^k_i`$, we have $`x\in W`$. ∎

**Lemma 4.** *Let $`z=s(x,a)\in Y`$ and let $`V`$ be an open neighbourhood of $`x`$ in $`I^n`$. There is a clopen set $`Q\subset Y`$ with $`z\in Q\subset p^{-1}(V)`$.*

*Proof.* Let $`y\in I^n\setminus V`$. Choose $`k,i,W`$ for $`x,y`$ by Lemma 1(2). Since $`x\in U^k_i`$, the label $`a^k_i`$ is not in $`B_k`$. By Lemma 3 the set $`Q_y=T^k_i(a^k_i)\cap p^{-1}(W)`$ is clopen. It contains $`z`$, and $`p(Q_y)\subset W`$ is disjoint from the open neighbourhood $`I^n\setminus\overline W`$ of $`y`$. Finitely many of these neighbourhoods cover the compact set $`I^n\setminus V`$. The intersection of the corresponding sets $`Q_y`$ is the required set. If $`V=I^n`$, take $`Q=Y`$. ∎

**Lemma 5.** *$`\mathop{\mathrm{ind}}Y=0`$.*

*Proof.* Let $`z=s(x,a)\in Y`$. It is enough to find, for each coordinate of $`E`$ and each open set $`O`$ of the factor that contains the coordinate of $`z`$, a clopen set $`Q\ni z`$ in $`Y`$ whose points all have this coordinate in $`O`$. For the coordinate in $`I^n`$ this is Lemma 4. The factors $`C_k^{\mathbb N}`$ have a base of clopen sets. It remains to consider the coordinate $`d^k_i(x)\cdot a^k_i`$ in $`H(C_k)`$.

- If $`x\notin U^k_i`$, then this coordinate is $`0`$, and $`O`$ contains all $`t\cdot c`$ with $`t<\varepsilon`$ for some $`\varepsilon>0`$. Take $`Q`$ from Lemma 4 for $`V=\{y:d^k_i(y)<\varepsilon\}`$.
- If $`x\in U^k_i`$, then $`a^k_i\notin B_k`$, and $`O`$ contains all $`t\cdot a^k_i`$ with $`|t-d^k_i(x)|<\varepsilon`$ for some $`\varepsilon>0`$. Take $`Q`$ from Lemma 4 for $`V=\{y:|d^k_i(y)-d^k_i(x)|<\varepsilon\}`$ and intersect it with the clopen set $`T^k_i(a^k_i)`$. ∎

## 5. Every G-delta set around the space contains a cube

**Lemma 6.** *Let $`G\supset Y`$ be a $`G_\delta`$ subset of $`E`$. There is $`a=(a^1,\dots,a^m)`$ with $`s(x,a)\in G`$ for all $`x\in I^n`$.*

*Proof.* Let $`E\setminus G=\bigcup_{j\in\mathbb N}F_j`$ with closed sets $`F_j`$. We choose $`a^m,a^{m-1},\dots,a^1`$ in this order, such that all $`a^k_i\notin B_k`$ and the following statement holds for $`k=m,m-1,\dots,0`$.

> $`(A_k)`$ If $`x\in I^n`$ and $`b^1,\dots,b^k`$ are such that $`(x,b^l)`$ is admissible for all $`l\le k`$, then $`s(x,b^1,\dots,b^k,a^{k+1},\dots,a^m)\in G`$.

Statement $`(A_m)`$ holds because $`Y\subset G`$. Statement $`(A_0)`$ is the claim of the lemma. Let $`k\ge1`$, and suppose that $`a^{k+1},\dots,a^m`$ are chosen and $`(A_k)`$ holds. We choose $`a^k_0,a^k_1,\dots`$ one after the other in $`C_k\setminus B_k`$ such that for every $`i`$ the following holds.

> $`(A_{k,i})`$ If $`x\in\partial U^k_i`$, if $`(x,b^l)`$ is admissible for all $`l<k`$, and if $`t\in C_k^{\mathbb N}`$ is arbitrary, then $`s\bigl(x,b^1,\dots,b^{k-1},(a^k_0,\dots,a^k_i,t_0,t_1,\dots),a^{k+1},\dots,a^m\bigr)\in G`$.

Suppose that $`a^k_0,\dots,a^k_{i-1}\in C_k\setminus B_k`$ are chosen. For $`(c,t)\in C_k\times C_k^{\mathbb N}`$ write $`e(c,t)=(a^k_0,\dots,a^k_{i-1},c,t_0,t_1,\dots)`$. For an index $`q=(x,b^1,\dots,b^{k-1},j)\in P_k`$ such that $`x\in\partial U^k_i`$ and $`(x,b^l)`$ is admissible for all $`l<k`$, let

```math
R_q=\{(c,t)\in C_k\times C_k^{\mathbb N}:s(x,b^1,\dots,b^{k-1},e(c,t),a^{k+1},\dots,a^m)\in F_j\}.
```

For all other $`q\in P_k`$ let $`R_q=\emptyset`$.

*The set $`R_q`$ is closed.* Let $`x\in\partial U^k_i`$. Then $`x\notin U^k_i`$, because $`U^k_i`$ is open. For $`i'>i`$ Lemma 1(1) gives $`x\notin\overline{U^k_{i'}}`$. So $`d^k_{i'}(x)=0`$ for all $`i'\ge i`$, and the hedgehog coordinates with index $`k,i'`$, $`i'\ge i`$, are $`0`$ for all $`(c,t)`$. All other hedgehog coordinates do not depend on $`(c,t)`$. So $`(c,t)`$ enters the point $`s(x,\dots)`$ only through the coordinate $`e(c,t)\in C_k^{\mathbb N}`$, which is a continuous function of $`(c,t)`$. Since $`F_j`$ is closed, $`R_q`$ is closed.

*No $`R_q`$ contains a pair $`(c,t)`$ with $`c\in B_k`$.* Suppose $`(c,t)\in R_q`$ and $`c\in B_k`$. We show that $`(x,e(c,t))`$ is admissible.

- For $`i'<i`$ the label with index $`i'`$ is $`a^k_{i'}\notin B_k`$. By Lemma 1(1) we have $`\overline{U^k_i}\cap\partial U^k_{i'}=\emptyset`$, and $`x\in\partial U^k_i\subset\overline{U^k_i}`$, so $`x\notin\partial U^k_{i'}`$.
- For the index $`i`$ we have $`x\in\partial U^k_i`$, $`x\notin U^k_i`$ and $`c\in B_k`$.
- For $`i'>i`$ we have $`x\notin\overline{U^k_{i'}}`$, so there is no condition.

By $`(A_k)`$ the point $`s(x,b^1,\dots,b^{k-1},e(c,t),a^{k+1},\dots,a^m)`$ lies in $`G`$. This contradicts the definition of $`R_q`$.

By Lemma 2 there is $`a^k_i\in C_k\setminus B_k`$ such that no $`R_q`$ contains a pair $`(a^k_i,t)`$. This is $`(A_{k,i})`$, because $`q`$ runs through all $`j\in\mathbb N`$.

After all steps let $`a^k=(a^k_i)_{i\in\mathbb N}`$. We prove $`(A_{k-1})`$. Let $`(x,b^l)`$ be admissible for all $`l<k`$. If $`x\in\partial U^k_i`$ for some $`i`$, use $`(A_{k,i})`$ with $`t=(a^k_{i+1},a^k_{i+2},\dots)`$. If $`x`$ is in no $`\partial U^k_i`$, then $`(x,a^k)`$ is admissible because all $`a^k_i\notin B_k`$, and $`(A_k)`$ with $`b^k=a^k`$ gives the claim. ∎

*Proof of the first part of Theorem 1.* Let $`Z`$ be a completely metrizable space that contains $`Y`$. By the theorem of Lavrentieff [En1, Theorem 4.3.21] the identity map of $`Y`$ extends to a homeomorphism between a $`G_\delta`$ set $`G\subset E`$ and a $`G_\delta`$ set $`G'\subset Z`$, both containing $`Y`$. By Lemma 6 the set $`G`$ contains a copy $`s(I^n,a)`$ of $`I^n`$. So $`Z`$ contains a copy of $`I^n`$. ∎

## 6. The covering dimension

*Lower bound.* By a theorem of Katětov and Morita every metrizable space has a completion of the same covering dimension [En2, Section 4.1]. A completion $`Z`$ of $`Y`$ contains a copy of $`I^n`$, which is closed in $`Z`$. So $`\dim Y=\dim Z\ge n`$ for a suitable $`Z`$.

*Upper bound.* The cube $`I^n`$ is the union of $`n+1`$ subspaces of dimension 0. A metrizable space that is the union of $`n+1`$ subspaces of covering dimension at most 0 has covering dimension at most $`n`$ [En2, Section 4.1]. So it is enough to show that $`\dim p^{-1}(S)\le0`$ for every zero-dimensional $`S\subset I^n`$. We embed $`p^{-1}(S)`$ in a countable product of discrete spaces.

The set $`U^k_i\cap S`$ is open in $`S`$, so it is the union of countably many disjoint sets $`S^k_{i,r}`$, $`r\in\mathbb N`$, that are clopen in $`S`$. For $`c\in C_k\setminus B_k`$ the set of all $`s(x,a)\in p^{-1}(S)`$ with $`x\in S^k_{i,r}`$ and $`a^k_i=c`$ is open. For fixed $`k,i,r`$ these sets form a partition of the clopen subset $`p^{-1}(S^k_{i,r})`$ of $`p^{-1}(S)`$. So the function $`f^k_{i,r}`$ on $`p^{-1}(S)`$ with $`f^k_{i,r}(s(x,a))=a^k_i`$ if $`x\in S^k_{i,r}`$, and with a constant value $`*\notin C_k`$ otherwise, is continuous for the discrete topology on $`C_k\cup\{*\}`$.

Consider the map that sends $`s(x,a)\in p^{-1}(S)`$ to $`x\in S`$, all labels $`a^k_i\in C_k=D_k^{\mathbb N}`$ and all values $`f^k_{i,r}(s(x,a))`$. The space $`S`$ embeds in $`\{0,1\}^{\mathbb N}`$, so the target is contained in a countable product of discrete spaces. The map is continuous and injective. Its inverse is continuous. To see this, suppose that the images of $`z_j=s(x_j,a_j)`$ converge to the image of $`z=s(x,a)`$. Then $`x_j\to x`$ and all labels converge. If $`x\notin U^k_i`$, then $`d^k_i(x_j)\to0`$, and the hedgehog coordinates with index $`k,i`$ converge to $`0`$. If $`x\in U^k_i`$, then $`x\in S^k_{i,r}`$ for some $`r`$, and $`f^k_{i,r}(z_j)=a^k_i`$ for large $`j`$. So for large $`j`$ the hedgehog coordinate of $`z_j`$ is $`d^k_i(x_j)\cdot a^k_i`$, which converges to $`d^k_i(x)\cdot a^k_i`$. So $`z_j\to z`$. A subspace of a countable product of discrete spaces has covering dimension at most 0. ∎

## 7. Relation to earlier work

1. Mrówka [M1, M2] constructed a metrizable space $`\nu\mu_0`$ with ind = 0 such that every completion contains an interval, under the hypothesis $`S(\aleph_0)`$. This hypothesis needs a large cardinal, and under CH the space $`\nu\mu_0`$ has a completion with ind = 0. Kulesza [K1, K2] extended this to powers of $`\nu\mu_0`$ and to all complete separable metric spaces in place of $`I`$, also under such hypotheses.
2. The construction above is a variant of the lifting construction of L. Wiman and Codex [W], which was published in December 2026 and answers Question 1 of Kulesza in [KLM]. They proved in ZFC that every *open* neighbourhood of the space contains a section over the cube, and derived $`\dim=n`$. The arrangement of the cuts in Lemma 1, the label sets in Lemma 2, the choice of labels one after the other and the upper bound in Section 6 are taken from there with small changes. The new step is Lemma 6 for $`G_\delta`$ sets. The countably many closed sets $`F_j`$ are included in the index set of Lemma 2, so one label avoids all of them for all points of the cube at the same time.
3. The number of sequences of cuts is finite, and the label sets $`C_1,\dots,C_m`$ grow. The proof of Lemma 6 chooses the labels from the last sequence to the first. So the proof does not extend directly to the Hilbert cube, which needs infinitely many sequences.

## Sources

- [En1] R. Engelking, *General Topology*, revised edition, Heldermann, 1989.
- [En2] R. Engelking, *Theory of Dimensions Finite and Infinite*, Heldermann, 1995.
- [K1] J. Kulesza, *New properties of Mrówka’s space νμ₀*, Proceedings of the American Mathematical Society 133 (2005), 899–904.
- [K2] J. Kulesza, [*On metrizable spaces in dimension theory*](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1188-6.pdf), RIMS Kôkyûroku 1188 (2001), 62–68.
- [KLM] J. Kulesza, R. Levy and M. Matveev, [*Some problems from George Mason University*](https://doi.org/10.1016/B978-044452208-5/50067-3), in: Open Problems in Topology II, Elsevier, 2007, 727–730. Kulesza’s problems, Questions 1 and 2.
- [M1] S. Mrówka, [*Small inductive dimension of completions of metric spaces*](https://doi.org/10.1090/S0002-9939-97-04132-4), Proceedings of the American Mathematical Society 125 (1997), 1545–1554.
- [M2] S. Mrówka, [*Small inductive dimension of completions of metric spaces. II*](https://doi.org/10.1090/S0002-9939-99-05162-X), Proceedings of the American Mathematical Society 128 (2000), 1247–1256.
- [W] L. Wiman and Codex, [*Metrizable spaces with a clopen basis and prescribed covering dimension*](https://github.com/DRMacIver/topology-by-example/blob/main/notes/open-problems-survey/metric-dimension-gaps.md), Topology by Example, December 2026.
