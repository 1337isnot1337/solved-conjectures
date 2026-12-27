# Simultaneous 2-sums on a host of rank at most three

OpenAI Codex and Cinna Davis

For a finite matroid $N$ of rank $s$ put

```math
 H_N(z)=\sum_{I\ \mathrm{independent}}z^{|I|}(1-z)^{s-|I|}.
```

A **pointed realization** at a nonloop, noncoloop $p$ is a finite divisor-closed monomial family with polynomial $H_N$, all maximal monomials of the same degree, and a designated variable whose exponent-zero slice has polynomial $`H_{N\setminus p}`$. We call $p$ a port. The slice need not be pure.

**Theorem.** Let $K$ be any finite loopless, coloopless matroid of rank at most three. For each element $e$ choose a finite matroid $N_e$ with a pointed realization at $p_e$. Use disjoint pieces. Replace every $e$ by the 2-sum with $N_e$ along $e,p_e$, removing the identified element. The resulting matroid $M$ satisfies [Stanley's pure O-sequence conjecture](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9).

An unchanged element uses the two-element circuit as its piece. The result admits a pointed realization at any one prescribed unchanged element. In particular, any tree of 2-sums of loopless, coloopless matroids of rank at most three admits a pure realization.

The [earlier gluing argument](https://github.com/1337isnot1337/solved-conjectures/blob/4e138c5828c186aa26de570868a3d8dbf06bfd23/research/stanley-pure-o-sequence/README.md) uses compatible marks on an independent, coindependent set. [Wu and Peng's simultaneous substitution theorem](https://github.com/zxcipo753/stanley-conjecture-graphic-matroids-binary-fibres/blob/10de2a8e7e0608f61a8731d6ca28cca40151b064/main.tex) uses ordinary cycle systems. Here the host may be nonbinary and every element is available at once. We use their idea of indexing the construction by heights in the pointed pieces. The new step is to make the [rank-three boxes](https://github.com/1337isnot1337/solved-conjectures/blob/7f654fad3b921dba1a30093f65e6bb4cd38d8c27/research/stanley-pure-o-sequence/weighted-rank-three.md) increase under every coordinatewise increase of the basis lengths, including changes through zero.

## 1. Heights

Write the pointed ideal of $N_e$ as

```math
  \{u y_e^j : u\in U_e,\ 0\le j\le n_e(u)\}
```

with $y_e$ the designated variable and $U_e$ the zero slice. The height $n_e(u)$ can only decrease as $u$ increases in divisibility order. With $`[n]=1+z+\cdots+z^{n-1}`$ and $`[0]=0`$, we have

```math
\begin{aligned}
 B_e&=H_{N_e/p_e}=\sum_{u\in U_e} z^{\deg u}[n_e(u)],
\\ C_e&=H_{N_e\setminus p_e}-(1-z)B_e
       =\sum_{u\in U_e} z^{\deg u+n_e(u)} .
\end{aligned}
```

The first identity follows from deletion-contraction by removing one copy of $y_e$ from the positive slice. The second follows by subtracting.

A set in $M$ is independent exactly when it is independent on every piece off the port and the set $I$ of indices whose selected elements span their port is independent in $K$. Indeed, in a single 2-sum two independent shores fail independence together exactly when both span the port. Iterating the mixed circuit rule, each host circuit gives circuits by replacing its members with circuits through the respective ports, omitting the ports. Circuits of pieces avoiding the ports remain unchanged. The remaining host elements stay ordinary at each step since circuits through them can be extended across each previously used port. The 2-sum rank formula gives rank $`\mathop{\mathrm{rk}}K+\sum_e(\mathop{\mathrm{rk}}N_e-1)`$.

Independent sets not spanning the port contribute $B_e$ with the contraction rank. Those spanning it contribute $C_e$ with the deletion rank. Thus

```math
 H_M(z)=\sum_{I\ \mathrm{independent\ in}\ K}
 (1-z)^{\mathop{\mathrm{rk}}K-|I|}
 \prod_{e\notin I}B_e\prod_{e\in I}C_e .
```

For each tuple $`u=(u_e)_e`$ in the product of the $U_e$, put $`n_e=n_e(u_e)`$. Its contribution is $`z^{\sum_e\deg u_e}G(n)`$, where

```math
 G(n)=\sum_{I\ \mathrm{independent\ in}\ K}
 (1-z)^{\mathop{\mathrm{rk}}K-|I|}
 \prod_{e\notin I}[n_e]\prod_{e\in I}z^{n_e}.
```

We construct a possibly empty order ideal for $G(n)$ for each nonnegative integer vector $n$. The same variables are used for every tuple.

## 2. The local problem

Choose a basis $B$ avoiding the prescribed unchanged element if there is one. This is possible since $K$ has no coloops. Pad the basis to three elements by adjoining coloops of length zero to the host. This leaves $G$ unchanged since each new coloop is forced into $I$ and contributes one. Number $`B=\{1,2,3\}`$ in a fixed order independent of the lengths. Put $`R=E(K)\setminus B`$, $`a_i=n_i`$ on the basis, and $`a(A)=\sum_{i\in A}a_i`$. Every positive basis length is on a noncoloop.

For $`J\subseteq R`$ independent define

```math
 P_J=\frac{\displaystyle
  \sum_{T\subseteq B,\ J\cup T\ \mathrm{independent}}
   \prod_{i\in T}z^{a_i}\prod_{i\in B\setminus T}(1-z^{a_i})}
 {(1-z)^{|J|}} .
```

Grouping the terms of $G$ by $`J=I\cap R`$ gives

```math
 G(n)=\sum_J z^{\sum_{e\in J}n_e}
      \left(\prod_{e\in R\setminus J}[n_e]\right)P_J .
 \qquad (1)
```

Use a new variable $x_e$ for each $e$ in $R$. Give the term for $J$ exponent vectors $b$ specified by

```math
 0\le b_e\lt n_e \quad(e\notin J),\qquad
 b_e=n_e+v_e \quad(e\in J),\quad v\in V_J .
```

A box of lengths $`(l_e)_{e\in J}`$ means $`0\le v_e\lt l_e`$ in each coordinate. A zero length gives the empty box. The support $A_e$ consists of basis points exchangeable for $e$. Put $`A(J)=\bigcup_{e\in J} A_e`$. Write $S_i$ for type $`\{i\}`$, $D_i$ for type $`B\setminus\{i\}`$, and $X$ for type $B$. Fix orders within equal types.

Our unions $V_J$ of boxes will have polynomial $P_J$. Every listed box will have sum of lengths $a(A(J))$. Each length must be nondecreasing in the three inputs. We check projections to subsets and extension of deficient corners separately.

Use **rule A** when any $X$ occurs anywhere in $R$ and **rule B** otherwise. The choice is global, including on subsets without an $X$.

## 3. Intervals and rectangles

Take one empty vector for $J$ empty and the interval of length $a(A_e)$ for a singleton. For an independent pair let $L$ be the set of basis points on its line. Put

```math
 t_i=a(D_i),\quad l_i=\min_{j\ne i}a_j,\quad
 h_i=\max_{j\ne i}a_j,\quad t=a(B).
```

Write $`a\le b\le c`$ for the three sorted values, allowing ties. For a repeated type list its coordinates in their fixed order. For two different types use the indicated order.

* For $S_i$ give it side $a_i$ and the other point side $`a(L\setminus\{i\})`$ when $`|L|=2`$, or $t_i$ when $`L=\{i\}`$.
* For $D_i,D_i$ use $`(l_i,h_i)`$.
* For $D_i,X$ with $`L=\{i\}`$ use $`(t_i,a_i)`$. For $X,X$ with $`L=\{i\}`$ use the sorted pair of $a_i,t_i$.
* For $D_i,D_j$ with $`i\lt j`$, or for $D_i,X$ with $L$ empty, use the two rectangles

```math
 (p,t-p),\qquad(t_i,a_i),
 \qquad p=\begin{cases}
 h_i &\text{under rule A},
 \\ a_j &\text{under rule B}.
 \end{cases}
```

* For $X,X$ with $L$ empty use $`(b,a+c)`$ and $`(a+b,c)`$.

A $D_i$ point lies on the line of the two basis points other than $i$, parallel to neither. Distinct such lines meet only at their common basis point up to parallelism. A point of type $X$ lies on no basis line. Thus two different doubletons have $L$ empty, and the list is exhaustive.

All side lengths are nondecreasing. In particular under rule A the expression $t-p$ means $`a_i+l_i`$. Every side fits the corresponding singleton. For mixed doubletons this uses $`l_i\le a_k`$ for $k$ the third label. For two full supports the first rectangle in the empty-line case contains $`(b,c)`$.

In the singleton case there is just the circuit $A_e$ after contraction and all remaining basis points are coloops. In the pair case the contracted basis has rank one with loops $L$. If $L$ has two points the two loop lengths give the indicated rectangle. If $L$ has one point the other two classes form a single circuit, giving the complementary sum. For $L$ empty the two rectangles have lengths $`(p,t-p)`$ and $`(t-q,q)`$ for two different basis labels of lengths $p,q$. Their intersection has lengths $p,q$. With $`y_i=z^{a_i}`$, the numerator of the union over denominator $`(1-z)^2`$ is

```math
 1-\sum_{i\in B}\prod_{j\ne i}y_j+2y_1y_2y_3 .
```

This follows by adding the two rectangle numerators and subtracting the intersection, and is exactly the numerator of $P_J$ with at most one basis class occupied. The computation remains valid for zero lengths and coincident boxes.

## 4. Triple boxes

For an independent triple, $P_J=[a_1][a_2][a_3]$. Use one box distributing the three lengths once each. We specify each distribution and check that all pair projections fit.

### With points parallel to the basis

Assign each $S_i$ side $a_i$. If at least two such points occur, the remaining label belongs to the remaining point's support by independence. Give it that side. Every pair with two basis labels on its line then receives exactly those two lengths.

Suppose only $S_i$ occurs among the singleton types. For the other two elements use the following rules.

* If both have type $D_i$, or both have type $X$, use the sorted remaining values $l_i,h_i$. A line through two $X$ points cannot contain $i$ by independence. If it contains $j$, the sorted pair of $a_j,t_j$ dominates the assigned pair since $t_j$ includes the other remaining length. For an empty line intersection use $`l_i\le b`$ and $`h_i\le c`$.
* If they are $D_i,X$, give them $h_i,l_i$. The line misses $i$, so the first rectangle fits.
* If they are $D_j,X$ for $`j\ne i`$, let $k$ be the third label. Give them $a_k,a_j$. Use the rectangle $`(t_j,a_j)`$, present whether the line meets $B$ or not.
* If they are $D_j,D_k$ for distinct $j,k$ both different from $i$, give them $a_k,a_j$. These are the exclusive labels of the doubletons and fit the first rectangle of their pair under either rule.
* If they are $D_i,D_j$ with $`j\ne i`$, the usual choice is $a_j,a_k$ where $k$ is the third label. Use this choice under rule B, or under rule A when $`j\lt i`$. Under rule B use the rectangle $`(a_j,t_j)`$ in the order $D_i,D_j$. Under rule A with $`j\lt i`$ the first side in order $D_j,D_i$ is at least $a_k$ and the second at least $a_j$. Under rule A with $`i\lt j`$, instead give $D_i,D_j$ the sides $h_i,l_i$. The first rectangle fits and $`l_i\le a_k`$ as required on the line through $S_i,D_j$.

Two points of the same type $D_j$ with $`j\ne i`$ would be dependent with $S_i$. The pairs involving $S_i$ satisfy its rectangle rule in all listed cases.

### Triples of doubletons

If two points have type $D_i$ and the third has type $D_j$, give the repeated pair $l_i,h_i$ and the third $a_i$ under rule B or when $`i\lt j`$. Both mixed pairs fit in $`(t_i,a_i)`$ in the order $D_i,D_j$.

Under rule B with three distinct types $D_i,D_j,D_k$, give them $a_j,a_k,a_i$, cyclically in increasing index order. Each pair uses the rectangle giving one of its members its exclusive label.

Under rule A with three distinct types, or with the later type repeated, list the points $D_i,D_j,D_k$ in increasing index order with $`i\lt j\le k`$. Put

```math
 P=\min(a_i,l_i),\qquad Q=\max(a_i,l_i).
```

Give $D_i$ side $h_i$. Give the last two sides $Q,P$ in the distinct case and $P,Q$ in the repeated case. The first rectangle with $D_i$ accommodates either side. In the distinct case $`Q\le h_j`$ and $`P\le a_j`$, so the remaining pair fits. In the repeated case $`P\le l_j`$ and $`Q\le h_j`$.

### Triples containing full supports, without singletons

Use rule A throughout. For two $D_i$ points and one $X$, give them $l_i,h_i,a_i$. Each mixed pair fits in $`(t_i,a_i)`$. For $D_i,D_j,X$ with $`i\lt j`$, give them $h_i,Q,P$ with $P,Q$ as above. The doubleton pair fits its first rectangle. Each doubleton can use $`(t_s,a_s)`$ with $X$, since $P$ is the least basis length and $`Q\le h_j`$.

For $D_i$ and two full supports $f,g$ in order, give the first point $h_i$. Usually give $f,g$ the sorted values $P,Q$. If the line through $D_i,g$ contains $i$, give $f,g$ the values $l_i,a_i$ instead. At most one line from $D_i$ to a full support contains $i$, by independence. On that line the full support side is at most $a_i$. On other lines from $D_i$ the first rectangle accommodates either $a_i$ or $l_i$ and hence also $P,Q$.

The pair $f,g$ fits when its line misses the basis, since its first side is at most $b$ and its second at most $c$. If the line contains $i$, the exceptional choice cannot occur and the sorted pair fits in the sorted values of $a_i,t_i$. If it contains $`j\ne i`$, let $k$ be the third label. The first side is at most $`l_i\le a_j,a_k`$, and the second at most $`\max(a_i,l_i)\le t_j`$. These fit the sorted pair on the line.

Finally let three full supports be in order $e,f,g$. Give $g$ side $c$. If the line through $f,g$ contains a basis point of length $a$, give $e,f$ sides $b,a$. Otherwise give them $a,b$. Each basis point belongs to at most one pair line, by independence and the absence of parallels to the basis. Hence if $`a\lt b`$ the lower point of any pair through the shortest label gets $a$. If $a=b$ both lower sides are $a$. A pair through any other label has lower side at most $b$ and upper side at most $c$, so it fits the corresponding sorted rectangle. Indeed for the middle length the complementary sum is at least $c$, and for the largest it is at least $b$. A pair missing the basis uses $`(b,a+c)`$.

Every length is a nondecreasing function of the three inputs. In particular, with a basis point $j$ on the line through $f,g$ in the last rule, the sides for $e,f$ are $l_j$ and $`\min(a_j,h_j)`$.

## 5. Extension to full degree

For each $J$ every box has sum of side lengths $a(A(J))$. For a triple this uses $A(J)=B$, since the three points cannot all lie on a basis line. In (1) the degree at a nonempty box corner with all inactive powers maximal is therefore

```math
 \sum_{e\in R}(n_e-1)+a(A(J))
 =\sum_{e\in E(K)} n_e-|R|-a(B\setminus A(J)).
```

Suppose a positive basis length is missing. We show how to add an outside element and increase the degree without decreasing any powers. The new element is currently inactive, so its threshold is positive.

* Under rule A, add any point of type $X$. From the empty term this gives a positive interval. From a singleton the rectangle with its full old length and complementary sum is available. For a deficient pair its line contains two basis labels. It consists of two singleton types, two equal doubletons or a singleton type on the doubleton's basis line. In each case adding $X$ preserves exactly the old rectangle and assigns the missing length to $X$.
* Under rule B, choose an outside element with a missing positive label in its support. Such an element exists since that basis point is not a coloop. It cannot lie in the closure of $J$, since all old points lie in the closure of the other two basis labels. For the empty term or a singleton type $S_i$ the claim follows from the interval and pair rules. For a singleton of type $D_i$, the new point is $S_i$ or another doubleton. In either case a rectangle preserves $t_i$ and adds $a_i$. For a deficient pair the same three possibilities as under rule A apply. With two singleton types the third point gets the remaining length. With two equal doubletons the sorted sides stay fixed. With $S_j,D_i$ on the doubleton line, the $D_i$ point keeps the label outside $`\{i,j\}`$ by the rule B assignment. Thus in all cases the triple preserves the old two lengths and adds the missing one.

This proves the asserted extension. Projections give divisor closure at each threshold. Increasing a threshold outside the basis can only remove that index from $J$ or decrease its residual exponent, so projections also give nesting under these increases. Nesting in basis lengths was checked side by side above. Thus we have a family of ideals increasing with all of $n$. Whenever the family for a particular $n$ is nonempty all its maximal monomials have degree $`\sum_e n_e-|R|`$.

Return to the pieces and multiply each monomial in this ideal by $`\prod_e u_e`$. These products recover the tuple from disjoint alphabets, hence count (1) with the required shifts. Dividing in a piece can only increase its height. Nesting proves divisor closure of the union. If the original pointed ideal for piece $e$ is pure in degree $d_e$, then $`u_e y_e^{n_e}`$ can be extended to that degree without increasing the exponent of $y_e$. Indeed a higher exponent would already be possible at $u_e$ by division. Consequently we can extend each $u_e$ at the same height to degree $d_e-n_e$. Together with the extension above this proves purity in degree $`\sum_e d_e-|R|`$. The union is nonempty since its polynomial is $H_M$, with constant coefficient one.

For the prescribed unchanged element $f$ outside the basis, the two-element circuit uses the ideal $`\{1,y_f\}`$, so $n_f=1$. Setting $x_f$ to exponent zero in (1) simply removes all terms using $f$ and contributes one elsewhere. The remaining terms count the deletion since the chosen basis survives. The unchanged element is ordinary since the host circuits lift. This proves the pointed version. For a tree, start with the leaves, keeping the port to the parent unchanged at each stage. The root gives the asserted pure realization.
