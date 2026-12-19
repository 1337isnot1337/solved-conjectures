# A row criterion for the rectangular geometric mean

The [general growth bound](PROOF.md) uses the density of $`A`$ on unions of anchored rectangles. Here only its density on single rectangles enters. The additional hypothesis is on $`B`$. In particular, the conjectured bound holds on a two-row grid whenever $`kB`$ covers the grid, for **every** starting set $`A`$. The proof puts part of the sum into one distinguished increment and makes the other increments horizontal. It then bounds the density on a rectangle and the density on its last row together.

These are partial results on [Bulinski, Questions 7.1 through 7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=28). The method also works on growing rectangles, with thin horizontal strips in place of rows. We do not resolve the unrestricted questions.

## 1. Finite statement

Write $`[n]=\{0,\ldots,n-1\}`$ and $`Q(n,m)=[n]\times[m]`$. All summands have nonnegative coordinates. Write $`0X=\{(0,0)\}`$, and take integers $`0\lt r\lt k`$. Put

```math
 q=\frac rk,\qquad l=\min(r,k-r).
```

Fix a finite box $`Q(N,M)`$ and subsets $`A,B`$ of the box with $`(0,0)\in B`$. Write $`\sigma`$ for the minimum density on nonempty anchored subrectangles and let $`\alpha=\sigma(A)`$ and $`\beta=\sigma(kB)`$. Define

```math
 X=B\cap(\mathbb N\times\{0\}),\qquad
 T=(k-l)X+lB,\qquad
 \gamma=\min_{\substack{1\le u\le N\\0\le v\lt M}}
 \frac{|T\cap([u]\times\{v\})|}{u}.
```

Since $`T\subseteq kB`$, averaging the rows gives $`\gamma\le\beta`$.

**Theorem 1.** We have

```math
 \sigma(A+rB)\ge\alpha^{1-q}\gamma^q.                     \qquad (1)
```

More precisely, for every nonempty anchored subrectangle $`Q=Q(n,m)`$, with last row $`R=[n]\times\{m-1\}`$,

```math
 \left(\frac{|(A+rX)\cap Q|}{nm}\right)^{1-q}
 \left(\frac{|(A+(r-l)X+lB)\cap R|}{n}\right)^q
 \ge\alpha^{1-q}\gamma^q.                               \qquad (2)
```

Thus the proposed geometric mean follows if $`\gamma=\beta`$ in either choice of coordinate order. If $`M\le l+1`$, then $`T`$ and $`kB`$ agree in the box. Indeed, a sum in the box has at most $`M-1`$ summands of positive second coordinate. In particular, if $`kB`$ covers the box and $`\min(N,M)\le l+1`$, then

```math
 \sigma(A+rB)\ge\sigma(A)^{1-r/k}.
```

This includes the basis case of Question 7.3, where the paper's parameter $`M=1`$ means two rows in our side-length notation. For instance the diagonal of a two-by-two box has rectangular minimum $`1/2`$ and tableau minimum $`1/3`$. Take $`B`$ to consist of the origin and the two unit vectors, and $`k=2`$. The theorem uses $`1/2`$ even with this gap.

The hypothesis on $`T`$ is substantive. If $`A=B=[N]\times\{0\}`$ and $`M=2`$, then $`\beta=1/2`$ but $`\gamma=0`$. The last-row factor in (2) vanishes on the full box. Thus replacing $`\gamma`$ by $`\beta`$ in the stronger product assertion would be false. The example satisfies the original conjecture.

## 2. An entropy estimate with specified endpoints

We give the argument to explain how the restrictions at both ends of the sum are retained. The recombination at an intermediate sum is the maximum-entropy method of [Nair, Namayandeh and Zhu, Theorem 2.1, pp. 2–3](https://arxiv.org/pdf/2610.11614v1#page=2). For the classical different-summand cardinality inequality see [Gyarmati, Matolcsi and Ruzsa, Theorem 1.3](https://arxiv.org/pdf/0810.1488v1#page=2).

Suppose prescribed probability laws of $`U`$ and $`V`$ in a finite part of an abelian group can be coupled with

```math
 V=U+D_1+\cdots+D_b,\qquad D_i\in F_i
```

for given finite sets $`F_i`$. Among all such laws of the tuple $`(U,D_1,\ldots,D_b)`$ take one maximizing its Shannon entropy $`H_*`$, using natural logarithms. The feasible set is nonempty and compact. Write $`Z_I=U+\sum_{i\in I}D_i`$ for each subset of indices $`I`$. If nonnegative weights $`w_I`$ sum to one and each index has inclusion weight $`q`$, then for this law

```math
 \sum_I w_I H(Z_I)\ \ge\ (1-q)H(U)+qH(V).                \qquad (3)
```

To see this, the pair $`(U,D_I)`$ and the pair $`(V,D_{I^c})`$ each determine $`Z_I`$. Conditional on $`Z_I`$, couple these pairs independently with their existing conditional laws. This keeps all increment restrictions and both endpoint laws, since the two pairs agree on the intermediate value. The entropy of the new full tuple is $`H(U,D_I)+H(V,D_{I^c})-H(Z_I)`$. It cannot exceed $`H_*`$. Hence

```math
 H(Z_I)\ge H(U)+H(D_I\mid U)+H(V)+H(D_{I^c}\mid V)-H_* .
```

By the entropy chain rule, the weighted average of $`H(D_I\mid U)`$ is at least $`q H(D_1,\ldots,D_b\mid U)`$. In index order, conditioning each included increment on **all** earlier increments can only decrease its conditional entropy. For the complements the weight is $`1-q`$ with conditioning on $`V`$. Substitute and use that $`(V,D_1,\ldots,D_b)`$ and $`(U,D_1,\ldots,D_b)`$ determine one another. This proves (3).

[Arksine’s note](https://github.com/Arksine06/mmt-fractional-cover/blob/10b84ed04376ad76ab0f6cf6bc9723fad1ffc858/note.pdf) applies (3) to the fractional cover inequality in [Madiman, Marcus and Tetali, Conjecture 3.8](https://arxiv.org/pdf/0901.0055v3#page=17). A capacitated matching keeps the starting point uniform on all of $`A`$, so every sumset on the right uses the original set even though the left allows a subset.

Use $`k-l`$ ordinary increments from $`X`$ and one distinguished increment from $`lB`$. Give weight $`1-q`$ to choosing $`r`$ ordinary increments uniformly. Give weight $`q`$ to choosing the distinguished increment and $`r-l`$ ordinary increments uniformly. These choices are possible since $`l\le r\le k-l`$. Each ordinary increment has inclusion weight

```math
 \frac{(1-q)r+q(r-l)}{k-l}=q.
```

Thus if all possible intermediate positions of the first kind belong to $`S`$ and of the second kind to $`P`$, then

```math
 |S|^{1-q}|P|^q\ \ge\ \exp((1-q)H(U)+qH(V)).             \qquad (4)
```

Only the laws at the two ends are prescribed. A coupling used to establish feasibility need not maximize entropy. After recombination every partial sum is still coordinatewise between the endpoints, since every increment is nonnegative.

## 3. Sending mass to the last row

Assume $`\alpha\gamma\gt0`$. Connect $`a\in A\cap Q`$ to $`z\in R`$ when $`z-a\in T`$. Give the starts capacity $`1/(\alpha nm)`$ each and the ends capacity $`1/(\gamma n)`$ each. There is a unit flow across this graph. Indeed, for any nonempty set of starts $`L`$, let $`x`$ be the least first coordinate in $`L`$. The starts outside $`L`$ include $`A\cap Q(x,m)`$ and have total capacity at least $`x/n`$. One start in column $`x`$ has at least $`\gamma(n-x)`$ neighbors in the last row, by the condition on the appropriate row of $`T`$. Their capacity is at least $`1-x/n`$. For empty $`L`$ the starts alone have capacity at least one. This proves every cut bound for max-flow min-cut, with unrestricted capacities on the edges between the two sides.

Sample an edge according to the unit flow, and use its starting and ending laws for $`U,V`$. For each such edge choose a representation of its difference in $`T`$. The maximal point probabilities give

```math
 H(U)\ge\log(\alpha nm),\qquad H(V)\ge\log(\gamma n).
```

A partial sum without the distinguished increment belongs to $`(A+rX)\cap Q`$. One with it belongs to $`(A+(r-l)X+lB)\cap R`$, since only horizontal increments remain. Now (4) gives (2).

Choose $`Q`$ attaining the minimum density of $`A+rB`$. The last row has density at most this minimum, by subtracting the first $`m-1`$ rows, or by equality for $`m=1`$. Both factors before exponentiation in (2) are therefore at most $`\sigma(A+rB)`$. This proves (1).

## 4. Growing rectangles

We now allow arbitrary $`A,B\subseteq\mathbb N^2`$. Let $`d_R`$ be the lower limit over $`Q(n,m)`$ as both sides tend to infinity independently. Write $`\alpha=d_R(A)`$ and $`\beta=d_R(kB)`$. Neither the existence of the density of $`A`$ nor the presence of zero in $`B`$ is needed.

For $`\rho\gt0`$ and a positive integer $`h`$ put

```math
 X_{\rho,h}=\{(x,y)\in B:y\le\rho h\},\qquad
 T_{\rho,h}=(k-l)X_{\rho,h}+lB .
```

Let $`\gamma`$ be the largest number such that, for every fixed $`\rho\gt0`$, $`C\ge1`$ and $`\eta\gt0`$, all sufficiently large $`u,h`$ satisfy

```math
 |T_{\rho,h}\cap([u]\times[a,a+h))|\ \ge\ (\gamma-\eta)uh
 \quad\text{for all integers }0\le a\le Ch.             \qquad (5)
```

Equivalently take the infimum over $`\rho,C`$ of the lower limits of the minimum fractions over the indicated $`a`$. The case $`a=0`$ gives $`\gamma\le\beta`$.

**Theorem 2.** Under these definitions,

```math
 d_R(A+rB)\ge \alpha^{1-q}\gamma^q .
```

In particular the conjectured inequality holds whenever (5) holds with $`\gamma=\beta`$. For example, if $`B`$ contains $`E\times\{0\}`$ and $`\{0\}\times F`$ with $`(k-l)E`$ and $`lF`$ each containing all sufficiently large nonnegative integers, then $`\gamma=\beta=1`$. Indeed, $`T_{\rho,h}`$ contains $`(k-l)E\times lF`$. The omitted strips have vanishing relative area uniformly in $`a`$.

**Proof.** Suppose $`\alpha,\gamma\gt0`$, let $`\delta=d_R(A+rB)`$ and choose $`n,m`$ tending to infinity with density $`\delta+o(1)`$ for $`A+rB`$ on $`Q(n,m)`$. Fix $`0\lt\epsilon\lt1/3`$ and put $`h=\lfloor\epsilon m\rfloor`$, $`d=\lceil k\rho h\rceil`$, with $`0\lt k\rho\lt1`$. Use the starts in $`A\cap Q(n,m-h)`$ and the ends in $`[n]\times[m-h,m)`$. The difference must belong to $`T_{\rho,h}`$. All increment sets may be truncated to $`Q(n,m)`$.

Fix $`0\lt\eta\lt\min(\alpha,\gamma)`$. Use start capacity $`1/((\alpha-\eta)n(m-h))`$ and end capacity $`1/((\gamma-\eta)nh)`$. For large $`n,m`$ the argument of Section 3 gives a flow of mass $`1-o(1)`$. In detail, if the least starting column in a cut is $`x`$, the two contributions are at least $`x/n`$ and $`1-x/n`$ when both $`x`$ and $`n-x`$ exceed a fixed threshold. For the latter bound apply (5) at $`u=n-x`$ and $`a=m-h-y`$, where $`y`$ is the start's second coordinate. Here $`0\le a\le m\le 2h/\epsilon`$ eventually. If one width is below the threshold, discard its contribution at cost $`O(1/n)`$. For the empty cut of starts, the full starting rectangle suffices.

Normalize the flow to a probability, taking at most one unit before normalization. The lower bounds on the two entropies are now

```math
 \log((\alpha-\eta)n(m-h))+o(1),\qquad
 \log((\gamma-\eta)nh)+o(1).
```

Apply (4) with $`X_{\rho,h}`$ as the ordinary increment set. The first intermediate set is contained in $`(A+rB)\cap Q(n,m)`$. In the second, the remaining increments have total height at most $`d`$. Thus the second set lies in the last $`h+d`$ rows of $`A+rB`$ in the box. These contain at most

```math
 (\delta+o(1))nm-(\delta-o(1))n(m-h-d)
 =\delta n(h+d)+o(nm)
```

points, by the definition of the lower limit. Divide (4) by $`(nm)^{1-q}(nh)^q`$ and take the limit for the fixed parameters. We obtain

```math
 \delta(1+k\rho)^q
 \ \ge\ ((\alpha-\eta)(1-\epsilon))^{1-q}(\gamma-\eta)^q .
```

Let $`\eta,\epsilon,\rho`$ tend to zero. The thresholds in (5) need not be uniform in those parameters. This finishes the proof.

[Checks and sources](REVIEW.md) · [Exact finite tests](check_rows.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
