# Small sets of forbidden sums in every finite abelian group

[Alon’s Conjecture 4.4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf#page=8) asks for a set of $t$ forbidden sums in every abelian group of odd order $n$ with independence number at most $(n/t)(\log n)^{O(1)}$ up to a constant factor. We prove the following subpolynomial-loss bound for every order. We allow every integer $1\le t\le n$, without a restriction on the factorization of $n$.

**Theorem.** Put $L=\log_2(2n)$ and $E=L^{2/3}(\log_2(2L))^{1/3}$. For every finite abelian group $G$ of order $n$ there exists $T\subseteq G$ of size $t$ such that

```math
 |A|>(n/t)\,2^{C E}
 \quad\Longrightarrow\quad
 T+(A\mathbin{\widehat +}A)=G
 \qquad(A\subseteq G).
```

Here the hat restricts the sum to two distinct inputs, and $C$ is absolute. In particular the Cayley sum graph joining $x\ne y$ when $x+y\in T$ has independence number at most $(n/t)2^{CE}$, by applying the conclusion to $-A$ and the element zero.

**Application to Green’s problem.** Write $f_2(G)$ for the largest integer $f$ for which every set of size at least $n-f$ is $A+A$ for some $A$. For sufficiently large $n$, take $`t=\lceil 4\sqrt n\,2^{CE}\rceil`$, which is at most $n/2$. If $G\setminus T=A+A$, then $A$ is independent and has size at most $\sqrt n/4$. But $|A+A|\le |A|^2\lt n/2$. Consequently

```math
 f_2(G)\le \sqrt n\,2^{O(E)}.
```

For odd orders the lower bound of [Chae and Lee, Theorem 1.3](https://arxiv.org/pdf/2610.08629v2#page=2) gives $f_2(G)=n^{1/2+o(1)}$ uniformly. For primes the lower bound already follows from [Alon, Theorem 1.1](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf). Changing the strict size convention changes the threshold by one. This determines the exponent. The polylogarithmic loss in Alon’s Conjectures 4.3 and 4.4 remains to be proved. The construction gives no typical-case bound for random generators.

**Provenance.** Shouqiao Wang's [manuscript for Erdős 788, Sections 4–7](https://github.com/ShouqiaoW/erdos/blob/1b1acc32a856fa94a598b5c1bb0ae29c8086714d/788/paper.pdf) gives the linear extractor and carry method for the balanced interval problem. That interval result also gives the balanced cyclic application by reduction modulo the group order. We make no separate priority claim for it. Our argument treats all ratios and arbitrary invariant factors. The challenge is that charging a constant cost for every cyclic coordinate already gives a polynomial loss in groups of large rank. We combine a single large mixed radix block with successive vector space quotients for the small factors. The proof below includes the needed form of extraction.

## 1. Linear images of two sets

All logarithms below are to base two. Let $p$ be prime and $1\le r\le d$. There is a family of at most

```math
 2^{C\log^2(2pd)\log(2r)}
```

linear maps from $\mathbb F_p^d$ to $\mathbb F_p^r$ with this property. For any two subsets each of size at least $(2pd)^{40}p^r$, some map takes each of them onto more than half the codomain. Such a map is surjective on the ambient space. In applications we can therefore discard all maps of smaller rank.

We give a weak-design proof following [Trevisan](https://doi.org/10.1145/502090.502099), [Raz, Reingold and Vadhan](https://doi.org/10.1006/jcss.2002.1824) and Wang. The design here uses a direct averaging bound, and we freeze the exterior seed before counting inputs.

**A short code.** Put $h=1/(200pr)$. There is a linear code with messages in $\mathbb F_p^d$, symbols in $\mathbb F_p$, and positions indexed by binary strings of length $\ell=O(\log(2pd))$, such that distinct messages agree on at most a $1/p+h^2/2$ fraction of positions. Indeed choose a separate uniform linear form at every position. For each fixed nonzero difference the indicators of zero are independent of mean $1/p$. Hoeffding's inequality and a union bound over fewer than $p^d$ differences give the assertion when $2^\ell$ is the next power of two above $10 h^{-4}d\log(2p)$. Denote the codeword of $x$ by $C_x$.

For any word $Q$ there are at most $2/h^2$ messages agreeing with it on more than a $1/p+h$ fraction. To see this, encode symbol $a$ by $e_a-\mathbf1/p$ in real $p$-space, concatenate the vectors and divide by the square root of the length. Inner products now equal the agreement fraction minus $1/p$, and squared norms are at most one. For $J$ such messages take the inner product of their sum with the vector for $Q$. Cauchy–Schwarz gives $J^2h^2\le J+J(J-1)h^2/2$, as required.

**Overlapping seeds.** There are $\ell$-subsets $S_1,\ldots,S_r$ of a set of size $D=O(\ell^2\log(2r))$ such that

```math
 \sum_{j\lt i}2^{|S_i\cap S_j|}\le r-1 .
```

While $b$ rows remain, form a block of $\lceil b/2\rceil$ rows in a fresh universe of size $4\ell^2$. For a fixed earlier row $S$ in that block and a uniform new row $U$, expand $2^{|S\cap U|}$ by counting subsets of $S$ contained in $U$. Each given $j$-subset is included with probability at most $(1/(4\ell))^j$. Thus the expectation is at most $(1+1/(4\ell))^\ell\lt2$. Choose each row so the sum of the excesses over one is at most the number of earlier rows in its block. That number is at most $\lfloor b/2\rfloor$, the number of rows in later blocks. Earlier blocks contribute no excess. The claimed inequality follows.

**Reconstruction.** For a seed $y$ of $D$ independent bits use the linear map

```math
 P_y(x)_i=C_x(y|_{S_i}),\qquad 1\le i\le r .
```

Let $X$ be uniform on a set of the stated size, independently of $Y$, and put $Z=P_Y(X)$. We claim the mean total variation distance of the conditional law of $Z$ given $Y$ from uniform is at most $1/10$.

Otherwise replace output coordinates by independent uniform symbols from right to left. By the triangle inequality some step $i$ has mean conditional distance above $1/(10r)$ for $Z_i$ given $Y$ and the actual prefix $Z_{\lt i}$. Indeed the two adjacent distributions share that prefix law and the independent uniform suffix. Predicting the most probable symbol succeeds with probability greater than $1/p+2h$, since the largest positive deviation from uniform is at least the total variation distance divided by $p$.

Fix the bits outside $S_i$ preserving this success probability averaged over the input and the remaining seed. For a fraction greater than $h$ of inputs the prediction is correct on more than a $1/p+h$ fraction of the remaining seeds. Each input specifies the table of earlier symbols as functions of the free bits. The $j$-th symbol needs only $2^{|S_i\cap S_j|}$ entries. There are at most $p^{r-1}$ possible lists of tables, each specifying one prediction word for coordinate $i$. By the code bound the input set has size at most $2p^{r-1}/h^3$, a contradiction.

An image of size at most half has distance at least $1/2$ from uniform. Therefore at most a fifth of the seeds fail on each of the two sets. A common good seed exists. This proves the claim on linear images.

## 2. A set meeting all translated sums in one layer

Let $Q$ be a finite abelian group and $F:Q\to\mathbb F_p^d$ an injection. Suppose that for some finite error set $W$ and all $x,y,c$ in $Q$,

```math
 F(x+y+c)-F(x)-F(y)-F(c)\in W .
```

For every integer $1\le b\le |Q|$ there exists $T_b\subseteq Q$ of size at most

```math
 \frac{|Q|}{b}\,\frac{p^d}{|Q|}\,|W|\,
 2^{C\log^2(2pd)\log(2d)}
```

meeting $U+V+c$ for **every** pair $U,V\subseteq Q$ of sizes at least $b$ and every $c\in Q$.

Take the largest $r\ge1$ with $(2pd)^{40}p^r\le b$. If none exists, use all of $Q$, which satisfies the bound on enlarging $C$. Otherwise $r\lt d$. Take the union over the surjective maps of Section 1 of the inverse images under $F$ of $W+\ker P_y$. Each contributes at most $|W|p^{d-r}$ points and $p^r>b/(p(2pd)^{40})$. This proves the size bound. For the good map on $F(U),F(V)$ the two images each cover more than half the vector space. Their sum contains $-P_y(F(c))$, so a suitable $x+y+c$ belongs to the indicated inverse image.

## 3. Separating large and small invariant factors

Write $G$ as a product of nontrivial cyclic groups of orders $m_1\mid m_2\mid\cdots\mid m_k$. The trivial group is immediate. Take

```math
 w=(L/\log(2L))^{1/3}.
```

Use one layer for the product $Q$ of all factors of order greater than $2^w$, omitting it if empty. It has $k'\le L/w$ cyclic coordinates. Identify it with the integers from zero to $M-1$ by the mixed radix map $\psi$, where $M=|Q|$. Choose a prime $2^w\le p\le 2^{w+2}$ by Bertrand's postulate and write $\psi(x)$ in $d=\lceil\log_p M\rceil$ digits in base $p$ to obtain $F(x)$. Then $p^d/M\le p$ and $d\le 1+L/w$.

For three inputs the integer $\psi(x+y+c)$ equals $\psi(x)+\psi(y)+\psi(c)$ minus one of at most $3^{k'}$ possible corrections. In each mixed radix coordinate we subtract zero, one or two times its radix, weighted by its place value. Reduce the negative correction modulo $p^d$ and add it as a fourth word in base $p$. Each incoming carry is in $`\{0,1,2,3\}`$. Reducing the digit equations modulo $p$ shows that $|W|\le 3^{k'}4^d$ works in Section 2, including when the two digit systems have unrelated radices.

For the remaining factors let $`m_*`$ be the largest order, or one if there are none. **Every remaining order divides $`m_*`$.** Start at the product $H$ of these factors. For each prime $p$ in a factorization of $`m_*`$ with multiplicity, pass from the current $H$ to $pH$. The quotient is an elementary abelian $p$-group, since multiplication by $p$ kills it. At the end $`m_*H_{\mathrm{initial}}=0`$. Omit trivial quotients. Each such layer has $Q=\mathbb F_p^d$, $F$ the identity and $`W=\{0\}`$. The sum of the field logarithms over all these layers is at most $w$, regardless of rank.

This gives a chain of quotients $Q_1,\ldots,Q_j$, with $j\le1+w$, beginning with the large block if present. Choose one representative for every quotient element. Each group element is uniquely a list of digits in the layers, by taking its first coset and continuing in the subgroup after subtracting the representative. Given the earlier digits of three summands, their sum in the next layer is the sum of their three next digits plus a fixed incoming element of that layer. This follows by subtracting the representatives of the already determined output prefix. In particular the small cyclic factors need not split as products of groups of prime order.

For each layer write the size bound of Section 2 as $|Q_i|B_i/b$. Then

```math
 \sum_i\log B_i=O(E).
```

Indeed the large block contributes $O(L/w+w+(w+\log(2L))^2\log(2L))$. For the other layers use $d\le L$, $\sum_i\log p_i\le w$ and $\sum_i(\log p_i)^2\le w^2$. Their contribution is $O((w^2+w\log^2(2L))\log(2L))$. Both bounds are $O(E)$.

## 4. Following two paths

Fix an integer $2\le K\le n$. We construct a single $S$ of size at most $(n/K)2^{O(E)}$ meeting every translate of the restricted sumset of every set $A$ with $|A|\ge K$.

View $A$ as the leaves of the digit tree. Prune the tree from the last level toward the first. At level $i$ group the nonempty parents by dyadic ranges $[b_i,2b_i)$ for the numbers of surviving children. Keep a most numerous group and exactly $b_i$ children at every retained parent. All children have the same number of descendant leaves at this stage. The loss factor at a level is at most $2(1+L)$. This gives a regular subtree with

```math
 \prod_i b_i\ge K/[2(1+L)]^j.
```

We may assume the right side exceeds one, since otherwise $S=G$ already meets the required bound and $K\ge2$. At each layer set $c_i=\max(1,b_i/2)$. For every dyadic profile satisfying the displayed lower bound include in $S$ every word whose $i$-th digit lies in the corresponding set $T_{c_i}$ from Section 2 for all $i$. Only profiles with $b_i\le |Q_i|$ are used. There are at most $(1+L)^j$ profiles. Since $\prod_i |Q_i|=n$, $\prod_i c_i\ge2^{-j}\prod_i b_i$ and $j\log(2L)=O(E)$, the claimed size bound follows.

To meet $A\mathbin{\widehat +}A+z$, follow two paths down this regular subtree. At the first branching level split the common set of available children into two disjoint halves. Elsewhere use all available children at each node. In each case both lists have at least $c_i$ elements. The earlier choices and $z$ determine the incoming translation, including the digit of $z$ in this layer. Section 2 gives a choice from each list that puts the output digit in the prescribed set. The paths diverge at the split and never rejoin. This proves the required intersection with **distinct** inputs.

Finally let $B=2^{CE}$ majorize the loss in the bound for $|S|$ and put $K=\lfloor nB/t\rfloor+1$. If $K>n$ the assertion is vacuous. Otherwise $|S|\le t$ and we enlarge it arbitrarily to size $t$. The fact that $S$ meets every translate of $A\mathbin{\widehat +}A$ gives $S-(A\mathbin{\widehat +}A)=G$. Apply this to $-A$ to get the stated plus sign.
