# A bounded list of multipliers at every denominator scale

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3177)

We strengthen the [recurrence theorem](https://github.com/1337isnot1337/solved-conjectures/blob/aa85c6c83ebe15757ea941c85cfe7dab9911ff3c/research/continued-fraction-patterns-multiples/README.md). In this note $`q_i(\beta)`$ denotes the denominator of the convergent $`[a_0;a_1,\ldots,a_i]`$ of an irrational $`\beta`$. An occurrence of a word $`w`$ starting at $`a_{i+1}`$ is said to follow $`q_i(\beta)`$.

**Theorem.** Fix a real $`c>0`$, a positive integer $`M`$ and a finite nonempty word $`w`$ of positive integers. There exist integers $`N,L\ge1`$ and a real number $`X_0>1`$ such that the following holds for every real $`\alpha`$ satisfying

```math
 q\|q\alpha\|_{\mathbb Z}\ge c \qquad(q=1,2,\ldots).
 \tag{1}
```

For every real $`X\ge X_0`$, some positive integer $`n\le N`$ divisible by $`M`$ has an occurrence of $`w`$ in the continued fraction of $`n\alpha`$ following a denominator in

```math
 [e^{-L} X,\ e^L X].
 \tag{2}
```

**Corollary.** There is a constant $`\eta>0`$ depending only on $`c,M,w`$ such that for each $`\alpha`$ as above, one fixed positive multiple $`n\le N`$ of $`M`$ satisfies

```math
 \limsup_{r\to\infty}\frac{1}{r}
 \#\{1\le i\le r:(a_i(n\alpha),\ldots,a_{i+|w|-1}(n\alpha))=w\}
 \ \ge\ \eta .
 \tag{3}
```

Indeed, take $`X_j=X_0 e^{(2L+1)j}`$ for $`j\ge1`$. The intervals (2) are disjoint. Among the first $`J`$ choices, one multiplier succeeds at least $`J/N`$ times. The same multiplier does so for an unbounded sequence of $`J`$. Since $`q_{i+2}\ge2q_i`$ for $`i\ge0`$, all those occurrences start at indices at most $`\lceil C J\rceil`$ for a constant $`C=C(L,X_0)`$. This proves (3), for example with $`\eta=1/(2CN)`$ if $`C\ge1`$. This is an upper frequency within one continued fraction. It makes no assertion about the density of successful multipliers.

## 1. Pairs in a sequence of growing windows

Use the notation $`G,\Gamma,a_t,U,V`$ of Section 1 of the recurrence proof. We prove the theorem with $`M=1`$. Applying it with lower bound $`c/M`$ to $`M\alpha`$ then suffices, on multiplying the resulting bound for the multiplier by $`M`$.

Suppose the conclusion fails. Choose for each $`i`$ a number $`\alpha_i`$ satisfying (1) and a scale $`X_i\ge e^{2i}`$ for which (2) fails with $`N=L=i`$. Write $`t_i=\log X_i`$.

For each fixed positive integer $`n`$, let $`P(n)`$ consist of all pairs obtained as limits along subsequences in $`i`$ of

```math
 \left(a_{t_i+s}U(-n\alpha_i)L_i,\ L_i\right),
 \qquad L_i\in\Gamma,
 \tag{4}
```

where $`s`$ is any fixed real number. Convergence in the second component means convergence modulo each fixed integer. The lattices in the first component stay in a compact part of the space of unimodular lattices for fixed $`n,s`$. Indeed, for a nonzero integral column $`(p,q)^{\mathsf T}`$ with $`q\ne0`$, the absolute product of the two coordinates after applying $`a_{t_i+s}U(-n\alpha_i)`$ is at least $`c/n`$. If $`q=0`$, the length is at least $`e^{t_i+s}`$. A lower bound on shortest vector length permits a bounded choice of basis. Take a shortest vector, which is primitive and bounded above in length by Minkowski’s theorem, and reduce a complementary basis vector along it. The perpendicular component of the latter has length the reciprocal of the first length. Extracting subsequences gives pairs in $`P(n)`$, also along any given subsequence of indices.

Every pair $`(g,C)\in P(n)`$ has the following properties.

1. For every nonzero integral $`v`$, both coordinates of $`gv`$ are nonzero. This follows from the product bound, since the zero-denominator case would give an unbounded vector.
2. $`g\notin V`$. Otherwise an integral basis change gives the inequalities in (2) of the recurrence proof along the subsequence. Its complete-quotient argument puts an occurrence of $`w`$ after the larger denominator $`q`$. Here $`q/X_i`$ tends to $`e^s Y_2\in(0,\infty)`$, with $`Y_2`$ the limiting second height. Thus eventually $`q\in[e^{-i}X_i,e^i X_i]`$ and $`n\le i`$, a contradiction.
3. The two immediate operations and the rational change of multiplier in Section 2 of the recurrence proof hold. A fixed real shift simply changes $`s`$. For coprime positive integers $`A,B`$ with $`B\mid n`$ the identity
```math
 a_{t_i+s}U(-nA\alpha_i/B)D^{-1}L_i R
 =D^{-1}a_{t_i+s}U(-n\alpha_i)L_i R
```
uses the same $`D,R`$ as there. The integral basis condition for $`D^{-1}L_i R`$ is eventually met by convergence of the residues. This gives a pair in $`P(nA/B)`$.

Let $`Z`$ be the set of limits of pairs from $`P(n_j)`$ where every fixed positive integer eventually divides $`n_j`$. The operations on $`Z`$, exclusion of $`V`$ and horizontal-vector lemma in Sections 2–4 of the recurrence proof apply verbatim. They use only the properties just checked and this divisibility condition. What remains is to produce a limit with a horizontal vector from these particular windows.

## 2. Why the windows must give short vectors

We use [Einsiedler, Fishman and Shapira, Corollary 5.2 and the proof that follows it](https://people.math.ethz.ch/~einsiedl/EFS6.pdf#page=16), a consequence of the adelic diagonal measure theorem of Lindenstrauss. This is the same compact-support obstruction that underlies their Theorems 1.11 and 5.5. We give the application explicitly because the initial numbers and times in (4) vary.

Let $`\mathbb A`$ be the ring of adeles of $`\mathbb Q`$ and let

```math
 Y=\mathrm{PGL}_2(\mathbb A)/\mathrm{PGL}_2(\mathbb Q).
```

We use the projection $`\pi`$ of their Section 5 to real lattices of covolume one. Choose a representative with finite components in $`\prod_p\mathrm{PGL}_2(\mathbb Z_p)`$ and take the real column lattice, scaling to covolume one. A compact set of lattices with a uniform lower bound on shortest vector length has compact preimage. Indeed the bounded bases described above lie in a compact subset of $`G`$. A real change of integral basis can be made simultaneously at every prime without leaving the compact finite group. The preimage is therefore closed in the image of a compact product.

Let $`H`$ be generated by $`a_1`$ at the real place alone and by $`b_p=\mathrm{diag}(p,1)`$ embedded at all places simultaneously, for every prime $`p`$. Their Corollary 5.2 says that there is no compactly supported $`H`$-invariant probability measure on $`Y`$. Indeed this subgroup is cocompact in the adelic diagonal group. The $`b_p`$ remove all nonzero finite valuations of the diagonal ratio, leaving only the compact finite-place unit groups. Powers of $`a_1`$ reduce the absolute real ratio to a compact interval.

**Claim.** For each integer $`d\ge1`$ and every $`\epsilon>0`$ there are a positive multiple $`n`$ of $`d`$ and a pair $`(g,C)\in P(n)`$ whose real lattice has a nonzero vector of length less than $`\epsilon`$.

Suppose otherwise for some $`d,\epsilon`$. Then for each fixed positive multiple $`n`$ of $`d`$ and fixed $`s`$, the lattice of $`a_{t_i+s}U(-n\alpha_i)`$ has shortest length at least $`\epsilon/2`$ for all sufficiently large $`i`$. In fact a contrary subsequence has a convergent choice of bounded bases and residues as in (4). A vector of length below $`\epsilon/2`$ in these bases has bounded integral coefficients because the inverse bases are bounded. Passing to a further subsequence gives a fixed nonzero coefficient vector and contradicts the supposition.

For each $`k`$ let $`F_k`$ consist of products of the first $`k`$ primes with each exponent ranging from $`0`$ to $`k-1`$. Choose one index $`i=i(k)`$ large enough that the lower bound $`\epsilon/2`$ holds simultaneously for $`n\in dF_k`$ and $`s=0,\ldots,k-1`$. Write $`y_i`$ for the class with real component $`U(-\alpha_i)`$ and all finite components equal to the identity. Use $`b_n=\mathrm{diag}(n,1)`$ diagonally embedded at all places. For real $`u`$,

```math
 \pi(a_u b_n y_i)=a_u U(-n\alpha_i)\mathbb Z^2 .
```

Here $`a_u`$ acts at the real place alone. To see the identity, right multiply the representative by the rational matrix $`b_n^{-1}`$.

Average the point masses of $`a_{t_i+s}b_n y_i`$ uniformly over this rectangle in $`s,n`$. The measures are supported on one compact set, the preimage of the closed set of lattices of shortest length at least $`\epsilon/2`$. A weak subsequential limit is a probability measure. Translation by $`a_1`$ or by any fixed $`b_p`$ changes a proportion at most $`2/k`$ of the rectangle for all sufficiently large $`k`$, since these diagonal elements commute. The limit is $`H`$-invariant, contradicting Corollary 5.2. This proves the claim.

## 3. Applying the horizontal-vector argument

For each $`j`$ take $`d=j!`$ and $`\epsilon=1/j`$ in the claim. In the resulting lattice choose a shortest vector $`(X,Y)^{\mathsf T}`$ and orient it so $`X>0`$. Both coordinates are nonzero by Section 1. Its absolute coordinate product is less than $`1/j^2`$. Use it as the first column by an integral basis change, arranging determinant one, and shift the real diagonal time by $`-\log X`$. Adding an integer multiple of the first column to the second now gives a pair in $`P(n_j)`$ with real matrix

```math
 \begin{pmatrix}1&x_j\\ y_j&1+x_j y_j\end{pmatrix},
 \qquad 0\le x_j<1,\qquad 0<|y_j|<1/j^2.
```

Each change was fixed on that individual limiting pair. Passing to a subsequence gives $`(U(x),C)\in Z`$. Section 4 of the recurrence proof makes $`x`$ integral and permits the normalization (8) there. Section 6 then gives the contradiction. In particular the exponent of two in that argument may tend to infinity with $`j`$, because for each fixed $`j`$ the change is made on a pair already in $`P(n_j)`$, with $`B=1`$. The larger multiplier and any additional real shift are fixed before the limit in $`i`$ used in (4). This proves the theorem. ∎
