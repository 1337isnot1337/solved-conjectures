# An obstruction from the color matrices

**12 December 2026.** [Erdős 810](https://www.erdosproblems.com/810) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/879) · [The finite template](LATIN-EXPONENT.md) · [Threshold for arbitrary colorings](LATIN-PROFILE.md#2-a-threshold-for-the-unrestricted-problem)

Suppose a bipartite graph has two parts of size $n$, at most $n$ colors and at least $`\epsilon n^2`$ edges. Suppose its coloring is proper and every four-cycle is rainbow. Write $G$ for its zero-one adjacency matrix between the parts, and $M_z$ for the matrix of edges of color $z$. Identify the two parts by **any** bijection, and use ordinary matrix multiplication in the following statement.

**Corollary.** Along any such sequence with fixed positive $`\epsilon`$ and $`n\to\infty`$,

```math
 \frac{1}{n^2}\sum_{z,i,j}
  \left((M_z G^{\mathsf T})_{ij}-(G^{\mathsf T}M_z)_{ij}\right)^2
  \longrightarrow\infty .
```

The matrices being compared have zero-one entries. Thus even the best identification must give more than any fixed multiple of $`n^2`$ disagreements. There are $`n^3`$ possible positions including the color, so this does not exclude every coloring. By the [proper bipartite reduction](LATIN-PROFILE.md#2-a-threshold-for-the-unrestricted-problem), a positive answer to the original question would supply such a sequence.

## Two template bounds

Take finite nonempty sets $X,Z$. For $`F:X\times X\times Z\to[0,1]`$ set $`C_z(i,j)=F(i,j,z)`$, $`A=\mathbb E_z C_z`$ and $`q=\mathbb E_{i,j} A(i,j)`$. All averages use independent uniform indices unless indicated. Put

```math
 h=\mathbb E_{i,u,j,v,z} C_z(i,j)C_z(u,v)A(i,v)A(u,j).
```

**Normalization from now on.** Use probability weights on every space, including matrix multiplication $`(UV)(i,j)=\mathbb E_k U(i,k)V(k,j)`$, trace $`\mathrm{tr}(U)=\mathbb E_i U(i,i)`$, and $`\|U\|_2^2=\mathbb E_{i,j}U(i,j)^2`$. Write $`\|\cdot\|_{\mathrm{op}}`$ for the operator norm on functions with the mean-square norm. For $`[U,V]=UV-VU`$ let

```math
 \Delta=\mathbb E_z\|[C_z,A^{\mathsf T}]\|_2^2 .
```

1. **Exact commutation.** If $`\Delta=0`$ then $`h\ge\|A\|_{\mathrm{op}}^5\ge q^5`$. The slices need not commute with one another. This includes all templates $`C_z(i,j)=f_z(j-i)`$ on a finite abelian group, by commutativity of convolution. The exponent five cannot be decreased even there, by the [progression-free examples](LATIN-EXPONENT.md#1-range-of-the-invariant).
2. **Approximate commutation.** Fix $`K\ge1`$. If each average of $F$ over one coordinate with the other two fixed is at most $Kq$, then uniformly as $`q\to0`$ through positive values,

```math
 \frac{h+\Delta/2}{q^5}\longrightarrow\infty .
```

For the corollary, pad the palette to $n$ and take $`C_z=M_z`$, so $`A=G/n`$. With $m$ edges one has $`q=m/n^3`$, $`h=m/n^7`$ and every pair density is at most $`1/n`$. Indeed two different edges with the same color cannot have both crosses present. Now $`h/q^5\le\epsilon^{-4}`$ and $`n^7\Delta`$ is the sum in the corollary, proving it.

## A trace identity

Put $`B=\mathbb E_z C_z^2`$. With $`D=A^{\mathsf T}`$, cyclic invariance of the trace gives

```math
 h=\mathbb E_z\mathrm{tr}(C_z D C_z D)
  =\langle B,A^2\rangle+\tfrac12\mathbb E_z\mathrm{tr}([C_z,D]^2).
```

The two negative terms in the expanded square each have trace $`\mathrm{tr}(C_z^2D^2)`$. Since $`|\mathrm{tr}(U^2)|\le\|U\|_2^2`$ by Cauchy–Schwarz,

```math
 \langle B,A^2\rangle\le h+\Delta/2.
```

## Proof for exact commutation

Suppose $`q>0`$. Averaging the commutations shows that $A$ is normal. Order the strongly connected components of its support to make it block upper triangular. Normality forces block diagonality, by comparing the sum of squared row norms and of squared column norms in the first block, then continuing. Each $C_z$ is supported on the same diagonal blocks since it is nonnegative.

Choose a block attaining $`\lambda=\|A\|_{\mathrm{op}}`$. The [Perron–Frobenius theorem](https://ahmadabdi.com/ma431/Lecture_2.pdf) and normality give a nonnegative eigenvector $v$, positive on that block and zero elsewhere, normalized by $`\mathbb E_i v_i^2=1`$. Both $A$ and its transpose have eigenvalue $`\lambda`$ on $v$, simple within the block. Commutation and its transpose therefore imply

```math
 C_z v=c_zv,\qquad C_z^{\mathsf T}v=c_zv,\qquad
 c_z=\langle v,C_z v\rangle\ge0,\qquad \mathbb E_z c_z=\lambda.
```

Define $`m(i,k,j)=\mathbb E_z C_z(i,k)C_z(k,j)`$. First use Cauchy–Schwarz on $`(i,j)`$ against $`v_i v_j`$, and then on the intermediate vertex $k$. The bound $`m(i,k,j)\le\min(A(i,k),A(k,j))`$ gives the last step.

```math
 \begin{aligned}
 \sqrt h
 &\ge\mathbb E_{i,j} v_i v_j \sqrt{B(i,j) A^2(i,j)}
 \\ &\ge\mathbb E_{i,k,j}v_i v_j\sqrt{m(i,k,j)A(i,k)A(k,j)}
 \\ &\ge\mathbb E_{i,k,j}v_i v_j\, m(i,k,j)
           (A(i,k)A(k,j))^{1/4}.
 \end{aligned}
```

Give $`(i,k,j,z)`$ probability density

```math
 \frac{v_i v_j C_z(i,k)C_z(k,j)}{\lambda c_z}
```

against uniform measure, taken as zero when $`c_z=0`$. In that case $C_z$ vanishes on the chosen block. The eigenvector identities show that the $z$ marginal has density $`c_z/\lambda`$ and that both consecutive pairs have the same density $`v_i A(i,k)v_k/\lambda`$ in their respective variables. In particular this is a probability law. Under it, the preceding lower bound for $`\sqrt h`$ is

```math
 \lambda\,\mathbb E_{\mathrm{law}}
  \left[c_z (A(i,k)A(k,j))^{1/4}\right].
```

The expectation of $`1/c_z`$ is at most $`1/\lambda`$. The expectation of the reciprocal of either consecutive $A$ entry is at most $`(\mathbb E_i v_i)^2/\lambda\le1/\lambda`$. All three entries are positive on the support. Thus each has geometric mean at least $`\lambda`$ by Jensen's inequality applied to the logarithm of its reciprocal. The arithmetic mean of the product is at least its geometric mean, giving $`\sqrt h\ge\lambda^{5/2}`$. Finally $`q=\langle 1,A1\rangle\le\lambda`$.

## A consequence of triangle removal

Let $W$ be a nonnegative function on the product of three finite nonempty sets, of average at least $`\eta>0`$. Suppose its three pair marginals $`U,V,T`$, obtained by averaging out the other variable, each have mean-square norm at most $L$. Then

```math
 \mathbb E_{x,y,z} U(x,y)V(y,z)T(x,z)\ge c(\eta,L)>0 .
```

Indeed, link a pair if its marginal is at least $`\eta/6`$. At most $`\eta/2`$ of the $W$ mass is lost by requiring all three links. Removing a fraction $r$ of any one pair space loses at most $`L\sqrt r`$ by Cauchy–Schwarz. Hence a fixed positive fraction of at least one pair space must be removed to kill all triangles. The [triangle removal lemma](https://annals.math.princeton.edu/2011/174-1/p17) gives positive triangle density depending only on $`\eta,L`$, proving the inequality. For unequal parts, blow each up uniformly to a common multiple of the sizes, copying $W$ as well. The same argument bounds the cost of arbitrary pair deletions after blowup, and the triangle density is unchanged.

## Proof for approximate commutation

Suppose instead that along a sequence $`h+\Delta/2\le Hq^5`$ for fixed $H$ and $`q\to0`$. Normalize

```math
 P_z=C_z/q,\quad a=A/q,\quad b=\mathbb E_z P_z^2,\quad
 d_z(i)=\mathbb E_j P_z(i,j),\quad e_z(j)=\mathbb E_i P_z(i,j).
```

The three pair marginals $`a,d,e`$ are at most $K$. The trace bound gives $`\langle b,a^2\rangle\le Hq`$, while $`\mathbb E_z\|[P_z,a^{\mathsf T}]\|_2^2\le 2Hq`$.

Apply the pair marginal bound to $`W(i,j,z)=P_z(i,j)`$ of mass one. It gives

```math
 c(1,K)\le \mathbb E_{i,u,z} d_z(u)(P_z a^{\mathsf T})(i,u)
       =\mathbb E_{i,u,z} d_z(u)(a^{\mathsf T} P_z)(i,u)+o(1)
       \le K\mathbb E_{u,z} d_z(u)e_z(u)+o(1).
```

The first expression on the right expands to $`\mathbb E_{u,j,z} d_z(u)a(u,j)e_z(j)`$. The replacement costs at most $`K\sqrt{2Hq}`$. Thus $`\mathbb E_{i,j}b(i,j)=\mathbb E_{u,z} d_z(u)e_z(u)\ge\gamma`$ for some fixed $`\gamma>0`$ and all sufficiently small $q$.

Set $`\tau=\gamma/(4K)`$. Delete $`P_z(i,k)`$ whenever $`a(i,k)\lt\tau`$, writing primes for the resulting arrays. This removes at most $`\tau`$ from the average of $P$. Each of the two factors in the product defining $b$ costs at most $`K\tau`$ in average lost mass, by the bounds on $d,e$. Hence $`\mathbb E b'\ge\gamma/2`$. The primed arrays need not satisfy the commutation estimate.

Since $`P'_z\le1/q`$,

```math
 \mathbb E_z P'_z(i,k)P'_z(k,j)
 \le\frac{\min(a'(i,k),a'(k,j))}{q}
 \le\frac{a'(i,k)a'(k,j)}{\tau q}.
```

Consequently $`\tau q b'\le (a')^2`$ pointwise and

```math
 \tau q\|b'\|_2^2\le\langle b',(a')^2\rangle
       \le\langle b,a^2\rangle\le Hq .
```

Apply the pair marginal bound a second time, now to $`W(i,k,j)=\mathbb E_z P'_z(i,k)P'_z(k,j)`$. Its mass is at least $`\gamma/2`$. The endpoint marginal is $`b'`$, with bounded mean-square norm. The other two marginals are bounded by $`K a'(i,k)`$ and $`K a'(k,j)`$, respectively, hence by $`K^2`$. The product of the three marginals must have average bounded below, yet its average is at most $`K^2\langle b',(a')^2\rangle\le K^2 Hq`$. This contradiction proves the assertion.

## A quantitative form

In fact the quotient in the second assertion is at least $`\exp(c_K\log^*(1/q))`$ for all sufficiently small $q$, with $`c_K>0`$. Here $`\log^*`$ counts iterates of the base-two logarithm needed to reach at most one. Consequently the disagreement count in the corollary is at least $`n^2\exp(c_\epsilon\log^*n)`$ for all sufficiently large orders.

To see this, take $`H=\max(1,(h+\Delta/2)/q^5)`$. We may assume $`H\le q^{-1/2}`$ since otherwise the result follows directly. The first application of triangle removal and the replacement with error $`K\sqrt{2Hq}`$ still give $`\gamma,\tau`$ depending only on $K$. In the second application the marginal norms are at most $`L=O_K(\sqrt H)`$. Thus one must delete at least a fraction $`c'_K/H`$ of all edges of the complete graph on the blown-up vertex set to destroy all triangles in the linked graph, by the same deleted-mass estimate. The triangle density of the linked graph relative to the three parts is at most $`O_K(Hq)`$, by the product upper bound and the constant thresholds on all three marginals.

By [Fox, Theorem 1](https://arxiv.org/pdf/1006.1300#page=3), the reciprocal of this density is at most a tower of twos of height $`O_K(1+\log H)`$. Hence $`\log^*(1/q)\le O_K(1+\log H)`$, using $`Hq\le\sqrt q`$. Decreasing the exponent constant absorbs fixed factors, also when passing to the graph statement where $`q\in[\epsilon/n,1/n]`$.

## Scope and checks

The [2013 finite group-table theorem of Solymosi](https://arxiv.org/pdf/1309.0133#page=4) and the [arbitrary-group extension](https://github.com/1337isnot1337/solved-conjectures/blob/f462139738907586e623a69df6da313126a5c796/research/erdos-burr-graham-sos-rainbow-four-cycle/ARBITRARY-GROUPS.md) concern selected cells with product colors. They do not impose commutation with the transpose of the average. Conversely the bounds here require no multiplication table. For example, the three transposition matrices on three letters sum to the all-ones matrix, so the first bound applies although the slices do not commute in pairs. The [general sixth-power bound](LATIN-EXPONENT.md#1-range-of-the-invariant) still applies outside the special case. We have neither evaluated the general exponent nor excluded dense proper colorings with large disagreement.

[Gyárfás, Sárközy and Wagner](https://doi.org/10.1016/j.disc.2026.115005) already rule out positive density for shifted and translation invariant perfect colorings. In the perfect setting each color matrix is a permutation. Exact commutation with the transpose of the adjacency matrix then says that the permutation preserves adjacency after identification. We claim no priority for excluding translation invariant perfect examples. Our disagreement bound allows incomplete matchings and counts the errors for **every** identification. The template statements also allow real weights and repeated pairs. The comparison uses the published abstract. I could not check the authors' full definition of translation invariance in the article. [Hu, Kong and Wang](https://arxiv.org/abs/2609.02845) bound the number of colors in terms of degeneracy and degree, a different question.

The [12 December source screen](https://github.com/1337isnot1337/solved-conjectures/issues/879#issuecomment-7649898612) was supplemented by searches for matrix commutation, Latin squares, repeated diagonals and hypergraph Sidorenko exponents. The [loose-triangle obstruction](https://arxiv.org/abs/2307.04588) and [Lee's link theorems](https://arxiv.org/abs/2509.08680) concern ordinary hypergraph homomorphism densities. Here the three vertex classes have prescribed roles. I found no earlier statement of the two bounds in this limited screen.

Run `python3 -I -O -B check_commutation.py` in this directory. The [integer check](check_commutation.py) expands the four-cell count and trace identity on all 4,096 binary templates of size $`2\times2\times3`$. It compares fifth powers in a quadratic ring for all 158 with zero defect, including the empty template. It also checks the three transpositions and all 120 identifications for the cyclic differences zero and one modulo five. The latter give ten diagonal maps in each instance, with minimum disagreement zero and maximum disagreement twenty. These examples check the normalizations. They do not certify the asymptotic proof. Author checks only, without independent mathematical review or Lean verification.
