# A recursive residue test for cyclic spectral pairs

OpenAI Codex and Cinna Davis · 27 December 2026 · Research issue 3037 (<https://github.com/1337isnot1337/solved-conjectures/issues/3037>)

A spectral pair in a cyclic group gives constraints on the number of elements in each residue class. We show how a test on two primes can force an additional test involving a third prime. The argument uses the fact that two commutators of projections have product zero. The example with 32 labels below passes every pair of the three specified tests but fails their iteration.

This is an intermediate result toward the one-dimensional Fuglede conjecture (<https://www.proofatlas.ai/open-problems/#problem-fuglede-spectral-set-conjecture-in-dimension-one>). It neither constructs a tiling nor produces a counterexample.

## Statement

Let $`A,B\subseteq\mathbb Z/N\mathbb Z`$ have size $`m>0`$, with unitary matrix

```math
U_{xy}=m^{-1/2}\exp(2\pi ixy/N),\qquad x\in A,\quad y\in B.
```

For a prime power $`p^a\Vert N`$, choose $`0\le r\le a`$. Partition the rows modulo $`p^r`$ and the columns modulo $`p^{a-r}`$. Call this a cut at $`p`$. We allow every such cut.

Start with a rectangle $`X\times Y`$ formed from one row class and one column class of the same cut. Ignore empty rectangles. The following rules apply also to rectangles obtained by the rules themselves.

1. Write $`u=|X|`$ and $`v=|Y|`$. Then $`h=uv/m`$ is an integer.
2. At any cut, let $`X_j`$ be the intersections of $`X`$ with its row classes, and $`Y_l`$ the intersections of $`Y`$ with its column classes. Then

```math
\sum_j \left\lfloor\frac{|X_j|v}{m}\right\rfloor
+\sum_l \left\lfloor\frac{u|Y_l|}{m}\right\rfloor \ \ge\ h.
```

3. If $`|X_j|v\lt m`$ for every $`j`$, all the rectangles $`X\times Y_l`$ may be used in the next step. If $`u|Y_l|\lt m`$ for every $`l`$, all $`X_j\times Y`$ may be used. Further cuts may be at other primes.
4. For fixed $`Y`$, one may also take intersections, unions and differences of admissible row sets. The same holds for column sets with $`X`$ fixed.

The first rule for the starting rectangles follows from the usual commuting projections at complementary digit depths. See Huang, §5 (<https://github.com/Moonlight-1210/fuglede-cyclic-blocks/blob/main/Manuscripts/Blocks.md>) for the single-prime framework. Our argument below includes the prime two.

## Simultaneous changes of phase

For each cut, assign a unit complex number to each pair of classes. Multiply each entry of $`U`$ by the product of the assigned phases for that entry over all cuts. Denote the resulting matrix by $`V`$. It is unitary for every assignment.

Indeed take distinct rows $`x,x'`$. At a prime $`p^a\Vert N`$ where $`x-x'`$ has valuation $`b\lt a`$, the local component of the character

```math
y\longmapsto \exp(2\pi i(x-x')y/N)
```

has order $`p^{a-b}`$. For $`r\le b`$ the phases cancel between the rows. The remaining factors at $`p`$ depend only on $`y`$ modulo $`p^{a-b-1}`$. At primes where the row residues agree to full depth, every phase cancels.

Expand the product of phase ratios in characters of the corresponding quotients. Multiplication by any character in this expansion preserves the order at each prime, because its order there divides a strictly smaller prime power whenever the original component is nontrivial. All characters of a fixed order on a cyclic group are Galois conjugate. Their sums over $`B`$ therefore vanish by the original row orthogonality. This proves the claim since each row still has norm one.

## Compatible projections

Identify column space with row space by $`V`$. For row and column subsets write

```math
P_X=\mathop{\mathrm{diag}}(1_X),\qquad
Q_Y=V\mathop{\mathrm{diag}}(1_Y)V^*.
```

Call a rectangle compatible if $`P_X`$ and $`Q_Y`$ commute for **every** phase assignment above. Equivalently, changing just that rectangle by one further arbitrary unit phase always preserves unitarity. Indeed, multiplying the changed matrix on the right by $`V^*`$ gives $`I+(z-1)P_XQ_Y`$. A product of commuting projections is a projection. Conversely, differentiating the unitary identity at $`z=e^{it}`$, $`t=0`$, makes $`P_XQ_Y`$ self-adjoint.

Every starting rectangle is compatible because the extra phase can be absorbed into the assignment at its cut. Compatibility is preserved under rule 4 by the algebra of commuting diagonal projections. For a compatible rectangle the projection $`D=P_XQ_Y`$ has rank

```math
\mathop{\mathrm{tr}}(D)=\sum_{x\in X,\ y\in Y}|V_{xy}|^2=\frac{uv}{m}.
```

This proves rule 1.

## The mixed identity

Fix a compatible rectangle and any phase assignment. Abbreviate its projections by $`P,Q`$. At a second cut let $`R_j,S_l`$ be the row and column projections. For any choice $`R=R_j`$, $`S=S_l`$, the two rectangles can be changed simultaneously. First change the phase at the second cut, then use compatibility for the extra rectangle. After right multiplication by $`V^*`$ the unitary is

```math
I+(z-1)PQ+(w-1)RS+(z-1)(w-1)PRQS.
```

Set $`z=e^{it}`$ and $`w=e^{is}`$. In the product with its adjoint the coefficient of $`ts`$ vanishes. Thus

```math
(PQ)(RS)+(RS)(PQ)=PRQS+SQRP.
```

The projections in each of the pairs $`P,Q`$ and $`R,S`$ commute, as do $`P,R`$ and $`Q,S`$. Expanding the commutators now gives

```math
[P,S][R,Q]=0.
```

Every generator in $`\{P,S_l:l\}`$ commutes with every generator in $`\{Q,R_j:j\}`$. Let $`E`$ be the span of the ranges of all $`[P,S_l]`$ and their images under all words in $`P`$ and the $`S_l`$. This space is invariant under the first family by construction and under the second by commutation. Both families are self-adjoint, so $`E`$ reduces them. Each $`[R_j,Q]`$ vanishes on $`E`$ by the mixed identity and commutation. Each $`[P,S_l]`$ vanishes on $`E^\perp`$ because its range lies in $`E`$.

Consequently $`D`$ commutes with every $`R_j`$ on $`E`$ and with every $`S_l`$ on $`E^\perp`$. On $`E`$ the ranks of $`DR_j`$ add to the rank of $`D`$ there. Each is bounded above by the full trace $`\mathop{\mathrm{tr}}(DR_j)=|X_j|v/m`$, since the trace on the other part is nonnegative. The analogous bound on $`E^\perp`$ is $`\mathop{\mathrm{tr}}(DS_l)=u|Y_l|/m`$. Taking floors and adding proves rule 2.

If the row floors are all zero, $`D`$ vanishes on $`E`$ and commutes with all $`S_l`$ everywhere. Hence

```math
[P,QS_l]=[D,S_l]=0.
```

This holds for every phase assignment, even though $`E`$ may depend on the phases. Since $`QS_l=Q_{Y_l}`$, the new rectangles are compatible. Interchanging the two sides proves the other half of rule 3.

## A consequence for marginal counts

Take two cuts with row sizes $`a_i,c_j`$ and column sizes $`b_k,d_l`$, respectively. Sum rule 2 over the initial rectangles indexed by $`i,k`$. Superadditivity of the floor gives

```math
\sum_{j,k}\left\lfloor\frac{c_jb_k}{m}\right\rfloor+
\sum_{i,l}\left\lfloor\frac{a_id_l}{m}\right\rfloor\ge m.
```

Equivalently, the two sums of fractional parts together are at most $`m`$. If $`(\max_i a_i)(\max_l d_l)\lt m`$, every $`c_jb_k`$ is divisible by $`m`$.

The constant is sharp. Use the Chinese remainder coordinates of orders $`49,121,2`$ with rows $`(x,0,x)`$ and columns $`(0,y,y)`$ for $`x,y\in\{0,1\}`$. The only nontrivial phase comes from the binary coordinate. At the cuts modulo 7 and 11 the crossed fractional sums are 2 and 0.

Both sums can be positive. Use coordinates of orders $`49,121,2,3,5`$, with $`(c,x,y)`$ varying over the last three factors. Use columns $`(y,x,c,x,y)`$. For $`c=0`$ use rows $`(x,5,0,x,y)`$ and for $`c=1`$ use rows $`(3,y,1,x,y)`$. Distinct rows with different binary labels are orthogonal by summing in the binary column. For two rows with $`c=0`$ and distinct $`x`$, the column coordinate modulo 3 gives cancellation. For equal $`x`$, use the column coordinate modulo 5. For $`c=1`$, test $`y`$ first and interchange 3 and 5. The crossed sums are 6 and 15, so neither of the crossed pairs of families commutes globally.

## Why iteration matters

Consider only labels at cuts modulo 5, 11 and 7 in that order, each prime occurring to exponent two. Take 32 row labels

```math
((x+y)\bmod 2,x,y),\qquad 0\le x\lt8,\quad 0\le y\lt4,
```

and column labels $`(i,j,k)`$ of multiplicity $`2+(-1)^{i+j+k}`$ for $`0\le i\lt4`$ and $`0\le j,k\lt2`$. Repeated labels are allowed here since the tables record only the three lowest digits.

Each pair of row labels is uniformly distributed over its two ranges, and the same holds on the column side. The row widths are $`(2,8,4)`$ and column widths $`(4,2,2)`$. The three starting ranks are $`4,2,4`$. For any of the six ordered pairs of distinct cuts, at least one of the two widths at the second cut divides the starting rank. Hence its side of rule 2 already contributes that rank.

Start with the first cut, so $`u=16`$ and $`v=8`$. The second cut has $`|X_j|=2`$, so rule 3 allows retaining one column class. The new rectangle has sizes 16 and 4. At the third cut the row intersections have size 4 and the column intersections have sizes 1 and 3. The floors give $`0+1\lt2`$. Thus no spectral pair can realize these three label tables, regardless of the remaining coordinates. The comparison concerns just these tests on the indicated cuts.

## Checks and scope

Run `python3 check_cuts.py` in the directory of this note with assertions enabled. The script tests all ordered pairs of the three specified cuts and the forced third step. It checks the two spectral examples by summing squared column-mask values over Galois conjugates using Ramanujan sums. A modified example checks rejection of a nonorthogonal matrix. These examples are separate from the proof.

Dutkay and Lai (<https://arxiv.org/abs/1301.0814>) discuss the bounded real-line problem and the cyclic reduction. Fu and Song (<https://arxiv.org/abs/2607.19858>) address rational spectra, and Li and coauthors (<https://arxiv.org/abs/2609.14026>) report the tiling-to-spectral implication for bounded sets. The other implication for general cyclic orders and the case of unbounded sets of finite measure remain outside this note. For recent finite results compare Tan and Zhang (<https://arxiv.org/abs/2610.02218>), Song and Wang (<https://arxiv.org/abs/2611.38476>), Uyar (<https://doi.org/10.5281/zenodo.25109611>) and Andersen (<https://doi.org/10.5281/zenodo.25637946>).
