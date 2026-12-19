# Exact classification for integer coefficient ratios

**Theorem.** Suppose one of the two nonzero integer coefficients divides the other. For $`ax+by=ax'+by'`$ on $`[n]`$, let $`r`$ be the ratio of the larger to the smaller absolute coefficient. The equation is common in the exact weighted sense of [Dong, Mani, Pham and Tidor, Definition 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=4) if and only if
```math
 r=1\quad\text{or}\quad r\ge5 .
```

The result is partial for [Question 11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=13), where divisibility is not assumed. The case $`r=1`$ is classical. The [first proof](PROOF.md) covers $`r=2,3`$ and $`r\ge16`$. The [periodic counterexample](RATIO-FOUR.md) covers $`r=4`$. Here we prove the remaining positive cases $`5\le r\le15`$ by a finite family of **exact matrix certificates**, with a proof that they control every sufficiently large length. This step is computer-assisted. The [replay](check_integers.py) uses just Python integers and rational numbers. A [second check](check_assembly.py) expands the entire auxiliary form in squared differences and tests each base insertion.

Normalize to $`a=1,\ b=r`$ in this remaining range. The main obstacle is that positivity for a smoothed kernel does not protect against perturbations on the lattice scale, as seen at ratio four. We use two different prefix sums. A short convolution transfers energy from one to the other so that, even after treating them as independent, a matrix with repeating blocks stays positive. We certify that matrix by cutting a single link and inserting as many copies as needed.

## 1. The auxiliary form

Write $`n=bN+s,\ 0\le s\lt b`$. Use the ordinary inner product on real sequences on $`\mathbb Z`$. All vectors on finite intervals in this section are extended by zero. Define
```math
 (H U)_i=\sum_{k=0}^{b-1}U_{i-k},\qquad
 T_L Z=2Z-Z_{\cdot-L}-Z_{\cdot+L},\qquad
 T=(1-s/b)T_N+(s/b)T_{N+1}.
```
Thus $`\langle Z,T_LZ\rangle=\sum_i (Z_i-Z_{i-L})^2`$. Write $`J=T_1/4`$. Use $`p=(x I+yJ+wJ^2)/100000`$, with the following integer coefficients. Let $`h`$ be the degree, either two or one. Write $`p_0=x/100000`$ for the value on constants.

| $`b`$ | $`x`$ | $`y`$ | $`w`$ |
| --- | --- | --- | --- |
| 5 | 21399 | −26765 | −10755 |
| 6 | 16945 | −24942 | 0 |
| 7 | 13479 | −19831 | 0 |
| 8 | 10933 | −16103 | 0 |
| 9 | 9000 | −13000 | 0 |
| 10 | 7600 | −11000 | 0 |
| 11 | 6400 | −9800 | 0 |
| 12 | 3100 | −1000 | 0 |
| 13 | 2740 | −900 | 0 |
| 14 | 2400 | −800 | 0 |
| 15 | 2150 | −800 | 0 |

For $`Z`$ supported on $`1,\ldots,n-1`$ and $`U,V`$ each supported on $`1,\ldots,n-b`$, set
```math
\begin{aligned}
 A(W)&=\|W\|^2+\tfrac b2\langle HW,pHW\rangle ,
 \\ E(Z,U,V)&= b\langle Z,(T-p)Z\rangle +A(U)+A(V)
 \\ &\quad+4\sum_{d=1}^N\big(Z_d(HU)_{bd}+Z_{n-d}(HV)_{bd}\big).
\end{aligned}
\tag{1}
```

**Certificate lemma.** For each of these $`b`$, some $`c_b>0`$ works for every sufficiently large $`N`$, every remainder $`s`$ and every triple of real vectors in (1), giving
```math
 E(Z,U,V)\ge c_b\big(\|Z\|^2+\|U\|^2+\|V\|^2\big).
 \tag{2}
```

We first use the lemma, proved in Sections 4–5.

## 2. Actual prefixes and totals

Use $`Q,D_1,D_2,F,M`$ from [Section 1 of the first proof](PROOF.md#1-the-quadratic-variation), and restrict to symmetric $`f`$ as justified there. Write $`m_i=\sum_{j\equiv i\bmod b}f(j)`$ over $`j\in[n]`$, using periodic indices for the $`b`$ residue totals. Put $`\mu^2=\sum_{i=1}^b m_i^2`$, so $`|M|\le\sqrt b\,\mu`$. Define
```math
 Z_i=F(i)-M/2\quad(1\le i\le n-1),\qquad
 U_i=\sum_{k\ge0}f(i-kb)-m_i/2\quad(1\le i\le n-b).
```
Both are zero elsewhere, with $`f`$ also zero outside its domain. By reflection $`Z_{n-i}=-Z_i`$ and $`U_{n-b+1-i}=-U_i`$, the latter because reflecting the terms through $`i`$ in one class gives the terms from $`n+1-i`$ on in the reflected class. In particular
```math
 \sum_{d=1}^N(HU)_{bd}=\sum_i U_i=0,\qquad \|Z-HU\|\le C_b\mu .
```
Indeed $`HU`$ sums the most recent centered prefix in each class. Only the first and last $`b-1`$ positions can omit a prefix, whose omitted value is then $`\pm m_i/2`$. Constants in all $`O_b`$ estimates depend only on $`b`$. Write $`B=\mu(\mu+\|Z\|+\|U\|)`$.

The distance identity for $`D_1`$ in [Section 3 of the first proof](PROOF.md#3-finite-grid-reductions-for-the-common-range) gives
```math
 D_1=(n-N/2)\mu^2+2\|U\|^2+\tfrac12\sum_{i=s+1}^b m_i^2 .
```
The last sum accounts for the complete prefixes at the end of the shorter classes.

For $`D_2`$, use window lengths $`L=N,N+1`$ with weights $`b-s,s`$. Extending the ordinary prefix by its two constant end values, the sum of squared differences at shift $`L`$ equals
```math
 \langle Z,T_L Z\rangle+2M\sum_{i=1}^L Z_i+LM^2/2.
```
Indeed the first $`L`$ differences use $`Z_i+M/2`$, and the final $`L`$ are their reflections. Hence
```math
 D_2=b\langle Z,T Z\rangle+2bM\sum_{i=1}^N Z_i+nM^2/2+O_b(B).
```
In the cross term of (1) of the first proof, we may replace $`F(bd)-M/2`$ by $`(HU)_{bd}`$ with error $`O_b(B)`$ in the quadratic form, including $`bd=n`$ when $`s=0`$. Only a bounded number of samples incur errors, each $`O_b(\mu)`$. Thus the cross term, including the zero difference, is
```math
 8\sum_{d=1}^N Z_d(HU)_{bd}-4M\sum_{d=1}^N Z_d+2NM^2+O_b(B).
```

When $`V=-U`$, the last line of (1) is exactly the sum of products just displayed, with coefficient 8. The contributions involving $`p`$ cancel up to $`O_b(B)`$, since $`p`$ has bounded norm and $`\|Z-HU\|\le C_b\mu`$. Putting the estimates together,
```math
\begin{aligned}
 Q(f)={}& E(Z,U,-U)+(b-2)M\sum_{d=1}^N(Z_d-Z_{n-d})
 \\ &+N(b/2+2)M^2+(n-N/2)\mu^2+O_b(B).
\end{aligned}
\tag{3}
```

## 3. Removing the linear term in the prefixes

Let $`D_b`$ be the $`b`$-by-$`b`$ tridiagonal matrix with diagonal $`2-p_0`$ and neighbors $`-1`$. Put $`e=(1,0,\ldots,0,-1)^T`$. The [rational tridiagonal calculation](check_integers.py) checks
```math
 D_b>0,\qquad v=D_b^{-1}e,\qquad
 (b-2)^2 e^T v\lt 2b(b+4).
 \tag{4}
```
Define $`R_{qN+d}=v_{q+1}`$ for $`0\le q\lt b,\ 1\le d\le N`$, truncating to $`1,\ldots,n-1`$ and putting zeros elsewhere. On that support, $`(T-p)R`$ equals the indicator of the first $`N`$ positions minus that of the last $`N`$, except at $`O_b(1)`$ positions with bounded error. Indeed outside a fixed neighborhood of each block boundary, shifting by $`N+1`$ or by $`N`$ visits the same block and $`p`$ acts by $`p_0`$, giving the calculation $`D_bv=e`$. It follows that
```math
 \langle R,(T-p)R\rangle=N e^T v+O_b(1).
```
Also $`\sum_{d=1}^N(R_d-R_{n-d})(HU)_{bd}=O_b(\|U\|)`$, since the coefficient is constant up to $`O_b(1)`$ exceptions and the sample sum vanishes.

Put $`Z'=Z+(b-2)MR/(2b)`$. Expanding (1) in (3) now yields
```math
 Q(f)= E(Z',U,-U)
 +N\left(\tfrac b2+2-\tfrac{(b-2)^2}{4b}e^Tv\right)M^2
 +(n-N/2)\mu^2+O_b(B).
```
The parenthesis is positive by (4). Since $`\|R\|=O_b(\sqrt N)`$,
```math
 B=O_b\big(\sqrt N\,\mu^2+\mu(\|Z'\|+\|U\|)\big)
   =o\big(N\mu^2+\|Z'\|^2+\|U\|^2\big)
```
uniformly, interpreting this as a bound by $`O_b(N^{-1/2})`$ times the latter expression, including when all terms vanish. Thus (2) gives $`Q(f)\ge0`$ for all sufficiently large $`N`$. The quartic form is nonnegative, proving the theorem once the lemma is established.

## 4. Inserting a repeating block

We specify exactly how the finite matrix calculation proves the certificate lemma.

Use cyclic column numbers $`1,\ldots,N`$ with residue zero represented by $`N`$. For every $`i`$, place $`Z_i`$ in column $`i\bmod N`$. For every $`j`$ put $`d=\lceil j/b\rceil`$, and place $`U_j`$ in column $`d`$ and $`V_j`$ in column $`n-d\bmod N`$. Within each column order first the $`Z`$'s, then the $`U`$'s, then the $`V`$'s, in increasing subscript within each type.

* All couplings in (1) join columns at cyclic distance at most $`h`$. For $`Z`$, the shifts are $`0,\pm N,\pm(N+1)`$ and displacements at most $`h`$. The mixed terms are within a column. For $`U,V`$, the width of $`H^TpH`$ is $`b-1+h`$, so the block numbers differ by at most $`h`$.
* Columns $`s+1,\ldots,N-1`$ are regular, with exactly $`b`$ entries of each type. In column $`k`$ in this range, the $`Z`$'s have subscripts $`qN+k,\ 0\le q\lt b`$. The $`U`$'s are the complete block $`k`$, and the $`V`$'s the complete block $`N+s-k`$, where block $`d`$ has subscripts $`b(d-1)+1,\ldots,bd`$.
* Away from the cyclic join and the incomplete blocks, the coefficients depend only on the local column difference and the labels within the columns. For $`Z`$ a forward shift by $`N`$ increments $`q`$, and a shift by $`N+1`$ increments both $`q`$ and the column. A shift by $`1`$ increments just the column. At a wrap the column returns from $`N`$ to 1 and $`q`$ gets an extra increment. The $`U`$ and $`V`$ block numbers move in opposite directions, with no coupling across the ends of either underlying sequence. The mixed terms in a regular column use $`q=0`$ and $`q=b-1`$ respectively. These rules are independent of $`N`$.

For each $`b,s`$, take the $`h`$ base lengths
```math
 N=s+2h+2+j,\qquad 0\le j\lt h.
```
Cut between columns $`s+h`$ and $`s+h+1`$. Let $`l,r`$ be the vectors in the $`h`$ columns on each side, taken in increasing column order. Their two identical diagonal blocks are denoted by $`A`$, and their off-diagonal block, in the order left to right, by $`B_0`$. Thus the corresponding terms in $`E`$ are
```math
 l^T A l+2l^T B_0 r +r^T A r.
```
Here $`A`$ is a matrix local to this argument.

Increasing $`N`$ by $`h`$ inserts $`h`$ regular columns into the cut. All couplings crossing the cut pass between the indicated two groups because of the bandwidth. No coupling between them goes the other way around the circle, since $`N-(2h-1)>h`$. The rest of the form is unchanged after relabeling. In detail, keep the columns through $`s+h`$ fixed and shift all later columns forward by $`h`$. The wrap rule for $`Z`$ is unchanged, with identical rows $`q`$ present in each retained column. For $`U`$ the last blocks shift forward, keeping the partial block at the end. For $`V`$ the complete blocks run in reverse column order from column $`s-1`$ cyclically down to column $`s+1`$, followed by the possible partial block at column $`s`$ (with column indices read modulo $`N`$). Their order and their distances in blocks are unchanged except across the insertion. Thus if $`t`$ groups are inserted the only change is to replace the single link by a chain with vertices $`l,z_1,\ldots,z_t,r`$, diagonal block $`A`$ on the new vertices, and off-diagonal block $`B_0`$ on every edge.

The finite tests find a symmetric matrix $`P`$ such that both of the following matrices are positive definite.

1. The edge matrix
```math
 \begin{pmatrix}P&B_0\\ B_0^T&A-P\end{pmatrix}.
```
2. The base matrix of (1) with the edge matrix subtracted on $`l,r`$. This removes the link, leaving blocks $`A-P,P`$ there.

For any $`t\ge0`$, add one copy of the edge matrix per edge to the second form. Each new vertex receives $`(A-P)+P=A`$, and the original endpoints regain their full diagonal blocks. Every variable occurs in at least one positive definite summand. The least eigenvalue among this finite family of positive definite matrices therefore gives a single positive lower bound valid for all lengths constructed this way. The $`h`$ consecutive base lengths cover all sufficiently large $`N`$ by these insertions.

## 5. Exact positive definiteness tests

Run `python3 -I -B -O check_integers.py`. The [program](check_integers.py) multiplies (1) by $`D=10^{12}`$. All entries are then integers, including the off-diagonal entries for the mixed terms, which are $`2D`$. In `assemble`, the diagonals of $`H^TpH`$ are the convolution of the diagonals of $`p`$ with the triangle $`(b-|d|)_+`$. In `split`, repeated elimination in doubled paths, with a small downward shift of the diagonal blocks, suggests the integer matrix representing $`DP`$. The suggestion needs no convergence or accuracy assumption. The program directly tests the two matrices in Section 4 with this split.

For precision, `eliminate` uses a one-sided rounding rule. If its current positive pivot is $`d`$, with off-diagonal row $`a`$ and remaining matrix $`C`$, the exact Schur complement is $`C-aa^T/d`$. For each entry subtract $`\lfloor a_i a_j/d\rfloor`$ instead. The error is symmetric, has entries in $`[0,1)`$, and is supported on the square of the support of $`a`$. Its operator norm is at most the support size by the row-sum bound. Subtracting that size from each affected diagonal gives a lower bound for the exact Schur complement in the positive semidefinite order. Positive pivots throughout therefore certify strict positive definiteness by backward induction. The test uses arbitrary-precision integer arithmetic. The mass calculation (4) uses exact fractions.

The check covers all 110 pairs $`(b,s)`$ and 115 base lengths, including both parities when $`b=5`$. The largest base matrix has dimension 821. This proves the certificate lemma and finishes the classification under the divisibility assumption.

[Overview](README.md) · [Scope and checks](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1871)
