# The sharp quantum Schrijver constant in order three

**Written proof for the first part of [Eriksson, Problem 8.2, page 19](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/ARR-2026-3CBHQHXKXX9VPRWM-v1.pdf#page=19).** The infimum is $`7/4`$. The [cyclic construction](principal-minors.md) answers the second question on asymptotic sums of squared principal minors. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1708)

Let $`A_1,A_2,A_3`$ be Hermitian positive semidefinite matrices of order three, each of trace one, summing to $`I`$. Use $`D(X_1,X_2,X_3)=[z_1z_2z_3]\det(\sum z_i X_i)`$. Then
```math
 D\big((A_i(I-A_i))_i\big)\ge\frac74\prod_i\det(I-A_i).
```
The source proves $`4/3`$ for arbitrary triples and $`7/4`$ for triples of rank-two matrices. We keep track of the full-rank contribution through the adjugates. This replaces the trace completion in [Theorem 1.5(a)](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/ARR-2026-3CBHQHXKXX9VPRWM-v1.pdf#page=14).

## A cyclic trace

Assume $`q_i=\det(I-A_i)\gt0`$. Otherwise the result follows from nonnegativity by the rank-one expansion of the mixed discriminant. Put
```math
 s_i=\frac{\det A_i}{q_i},\quad
 R_i=\frac{\mathrm{adj}(A_i)}{q_i},\quad
 M_i=\frac{A_i(I-A_i)}{q_i}.
```
For eigenvalues $`a,b,c`$ of $`A_i`$ we have
```math
 q_i=(a+b)(b+c)(c+a)=ab+bc+ca-abc\ge8abc.
```
Since $`a(1-a)+bc=ab+bc+ca`$, it follows that
```math
 0\le s_i\le1/8,\quad
 A_i R_i=R_i A_i=s_i I,\quad
 \mathrm{tr}\,R_i=1+s_i,\quad
 M_i=(1+s_i)I-R_i .
```
These identities also hold at rank two. For trace-one matrices $`W_i`$, expansion gives
```math
 D(I-W_1,I-W_2,I-W_3)=2-2\Re\mathrm{tr}(W_1W_2W_3)
```
when the matrices are Hermitian. Indeed, the linear and constant terms cancel, and the quadratic and cubic terms are $`3-\sum_{j\lt k}\mathrm{tr}(W_jW_k)`$ and $`-1+\sum_{j\lt k}\mathrm{tr}(W_jW_k)-2\Re\mathrm{tr}(W_1W_2W_3)`$. Apply this with $`W_i=R_i/(1+s_i)`$ to get
```math
 \tfrac12 D(M_1,M_2,M_3)=\prod_i(1+s_i)-\Re\mathrm{tr}(R_1R_2R_3).
 \tag{1}
```

The key identity is
```math
 G:=\mathrm{tr}(R_1 A_3 R_2 A_1 R_3 A_2)
 =\mathrm{tr}(R_1R_2R_3)-\sum_{\mathrm{cyc}}s_i\mathrm{tr}(R_jR_k)+3s_1s_2s_3.
 \tag{2}
```
Here the cyclic sum has three terms. For a direct verification replace $`R_1A_3R_2`$ by $`R_1R_2-s_1R_2-s_2R_1`$. The last two terms contribute
```math
 -s_1s_2\mathrm{tr}\big(R_3(A_1+A_2)\big)=-s_1s_2\mathrm{tr}(R_3)+3s_1s_2s_3.
```
In the first term replace $`R_2A_1R_3`$ by $`R_2R_3-s_2R_3-s_3R_2`$. It gives
```math
 \begin{aligned}
 \mathrm{tr}(R_1R_2R_3 A_2)-s_2\mathrm{tr}(R_1R_3 A_2)-s_3\mathrm{tr}(R_1R_2 A_2)
 \\ =\mathrm{tr}(R_1R_2R_3)-\sum_{\mathrm{cyc}}s_i\mathrm{tr}(R_jR_k)+s_1s_2\mathrm{tr}(R_3),
 \end{aligned}
```
by $`A_2=I-A_1-A_3`$ in the first two traces and $`R_2A_2=s_2I`$ in the last. This proves (2) without commuting factors belonging to distinct indices.

## The estimate

By cyclicity, $`G`$ is the trace of the product of the three matrices
```math
 A_2^{1/2}R_1A_3^{1/2},\qquad A_3^{1/2}R_2A_1^{1/2},\qquad A_1^{1/2}R_3A_2^{1/2}.
```
Its modulus is at most the product of their Frobenius norms by Cauchy–Schwarz and submultiplicativity. For each factor,
```math
 \begin{aligned}
 \|A_j^{1/2}R_i A_k^{1/2}\|_F
 &\le \|A_j^{1/2}R_i^{1/2}\|_F\,\|R_i^{1/2} A_k^{1/2}\|_F
 \\ &\le \tfrac12\mathrm{tr}\big(R_i(A_j+A_k)\big)
 =\tfrac12(1-2s_i).
 \end{aligned}
```
Thus $`|G|\le\prod_i(1-2s_i)/8`$. Also $`\mathrm{tr}(R_jR_k)\le(1+s_j)(1+s_k)`$ by positivity. Write $`S=\sum_i s_i`$, $`T=\sum_{j\lt k}s_js_k`$, $`P=s_1s_2s_3`$. Substituting (2) into (1) now gives
```math
 \begin{aligned}
 \tfrac12 D(M_1,M_2,M_3)
 &\ge \prod_i(1+s_i)-\tfrac18\prod_i(1-2s_i)
 -\sum_{\mathrm{cyc}}s_i(1+s_j)(1+s_k)+3P
 \\ &=\tfrac78+\tfrac14S-\tfrac32T+2P
 \ \ge\ \tfrac78+\tfrac1{16}S+2P.
 \end{aligned}
```
The last step uses $`2T=\sum_i s_i\sum_{j\ne i}s_j\le S/4`$. In particular the ratio exceeds $`7/4`$ whenever at least one matrix has full rank.

## Sharpness

Here is a rational parametrization of the symmetric rank-two family in [Theorem 1.6(c), page 17](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/ARR-2026-3CBHQHXKXX9VPRWM-v1.pdf#page=17). For an integer $`h\ge1`$ take $`u=(h,1,1)^t`$, $`v=(0,1,-1)^t`$ and
```math
 A_1=\frac{uu^t+(2h+1)vv^t}{(h+2)^2}.
```
Use the two cyclic coordinate shifts for $`A_2,A_3`$. The numerator has trace $`(h+2)^2`$ and off-diagonal entries above the diagonal $`h,h,-2h`$, giving the two balance conditions. All three matrices have rank two. Their $`R_i`$ are projections onto the kernel lines, spanned by $`(-2,h,h)^t`$ and its shifts. The pairwise inner products after normalization are $`(h^2-4h)/(2h^2+4)`$. Hence (1) gives
```math
 D(M_1,M_2,M_3)=2-2\left(\frac{h^2-4h}{2h^2+4}\right)^3
 \ \longrightarrow\ \frac74.
```

## Checks and provenance

The question is the first part of Problem 8.2 in the [8 December 2026 v1 manuscript](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/). The stronger source result on triples of rank-two matrices already supplies sharpness. The contribution here is the lower bound covering arbitrary mixtures of ranks. The [venue audit](AUDIT.md) applies to the same source. On 12 December we also checked the current branches, reservations, issues, PRs, formal libraries, DataCite, Palomar, Hexagon and indexed literature by author, identifier, sharp ratio, rank-two floor and principal-minor formulations. We found no prior full order-three bound. Some citation queries throttled. These checks do not establish priority.

The [script](check_sharp_three.py) uses the [integer-pair matrix operations](check_bounds.py) to verify the complex identity before taking real parts, the norm bound and the final inequality by independent coefficient extraction. Run `python3 -I -B check_sharp_three.py` in this directory. All 24 complex triples had nonreal cyclic trace. Six members of the sharp family and two further triples of mixed ranks passed. This is an author check. No independent review or Lean formalization.
