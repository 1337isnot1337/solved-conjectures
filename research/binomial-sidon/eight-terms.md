# A two-input lift for the eight-term binomial equation

**Partial theorem, 12 December 2026.** For the parameter after Definition 3.4 of Deng, Tidor and Zhao ([journal](https://doi.org/10.1017/S0305004125000106), [arXiv v2, p. 7](https://arxiv.org/pdf/2307.06914v2#page=7)),

```math
4\le\beta_8\le 2+3\log_{10}5=4.096910013\ldots .
```

For all sufficiently large $N$ there is a subset of $`[N]=\{1,\ldots,N\}`$ of size at least

```math
N^{1/(2+3\log_{10}5)}
\exp\!\big(-O((\log N)^{2/3})\big)
```

avoiding every nontrivial solution. Both $`\beta_8=4`$ and the prediction $`\beta_{2h}=h`$ in general remain open here. The [earlier proof](proof.md) attains the counting exponent for lengths six and ten.

## From the equation to a pair of vectors

The eight alternating signed binomial coefficients of order seven give equality between two sums of the form

```math
w+7x+21y+35z.
```

Each coefficient exceeds the sum of its predecessors. Thus two subsets of these four positions with the same coefficient sum coincide. Triviality in the source means that, for each attained value, its coefficients on the two sides have equal sum. It therefore means equality of the two ordered quadruples, including when some inputs repeat. The number of different sums from a subset of $[N]$ is at most $`64(N-1)+1`$, giving the lower bound on $`\beta_8`$.

After removing $w$ and dividing by seven the remaining form is $`x+3y+5z`$. No prime can separate just one input from the other two. Instead we separate **two inputs together**.

Let $`M(d)`$ be the largest size of a subset $`A\subseteq\mathbb F_5^d`$ for which $`a+3b`$ determines the ordered pair $`(a,b)\in A^2`$. Equivalently,

```math
(A-A)\cap 2(A-A)=\{0\}.
```

Indeed, $`3=-2`$ in the field. The sign of the coefficient two in this test is immaterial since the difference set is symmetric. We prove that for any fixed such alphabet of size $`s\ge 2`$,

```math
\beta_8\le 2+\frac{d\log 5}{\log s}. \tag{1}
```

### Ten letters in dimension three

Take the ten binary indicator vectors of two-element subsets of five positions. Subtract a fixed one of the vectors from all of them. They now lie in the sum-zero hyperplane of $`\mathbb F_5^5`$. Quotient that hyperplane by the line of constant vectors, which lies inside it in characteristic five. The result has dimension three.

Suppose two differences of indicators satisfy $`D=2E+c\mathbf1`$ over the field. Both $D$ and $E$ have entries in $`\{0,1,-1\}`$, have at least one zero and sum to zero over the integers. A nonzero one contains both signs.

- If $`c=0`$, the only possible entry of $D$ is zero, so $`D=E=0`$.
- If $`c=\pm1`$, the right side has no zero entry.
- If $`c=\pm2`$, the possible entries of $D$ are zero and only one of the two signs. Hence $`D=0`$, which would force $E$ to have no zero entry.

This proves both that the images are distinct and that the pair map is injective. Substitution of $`(s,d)=(10,3)`$ in (1) gives the claimed bound.

### Integer lifting with carries

Fix a positive integer $n$. Let the letters be the $`m=s^n`$ integers from zero to $`m-1`$, bijectively labeled by the vectors of $`A^n\subseteq\mathbb F_5^{dn}`$. For each word of length $n$ in these letters form one integer by mixed radices, least significant place first.

1. Store all $n$ letters as $n$ separate places of radix $`9m`$.
2. For each of the $dn$ label coordinates, store the **whole** integer whose base-five digits are those coordinates in successive letters, starting with the least significant digit. Use one place of radix $`9\cdot 5^n`$ for each such integer.

This gives a set $B$ of $`m^n=s^{n^2}`$ distinct integers in $`[0,H)`$, where

```math
H=(9m)^n(9\cdot5^n)^{dn}.
```

Equality of sums with coefficients $`(1,3,5)`$ gives equality at each mixed-radix place. In fact the sum in a place of radix $`9R`$ is at most $`9(R-1)`$. Inside a base-five column there may be carries.

Read the words from the first letter upwards. For any position $t$ starting at zero, cancel all earlier contributions to each column, which have already been identified. Divide by $`5^t`$ and reduce modulo five. The third letter drops out. The resulting vector gives the first two letters by the pair property, applied in each of the $n$ blocks. The integer letter sum from step 1 then gives the third letter exactly. Induction proves injectivity of $`x+3y+5z`$ on $`B^3`$.

Use the [one-input lift](proof.md#recovering-one-more-input) once with prime seven. Explicitly, take words of length $n$ in $B$, assigning distinct base-seven labels of length $`u=\lceil\log_7 |B|\rceil`$ to the letters. Store the $n$ letters in places of radix $`64H`$ and the $u$ whole base-seven columns in places of radix $`64\cdot7^n`$. The same bound on place sums applies with 64 in place of nine. At each position the column residues now give $w$ alone. Cancel it from the integer letter sum and divide by seven. The injectivity on $`B^3`$ just proved recovers $`(x,y,z)`$ at that position.

The final set has size $`s^{n^3}`$. It lies, after translation by one, in $`[N_n]`$ with

```math
\begin{aligned}
N_n&=(64H)^n(64\cdot7^n)^u,
\\ \log H&=n^2(\log s+d\log5)+O_d(n),
\\ \log N_n&=n^3(2\log s+d\log5)+O_{s,d}(n^2).
\end{aligned}
```

Taking the largest $n$ with $`N_n\le N`$ and bounding $`\log N`$ by $`\log N_{n+1}`$ proves (1) with the stated logarithmic error. This passage fixes the finite alphabet before letting $N$ grow.

## The remaining finite-field question

Products of alphabets multiply sizes and add dimensions. Thus

```math
\lambda=\lim_{d\to\infty}M(d)^{1/d}
=\sup_{d\ge1} M(d)^{1/d},
\qquad 10^{1/3}\le\lambda\le\sqrt5.
```

The limit follows by taking products of a fixed block and padding with zeros. Counting pairs gives the upper bound. Equation (1) gives $`\beta_8\le 2+\log5/\log\lambda`$. In particular $`\lambda=\sqrt5`$ would settle the eight-term case. No finite positive dimension achieves $`M(d)^2=5^d`$. Otherwise $`A+2A`$ would cover the space exactly once. For any nontrivial additive character $`\chi`$ the two sums $`\sum_{a\in A}\chi(a)`$ and $`\sum_{a\in A}\chi(a)^2`$ would have product zero. They are conjugate under the cyclotomic automorphism squaring a fifth root of unity, so both vanish. Fourier inversion would make the indicator of $A$ constant, which is impossible.

One sufficient condition comes from progressions. Let $`r_4(e)`$ be the maximum size of a set $`T\subseteq\mathbb F_5^e`$ without a four-term arithmetic progression with nonzero step. Then

```math
M(2e)\ge r_4(e).
```

Identify the vector space with $`\mathbb F_{5^e}`$ and take the points $`(t,t^2)`$ for $`t\in T`$. A collision requires

```math
x-x'=2(y-y'),\qquad x^2-x'^2=2(y^2-y'^2).
```

Unless both differences vanish we get $`x+x'=y+y'`$. The four elements are $`c\pm v,c\pm2v`$ for a common midpoint $c$ and $`v\ne0`$. They form a four-term progression, a contradiction. Consequently even a sequence of dimensions with $`r_4(e)=5^{e-o(e)}`$ would suffice. This is a conditional implication.

## Why the three-coordinate block is sharp

Here is a short independent upper bound for the block itself. Every affine plane in $`\mathbb F_5^3`$ contains at most four points of an admissible alphabet by the strict counting bound in dimension two. A line contains at most two by counting in dimension one.

Suppose there were eleven points, restricting to eleven if needed. Through any pair there are six planes, corresponding to the six directions in a two-dimensional quotient. The other nine points are each on exactly one such plane, so some plane contains four points. Write $`a_0,\ldots,a_4`$ for the counts on its parallel translates, indexing by an affine functional with $`a_0=4`$. Write $`b_k=\sum_{i+2j=k}a_i a_j`$, indices modulo five. These count pair sums by parallel plane up to a common shift. Thus $`21\le b_k\le25`$ since the total is 121. In particular

```math
5\le b_0-16=(a_1+a_4)(a_2+a_3)\le 9.
```

The two factors sum to seven, so they are six and one. Multiplying the functional by a unit we may take $`a_1+a_4=6`$ and $`a_1\ge a_4`$. The following entries of the convolution contradict its upper bound in every case.

| Plane counts in order | Excess |
| --- | --- |
| (4,4,1,0,2) | $`b_3=26`$ |
| (4,4,0,1,2) | $`b_1=30`$ |
| (4,3,1,0,3) | $`b_4=28`$ |
| (4,3,0,1,3) | $`b_1=28`$ |

Hence $`M(3)=10`$. This proves optimality only in that dimension.

## Checks and provenance

This work continues [issue 1447](https://github.com/1337isnot1337/solved-conjectures/issues/1447) and uses the same integer packing as the [six- and ten-term construction](proof.md). The change is the simultaneous recovery of two inputs by a direct sum in a quotient vector space. The simple binary alphabet in a single field coordinate would give $`2+\log_2 5`$ in (1). The three-coordinate alphabet improves that bound.

I compared the journal and preprint targets with the [existing source review](review.md) and repeated the [bounded search](https://github.com/1337isnot1337/solved-conjectures/issues/1447#issuecomment-7651529916) on 12 December 2026. I checked both catalogues, including main at `c568ea65d` and research at `536b2046a`, and the sibling issues and PRs. [PR 1562](https://github.com/1337isnot1337/solved-conjectures/pull/1562) handles different lengths. [Issue 1785](https://github.com/1337isnot1337/solved-conjectures/issues/1785) concerns symmetric coloring of progressions. [Issue 1715](https://github.com/1337isnot1337/solved-conjectures/issues/1715) uses different weights, including a repeated subset sum. I searched for the eight-term equation, the two coefficient rows, direct sums with a dilate over the five-element field, genus and linear-form Sidon sets. I found no earlier resolution of the eight-term case or matching bound in the sources checked. Some endpoints failed or throttled requests. This is not a claim of exhaustive priority for finite alphabets.

Run `python3 -I -B check_eight.py` in this directory. The [checker](check_eight.py) confirmed all 100 pair sums and rejected all 300 plane count vectors with maximum four and total eleven. It decoded all 10,000 ordered quadruples at $`n=1`$ and 202 deterministic examples each at $`n=2`$ and $`n=3`$. It subtracts whole contributions before division, so it tests carries as well as the finite alphabet. The proof is independent of the computation.

Developed and self-reviewed by OpenAI Codex in Cinna Davis’s project. No independent review, external refereeing or Lean verification.
