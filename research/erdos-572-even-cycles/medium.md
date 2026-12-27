# Arbitrary columns at five further odd orders

**Theorem.** For $`q\in\{49,121,125,169,243\}`$ and every function $`g:\mathbb F_q^2\to\mathbb F_q`$, the graph on two copies of $`\mathbb F_q^4`$ with incidence equations

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g(x,y)
```

contains a simple eight-cycle. Together with the [order-nine and order-27 argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/small.md), the [characteristic-five theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/four.md) and the [ternary theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/ternary.md), this covers all proper odd extension fields of order below 289.

The proof uses an [integer calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/pair_check.py) on possible exponents, followed by a separate argument at order 243. These are finite cases of the [first-coordinate lift question](https://doi.org/10.5281/zenodo.25618738). The general extension question and [Erdős problem 572](https://www.erdosproblems.com/572) remain open.

## 1. Selecting a point power

Assume no simple eight-cycle exists. Write $`q=p^m`$, $`d=(p-1)/2`$, $`L=(q-1)/2`$ and $`P_i=p^i`$ for $`0\le i\lt m`$. Use reduced polynomials in both variables, of degree at most $`q-1`$ in each. Subtract a fixed reference column $`g(x,y_0)`$ by changing the last point coordinate. Each remaining column with $`y\ne y_0`$ is planar by the alternating paths in the [small-order argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/small.md). Thus every remaining point power $`x^n`$ has digit sum at most

```math
md+\mathbf1_{m\ne2}.
```

For $`m=2`$ this is the lemma there. In general it follows from the [degree bound for planar functions](https://arxiv.org/abs/2407.04570v2), or from the same inversion calculation with $`md+2`$ differences, since the character sums with nonzero output frequency have order $`md`$ at $`\zeta-1`$. In passing from prime-field coordinates to field powers, every carry decreases digit sum.

Ordinarily we select $`N`$ of maximum digit sum among point powers with nonconstant coefficient, breaking ties by largest ordinary exponent. Let $`a(Y)`$ be its coefficient. Call an exponent **eligible** if some digit is greater than $`d+1`$ or at least two digits are greater than $`d`$. By the [simultaneous restriction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/leading-pair.md), $`N`$ is eligible, $`a`$ has degree at most $`q-2`$, and the maximum of its support in every cyclic digit order is eligible. This last assertion uses weights $`p^i+\epsilon`$ in the respective order with a sufficiently small positive $`\epsilon`$.

There is an extra choice available at $`q=243`$. First use the [ternary theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/ternary.md) to obtain a point exponent with at least three twos. Apply a common output Frobenius to move one of those twos to the highest position. This is a change of the last coordinates on both sides. **Now select the largest ordinary point exponent** $`N`$. Its top digit is two and $`N>2\cdot3^{m-1}`$. We justify applying the same restrictions to this choice.

For either selection we may extract the reduced coefficient of $`U^{2N-K}V^K`$ in both quadratic path moments of the [leading digit argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md) for every $`K`$ with digits $`k_i`$ satisfying

```math
\max(0,2n_i-p+1)\le k_i\le\min(2n_i,p-1),
\qquad N=\sum_i n_iP_i.
\tag{1}
```

With the first selection this is precisely the digit-sum argument there. With the second, the required ordinary total degree is $`2N`$, so only two copies of the largest power can contribute, with no reduction. In either case the digit sums in the two variables total twice that of $`N`$, prohibiting even internal carries. Also $`a`$ has sum zero by the alternating-path argument, as $`N`$ is nonlinear.

If the second selection had only one two, it would also have a digit one. The two extractions at $`K=2P_i`$ and $`K=2P_i+2P_j`$ for these two positions give exactly the contradiction in the characteristic-three part of the leading digit argument, which uses only (1) and the zero sum. Thus $`N`$ is eligible. The proof of the simultaneous restriction for the direction variable subsequently uses only these extracted identities for (1), eligibility of $`N`$ and the zero sum. It therefore still gives eligibility of each cyclic maximum of $`a`$. For the same reason the [direction-variable proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/dual.md) gives that each such maximum, when written in its own digit order, exceeds $`L`$. We explain the rotations below.

## 2. Two tests at each direction power

Use the [two path lists](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/unrestricted.md) with nonzero parameter $`s`$, starting first coordinate $`U`$, and arbitrary field parameters $`V,M,R`$. The first has directions $`M+Rs,M+Rt`$ and steps $`\tau V,(1-\tau)V`$, with $`C`$ nonsquare, $`t=C/s`$, $`\tau=-t/(s-t)`$. Subtract the displacement along $`M`$. The second has directions $`M+Rs,M-Rs`$ and steps $`V/(2s),-V/(2s)`$. Its common displacement in the first three coordinates is $`(0,RV,2MRV)`$. At $`R=0`$ or $`V=0`$ both last-displacement lists vanish. Hence in both families the quadratic moment vanishes on the full grid, with associated bilinear form

```math
\mathcal B(B,D)=\sum_{s\ne0} B_sD_s+
\left(\sum_{s\ne0}B_s\right)\left(\sum_{s\ne0}D_s\right).
```

Take the coefficient specified by (1). Each summand uses positive indices $`j,k`$ with $`j+k=K`$, with no carries, weighted by $`\binom Nj\binom Nk`$. At index $`j`$ the two respective lists are

```math
\tau^j(a(M+Rs)-a(M+Rt))+a(M+Rt)-a(M),
\quad
(2s)^{-j}(a(M+Rs)-a(M-Rs)).
```

Raising these identities to $`p^i`$ rotates the digits of $`j,k,N,K`$ by $`i`$ positions and replaces the coefficient function by $`a^{p^i}`$. The binomial factors are unchanged modulo $`p`$ by the digit rule. The family of splits (1) rotates bijectively. The positive exponents of the coefficient function also rotate, by multiplication by $`p^i`$ modulo $`q-1`$. This occurs **after** extraction in $`U,V`$, so no maximality of the rotated point exponent is needed. In particular the direction-variable argument from (1) applies to every rotation.

In one such ordering, denote the rotated point exponent again by $`N`$, and take $`A`$ to be the largest ordinary power of the rotated coefficient. Now take the coefficient of $`M^{2A-H}R^H`$ for even $`H`$ with

```math
2\le H\le q-1,\qquad 0\le 2A-H\le q-1.
\tag{2}
```

Only two copies of $`A`$ enter by total degree. Use all positive $`r,l`$ with $`r+l=H`$, weighted by $`\binom Ar\binom Al`$. We also use a smaller family with (1) imposed on $`A,H`$ in place of $`N,K`$. These splits have no carries in either variable and may therefore be rotated back to a common reference order. For the full family (2) internal carries must be allowed, and the calculation is done in the given ordering.

After cancelling the nonzero square of the leading coefficient, the two tests require

```math
\sum_{j+k=K,\ r+l=H}
\binom Nj\binom Nk\binom Ar\binom Al
\mathcal B(B_{j,r},B_{k,l})=0
\tag{3}
```

for each of the following choices, always with positive indices.

```math
E_{j,r}(s)=t^r+\tau^j(s^r-t^r),
\qquad
J_{j,r}(s)=(1-(-1)^r)2^{-j}s^{r-j}.
```

### Integer formulas

For the second list the value of the pairing, omitting the common nonzero factor $`-4/2^K`$, is

```math
[r\text{ odd}]\,[H=K]\,[r\ne j].
```

Indeed $`r,l`$ have the same parity. The sum of products requires $`H-K`$ divisible by $`q-1`$, hence zero. The product of sums cancels it exactly when $`r=j`$, $`l=k`$.

For the first list use $`h=H/2`$, $`u=s^2/C`$ and

```math
I(i,e)=\sum_{s\ne0}\tau^i u^e
=(-1)^{b+i}\left(\binom{c+L}i-\binom ci\right)-(-1)^b[c=0],
\qquad e=bL+c,\quad 0\le c\lt L .
```

This is (2) of the [fourth-power calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/four.md), valid also for $`i=0,q-1`$. Set $`Z(j,r)=0`$ for odd $`r`$ and otherwise set

```math
Z(j,r)=I(0,-r/2)+I(j,r/2)-I(j,-r/2).
```

For even $`r`$ this is the sum of $`E_{j,r}`$ divided by $`C^{r/2}`$. For odd $`r`$ the sum vanishes by negation. Expanding the product and using $`st=C`$ gives

```math
\begin{aligned}
C^{-h}\mathcal B(E_{j,r},E_{k,l})={}&I(0,-h)+I(j,r-h)-I(j,-h)\\
 &+I(k,l-h)-I(k,-h)\\
 &+I(K,h)-I(K,r-h)-I(K,l-h)+I(K,-h)\\
 &+Z(j,r)Z(k,l).
\end{aligned}
```

These two formulas suffice to evaluate (3) modulo $`p`$ with integers.

## 3. Consistency across cyclic orders

Run `python3 pair_check.py` in the directory of the [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/pair_check.py) with ordinary Python 3. It uses the standard library. For each eligible point exponent within the bound of Section 1, use one representative up to rotation. The coefficient support in these coordinates is unknown.

1. Enumerate eligible direction exponents from $`1`$ through $`q-2`$. Keep as possible maxima only those passing (3) for the smaller family without carries, in the representative order. This is a valid common test for the maxima from every rotation by Section 2.
2. For each rotation, rotate these candidates together with the point exponent. Keep as allowed maxima in that order only those above $`L`$ passing (3) for the full family (2).
3. Start with **all** positive direction exponents from $`1`$ through $`q-2`$ as possible members of the support. In each order, intersect the current set in that order with the allowed maxima for that order. Remove every support candidate greater than the largest member of the intersection, removing all if it is empty. Repeat to stability.

The process preserves every actual positive support term. Inductively, the true maximum in a given order would still be in the set and would be among the allowed maxima. The upper bound used to remove terms is therefore at least that large. Since the coefficient function is nonconstant, an empty set rules out the point exponent.

| Field order | Point representatives | Initial eligible direction powers | Point representatives with nonempty final set |
| --- | --- | --- | --- |
| 25 | 1 | 9 | none |
| 49 | 3 | 24 | none |
| 81 | 5 | 32 | none |
| 121 | 10 | 72 | none |
| 125 | 12 | 70 | none |
| 169 | 15 | 105 | none |
| 243 | 16 | 130 | 62 |

The rows for 25 and 81 give additional checks against the analytic results. At order 49, for example, 5 and 6 both leave the single candidate 42 in the first step. Its rotation is 6, below $`L=24`$. No maximum larger than $`L`$ is then available in that order.

## 4. The last point exponent

At order 243 the ordinary maximum $`N`$ selected in Section 1 must therefore be a rotation of $`62=2+2\cdot3+2\cdot3^3`$. Its three twos occupy two runs cyclically. Hence there is a position $`i`$ with $`n_i=2`$ and $`n_{i+1}=0`$ without crossing the boundary from the highest digit to the units digit. Let $`S`$ consist of the other two positions with digit two, and put

```math
X=\sum_{j\in S}2\cdot3^j .
```

Now in the first path family take $`U^{2N-X}V^X`$. The exponent $`2N-X`$ has the value four in the block $`i,i+1`$ of radix nine, and valid ternary digits elsewhere. Thus both exponents are at most $`q-1`$. Only two copies of $`N`$ contribute by **ordinary** total degree. For any contributing pair of indices adding to $`X`$, the separate digits are bounded by those of $`N`$ by the binomial digit rule. They cannot carry between blocks. At every single digit outside the block, the target plus three exceeds twice the digit of $`N`$. Inside the block the two indices are each at most two and their sum is zero modulo nine, so both are zero there. This argument starts at the units position and proceeds upwards.

Consequently the positive splits are exactly $`j,X-j`$ with $`0\lt j\lt X`$ and $`j`$ digitwise at most $`X`$. Every paired binomial multiplier is one in characteristic three. The extracted first-family identity is now precisely the one used in Section 1 of the [ternary theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/ternary.md) for two positions. The coefficient $`a`$ still has an eligible maximum below $`q-1`$ in every cyclic order, as proved using the original $`N`$ in Section 1 here. Hence after moving one position of $`S`$ to the units place, that maximum has at least two twos and at least one digit different from two. From the direction extraction onward the ternary proof uses only these properties and the displayed list of splits. Sections 2–4 there give a contradiction. This excludes the final rotation class and proves the theorem.
