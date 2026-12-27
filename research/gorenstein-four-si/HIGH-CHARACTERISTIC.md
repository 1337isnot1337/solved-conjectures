# First differences in characteristic above half the socle

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**High-characteristic extension.** The [codimension-four proof](https://github.com/1337isnot1337/solved-conjectures/blob/2b5e0447d92bc56a4d6581547c67c10a79864e6b/research/gorenstein-four-si/PROOF.md) also works for a positive characteristic $`\ell>\lfloor e/2\rfloor+1`$, with the changes below. Keep the notation there, in particular $`m=\lfloor e/2\rfloor`$, $`k=e+1-i`$, $`p=i+2-c`$ and $`N_j=\binom{j+2}2`$. Extend scalars to the algebraic closure and use graded duals of symmetric powers, with contraction the transpose of multiplication. We use the stated positive-characteristic range of the [two-section theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r402-codimension-four-unimodality/supporting/codimension-four-gorenstein-unimodality-high-characteristic.md). The obstacle is that $`k`$ may be at least $`\ell`$. A general $`k`$th power need not detect every degree-$`k`$ functional.

## A truncated contraction estimate

Apply this estimate to $`E=W`$ and to $`E=W\cap\bar V`$ in the proof. For any such nonzero space, put
```math
 C_l=M^{k-l}E,\quad x_l=\dim C_l,\quad D'_l=\ker(M:C_l\to C_{l-1}),\quad C_{-1}=0.
```
Set $`a=k-m`$. We have $`x_m=\cdots=x_k=\dim E`$ by the two-section theorem. We need the estimate only after (3) and $`w\ge2`$, so $`i\ge2`$ and $`0\le a\le m`$.

For $`a+1\le l\le k`$ the differentiation in §2 uses the coefficient $`k-l+1\in[1,m]`$, invertible in the field. Thus all contractions carry $`D'_l`$ into $`D'_{l-1}`$ in this range. The $`D'_l`$ are spaces of binary functionals since they are killed by $`L`$ and $`M`$. If $`\dim D'_l\lt l+1`$ for $`a\le l\lt k`$, then $`\dim D'_{l+1}\le\dim D'_l`$. Indeed the nonzero annihilator in binary degree $`l`$ grows by at least one on multiplication by both variables, and is carried into the next annihilator.

In this estimate write $`y_j=x_{a+j}`$ for $`0\le j\le m`$ and $`z_j=y_j-y_{j-1}`$ with $`y_{-1}=0`$. For $`j>0`$, $`z_j=\dim D'_{a+j}`$, and $`z_0\ge\dim D'_a`$. Consequently
```math
 z_j\lt j+1\ \Longrightarrow\ z_{j+1}\le z_j,\qquad
 \frac{z_{j+1}}{j+2}\le\frac{z_j}{j+1}\quad(0\le j\lt m).
```
For the ratio, if $`D'_{a+j}`$ is full, use $`(a+j+2)/(a+j+1)\le(j+2)/(j+1)`$. Otherwise the dimension cannot increase. Taking weighted averages shows that $`y_j/N_j`$ is nonincreasing.

We also have the divisor lower bound of §4.2 for $`y`$. Suppose $`y_f\ge s_0`$, $`f\ge D`$, $`s_0\le N_D`$. Compare with the degree-$`f`$ colex segment of size $`s_0`$ having $`u`$ full rows and $`v`$ entries in the next. Its divisor counts in successive degrees have first differences
```math
 z_j^0=\min(j+1,u)+\mathbf 1_{\{u\le j\lt u+v\}}.
```
This follows by counting the divisors in each row. A first strict deficit $`z_j\lt z_j^0`$ would imply $`z_j\le u`$ and $`z_j\lt j+1`$. Subsequent terms can only decrease weakly and are at most their corresponding $`z_t^0`$, since $`z_t^0\ge\min(j+1,u)`$ for $`t>j`$. Hence no partial sum can be too small, as the total is at least $`s_0`$. The monotonicity in the final degree from §4.2 now gives the required divisor bound at degree $`D`$.

## Substitutions

* For §3 use $`y_{m-a}=x_m=\dim E`$. Summing normalized dimensions and adding the plateau above degree $`m`$ gives
```math
 \sum_{l=0}^k x_l\ \ge\ \left(\frac{m-a+3}{3}+a\right)\dim E
      \ \ge\ \frac{k+3}{3}\dim E .
```
  This gives the last inequality of (7) and the bound (9), since $`k\ge m+2\ge n+4`$ with $`n=p-2`$.
* For (11) take $`f=m-a=2m-k\ge i-2`$. The comparison degree $`D=q+\lfloor(b-1)/2\rfloor`$ satisfies $`D\le q+b-1=p-3\le i-2`$. Apply the divisor bound to the total size of the first $`b`$ rows in degree $`D`$. Equation (10) exceeds that size. This gives (11) unchanged.
* For (17) replace $`N_{k-a_*}/N_k`$ by $`N_{m-a_*}/N_m`$, using $`y_m=x_k=s`$ and $`y_{m-a_*}=x_{k-a_*}`$. Here $`a_*=\lfloor\beta/3\rfloor`$. Use this same replacement in (18). Because $`m\ge q`$ the new fraction is still at least $`1-2a_*/q`$. The other normalized contraction uses degrees at most $`j+a_*\le i\le m`$ and works verbatim, as all the relevant integers are invertible.

The Taylor coefficient counts along a pencil require no division. The other lifting rules differentiate powers of exponent at most $`i`$. The root polynomial in §4.3 has degree at most $`i`$, so its distinct irreducible factors are separable over the line parameter field. The remaining arguments of the proof apply and give the same contradiction. This concerns the numerical necessity of SI and leaves small characteristics untreated.

## Review

An independent Codex reader checked this extension against the [base proof](https://github.com/1337isnot1337/solved-conjectures/blob/2b5e0447d92bc56a4d6581547c67c10a79864e6b/research/gorenstein-four-si/PROOF.md), including the first term of the shifted ranks, the colex divisor comparison, the odd-socle endpoint and all differentiation indices. The reviewed text had SHA-256 `4c7479e66f38daeb01f5dd527948c2cb433ea48ad17c09abba6b64b0af3a538f`. Only the opening status and this review paragraph changed afterwards. This supplements the same result, with no additional catalogue entry.
