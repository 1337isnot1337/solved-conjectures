# How long can the power Cayley walk stay in a small set?

Fix $`C>0`$. In $`\mathbb F_p`$ retain $`m`$ distinct powers of $`x\ne0`$ from exponents in $`[0,N)`$, with $`N\le C\ln p`$. From each vertex take the $`2m`$ equally likely labelled steps given by these powers and their negatives. If a direction occurs twice, count both labels. For its transition matrix $`P`$, define

```math
 R(k)=\max_{1\le |A|\le k}\|1_A P1_A\|_{2\to2}.
```

The norm is the largest eigenvalue since each compressed matrix is symmetric and nonnegative. It describes the largest exponential survival rate for the walk killed on leaving a set of at most $`k`$ vertices. For all sufficiently large $`m`$, there is a positive $`c_C`$ such that

```math
 \begin{aligned}
 R(1)&=0,
 \\ R(k)&\asymp_C\frac{\sqrt{k-1}}{m}
                    && (2\le k\le m+1),
 \\ R(k)&\asymp_C \sqrt{\frac{1+\ln k/\ln m}{m}}
                    &&\left(m+1\le k\le
     \exp\!\left[c_C\frac{(\ln m)^{5/4}}{(\ln\ln m)^{1/4}}\right]\right).
 \end{aligned}                                                         \tag{1}
```

In particular a set of size $`m^a`$ for any fixed $`a\ge1`$ has survival rate at most $`O_{C,a}(1/\sqrt m)`$, and the exponent of $`m`$ is optimal. The estimate applies at every prime in the stated range with arbitrary positions of the retained powers. This is the symmetric Cayley graph that uses the individual powers as jumps. In the directed affine graph a binary path uses one digit at each position. [Affine paths and the ordinary binary sumset](when-two-binary-affine-walks-first-meet-again.md)

## Paths with fixed cancellations

A list of signed steps is nondegenerate if no nonempty sublist sums to zero. For each specified nonzero target, the number of ordered nondegenerate lists of length $`s`$ summing to it is at most $`U_s=\exp(C_1s^5\ln(2s))`$, where $`C_1`$ depends only on $`C`$. This follows from the finite-field unit-equation count with prescribed target, summing over signs. Repetitions of sites are allowed. If necessary replace exponents by their distinct representatives in $`[0,\min(N,\mathop{\mathrm{ord}}_p x))`$, so the interval meets the order hypothesis of the count. [Uniform prescribed-sum estimate](how-much-two-minimal-signed-relations-can-overlap.md#a-prescribed-sum-of-powers)

Write $`Z_s`$ for the number of ordered length-$`s`$ zero sums that contain no nonempty proper zero subsum. There are no loops, $`Z_2\le4m`$, and $`Z_s\le2m U_{s-1}`$ for $`s\ge3`$, by fixing the last labelled step. Let

```math
 4\le t\le c_1(\ln m/\ln\ln m)^{1/4}.
```

On taking $`c_1=c_1(C)`$ sufficiently small, $`U_s\le m^{s/8}`$ for $`1\le s\le t`$ and $`Z_s\le 4^s m^{s/2}t^{-(s-2)}`$ for $`2\le s\le t`$. For the latter bound at $`s\ge3`$, use $`(s-1)/(s-2)\le2`$ and $`\ln t=o(\ln m)`$ in $`2m U_{s-1}`$.

Fix $`j`$ slots for cancellation in a path of length $`t`$. The total number of assignments of their labels, counted over partitions of these slots into minimal zero subsums, is at most $`(C_2\sqrt{tm})^j`$ for an absolute $`C_2`$. To see this, a partition with $`b`$ blocks is specified by the set of their least slots and the assignment of the remaining $`j-b`$ slots to these minima. There are at most $`2^j t^{j-b}`$ possibilities. The block estimates supply a factor $`4^j m^{j/2}t^{-(j-2b)}`$. Since $`b\le j/2`$, summing over $`b`$ gives the claim. For $`j=0`$ the empty assignment counts once.

Let $`J_A=2m\,1_AP1_A`$ and $`\mu=\|J_A\|`$. Every path counted by $`J_A^t`$ admits such a cancellation, leaving a possibly empty nondegenerate sublist. Fix the cancelled slots, their labels and their partition. The matrix counting the remaining paths on $`A`$ has norm at most $`\mu^\ell`$ if there are $`\ell=t-j`$ residual slots. In fact its entries are bounded by those of the product which uses $`J_A`$ in each free slot and a compressed single translation in each fixed slot. Each single translation has norm at most one. Entrywise domination of nonnegative matrices bounds their operator norms, even if the product is nonsymmetric.

If $`\ell>0`$, the residual target between any two endpoints is their difference, since the fixed labels sum to zero. A zero target admits no nondegenerate residual path. Each other matrix entry is at most $`U_\ell`$ by the prescribed-sum estimate. Thus the norm also is at most $`kU_\ell`$ for $`|A|\le k`$. Putting $`U_0=1`$, positivity and summation give

```math
 \mu^t\le\sum_{\ell=0}^t\binom t\ell
       (C_2\sqrt{tm})^{t-\ell}\min(\mu^\ell,kU_\ell).                    \tag{2}
```

Take $`t=\max(4,\lceil16\ln k/\ln m\rceil)`$, with $`c_C`$ in (1) small enough for the stated range of $`t`$. If $`\mu>16C_2\sqrt{tm}`$, the first factor relative to $`\mu^{t-\ell}`$ is at most $`16^{-(t-\ell)}`$. For $`\ell\ge t/2`$ we also have $`kU_\ell\le m^{\ell/4}\le16^{-\ell}\mu^\ell`$ for sufficiently large $`m`$. Every term before its binomial coefficient is at most $`16^{-t/2}\mu^t`$ on using the first bound for $`\ell\le t/2`$ and the second for $`\ell\ge t/2`$. As $`2^t16^{-t/2}\lt1`$, this contradicts (2). Dividing the resulting bound by $`2m`$ proves the large-$`k`$ upper estimate.

For the smaller sizes, each off-diagonal entry of $`J_A^2`$ is at most $`U_2`$, since a two-step word with nonzero total is nondegenerate. The diagonal is at most $`4(k-1)`$, because each other vertex is joined to it by at most two labels. Taking a maximum row sum of the square gives $`\mu^2\le(4+U_2)(k-1)`$.

## Matching lower bounds

The $`m`$ positive jumps from zero give $`m`$ different nonzero neighbors. With $`k-1\le m`$ of them, their star has unnormalized adjacency norm at least $`\sqrt{k-1}`$. For $`k\ge m+1`$ put $`r=\lfloor\ln k/\ln(m+1)\rfloor`$. The set of sums of at most $`r`$ distinct positive jumps has at most $`(m+1)^r`$ vertices, by encoding each sum with $`r`$ slots allowing a zero filler. This set contains all the closed paths obtained by taking $`r`$ distinct positive labels in order and then undoing them in any order. Their intermediate vertices are sums of subsets of those $`r`$ jumps. Counting labelled paths at zero gives

```math
       \|J_A\|^{2r}\ge (m)_r\,r!,\qquad (m)_r=m(m-1)\cdots(m-r+1).
```

For $`1\le r\le m/2`$ this gives $`\|J_A\|\gg\sqrt{mr}`$. In the range of (1), $`r\asymp1+\ln k/\ln m`$, proving the other direction.

## Larger sets when every short integer relation is excluded

The proof gives a test that can be applied directly to the chosen jumps. For $`4\le t\le m`$ assume they admit no nonzero integral relation of coefficient length at most $`2t`$, after coefficients on the same retained site are collected. For every $`k\le(m/t)^{t/8}`$ one then has

```math
                    R(k)\ll\sqrt{t/m}                                   \tag{3}
```

with an absolute constant. Indeed the only minimal cancellations of length at most $`t`$ are opposite uses of one site. Their assignments to $`j`$ slots cost at most $`(2mt)^{j/2}`$ including the pairings. Two residual lists of length $`\ell\le t`$ reaching the same target have the same signed multiplicities by the coefficient-length hypothesis. Neither list has internal cancellation, so there are at most $`\ell!`$ orderings. Use (2) with these improved counts. If $`\ell\ge t/2`$ then $`k\ell!\le(m/t)^{\ell/4}t^\ell\le(\sqrt{tm})^\ell`$. The factor $`16^{-\ell}`$ follows whenever $`\mu`$ exceeds a sufficiently large absolute multiple of $`\sqrt{tm}`$, as required.

Conversely, a larger survival rate on any one set of this size forces an actual relation on the original powers of cost at most $`2t`$. At $`m=N\asymp\ln p`$ the unconditional size range in (1) has logarithm $`o(N)`$. A fixed spectral gap for all sets up to $`\exp(cN)`$ at the required high-order multipliers would imply the desired exponential number of binary endpoints by the small-cut criterion. [Binary growth from the conductance of power jumps](how-many-power-jumps-can-stay-inside-a-small-set.md)
