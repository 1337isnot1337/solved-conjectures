# Dilation limits for the signed four-term problem

Consider the one-sided permutations of all integers in [Erdős #195](https://www.erdosproblems.com/195). A permutation defines an order by position. A sequence of orders converges pointwise if each comparison of two fixed integers eventually stabilizes. Diagonal selection over the countably many comparisons gives a convergent subsequence, whose limit is again a linear order. The limiting order need not have order type $`\omega`$.

## A sufficient condition for a one-sided avoiding permutation

Let $`E`$ be an order of the integers. Suppose the set of its monotone four-term arithmetic progressions with common difference $`d`$ is finite at each fixed value of $`\nu_2(d)`$. For positive odd integers $`m_j\to\infty`$, pull $`E`$ back by $`x\mapsto m_jx`$. Every pointwise limit avoids monotone four-term progressions. Indeed, a fixed progression of nonzero step $`h`$ maps to one of step $`m_jh`$. These steps escape every finite set and their valuations are all $`\nu_2(h)`$. A monotone progression in the limit would therefore give infinitely many exceptional progressions of the same valuation in $`E`$.

Suppose also that for each fixed $`x`$ there is a finite set $`S_x`$ such that, for each $`y\notin S_x\cup\{x\}`$, one eventually has $`m_jx\prec_E m_jy`$. Then the limit is a one-sided permutation, since all predecessors of $`x`$ belong to $`S_x`$. Indeed the number of predecessors maps this countably infinite order onto the nonnegative integers in increasing order. In particular it is enough that $`E`$ is ordered by a real key $`F`$, with arbitrary tie-breaking, satisfying

```math
c|z|\le F(z)\le C|z|\qquad(z\in\mathbb Z)
```

for constants $`0<c\le C<\infty`$. One can then use $`S_x=\{y:|y|\le (C/c)|x|\}`$, independently of $`j`$. Thus valuation-wise finiteness and a bounded radius ratio in the **same** order suffice to construct a permutation avoiding all four-term progressions.

[Lopez's Theorem H](https://github.com/Alex-lop/erdos-195-valuation-bands/blob/a2da7af3c13e20929c34527bb042f321b89a15f9/docs/proof.md) gives valuation-wise finiteness. The [radial construction](RADIAL.md) gives a bounded radius ratio and finitely many exceptions per individual step. Its estimate is not uniform over the odd part of the step.

## The increasing-width valuation bands have no one-sided affine limit at infinity

Use the order $`E`$ in Section 2 of [Lopez's construction](https://github.com/Alex-lop/erdos-195-valuation-bands/blob/a2da7af3c13e20929c34527bb042f321b89a15f9/docs/proof.md), with $`t_k\to\infty`$. For any integer coefficients $`b_j,d_j`$, where $`d_j\ne0`$ and $`M_j=\max(|b_j|,|d_j|)\to\infty`$, **no pointwise limit** of the orders pulled back by $`x\mapsto b_j+d_jx`$ has order type $`\omega`$.

To see this, take any convergent subsequence. Refine it so that $`b_j/M_j\to\beta`$ and $`d_j/M_j\to\delta`$. Since $`\max(|\beta|,|\delta|)=1`$, the set $`X=\{x\in\mathbb Z:\beta+\delta x\ne0\}`$ omits at most one integer. For each $`x\in X`$ the images $`z_j(x)=b_j+d_jx`$ eventually have fixed sign and

```math
\log_a|z_j(x)|=\log_a M_j+O_x(1).
```

Lopez's stages have boundaries $`L_k`$, where $`L_{k+1}-L_k=2^{t_{k+1}+1}\to\infty`$. For nonzero $`z`$, its stage $`s(z)`$ is the least $`s`$ with $`\log_a|z|<T_s(z)`$, and $`L_s<T_s(z)\le L_{s+1}`$. Choose $`k_j`$ with $`L_{k_j}\le\log_a M_j<L_{k_j+1}`$. For each fixed $`x\in X`$, eventually

```math
L_{k_j-1}<\log_a|z_j(x)|\lt L_{k_j+2}.
```

It follows that $`s(z_j(x))-k_j\in\{-1,0,1,2\}`$. Refine once more by diagonal selection so that each $`x\in X`$ has a fixed limiting pair consisting of this relative stage and its sign. The resulting at most eight classes occur in a fixed order, since stages are listed consecutively and negatives precede positives in each stage.

Each individual class contains no monotone three-term progression in the limiting order. In Lopez's stage order the elements of a fixed sign are compared by the low-bit-first binary order or its reverse. For a nonconstant three-term progression of step $`q`$, its adjacent comparisons in that binary order are opposite, since the bit at $`\nu_2(q)`$ toggles twice. The affine image of any fixed three-term progression still has nonzero step; if its terms belong to one limiting class, then they belong to one sign and one stage for all sufficiently large $`j`$. Stabilization gives the claim.

If the limit had order type $`\omega`$, its restriction to $`X`$ would also have this type. Within a finite ordered list of nonempty classes, every class preceding the last would have to be finite, since each element of the last class has finitely many predecessors. The last class would be cofinite in the integers. Its restriction to a full positive ray would give a one-sided permutation of that ray with no monotone three-term progression, contradicting [Davis, Entringer, Graham and Simmons, Fact 3](https://doi.org/10.4064/aa-34-1-81-90). This proves the obstruction.

The sufficient condition leaves open whether another order can combine both properties, and the signed problem remains open.
