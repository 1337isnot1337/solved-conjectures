# Separating size from congruences

[Vector theorem](README.md) · [Orbit estimates](orbit.md)

**Draft argument.** Write $`U=(\log X)^B`$ for any fixed $`B>1`$. For $`q\le U`$, $`(a,q)=1`$, $`|\beta|\le U/X`$ we want, for every fixed $`D>0`$,

```math
 S(a/q+\beta)=\frac{\mu_{\rm ar}(q)}{J_2(q)}S(\beta)
                  +O_{B,D}(M(\log X)^{-D}), \qquad
 |S(\beta)|\ll_B M(1+X|\beta|)^{-2}.
 \tag{1}
```

Here $`\mu_{\rm ar}`$ is the arithmetic Möbius function and $`J_2(q)=q^2\prod_{p\mid q}(1-p^{-2})`$. The congruence estimate below aims to avoid any loss at primes excluded by uniform counting theorems.

## A finite group estimate

Let $`\pi`$ denote the unitary permutation action of $`\mathrm{SL}_2(\mathbb Z/q\mathbb Z)`$ on primitive residue columns, restricted to the orthogonal complement of constants. For any probability weights $`p_g`$ on the pair generators, bounded below by a fixed positive constant, and arbitrary complex units $`z_g`$, there is a uniform $`\kappa>0`$ such that

```math
 \left\|\sum_g p_g z_g\pi(g)\right\|\le1-\kappa .
 \tag{2}
```

Indeed the action is transitive by completion to bases. It has no nontrivial one-dimensional constituent. A nonzero character eigenfunction must be nonzero on every vector. The stabilizer of $`e_2`$ contains the elementary lower unipotent $`L(1)`$, so the character kills it and its conjugate upper unipotent. They generate the whole group, by elementary reduction over the prime-power factors followed by the Chinese remainder theorem.

Write $`U(b)`$ for the elementary upper unipotent. The generators are $`L(a)U(b)`$. Their differences $`g^{-1}g'`$ generate $`\mathrm{SL}_2(\mathbb Z)`$, as taking common left factors gives $`U(1)`$ and taking equal right factors gives a conjugate of $`L(1)`$ by $`U(b)`$. Thus [Selberg's congruence gap, Lubotzky Corollary 2.13](https://www.math.u-bordeaux.fr/~cbachocb/master2013/L.pdf#page=20) applies uniformly to this fixed symmetric generating set. Equivalently in any unitary representation of these finite quotients the maximum displacement by this set dominates distance to the invariant subspace, by decomposing into irreducibles in the regular representation.

If (2) failed along a sequence, the variance identity for the weighted mean would give unit vectors $`u`$ for which all $`z_g\pi(g)u`$ have pairwise distances tending to zero. The rank-one projections onto $`u`$ would then be almost fixed in Hilbert–Schmidt norm by conjugation by the differences. But the group average of any such projection is positive with trace one, with every nonzero eigenspace of dimension at least two. Its operator norm is at most $`1/2`$. This average is the orthogonal projection onto the invariant operators, so the squared distance from the rank-one projection is at least $`1/2`$, contradicting the gap. The case $`q=1`$ needs no mixing.

## Buffers

Fix $`v`$ and sum over words of a fixed length $`l`$. Only $`l\asymp_A\log X`$ contribute to the smooth original sum. For any real $`\tau`$ consider

```math
 \sum_{|g|=l}n(g,v)^{-2\delta+i\tau}\pi(g).
```

Partition the word into free single pair generators separated by fixed buffers of $`b=\lceil C\log\log X\rceil`$ pairs. Condition on every other letter. There are $`k\asymp l/b`$ free choices. Each buffer $`P`$ has entries comparable to $`N(P)\ge2^b`$. Replacing its upper left entry by $`P_{12}P_{21}/P_{22}`$ makes it positive rank one, changing that entry by a relative $`O_A(4^{-b})`$ by the determinant. Positivity gives relative error $`O_A(l4^{-b})`$ in $`n`$ after all replacements. Since each buffer is now rank one, the new scalar factors as $`c\prod_{i=1}^{k}h_i(g_i)`$, a product of positive linear forms in the free letters with bounded max-to-min ratios. This holds at the ends too, since every free generator has strictly positive entries in a fixed finite set.

After the replacement the normalized sum of matrices is a product of fixed unitaries and the averages (2) with weights proportional to $`h_i^{-2\delta}`$ and phases $`h_i^{i\tau}`$. The matrices in the representation still use the **original** buffers. Undo the scalar replacement using $`|e^{it}-1|\le|t|`$. Conditional summation and then the triangle inequality give a norm bound

```math
 \ll \left((1-\kappa)^k+(1+|\tau|)l4^{-b}\right)
       \sum_{|g|=l} n(g,v)^{-2\delta}
 \ll \left((1-\kappa)^k+(1+|\tau|)l4^{-b}\right)V^{-2\delta}
```

by the partition sum in [the orbit argument](orbit.md). This estimate allows the length to vary without independent digit assumptions.

Use Fourier inversion in $`s=\log(n/X)`$ for $`e^{2\delta s}\Phi(e^s)e(X\beta e^s)`$. The integral of the absolute Fourier transform times $`1+|\tau|`$ is $`O((1+U)^4)`$ by four integrations by parts. Multiplication by $`X^{2\delta} n^{-2\delta}`$ restores the desired weight. Apply the operator bound to a point mass at the class of $`v`$ with its mean removed, then test against $`w\mapsto e(aw_2/q)`$, of counting norm at most $`q`$. The length sum costs $`O(\log X)`$. Taking $`C`$ large enough depending on $`B,D`$ absorbs all those polynomial logarithmic factors. Summing over $`v`$ gives the first error in (1). The constant part contributes exactly the uniform primitive average. Inclusion-exclusion in the common divisor of both entries and $`q`$ leaves only the divisor $`q`$ in the additive sum since $`(a,q)=1`$. This gives $`\mu_{\rm ar}(q)/J_2(q)`$.

## The scalar estimate

Use [Magee, Oh and Winter, v3, Proposition 17, with Definitions 6–7 and `3](https://arxiv.org/pdf/1601.03705v3#page=19), **at modulus one**. For starting slope $`x`$ in their continued-fraction domain and terminal test $`G`$, this gives

```math
 \sum_{g:\ |g w|_2/|w|_2\le r}G(g x)
  =c(x)r^{2\delta}\int G\,d\sigma
    +O(\|G\|_{C^1}r^{2\delta-\epsilon}),\qquad x=w_1/w_2 ,
 \tag{3}
```

where $`c`$ is bounded and $`\sigma`$ a fixed finite positive measure. Here the norm is Euclidean. Indeed the angular derivative of the projective action of $`g`$ on the line through $`w`$ is $`|w|_2^2/|gw|_2^2`$ by determinant one. Thus their inverse-branch distortion time equals $`2\log(|gw|_2/|w|_2)`$. The preimages correspond to all pair words, since every concatenation is allowed. For a signed or complex test apply the result to nonnegative parts obtained by adding constants and separating real and imaginary parts. If the original slope lies outside their domain, peel a fixed number of rightmost pairs and replace $`v`$ by their product applied to $`v`$. Two pairs suffice since the first maps $`[0,1]`$ into $`I_0`$ and the next maps into a pair interval. Finitely many short words give no contribution for large $`X`$. The resulting $`|w|_2\asymp V`$ uniformly.

For clarity, put $`Z=X/|w|_2`$, $`b=X\beta`$ and $`F(t,y)=\Phi(t/\sqrt{1+y^2})e(bt/\sqrt{1+y^2})`$. The value to be summed is $`F(|gw|_2/X,gx)`$. Write it as the integral of $`-\partial_t F(t,gx)`$ from $`|gw|_2/X`$ to infinity. Apply (3) at $`r=Zt`$ inside the integral, with test $`-\partial_t F(t,\cdot)`$, supported in a fixed compact interval of positive $`t`$ and of norm $`O((1+U)^2)`$. The error is $`O(Z^{2\delta-\epsilon}(1+U)^2)`$. An integration by parts and the substitution $`s=t/\sqrt{1+y^2}`$ give a main term equal to a bounded coefficient times

```math
 Z^{2\delta}\int_0^\infty s^{2\delta-1}\Phi(s)e(bs)\,ds .
```

Two further integrations by parts for large $`b`$ give the second bound in (1), since $`Z\gg X^{19/20}`$. The cutoff for sufficiently large $`X`$ may depend on $`B`$.

## Summing the arithmetic factors

Write $`c_q(n)`$ for a Ramanujan sum. On Fourier inversion, the main term from (1) is

```math
 \left(\int_{-U/X}^{U/X}S(\beta)e(-n\beta)\,d\beta\right)
 \sum_{q\le U}\frac{\mu_{\rm ar}(q)c_q(n)}{J_2(q)} .
```

The integral is $`O(M/X)`$ with a constant independent of $`B`$ once $`X`$ is large enough. The infinite series at positive $`n`$ has absolutely convergent Euler product bounded by $`\prod_p(1+1/(p^2-1))`$, since $`c_p(n)`$ is $`p-1`$ or $`-1`$. The tail is small **on average**. Using $`|c_q(n)|\le\sum_{d\mid(q,n)}d`$ and $`J_2(q)\gg q^2`$,

```math
 \sum_{X\le n\le2X}\sum_{q>U}\frac{|c_q(n)|}{J_2(q)}
 \ll X\sum_{q>U}\frac{\tau(q)}{q^2}\ll X U^{-1/2}.
```

The first error in (1) integrated over the arcs costs at most $`O_{B,D}(M U^3(\log X)^{-D}/X)`$ per coefficient. Taking $`D>4B`$ proves the promised total excess bound $`O_B(MU^{-1/2})`$.
