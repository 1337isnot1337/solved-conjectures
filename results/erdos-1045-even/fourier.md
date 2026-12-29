# A positive diameter cycle from order 1,600

**Theorem.** For $`n\ge1600`$, every planar maximizer of the product of pairwise distances under a positive diameter bound has an odd unicyclic diameter graph. Every active distance multiplier is strictly positive.

This is a partial result for [Erdős 1045 at even orders](README.md). The argument uses [Puniru's chord-layer entropy theorem, version 1](https://github.com/Puniru01/erdos-1045-note/blob/52b7221ac5943e292fd88cf5100aac5f829e3bb0/Note.tex#L90-L121) as an external input, including its computer-assisted constants. See also [Zhou’s account of the 12 December certificates](https://aixiv.online/pdf/2612.04400#page=26). The [previous cutoff of 100,000](https://github.com/1337isnot1337/solved-conjectures/blob/41f872f988379833fa0efb09b66a58d9ee5d5219/research/erdos-1045-even/tree-instability.md) does not require that input. Neither argument proves that the number of leaves is three or implies the conjectured symmetries.

We show that a putative exceptional configuration violates the [two-motion test](trace.md). The proof uses the freedom to choose the origin in that test. We annihilate the first Fourier mode of the squared radii in **regular polygon order**. We then use a nonnegative polynomial in the actual angular differences to bound the quadratic form on all remaining modes.

## 1. Centering with a small mean squared displacement

Use diameter **two** in this proof. Let $`P_i`$ be the sites in convex order, $`q_i=\exp(2\pi\mathrm i i/n)`$ for $`1\le i\le n`$, and $`\langle\cdot\rangle`$ the average over sites. Identify complex numbers with real plane vectors as appropriate. Set $`d_{ij}=|P_i-P_j|`$ and write $`\Delta`$ for the product over ordered pairs. By comparison with the regular polygon, $`\Delta\ge n^n`$. The points are strictly exposed by the [diameter graph argument](graph.md).

Write $`R`$ for the perimeter divided by $`2n\sin(\pi/n)`$, $`d^0_{ij}=R|q_i-q_j|`$, $`\Phi(t)=t-1-\log t`$. Puniru's theorem with all layer weights one, together with the polygon perimeter bound for diameter two, gives

```math
1\le R\le\sec(\pi/(2n)),\qquad
0.023\sum_{i\ne j}\Phi(d_{ij}/d^0_{ij})
 \le\log(n^nR^{n(n-1)}/\Delta)\le\pi^2/8 .
```

The entropy sum counts both orientations of every pair, including the half-turn layer. For the last bound one can use $`\cos t\ge1-t^2/2`$ and $`-\log(1-x)\le x/(1-x)`$.

Let $`E,E_0`$ be the matrices of squared distances. Since $`(t-1)^2\le 2\max(1,t)\Phi(t)`$ and both distances are at most $`2R`$,

```math
\|E-E_0\|_F^2\le128R^4\sum_{i\ne j}\Phi(d_{ij}/d^0_{ij})\lt83^2 .
```

Here $`\|\cdot\|_F`$ denotes the Frobenius norm. We refine the Gram matrix alignment used in [the positional stability proof](https://github.com/Puniru01/erdos-1045-note/blob/52b7221ac5943e292fd88cf5100aac5f829e3bb0/Note.tex#L1156-L1225) to pay for a translation as well.

Write $`X`$ for the matrix of centroid-centered coordinates and $`Q`$ for the matrix with rows $`q_i`$. Let $`U=\sqrt{2/n}\,Q`$, $`\sigma=\sqrt{n/2}\,R`$, and write $`X=UB+W`$ with $`U^{\mathsf T}W=0`$. Set $`G=XX^{\mathsf T}-\sigma^2UU^{\mathsf T}`$ and $`h_i=|X_i|^2-\langle|X|^2\rangle`$. The zero row sums of $`G`$ give

```math
4\|G\|_F^2+2n\|h\|^2\le\|E-E_0\|_F^2 .
```

Indeed the omitted term is $`4n^2(\langle |X|^2\rangle-R^2)^2`$. In particular the singular values of $`B`$ have squares at least $`\sigma^2-83/2`$ by compressing $`G`$ to $`U`$. Rotate or reflect the plane so $`B`$ is symmetric positive definite. With $`b=1-83/n`$, the four blocks of $`G`$ give

```math
\begin{aligned}
\|G\|_F^2
 &\ge\|B^2-\sigma^2 I\|_F^2+2\|WB\|_F^2
\\ &\ge nb\big(\|B-\sigma I\|_F^2+\|W\|_F^2\big)=nb\|X-RQ\|_F^2 .
\end{aligned}
```

Choose $`c`$ by $`2Bc=U^{\mathsf T}h`$ and now put $`p_i=X_i-c`$, $`r_i=|p_i|`$, $`\mu=\langle r^2\rangle`$, $`v_i=r_i^2-\mu`$. Then

```math
\langle v\rangle=\langle v q\rangle=0,\qquad |c|^2\le\|h\|^2/(2nb).
```

As the translation is orthogonal to the centered matrix error, we obtain

```math
\langle|p-q|^2\rangle^{1/2}\le\frac{83}{2n\sqrt b}+R-1\lt 0.0268\lt S=0.0269 .
```

## 2. A uniform radial bound

If $`r_i\ge1.1`$, all points have projection at most $`0.9`$ in direction $`-p_i/r_i`$, by the diameter bound. For a regular direction at angle $`t\in[-\pi,\pi]`$ to this direction the corresponding squared displacement is therefore at least $`(0.1-t^2/2)_+^2`$. Its average over the regular directions is at least

```math
\frac{8\sqrt2}{15\pi}(0.1)^{5/2}-0.02/n\gt S^2 .
```

The first term is the circle average by integration, and the error is bounded by total variation divided by $`n`$ on an equally spaced mesh. This contradiction proves $`r_i\lt1.1`$. Every point has a diameter neighbor, so $`r_i\gt0.9`$ as well.

Write $`\xi_i=p_i/r_i`$, $`a_i=r_i-1`$, $`t_i=|\xi_i-q_i|`$. Then

```math
\langle a^2+0.9t^2\rangle\le\langle a^2+rt^2\rangle\le S^2 .
```

Assume now that the graph is a tree or some active multiplier vanishes. The [two-motion test](trace.md), applied to $`p_i/2`$, implies $`\mu\gt1`$ and $`\langle a\rangle\ge-S^2/2`$. For the reverse bound, project each polygon side onto the corresponding regular side. Cyclic indexing gives

```math
4\sin^2(\pi/n)\langle p\cdot q\rangle=
 \langle(p_i-p_{i+1})\cdot(q_i-q_{i+1})\rangle
 \le4\sin^2(\pi/n)R.
```

Thus $`\langle a\rangle\le R-1+(0.0268)^2/2\lt S^2/2`$ since $`r_i-p_i\cdot q_i=r_i t_i^2/2`$. Also $`\mu\lt2`$. On discarding a nonnegative term, the second inequality of the two-motion test requires

```math
\frac1{n^2}\sum_{i\lt j}
  \frac{4-r_i^2-r_j^2}{d_{ij}^2}(v_i-v_j)^2
 \lt (1-1/n)\langle v^2\rangle. \tag{1}
```

In particular $`v`$ is nonzero.

## 3. A polynomial lower bound

For a unit complex number $`z`$ let $`x=\Re z`$ and

```math
K(z)=1+x+x^2+x^3+x^4+x^5=\sum_{k=-5}^5 \ell_k z^k,
\qquad
(\ell_0,\ldots,\ell_5)=(60,38,16,9,2,1)/32,\quad\ell_{-k}=\ell_k .
```

Then $`0\le K\le6`$ and $`(1-x)K\le1`$. Put $`w_i=w(a_i)=1-2a_i-5a_i^2`$, so $`0.75\le w_i\le1.15`$. We have

```math
\frac{4-r_i^2-r_j^2}{d_{ij}^2}\ge w_i w_j K(\xi_i\bar\xi_j).
```

Indeed $`d_{ij}^2 K(\xi_i\bar\xi_j)\le2r_i r_j+6(r_i-r_j)^2`$. To verify the remaining scalar inequality set $`p=(a_i+a_j)/2`$, $`q=(a_i-a_j)/2`$. Half of $`4-r_i^2-r_j^2-w_iw_j(2r_ir_j+6(r_i-r_j)^2)`$ expands to

```math
\begin{aligned}
 &p^2(12-4p-59p^2-70p^3-25p^4)
\\ &+q^2(2+92p+170p^2-100p^3-225p^4)
\\ &+q^4(129+170p+525p^2-275q^2).
\end{aligned}
```

Since $`|p|,|q|\le0.1`$, this is at least $`10p^2+(2+92p)q^2+109q^4\ge0`$ by completing the square.

## 4. Row estimates

We claim $`A_i=\langle w_j K(\xi_i\bar\xi_j)\rangle_j\ge A=1.725`$. We give the details to quantify the effects of measuring angles at the actual points.

For unit $`z`$ and integer $`k`$,

```math
|z^k-1-\mathrm i k\Im z|\le k^2 |z-1|^2/2 .
```

For positive $`k`$ expand $`z^k-1`$ by the geometric sum and use $`|z^j-1|\le j|z-1|`$. The real part of $`z-1`$ has magnitude $`|z-1|^2/2`$, and conjugation treats negative $`k`$.

Fix $`i`$ and write $`K_j^0=K(\xi_i\bar q_j)`$. Denote its angular derivative in the second argument by $`K'_j`$. The finite expansion above gives

```math
|K(\xi_i\bar\xi_j)-K_j^0-K'_j\Im(\xi_j\bar q_j)|\le7.5 t_j^2,\qquad
|K(\xi_i\bar\xi_j)-K_j^0|\le6.875t_j.
```

Here $`\sum k^2\ell_k=15`$ and $`\sum|k|\ell_k=6.875`$. Orthogonality on the regular mesh gives $`\langle K^0\rangle=\ell_0`$, $`\langle(K^0-\ell_0)^2\rangle=3.48828125`$, $`\langle(K')^2\rangle=6.41796875`$. Expand $`w_j K(\xi_i\bar\xi_j)`$, use $`K\le6`$ on the quadratic part of the weight and Cauchy's inequality on the two linear errors. This gives

```math
\begin{aligned}
A_i\ge \ell_0 &-2\ell_0\langle a\rangle
  -S\sqrt{4\cdot3.48828125+6.41796875/0.9}
\\ &-\langle30a^2+13.75|a|t+7.5t^2\rangle .
\end{aligned}
```

The last integrand is at most $`33(a^2+0.9t^2)`$ by the quadratic discriminant. Hence $`A_i\ge 1.875-4.6S-35S^2\gt A`$.

## 5. Fourier modes two through five

Let $`J=\{k:2\le|k|\le5\}`$. For any complex coefficients with $`\sum_{k\in J}|c_k|^2=1`$ put $`f(z)=\sum_{k\in J}c_k\sqrt{\ell_k}z^k`$. We need the estimate

```math
\langle |f(\xi)|^2\rangle\le0.591 .
```

The regular mesh gives $`\langle |f(q)|^2\rangle\le\ell_2=1/2`$. Let $`g_d`$ denote the coefficient of $`z^d`$ in $`|f(z)|^2`$ on the circle. Cauchy's inequality gives $`|g_d|^2\le M_d C_d`$ where

```math
M_d=\sum_{\substack{k,h\in J\\k-h=d}}\ell_k\ell_h,\qquad
C_d=\sum_{\substack{k,h\in J\\k-h=d}}|c_k|^2|c_h|^2,\qquad \sum_d C_d=1 .
```

The angular derivative of $`|f|^2`$ on the regular mesh has root mean square at most $`\sqrt{\max_d d^2 M_d}\lt2.652`$ by orthogonality. Also $`\sum_d d^2 |g_d|/2\le\sqrt{\sum_d d^4 M_d}/2\lt18.845`$. Both bounds use just the eight displayed coefficients. Applying the unit-circle remainder estimate from Section 4 to each $`d`$ gives

```math
\langle |f(\xi)|^2\rangle\le
 1/2+2.652 S/\sqrt{0.9}+18.845 S^2/0.9\lt0.591 .
```

## 6. Comparison of quadratic forms

Set $`H_i=Aw_i-1\ge H_*=0.29375`$, $`F_i=w_i^2/H_i`$ and $`F_0=1/(A-1)`$. We have

```math
\langle(F-F_0)_+\rangle\le
 F_0^2\left(\frac{(2-A)(2.5 S+6 S^2)}2+\frac{6.25 S^2}{H_*}\right)\lt0.049 .
```

Indeed $`F_i-F_0=F_0^2((A-2)(w_i-1)+(w_i-1)^2/H_i)`$. Use $`|w_i-1|\le2.5|a_i|`$ and $`\langle1-w\rangle=2\langle a\rangle+5\langle a^2\rangle`$.

Since $`|f|^2\le\sum_{k\in J}\ell_k=1.75`$, Section 5 gives $`\langle F|f(\xi)|^2\rangle\le0.591 F_0+1.75\cdot0.049`$. Take the supremum over the unit coefficient vector and apply Cauchy's inequality with weights $`H_i`$. Then

```math
\sum_{k\in J}\ell_k|\langle wv\xi^k\rangle|^2
 \le (0.591 F_0+1.75\cdot0.049)\langle H v^2\rangle .
```

For $`k=0,1,-1`$ we have $`\langle v q^k\rangle=0`$. Subtract $`q^k`$ from $`w\xi^k`$ in the inner average and use Cauchy's inequality again. For both signs,

```math
|w_i\xi_i^{\pm1}-q_i^{\pm1}|^2=(w_i-1)^2+w_i t_i^2
 \le6.25(a_i^2+0.9 t_i^2) .
```

The three low modes together therefore cost at most $`4.25\cdot6.25 S^2\langle H v^2\rangle/H_*`$. Adding both bounds gives

```math
\sum_{k=-5}^5\ell_k|\langle wv\xi^k\rangle|^2
 \lt 0.97\langle H v^2\rangle .
```

Expanding the quadratic form from Section 3 shows that the left side of (1) is at least

```math
\langle w_i A_i v_i^2\rangle_i
   -\sum_{k=-5}^5\ell_k|\langle wv\xi^k\rangle|^2
 \ge\langle v^2\rangle+0.03\langle H v^2\rangle .
```

This contradicts (1), proving the theorem.

The [rational check](check_fourier.py) covers the scalar estimates and the polynomial coefficients used here. It does not recheck the external entropy theorem. No independent review or Lean verification is claimed.
