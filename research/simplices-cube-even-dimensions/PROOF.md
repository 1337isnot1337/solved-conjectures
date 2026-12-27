# Proof: simplices with S ⊂ Qₙ ⊂ nS in even dimensions

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

We use the cube $`Q_n=[-1,1]^n`$. An affine map takes it to $`[0,1]^n`$ and changes nothing below. For an $`n`$-dimensional simplex $`S\subset Q_n`$, let $`\sigma S`$ be the copy of $`S`$ enlarged by the factor $`\sigma`$ about the centroid of $`S`$. Let $`\xi(S)`$ be the least $`\sigma\ge1`$ with $`Q_n\subset\sigma S`$, and let $`\xi_n`$ be the minimum of $`\xi(S)`$. Nevskii proved $`\xi_n\ge n`$ for all $`n`$ (see [(10) in this survey](https://arxiv.org/pdf/2108.00880v1.pdf)). So $`\xi_n=n`$ if and only if some simplex satisfies $`S\subset Q_n\subset nS`$.

**Theorem 1.** For every even $`n\ge8`$ there is a simplex $`S`$ with rational vertices and $`S\subset Q_n\subset nS`$. Hence $`\xi_n=n`$.

For odd $`n`$ the same equality is a theorem of [Shmalo](https://doi.org/10.5281/zenodo.24708267). Section 2 contains a short proof of it as well. Together these give:

**Corollary 2.** $`\xi_n=n`$ for every $`n`$ except possibly $`n=2,4,6`$.

Nevskii proved $`\xi_2=1+\frac{3\sqrt5}5\gt2`$. We do not decide the cases $`n=4`$ and $`n=6`$.

## 1. Weighted simplices

Let $`v_1,\dots,v_m\in Q_{m-1}`$ be the vertices of a simplex of dimension $`m-1`$, and let $`f_1,\dots,f_m`$ be its barycentric coordinates. These are the affine functions on $`\mathbb R^{m-1}`$ with $`f_j(v_i)=\delta_{ij}`$. They satisfy $`\sum_jf_j=1`$ and $`\sum_jf_j(z)v_j=z`$ for all $`z`$. We call the simplex *tight* if

```math
f_j\le1\ \text{ on } Q_{m-1}\quad\text{and}\quad\beta_j:=f_j(0)\gt0\qquad(1\le j\le m),
```

and we call $`(\beta_1,\dots,\beta_m)`$ its *weights*. The weights have sum 1, and $`\sum_j\beta_jv_j=0`$.

**Lemma 3.** Let $`N=n+1\ge2`$. If a tight simplex $`S\subset Q_n`$ has all weights equal to $`\frac1N`$, then $`Q_n\subset nS`$.

*Proof.* The centroid of $`S`$ is $`\frac1N\sum_jv_j=0`$. So a point $`z`$ lies in $`nS`$ exactly when $`f_j(z/n)\ge0`$ for all $`j`$. Since $`f_j`$ is affine and $`f_j(0)=\frac1N`$, we have $`f_j(z)+f_j(-z)=\frac2N`$ and

```math
f_j\Bigl(\frac zn\Bigr)=\frac1N+\frac1n\Bigl(f_j(z)-\frac1N\Bigr)=\frac1N+\frac1n\Bigl(\frac1N-f_j(-z)\Bigr)\ge\frac1N+\frac1n\Bigl(\frac1N-1\Bigr)=0
```

for all $`z\in Q_n`$, because $`-z\in Q_n`$ and $`1-\frac1N=\frac nN`$. ∎

## 2. Splitting a weight

**Lemma 4.** Suppose that there is a tight simplex with weights $`\beta_1,\dots,\beta_m`$, where $`m\ge2`$. Let $`1\le j\le m`$ and $`0\lt\pi\lt1`$. Then there is a tight simplex with $`m+1`$ vertices whose weights are $`\beta_i`$ for $`i\ne j`$, together with $`\pi\beta_j`$ and $`(1-\pi)\beta_j`$. If the vertices, the weights and $`\pi`$ are rational, then so are the new vertices.

*Proof.* Choose $`i\ne j`$. As $`f_j(v_i)=0`$ and $`-v_i\in Q_{m-1}`$, we get $`2\beta_j=f_j(v_i)+f_j(-v_i)\le1`$. So $`\beta_j\le\frac12`$, and the number

```math
t=-\frac{\beta_j(2\pi-1)}{1-\beta_j}
```

satisfies $`|t|\lt1`$. Take the points $`(v_i,t)`$ for $`i\ne j`$ and the two points $`(v_j,1)`$, $`(v_j,-1)`$ in $`Q_m`$. Consider the functions $`f_i(z)`$ for $`i\ne j`$ and

```math
f_\pm(z,u)=\tfrac12\bigl((1\pm t)f_j(z)\pm(u-t)\bigr)
```

of $`(z,u)\in\mathbb R^{m-1}\times\mathbb R`$.

These $`m+1`$ functions are the barycentric coordinates of the new points:

- At $`(v_i,t)`$ with $`i\ne j`$ we have $`f_j=0`$ and $`u=t`$, so $`f_\pm=0`$.
- At $`(v_j,1)`$ we get $`f_+=\frac12(1+t+1-t)=1`$ and $`f_-=\frac12(1-t-1+t)=0`$. The point $`(v_j,-1)`$ is similar.
- The functions $`f_i`$ with $`i\ne j`$ depend only on $`z`$ and have the correct values.

So the new points are affinely independent. The bound $`f_i\le1`$ on the cube is inherited. Since $`1\pm t\gt0`$, $`f_j\le1`$ and $`\pm u\le1`$, we also have $`f_\pm\le\frac12\bigl((1\pm t)+1\mp t\bigr)=1`$ on $`Q_m`$. At the origin $`f_i=\beta_i`$ for $`i\ne j`$, and

```math
f_\pm(0)=\tfrac12\bigl((1\pm t)\beta_j\mp t\bigr)=\tfrac12\bigl(\beta_j\mp t(1-\beta_j)\bigr)=\tfrac12\bigl(\beta_j\pm\beta_j(2\pi-1)\bigr),
```

which is $`\pi\beta_j`$ for the sign $`+`$ and $`(1-\pi)\beta_j`$ for the sign $`-`$. ∎

Repeated splitting gives the following.

**Corollary 5.** Let $`N\ge2`$. If there is a tight simplex whose weights are all integer multiples of $`\frac1N`$, then there is a tight simplex with $`N`$ vertices and all weights $`\frac1N`$.

**The odd case.** The segment with vertices $`1`$ and $`-1`$ in $`Q_1`$ is tight, with barycentric coordinates $`\frac{1\pm u}2`$ and weights $`\frac12,\frac12`$. If $`n`$ is odd, then $`N=n+1`$ is even and Corollary 5 applies. By Lemma 3, $`\xi_n=n`$. The simplices obtained in this way are of the same kind as the tree simplices of Shmalo.

For even $`n`$ the number $`N`$ is odd, and we need a tight simplex in which no set of vertices has total weight $`\frac12`$.

## 3. Seven points in the six-dimensional cube

Let $`N\ge9`$ be a real number and put

```math
a=\frac{N-5}{2N},\quad x=\frac{N-10}N,\quad y=\frac{N-5}N,\quad s=\frac{N-4}N,\quad p=\frac1{N-5},\quad q=\frac{N-8}{N(N-5)} .
```

Consider the points in the following table.

| Point | $`z_1`$ | $`z_2`$ | $`z_3`$ | $`z_4`$ | $`z_5`$ | $`z_6`$ |
| --- | --- | --- | --- | --- | --- | --- |
| $`A_+`$ | $`1`$ | $`-1`$ | $`-x`$ | $`p`$ | $`q`$ | $`p`$ |
| $`A_-`$ | $`-1`$ | $`x`$ | $`1`$ | $`p`$ | $`q`$ | $`-p`$ |
| $`B_+`$ | $`1`$ | $`1`$ | $`-x`$ | $`-1`$ | $`1`$ | $`-1`$ |
| $`B_-`$ | $`-1`$ | $`x`$ | $`-1`$ | $`-1`$ | $`1`$ | $`1`$ |
| $`C_+`$ | $`1`$ | $`1`$ | $`-x`$ | $`1`$ | $`-s`$ | $`1`$ |
| $`C_-`$ | $`-1`$ | $`x`$ | $`-1`$ | $`1`$ | $`-s`$ | $`-1`$ |
| $`D`$ | $`0`$ | $`y`$ | $`-y`$ | $`-1`$ | $`-1`$ | $`0`$ |

**Proposition 6.** These seven points are the vertices of a tight simplex in $`Q_6`$. The weights of $`A_+`$ and $`A_-`$ are $`a`$, and the other five weights are $`\frac1N`$.

*Proof.* For $`N\ge9`$ the numbers $`|x|,y,s,p,q`$ are at most 1, so the points lie in $`Q_6`$. The linear map

```math
\sigma(z_1,\dots,z_6)=(-z_1,-z_3,-z_2,z_4,z_5,-z_6)
```

preserves the cube, exchanges $`A_+`$ with $`A_-`$, $`B_+`$ with $`B_-`$ and $`C_+`$ with $`C_-`$, and fixes $`D`$. Put

```math
e_1=\frac{N^2-10N+30}{4N(N-5)},\quad e_3=\frac{N-6}{4(N-5)},\quad h_1=\frac{N^2-10N+20}{4N(N-5)},\quad h_3=\frac{N-4}{4(N-5)} .
```

These numbers are positive for $`N\ge9`$. For $`h_1`$ this holds because the larger root of the numerator is $`5+\sqrt5\lt8`$. They satisfy

```math
e_1+e_3=\frac12-\frac3{2N},\qquad h_1+h_3=\frac12-\frac1N. \tag{1}
```

Indeed $`e_1+e_3=\frac{2N^2-16N+30}{4N(N-5)}=\frac{2(N-3)(N-5)}{4N(N-5)}`$ and $`h_1+h_3=\frac{2N^2-14N+20}{4N(N-5)}=\frac{2(N-2)(N-5)}{4N(N-5)}`$. Define

```math
\begin{aligned}
f_{A}(z)&=a+\tfrac5{2N}z_1-\tfrac12z_2,
\\ f_{B}(z)&=\tfrac1N+e_1z_1+e_3z_2-\tfrac1{2N}z_4+\tfrac14z_5-\tfrac14z_6,
\\ f_{C}(z)&=\tfrac1N+h_1z_1+h_3z_2+\tfrac14z_4+\tfrac14z_6,
\\ f_{D}(z)&=\tfrac1N-\tfrac{N-2}{2N}z_4-\tfrac12z_5 .
\end{aligned}
```

We claim that $`f_A,f_B,f_C`$ belong to the points $`A_+,B_+,C_+`$, that $`f_A\circ\sigma,f_B\circ\sigma,f_C\circ\sigma`$ belong to $`A_-,B_-,C_-`$, and that $`f_D`$ belongs to $`D`$. Because of the symmetry $`\sigma`$ we only have to compute the values of $`f_A,f_B,f_C,f_D`$ at the seven points.

*Values of $`f_A`$.* Note $`a+\frac5{2N}=\frac12`$. So $`f_A(A_+)=1`$ and $`f_A(B_+)=f_A(C_+)=0`$. At $`A_-,B_-,C_-`$ the value is $`a-\frac5{2N}-\frac x2=\frac{N-10}{2N}-\frac{N-10}{2N}=0`$. At $`D`$ it is $`a-\frac y2=0`$.

*Values of $`f_D`$.* At $`D`$ the value is $`\frac1N+\frac{N-2}{2N}+\frac12=1`$. At $`B_\pm`$ it is $`\frac1N+\frac{N-2}{2N}-\frac12=0`$. At $`C_\pm`$ it is $`\frac{2-(N-2)+(N-4)}{2N}=0`$. At $`A_\pm`$ it is $`\frac{2(N-5)-(N-2)-(N-8)}{2N(N-5)}=0`$.

*Values of $`f_C`$.* We use (1) and

```math
h_3(1+x)=\frac{N-4}{4(N-5)}\cdot\frac{2(N-5)}N=\frac{N-4}{2N}=\frac12-\frac2N .
```

- $`C_+`$: $`\frac1N+(\frac12-\frac1N)+\frac14+\frac14=1`$.
- $`B_+`$: $`\frac1N+(\frac12-\frac1N)-\frac14-\frac14=0`$.
- $`A_-,B_-,C_-`$: here $`z_1=-1`$, $`z_2=x`$ and $`z_4+z_6=0`$. The value is $`\frac1N-h_1+h_3x=\frac1N-(h_1+h_3)+h_3(1+x)=\frac1N-\frac12+\frac1N+\frac12-\frac2N=0`$.
- $`D`$: $`\frac1N+h_3y-\frac14=\frac1N+\frac{N-4}{4N}-\frac14=0`$.
- $`A_+`$: $`\frac1N+h_1-h_3+\frac p2=\frac12-2h_3+\frac p2=\frac{(N-5)-(N-4)+1}{2(N-5)}=0`$.

*Values of $`f_B`$.* We use (1) and

```math
e_3(1+x)=\frac{N-6}{4(N-5)}\cdot\frac{2(N-5)}N=\frac{N-6}{2N}=\frac12-\frac3N .
```

It follows that $`-e_1+e_3x=-(e_1+e_3)+e_3(1+x)=-\frac3{2N}`$.

- $`B_+`$: $`\frac1N+(\frac12-\frac3{2N})+\frac1{2N}+\frac14+\frac14=1`$.
- $`C_+`$: $`\frac1N+(\frac12-\frac3{2N})-\frac1{2N}-\frac s4-\frac14=\frac14-\frac1N-\frac{N-4}{4N}=0`$.
- $`B_-`$: $`\frac1N-\frac3{2N}+\frac1{2N}+\frac14-\frac14=0`$.
- $`C_-`$: $`\frac1N-\frac3{2N}-\frac1{2N}-\frac s4+\frac14=-\frac1N+\frac1N=0`$.
- $`D`$: $`\frac1N+e_3y+\frac1{2N}-\frac14=\frac3{2N}+\frac{N-6}{4N}-\frac14=0`$.
- $`A_-`$: $`\frac1N-\frac3{2N}-\frac p{2N}+\frac q4+\frac p4=-\frac1{2N}+\frac{-2+(N-8)+N}{4N(N-5)}=-\frac1{2N}+\frac{2(N-5)}{4N(N-5)}=0`$.
- $`A_+`$: first, $`\frac1N+e_1-e_3=\frac12-\frac1{2N}-2e_3=\frac{(N-1)(N-5)-N(N-6)}{2N(N-5)}=\frac5{2N(N-5)}`$. The other terms are $`-\frac p{2N}+\frac q4-\frac p4=\frac{-2+(N-8)-N}{4N(N-5)}=-\frac{10}{4N(N-5)}`$. The sum is 0.

So the seven functions are the barycentric coordinates of the seven points. In particular the points are affinely independent. The constant terms are the weights: $`a`$ for $`A_\pm`$ and $`\frac1N`$ for the others.

The maximum of an affine function on $`Q_6`$ is its constant term plus the sum of the absolute values of its coefficients. As $`e_1,e_3,h_1,h_3\gt0`$, equation (1) gives

```math
\begin{aligned}
\max f_A&=a+\tfrac5{2N}+\tfrac12=1, & \max f_B&=\tfrac1N+\tfrac12-\tfrac3{2N}+\tfrac1{2N}+\tfrac12=1,
\\ \max f_C&=\tfrac1N+\tfrac12-\tfrac1N+\tfrac12=1, & \max f_D&=\tfrac1N+\tfrac{N-2}{2N}+\tfrac12=1 .
\end{aligned}
```

The functions composed with $`\sigma`$ have the same maxima. Hence the simplex is tight. ∎

## 4. Proof of Theorem 1

Let $`n\ge8`$ be even and $`N=n+1`$. Then $`N\ge9`$ is odd, so $`a=\frac{(N-5)/2}N`$ is an integer multiple of $`\frac1N`$. All weights in Proposition 6 are therefore integer multiples of $`\frac1N`$, and all coordinates are rational. By Corollary 5 there is a tight simplex $`S\subset Q_n`$ with $`N`$ rational vertices and all weights $`\frac1N`$. By Lemma 3, $`S\subset Q_n\subset nS`$. So $`\xi(S)\le n`$, and $`\xi_n=n`$. ∎

## 5. A question on Hadamard numbers

Let $`T`$ be an $`n`$-dimensional simplex and $`M`$ a convex body in $`\mathbb R^n`$ with $`M=-M`$. Following a [recent survey](https://arxiv.org/pdf/2611.21947v1.pdf#page=29) of Lassak and Szarek on the Banach–Mazur distance, let $`d^{\mathrm{ctr}}(T,M)`$ be the least $`\lambda`$ for which an affine image $`T'`$ of $`T`$ satisfies $`M\subset T'\subset\lambda M`$. Let $`d^{\mathrm{cen}}(T,M)`$ be the same number with the extra condition that the centroid of $`T'`$ is 0. Always $`d^{\mathrm{cen}}\ge d^{\mathrm{ctr}}\ge n`$, by [Theorem 17](https://arxiv.org/pdf/2611.21947v1.pdf#page=31) of that survey.

Let $`M`$ be a cube or a cross-polytope. If $`n+1`$ is the order of a Hadamard matrix, then both numbers equal $`n`$. [Problem 25](https://arxiv.org/pdf/2611.21947v1.pdf#page=47) asks whether these equalities characterize the orders of Hadamard matrices.

**Proposition 7.** Let $`M`$ be the cube $`Q_n`$ or the cross-polytope $`Q_n^\circ`$. Each of the equalities $`d^{\mathrm{ctr}}(T,M)=n`$ and $`d^{\mathrm{cen}}(T,M)=n`$ holds if and only if $`\xi_n=n`$.

By Corollary 2 both equalities hold for every $`n`$ except possibly $`2,4,6`$. So they do not characterize the orders of Hadamard matrices. This negative answer already follows from $`\xi_5=5`$, which Nevskii and Ukhalov proved in 2017.

*Proof.* Let $`S\subset Q_n`$ be a simplex with vertices $`v_j`$ and barycentric coordinates $`f_j(z)=\beta_j+\langle y_j,z\rangle`$. We use two facts.

(i) *If $`\frac1nQ_n\subset S`$, then all $`\beta_j`$ equal $`\frac1{n+1}`$, the centroid of $`S`$ is 0, and $`Q_n\subset nS`$.* Since $`-\frac1nv_j\in S`$, we have $`0\le f_j(-\frac1nv_j)=\beta_j-\frac1n(f_j(v_j)-\beta_j)=\frac{(n+1)\beta_j-1}n`$. So $`\beta_j\ge\frac1{n+1}`$ for all $`j`$. As the sum is 1, there is equality everywhere, and the centroid is $`\sum_j\beta_jv_j=0`$. The last claim follows by scaling.

(ii) *If $`Q_n\subset nS`$, then the centroid of $`S`$ is 0 and $`\frac1nQ_n\subset S`$.* Let $`c`$ be the centroid. For $`z\in Q_n`$ the point $`c+\frac1n(z-c)`$ lies in $`S`$, so $`0\le\frac1{n+1}+\frac1n\bigl(f_j(z)-\frac1{n+1}\bigr)`$ and hence $`f_j(z)\ge-\frac{n-1}{n+1}`$. For $`z=-v_j`$ this says $`2\beta_j-1\ge-\frac{n-1}{n+1}`$, that is, $`\beta_j\ge\frac1{n+1}`$. As before, all $`\beta_j`$ are equal and $`c=0`$.

*The cube.* If $`d^{\mathrm{ctr}}(T,Q_n)=n`$, then by compactness and scaling there is a simplex with $`\frac1nQ_n\subset S\subset Q_n`$. By (i) $`\xi_n=n`$. If $`\xi_n=n`$, there is a simplex with $`S\subset Q_n\subset nS`$. By (ii) $`T'=nS`$ has centroid 0 and $`Q_n\subset T'\subset nQ_n`$. So $`d^{\mathrm{cen}}(T,Q_n)\le n`$, and both numbers are $`n`$.

*The cross-polytope.* Polarity exchanges the inclusions $`\frac1nQ_n\subset S\subset Q_n`$ with $`Q_n^\circ\subset S^\circ\subset nQ_n^\circ`$, and $`S^\circ`$ is again a simplex with 0 in its interior. So $`d^{\mathrm{ctr}}(T,Q_n^\circ)=n`$ if and only if $`d^{\mathrm{ctr}}(T,Q_n)=n`$. In this case (i) applies to $`S`$. The simplex $`S^\circ`$ is given by the inequalities $`\langle v_j,w\rangle\le1`$, and its vertices are $`-y_j/\beta_j=-(n+1)y_j`$. Their sum is 0, because $`\sum_jf_j=1`$. So $`S^\circ`$ has centroid 0 and $`d^{\mathrm{cen}}(T,Q_n^\circ)=n`$ as well. ∎

## 6. What remains open

- *Dimensions 4 and 6.* The best known bounds are $`\xi_4\le\frac{19+5\sqrt{13}}9=4.114\ldots`$ and $`\xi_6\lt6.0166`$ (Nevskii and Ukhalov). For $`N=7`$ the number $`h_1`$ in Section 3 is negative, so our construction fails there, but only narrowly.
- *Perfect simplices.* Nevskii and Ukhalov call $`S`$ perfect if in addition every vertex of $`Q_n`$ lies on the boundary of $`\xi_nS`$. For odd $`n`$ such simplices exist by Shmalo's theorem. The simplices of Theorem 1 are not perfect. To see this, let $`k_j`$ be the number of coordinates on which $`f_j`$ depends. The equation $`f_j=1`$ holds at exactly $`2^{n-k_j}`$ vertices of the cube, and a vertex $`z`$ is on the boundary of $`nS`$ exactly when $`f_j(-z)=1`$ for some $`j`$. In Proposition 6 we have $`\sum_j2^{-k_j}=\frac14+\frac14+\frac1{32}+\frac1{32}+\frac1{16}+\frac1{16}+\frac14=\frac{15}{16}`$, and splitting does not change this sum. So at least $`\frac1{16}`$ of the vertices lie in the interior of $`nS`$. Whether an even dimension has a perfect simplex remains open.
