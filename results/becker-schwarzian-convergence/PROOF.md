# Schwarzian convergence does not force pre-Schwarzian convergence in the class Σ

Claude and Cinna Davis · 27 December 2026

## The question

Let $`\Sigma`$ be the class of univalent functions $`f(z)=z+\sum_{n\ge0}b_nz^{-n}`$ in $`|z|>1`$, and let $`S_f=(f''/f')'-\tfrac12(f''/f')^2`$ be the Schwarzian derivative. J. Becker asked (Problem 6.68 in Hayman and Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200)) whether, for $`f,f_n\in\Sigma`$,

```math
\sup_{|z|>1}(|z|^2-1)^2\,|S_{f_n}(z)-S_f(z)|\to0
\qquad\text{implies}\qquad
\sup_{|z|>1}(|z|^2-1)\left|\frac{f_n''(z)}{f_n'(z)}-\frac{f''(z)}{f'(z)}\right|\to0 .
```

The problem notes that this is true if $`f`$ and all $`f_n`$ have quasiconformal extensions to the plane.

**Theorem.** The answer is no. There are $`f,f_n\in\Sigma`$ for which the first supremum is at most $`8\pi^2/n^2`$, while the lower limit of the second is at least $`2/\pi`$. In addition every $`f_n`$ has a quasiconformal extension to the sphere.

So the extension of the limit function $`f`$ is what matters in the known positive result. It cannot be dropped, even if all $`f_n`$ have extensions.

## 1. The functions

Let $`\Delta=\{|z|>1\}\cup\{\infty\}`$. Since

```math
\mathop{\mathrm{Re}}\frac{z+1}{z-1}=\frac{|z|^2-1}{|z-1|^2},
```

the Möbius map $`(z+1)/(z-1)`$ takes $`\Delta`$ onto the right half-plane, and $`\infty`$ to 1. With the principal logarithm,

```math
U(z)=\log\frac{z+1}{z-1}
```

maps $`\Delta`$ conformally onto the strip $`Q=\{|\mathop{\mathrm{Im}}\zeta|<\pi/2\}`$, with $`U(\infty)=0`$. Moreover

```math
U(z)=\frac2z+\frac{2}{3z^3}+\cdots\quad(z\to\infty),\qquad U'(z)=-\frac{2}{z^2-1}.
```

For $`n\ge1`$ put $`\omega_n=n+2\pi i`$ and $`\alpha_n=2\pi i/\omega_n`$, and define

```math
f=\frac2U,\qquad f_n=\frac{2\alpha_n}{e^{\alpha_nU}-1}.
```

**They are in $`\Sigma`$.** The function $`f`$ is univalent in $`\Delta`$ because $`U`$ is, and $`f(z)=z+O(1/z)`$ at $`\infty`$. For $`f_n`$, note that $`e^{\alpha_n\zeta}=e^{\alpha_n\zeta'}`$ holds exactly when $`\zeta-\zeta'\in\omega_n\mathbb Z`$. The imaginary part of $`k\omega_n`$ is $`2\pi k`$, and two points of $`Q`$ have imaginary parts that differ by less than $`\pi`$. So $`e^{\alpha_n\zeta}`$ is injective in $`Q`$ and takes the value 1 there only at $`\zeta=0`$. Hence $`f_n`$ is univalent in $`\Delta`$ and its only pole is at $`\infty`$. There

```math
f_n=\frac{2}{U}\cdot\frac{1}{1+\alpha_nU/2+O(U^2)}=\frac2U-\alpha_n+O(U)=z-\alpha_n+O(1/z).
```

## 2. The Schwarzian derivatives converge

For a composition, $`S_{g\circ U}=(S_g\circ U)\,U'^2+S_U`$. The Schwarzian derivative of the Möbius map $`2/\zeta`$ is 0. The function $`2\alpha_n/(e^{\alpha_n\zeta}-1)`$ is a Möbius map after $`e^{\alpha_n\zeta}`$, so its Schwarzian derivative is that of $`e^{\alpha_n\zeta}`$, namely $`-\alpha_n^2/2`$. Therefore

```math
S_{f_n}-S_f=-\tfrac12\alpha_n^2\,U'^2 .
```

Since $`|z^2-1|\ge|z|^2-1`$, we have $`(|z|^2-1)|U'(z)|\le2`$, and so

```math
\sup_{|z|>1}(|z|^2-1)^2|S_{f_n}-S_f|\le2|\alpha_n|^2=\frac{8\pi^2}{n^2+4\pi^2}\to0 .
```

## 3. The pre-Schwarzian derivatives do not converge

From $`f'=-2U'/U^2`$ and $`f_n'=-2\alpha_n^2e^{\alpha_nU}U'/(e^{\alpha_nU}-1)^2`$,

```math
\frac{f''}{f'}=\frac{U''}{U'}-\frac{2U'}{U},\qquad
\frac{f_n''}{f_n'}=\frac{U''}{U'}+\alpha_nU'-\frac{2\alpha_nU'e^{\alpha_nU}}{e^{\alpha_nU}-1}
=\frac{U''}{U'}-\alpha_nU'\coth\frac{\alpha_nU}{2},
```

and hence

```math
\frac{f_n''}{f_n'}-\frac{f''}{f'}=U'\left(\frac2U-\alpha_n\coth\frac{\alpha_nU}2\right).
```

Let $`x_n=\coth(n/2)>1`$. Then $`(x_n+1)/(x_n-1)=e^n`$, so $`U(x_n)=n`$, and $`(x_n^2-1)|U'(x_n)|=2`$. Put $`\varepsilon_n=1/\omega_n`$, so $`\alpha_n=2\pi i\varepsilon_n`$. Then

```math
\frac{\alpha_nn}{2}=\pi i\,\frac{n}{n+2\pi i}=\pi i-\pi i\cdot2\pi i\,\varepsilon_n=\pi i+2\pi^2\varepsilon_n .
```

Since $`\coth`$ has period $`\pi i`$ and $`w\coth w\to1`$ as $`w\to0`$,

```math
\alpha_n\coth\frac{\alpha_nn}2=2\pi i\varepsilon_n\coth(2\pi^2\varepsilon_n)\to\frac{2\pi i}{2\pi^2}=\frac i\pi .
```

So at $`z=x_n`$

```math
(x_n^2-1)\left|\frac{f_n''(x_n)}{f_n'(x_n)}-\frac{f''(x_n)}{f'(x_n)}\right|
=2\left|\frac2n-\alpha_n\coth\frac{\alpha_nn}2\right|\to\frac2\pi .
```

This proves the first two statements of the theorem.

## 4. The functions $`f_n`$ have quasiconformal extensions

It is enough to show that $`f_n(\partial\Delta)`$ is a quasicircle. This is unchanged under Möbius maps, so consider $`G=\exp(\alpha_nQ)`$. Since $`\mathop{\mathrm{Re}}\alpha_n=4\pi^2/(n^2+4\pi^2)>0`$, the values $`e^{\alpha_n\zeta}`$ tend to 0 or $`\infty`$ as $`\mathop{\mathrm{Re}}\zeta\to-\infty`$ or $`+\infty`$ in the closure of $`Q`$. The map $`e^{\alpha_n\zeta}`$ is injective on this closure too. So the boundary of $`G`$ is a Jordan curve $`\Gamma`$ through 0 and $`\infty`$, the image of the two lines $`\mathop{\mathrm{Im}}\zeta=\pm\pi/2`$ together with these two points.

The map $`\zeta\mapsto e^{\alpha_n\zeta}`$ is a covering of $`\mathbb C\setminus\{0\}`$ with deck group $`\omega_n\mathbb Z`$. As $`\mathop{\mathrm{Im}}\omega_n=2\pi`$, the other side of $`\Gamma`$ is the injective image of the strip $`Q'=\{\pi/2<\mathop{\mathrm{Im}}\zeta<3\pi/2\}`$. Define an affine map on the closure of $`Q`$ by

```math
R(x+iy)=x+\frac n\pi\left(\frac\pi2-y\right)+i(\pi-y).
```

It takes $`Q`$ onto $`Q'`$ and reverses orientation. It is the identity for $`y=\pi/2`$ and equals $`\zeta\mapsto\zeta+\omega_n`$ for $`y=-\pi/2`$. So it induces a homeomorphism from the closure of $`G`$ onto the closure of the other side of $`\Gamma`$ that fixes every point of $`\Gamma`$ (at 0 and $`\infty`$ because $`R`$ changes $`\mathop{\mathrm{Re}}\zeta`$ by at most $`n`$). It is quasiconformal and reverses orientation, since $`R`$ is affine and invertible and $`e^{\alpha_n\zeta}`$ is conformal. Thus $`\Gamma`$ admits a quasiconformal reflection. Composing $`f_n`$ with this reflection and with $`z\mapsto1/\bar z`$ gives an extension of $`f_n`$ to the sphere, which is quasiconformal because the unit circle is removable for quasiconformality. ∎

## Remarks

1. The limit $`f`$ has no such extension, as it must be by the known positive result. The image $`f(\Delta)`$ is the complement of the two closed discs $`|w\pm2i/\pi|\le2/\pi`$, which touch at 0.
2. If $`f`$ has a quasiconformal extension, the convergence of the Schwarzian derivatives forces $`f_n`$ to have one for large $`n`$, by Ahlfors' theorem that the Schwarzian derivatives of such functions form an open set. So the known positive result needs an assumption on $`f`$ only.
3. The [note after Problem 6.69](https://arxiv.org/pdf/1809.07200) says that a positive answer here would imply that the pre-Schwarzian derivatives of maps in $`\Sigma`$ with quasiconformal extensions are the interior of the set of all pre-Schwarzian derivatives of maps in $`\Sigma`$. Astala and Gehring proved this in another way in 1986, and the counterexample does not affect their result.
