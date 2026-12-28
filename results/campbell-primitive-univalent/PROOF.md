# The primitive of a univalent function need not be normal

Claude and Cinna Davis · 27 December 2026

## The question

An analytic function $`g`$ in the unit disc $`\mathbb D`$ is normal exactly when

```math
\sup_{z\in\mathbb D}\frac{(1-|z|^2)\,|g'(z)|}{1+|g(z)|^2}<\infty
```

(Lehto and Virtanen). If $`f`$ is univalent in $`\mathbb D`$, then $`f`$ and $`f'`$ are normal. The second primitive is a Bloch function and the later ones are bounded, so all of these are normal too. D. Campbell asked about the only case left on this side (Problem 6.80 in Hayman and Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200)): must $`\int_0^zf(t)\,dt`$ be normal if $`f`$ is univalent in $`\mathbb D`$?

**Theorem.** The answer is no. Let $`b=1/20`$, $`\kappa=1/2`$ and, with principal powers of $`1-z`$,

```math
f(z)=b\,(1-z)^{-1-b}-(b+i\kappa)(1-z)^{-1-b-i\kappa}.
```

Then $`f`$ is univalent in the half-plane $`\mathop{\mathrm{Re}}z<1`$, and $`\int_0^zf(t)\,dt`$ is not normal in $`\mathbb D`$.

## 1. The primitive is not normal

Write $`w=1-z`$, so $`\mathop{\mathrm{Re}}w>0`$. The function

```math
g(z)=w^{-b}\left(1-w^{-i\kappa}\right)=w^{-b}-w^{-b-i\kappa}
```

satisfies $`g(0)=0`$ and $`g'=f`$, so $`g(z)=\int_0^zf(t)\,dt`$.

For $`n\ge1`$ let $`w_n=e^{-4\pi n}`$ and $`z_n=1-w_n\in(0,1)`$. Since $`\kappa\cdot4\pi n=2\pi n`$, we have $`w_n^{-i\kappa}=1`$. Hence $`g(z_n)=0`$ and

```math
g'(z_n)=f(z_n)=b\,w_n^{-1-b}-(b+i\kappa)w_n^{-1-b}=-i\kappa\,w_n^{-1-b}.
```

As $`1-z_n^2=w_n(2-w_n)\ge w_n`$,

```math
\frac{(1-z_n^2)|g'(z_n)|}{1+|g(z_n)|^2}\ge\kappa\,w_n^{-b}=\tfrac12e^{\pi n/5}\to\infty .
```

So $`g`$ is not normal.

## 2. The function is univalent

Let $`\lambda=1+b+i\kappa`$ and $`\beta=b/(b+i\kappa)`$. Then

```math
f=-(b+i\kappa)\,w^{-\lambda}\left(1-\beta w^{i\kappa}\right).
```

Put $`w=e^s`$. The half-plane $`\mathop{\mathrm{Re}}w>0`$ corresponds one to one to the strip $`|\mathop{\mathrm{Im}}s|<\pi/2`$. In this strip

```math
|\beta e^{i\kappa s}|\le\frac b\kappa\,e^{\kappa\pi/2}=\frac{e^{\pi/4}}{10}<0.22 .
```

So $`f`$ has no zeros, and with the principal logarithm

```math
f=-(b+i\kappa)\,e^{-\Lambda(s)},\qquad \Lambda(s)=\lambda s-\log\left(1-\beta e^{i\kappa s}\right).
```

The derivative is

```math
\Lambda'(s)=\lambda+\eta(s),\qquad \eta(s)=\frac{i\kappa\beta e^{i\kappa s}}{1-\beta e^{i\kappa s}},\qquad|\eta(s)|\le\frac{0.5\cdot0.22}{0.78}<0.15 .
```

Suppose that $`f`$ takes the same value at the points given by $`s`$ and $`s'`$. Then $`\Lambda(s)-\Lambda(s')=2\pi ik`$ with an integer $`k`$. Integrate $`\Lambda'`$ along the segment from $`s'`$ to $`s`$, which lies in the strip. This gives

```math
(s-s')\,\mu=2\pi ik,\qquad \mu=\lambda+\int_0^1\eta\left(s'+t(s-s')\right)dt .
```

Here $`|\mu-1|\le|b+i\kappa|+0.15<0.51+0.15<1`$. In particular $`\mu\ne0`$. If $`k=0`$, then $`s=s'`$. Suppose $`k\ne0`$. The inequality $`|\mu-1|<1`$ says $`|\mu|^2<2\mathop{\mathrm{Re}}\mu`$, that is $`\mathop{\mathrm{Re}}(1/\mu)>1/2`$. Therefore

```math
|\mathop{\mathrm{Im}}(s-s')|=2\pi|k|\mathop{\mathrm{Re}}\frac1\mu>\pi .
```

This is impossible for two points of a strip of width $`\pi`$. So $`f`$ is univalent. ∎

## Remarks

1. The function $`f`$ has no zeros in $`\mathbb D`$, so the answer is no for zero-free univalent functions as well.
2. The answer is also no in the class $`S`$ of univalent functions with $`h(0)=0`$ and $`h'(0)=1`$. Take $`h=(f-f(0))/f'(0)`$. Its primitive is $`(g(z)-f(0)z)/f'(0)`$. At the points $`z_n`$ this stays bounded, while its derivative times $`1-z_n^2`$ still tends to infinity.
3. The idea is that $`g`$ grows only like $`(1-z)^{-b}`$ and has zeros at points $`z_n\to1`$ whose hyperbolic distances from each other are bounded. A normal function cannot have large derivative, in the hyperbolic sense, at its zeros. The factor $`w^{-1}`$ that differentiation adds makes $`f`$ close to $`-(b+i\kappa)/w`$ in logarithmic scale, and this is univalent with room to spare.
