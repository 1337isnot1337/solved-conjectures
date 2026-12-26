# Assertion

The following three statements hold jointly.

## Conventions

Write $`I=[0,\infty)`$. Natural numbers include zero. All limits and eventual inequalities in $`x`$ or $`n`$ below concern $`+\infty`$ in $`\mathbb R`$ or $`\mathbb N`$, respectively. An eventual inequality holds at every argument at or above some threshold. Constants and thresholds in separate conditions may be chosen independently. Powers of positive real numbers with real exponents are real powers. Derivatives are ordinary real derivatives on $`\mathbb R`$, including at zero, and $`h^{(0)}=h`$. Reciprocals are pointwise, with $`1/0=0`$ in real division.

An entire extension of $`f:\mathbb R\to\mathbb R`$ is a function $`F:\mathbb C\to\mathbb C`$ complex differentiable everywhere with $`F(x)=f(x)`$ for every real $`x`$, using the real embedding into $`\mathbb C`$. For real $`\rho,c`$ write $`G(F,\rho,c)`$ for the assertion that some real $`R`$ satisfies
```math
  \forall z\in\mathbb C,\qquad |z|\ge R\ \Longrightarrow
  \ |F(z)|\le \exp(c|z|^\rho).
```
Having order $`\rho`$ and type $`\tau`$ means $`\rho,\tau>0`$, with $`G(F,\rho,c)`$ true for every real $`c>\tau`$ and false for every real $`c<\tau`$. There is no requirement at $`c=\tau`$.

For $`h:\mathbb R\to\mathbb R`$ and $`n\in\mathbb N`$, let $`E_n(h)`$ be the real infimum of the nonnegative real numbers $`E`$ for which some polynomials $`P,Q\in\mathbb C[X]`$, each of natural degree at most $`n`$, satisfy
```math
  \forall x\in I,\qquad Q(x)\ne0
  \quad\text{and}\quad
  \left|h(x)-P(x)/Q(x)\right|\le E.
```
The zero polynomial has natural degree zero. The empty set has real infimum zero under this convention. For a real $`p`$, an upper rate $`p`$ for $`h`$ means that some real $`C>0`$ satisfies $`E_n(h)\le Cn^{-p}`$ eventually. A sharp rate $`p`$ means this upper rate holds and some real $`c>0`$ satisfies $`cn^{-p}\le E_n(h)`$ eventually. Here $`n`$ is converted to a real number before exponentiation.

## 1. Simultaneous slow convergence

For every real $`\tau>0`$ and every sequence $`\eta:\mathbb N\to\mathbb R`$ with $`\eta(n)>0`$ for every $`n`$ and $`\lim_{n\to\infty}\eta(n)=0`$, there exist $`f:\mathbb R\to\mathbb R`$ and an entire extension $`F`$ of $`f`$ of order $`1/2`$ and type $`\tau`$ such that
```math
 f(0)=1,\qquad
 \forall x\in I,\quad f'(x)>0\ \text{and}\ 1\le f(x)<2,
 \qquad \lim_{x\to+\infty}f(x)=2.
```
For this same $`f`$, each of the four functions
```math
 h=\frac1f,\quad f,\quad \frac1{3-f},\quad 3-f
```
satisfies both $`\lim_{n\to\infty}E_n(h)=0`$ and $`\eta(n)\le E_n(h)`$ eventually. There is no monotonicity hypothesis on $`\eta`$.

## 2. Constancy

For every $`F:\mathbb C\to\mathbb C`$ complex differentiable everywhere, suppose that some real $`B`$ satisfies $`|F(x)|\le B`$ for every $`x\in I`$ and that $`G(F,1/2,c)`$ holds for every real $`c>0`$. Then $`F(z)=F(0)`$ for every $`z\in\mathbb C`$.

## 3. Upper bounds and examples with sharp rates

For every pair of real numbers $`\rho\ge 1/2`$, $`\alpha>0`$ and every $`k\in\mathbb N`$, put
```math
 p=k+\frac{\alpha}{\rho},
```
where $`k`$ is viewed as a real number. Both of the following statements hold for these parameters.

### Upper bounds

For every $`f:\mathbb R\to\mathbb R`$, $`F:\mathbb C\to\mathbb C`$ and $`L\in\mathbb R`$, assume all of the following.

- $`F`$ is an entire extension of $`f`$.
- There exists a real $`c>0`$ for which $`G(F,\rho,c)`$ holds.
- There exists a real $`C>0`$ with $`|f(x)-L|\le Cx^{-\alpha}`$ eventually.
- Either $`k=0`$, or $`f^{(k)}(x)\ge0`$ eventually, or $`f^{(k)}(x)\le0`$ eventually.

Then $`f`$ has upper rate $`p`$. In addition, if there exists a real $`m>0`$ with $`m\le |f(x)|`$ for every $`x\in I`$, then $`1/f`$ has upper rate $`p`$.

### Examples

For every real $`\tau>0`$, there exist $`f:\mathbb R\to\mathbb R`$ and an entire extension $`F`$ of $`f`$ of order $`\rho`$ and type $`\tau`$ such that $`1\le f(x)\le 2`$ for all $`x\in I`$, and both $`f`$ and $`1/f`$ have sharp rate $`p`$. The same $`f`$ also satisfies the following two implications.

If $`k=0`$, there exists a real $`C>0`$ with $`|f(x)-1|\le Cx^{-\alpha}`$ eventually, and there exists a real $`c>0`$ with $`cx^{-\alpha}\le f(x)-1`$ eventually.

If $`k>0`$, then $`f(0)=1`$ and there exists a real $`c>0`$ such that
```math
 \lim_{x\to+\infty}(2-f(x))x^\alpha=c.
```
Writing $`g(t)=3-f(t)`$ for every real $`t`$, one has
```math
 \begin{aligned}
 &\forall j\in\mathbb N,\ 1\le j\le k,\quad
   \forall x\in I,\qquad (-1)^{j-1} f^{(j)}(x)>0,
 \\ &\forall j\in\mathbb N,\ 0\le j\le k,\quad
   \forall x\in I,\qquad (-1)^j g^{(j)}(x)>0.
 \end{aligned}
```
In this positive-$`k`$ case both $`g`$ and $`1/g`$ also have sharp rate $`p`$.
