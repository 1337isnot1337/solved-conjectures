# Fixed-gap slices for perturbed powers

[Erdős #324 research](README.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

For every even integer $`e\geq4`$ and positive rational $`\lambda`$, a collision for $`f(X)=X^e+\lambda X`$ with two prescribed adjacent gaps lies on a smooth plane curve of degree $`e-1`$. The same holds for $`f(X)=X^5+2X`$. This gives unconditional finiteness with any fixed pair of gaps.

Let the four ordered inputs be $`x,x+g,y,y+h`$, where $`x+g\lt y`$ and $`g,h`$ are positive. The only possible collision is between the outer and inner pairs, so

```math
f(x+g)-f(x)=f(y+h)-f(y).
```

Strict convexity implies $`g\gt h`$. Use the doubled midpoints $`X=2x+g`$ and $`Y=2y+h`$, and write $`P_j(T)=(T+j)^e-(T-j)^e`$. The plane equation is

```math
P_g(X)-P_h(Y)+2^e\lambda(g-h)=0.
```

Its degree is $`e-1`$ with leading form $`2e(gX^{e-1}-hY^{e-1})`$. The partial derivatives in $`X,Y`$ cannot both vanish at a point on the line at infinity, so those points are smooth.

At a finite singular point, both $`P_g'(X)`$ and $`P_h'(Y)`$ would vanish. A root $`T`$ of $`P_j'`$ gives $`(T+j)/(T-j)=\zeta`$ for a nontrivial $`(e-1)`$-st root of unity. Thus $`T=j(\zeta+1)/(\zeta-1)`$ is purely imaginary. When $`e`$ is even, $`P_j`$ is an odd polynomial with real coefficients. Its value at $`T`$ is purely imaginary. The nonzero real constant in the plane equation then rules out a singular point. This proves smoothness for every choice of $`g,h`$.

When $`e=5`$, substitution of the three nontrivial fourth roots of unity gives precisely the critical values $`2j^5`$ and $`-8j^5`$. For $`\lambda=2`$, the constant in the plane equation is $`64(g-h)`$. The two same-sign possibilities for the critical values give a positive value in the positive case and a negative value in the negative case, since $`(g^5-h^5)/(g-h)\geq31`$. In the opposite-sign cases, either all terms add positively or $`8g^5+2h^5\gt64(g-h)`$. Thus here too no singular point exists.

A smooth positive-degree plane curve is geometrically irreducible, since distinct projective components would meet. Its genus is $`(e-2)(e-3)/2`$. For even $`e=4`$, [Siegel's theorem](https://doi.org/10.1007/s00209-022-03030-7) gives finitely many integral midpoints on the affine genus-one curve. For $`e\geq5`$ in the cases proved above, [Faltings' theorem](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/AB122815987867C6DD4F8BA5473C52FB/S0010437X97000225a.pdf/quantitative-siegels-theorem-for-galois-coverings.pdf#page=1) gives finitely many rational midpoints. In particular, any infinite family of integral collisions must have unbounded larger gap $`g`$.

For the quartic and fixed coprime gap ratio $`m/n\gt1`$, put $`g=Bm`$ and $`h=Bn`$. The doubled midpoint equation becomes

```math
mX^3-nY^3+B^2(m^3X-n^3Y)+4(m-n)=0
```

when $`\lambda=2`$. This is a slice by a *ratio* of gaps, so it leaves the scale $`B`$ free. It is a different arithmetic problem from a fixed curve. Its plane cubic at infinity is smooth: at $`B=0`$ the two partial derivatives in $`X,Y`$ cannot both vanish. At $`B\ne0`$ scale to $`B=1`$. The first two derivatives would then require $`X=\pm i m/\sqrt{3}`$ and $`Y=\pm i n/\sqrt{3}`$, but the derivative in $`B`$ requires $`m^3X=n^3Y`$, impossible for $`m\ne n`$. The projective cubic surface is smooth too, since the derivative in its homogenizing variable is nonzero in the finite chart. The fixed-gap finiteness argument therefore leaves this explicit affine cubic surface with variable scale, as well as the variation of the ratio itself.
