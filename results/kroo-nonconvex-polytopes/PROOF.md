# Exceptional zero sets of non-convex polytopes

Claude and Cinna Davis · 27 December 2026 · [Issue #3510](https://github.com/1337isnot1337/solved-conjectures/issues/3510)

The source of the problem is A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5.

Let $`H_n`$ be the space of real homogeneous polynomials of degree $`n`$ on $`\mathbb R^d`$, $`d\ge2`$. Let $`K\subset\mathbb R^d`$ be a compact set with $`K=-K`$ that is star-like: $`tx\in\mathop{\mathrm{int}}K`$ for $`x\in K`$ and $`0\le t<1`$. Its gauge $`p(x)=\min\{t\ge0:x\in tK\}`$ is continuous, even, positively homogeneous of degree one, and $`\partial K=\{p=1\}`$. Let $`\mathcal A(K)`$ be the set of uniform limits on $`\partial K`$ of sums $`h_n+h_{n+1}`$ with $`h_n\in H_n`$, $`h_{n+1}\in H_{n+1}`$, $`n\to\infty`$. Kroó’s exceptional zero set is
```math
 Z(K)=\{x\in\partial K:f(x)=0\text{ for all }f\in\mathcal A(K)\},
```
and $`\mathcal A(K)`$ consists of all continuous functions that vanish on $`Z(K)`$.

Now let $`K`$ be a non-convex polytope of this kind. Kroó showed that $`Z(K)`$ contains the inner faces of dimension $`d-2`$ and is contained in the union of the inner facets, and asked whether it equals that union (Problem 6).

**Theorem 1.** For every $`d\ge2`$ there is a non-convex star-like polytope $`K=-K`$ in $`\mathbb R^d`$ with an inner facet $`F`$ that lies in the interior of the convex hull of $`K`$ and has a relative interior point outside $`Z(K)`$. So the answer to Problem 6 is no.

**Theorem 2.** Let $`K=-K`$ be a star-like polytope, and let $`v\in\partial K`$ be a point near which $`p=\min(l_1,l_2)`$ for two different linear functionals with $`l_1(v)=l_2(v)=1`$. Then $`Z(K)`$ contains a neighbourhood of $`v`$ in $`\partial K`$.

The points $`v`$ in Theorem 2 are the points where exactly two facets meet at a reentrant angle. They exist on every non-convex star-like polytope. Indeed, $`p`$ is linear on each cone over a facet, and across a wall between two such cones it is either the maximum or the minimum of the two linear functionals. If it were the maximum at every wall, $`p`$ would be convex along every line that avoids the cones of codimension two, hence convex by continuity. So $`Z(K)`$ is always larger than the union of the inner faces of dimension $`d-2`$, and by Theorem 1 it can be smaller than the union of the inner facets.

## 1. The example

Write $`x=(x_1,x')`$ with $`x'\in\mathbb R^{d-1}`$, let $`\|x'\|`$ be the maximum norm and $`|x'|`$ the Euclidean norm. Put
```math
 m=\frac1{4(d-1)},\qquad \varphi(x')=1+m\,(\|x'\|-1)_+,\qquad K=\{\|x'\|\le\tfrac32,\ |x_1|\le\varphi(x')\}.
```
This is a box with a flat-bottomed dent in the two faces $`x_1=\pm(1+m/2)`$. In the plane it is the octagon with vertices $`(\pm1,\pm1)`$ and $`(\pm\frac98,\pm\frac32)`$.

*$`K`$ is a star-like polytope.* Its boundary is a finite union of polytopes of dimension $`d-1`$, and $`K=-K`$. Let $`x\in K`$ and $`0\lt t<1`$. We need $`t\varphi(x')<\varphi(tx')`$. Let $`r=\|x'\|`$. If $`r\le1`$, this is $`t<1`$. If $`tr\ge1`$, the difference is $`\varphi(tx')-t\varphi(x')=(1-t)(1-m)>0`$. If $`tr<1\lt r`$, it is $`1-t(1-m)-mtr>1-t(1-m)-m=(1-t)(1-m)>0`$.

*The inner facet.* The set $`F=\{1\}\times[-1,1]^{d-1}`$ is a facet. The convex hull of $`K`$ is $`[-1-\frac m2,1+\frac m2]\times[-\frac32,\frac32]^{d-1}`$, since $`K`$ is contained in this box and contains its vertices. So $`F`$ is in the interior of the convex hull and $`K`$ is not convex.

*A family of quadratic forms.* For $`s\in\mathbb R^{d-1}`$ let
```math
 q_s(x)=x_1^2-\frac{|x'-x_1s|^2}{4(d-1)}.
```

**Lemma 3.** $`|q_0|<1`$ on $`\partial K`$ except at the two points $`\pm e_1`$, where $`q_0=1`$.

*Proof.* Let $`r=\|x'\|\le|x'|`$. From below, $`q_0\ge-|x'|^2/(4(d-1))\ge-r^2/4\ge-\frac9{16}`$. From above, $`q_0\le\varphi(x')^2-r^2/(4(d-1))`$. If $`r\le1`$, the right side is $`1-r^2/(4(d-1))`$, which is less than $`1`$ unless $`x'=0`$, and then $`x=\pm e_1`$. If $`r=1+\sigma`$ with $`0<\sigma\le\frac12`$, then
```math
 \varphi^2-1=m\sigma(2+m\sigma)<4m\sigma=\frac{4\sigma}{4(d-1)}\le\frac{(1+\sigma)^2}{4(d-1)}. \qquad\square
```

*Proof of Theorem 1.* The set $`V=\{x\in\partial K:x_1=\pm1,|x'|<\frac12\}`$ is relatively open in $`\partial K`$. By Lemma 3 and compactness there are $`\eta\in(0,1)`$ and $`\delta\in(0,\frac14)`$ with $`|q_s|\le1-\eta`$ on $`\partial K\setminus V`$ for all $`|s|\le\delta`$. Let $`\psi:\mathbb R^{d-1}\to[0,\infty)`$ be continuous with $`\psi(0)>0`$ and $`\psi=0`$ outside $`|s|<\delta`$. Define
```math
 h_{2n}(x)=c_n\int_{\mathbb R^{d-1}}\psi(s)\,q_s(x)^n\,ds,\qquad c_n^{-1}=\int_{|s|\le1}\left(1-\frac{|s|^2}{4(d-1)}\right)^n ds.
```
This is a homogeneous polynomial of degree $`2n`$, and $`c_n=O(n^{(d-1)/2})`$. On $`\partial K\setminus V`$ we have $`|h_{2n}|\le Cc_n(1-\eta)^n\to0`$. At $`x=\pm(1,x')\in V`$ we have $`q_s(x)=1-|x'-s|^2/(4(d-1))`$ with $`|x'-s|\le\frac34`$ on the support of $`\psi`$. The kernels $`c_n(1-|s|^2/(4(d-1)))^n1_{|s|\le1}`$ form an approximate identity, so $`h_{2n}(x)\to\psi(x')`$ uniformly on $`V`$. Hence $`h_{2n}`$ converges uniformly on $`\partial K`$ to the continuous function $`f`$ equal to $`\psi(x')`$ at $`\pm(1,x')\in V`$ and zero elsewhere. Adding the zero polynomial of odd degree gives $`f\in\mathcal A(K)`$. Since $`f(e_1)=\psi(0)>0`$, the point $`e_1`$ of $`F`$ is not in $`Z(K)`$. $`\square`$

## 2. Reentrant angles

**Lemma 4.** Let $`P`$ be a real polynomial of degree at most $`N`$ in one variable, and let $`s>0`$. Then
```math
 \log|P(0)|\le\frac1{2\pi}\int_0^{2\pi}\log\left|P\left(\frac s{\cos\theta}\right)\right|d\theta
 =\frac1\pi\int_{|t|>s}\log|P(t)|\,\frac{s\,dt}{|t|\sqrt{t^2-s^2}}.
```

*Proof.* We may assume $`P(0)\neq0`$. The function $`H(w)=(1+w^2)^NP(2sw/(1+w^2))`$ is a polynomial with $`H(0)=P(0)`$. Jensen’s inequality gives $`\log|H(0)|\le\frac1{2\pi}\int_0^{2\pi}\log|H(e^{i\theta})|d\theta`$. Now $`2se^{i\theta}/(1+e^{2i\theta})=s/\cos\theta`$, and $`\frac1{2\pi}\int_0^{2\pi}\log|1+e^{2i\theta}|d\theta=0`$. The second form is the substitution $`t=s/\cos\theta`$. $`\square`$

*Proof of Theorem 2.* The functionals $`l_1,l_2`$ are linearly independent, because they are different and agree at $`v`$. Choose $`w`$ with $`l_1(w)=0`$ and $`l_2(w)=-1`$. There are $`r\in(0,1)`$ and a neighbourhood $`V_0`$ of $`v`$ in $`\partial K`$ such that $`p=\min(l_1,l_2)`$ at $`y+tw`$ for all $`y\in V_0`$, $`|t|\le r`$. Consider a point $`y\in V_0`$ with $`l_1(y)=1`$, and put $`\delta=l_2(y)-1\ge0`$. Then
```math
 p(y+tw)=\min(1,1+\delta-t)\qquad(|t|\le r). \tag{1}
```
There is also a constant $`B\geq 1`$ with $`p(y+tw)\le B(1+|t|)`$ for all $`t\in\mathbb R`$ and $`y\in\partial K`$.

Let $`h\in H_N`$ with $`|h|\le C`$ on $`\partial K`$, so $`|h|\le Cp^N`$ everywhere. Apply Lemma 4 to $`P(t)=h(y+tw)`$ with a number $`s\in(0,r/2)`$. If $`\delta\le s/2`$ then by (1) $`\log p(y+tw)\le0`$ for $`s<|t|\le r`$, and $`\log p(y+tw)\le-(t-\delta)\le-t/2`$ for $`s\lt t\le r`$. Since $`\sqrt{t^2-s^2}\le|t|`$, and $`\sqrt{t^2-s^2}\ge|t|/2`$ when $`|t|\ge r>2s`$,
```math
 \frac1N\log\frac{|h(y)|}C\le-\frac1\pi\int_s^r\frac t2\cdot\frac s{t^2}dt+\frac1\pi\int_{|t|>r}\log\big(B(1+|t|)\big)\frac{2s}{t^2}dt
 =s\left(C_1-\frac1{2\pi}\log\frac rs\right),
```
where $`C_1`$ depends only on $`B`$ and $`r`$. Fix $`s`$ so small that the bracket is less than $`-1`$. Then $`|h(y)|\le Ce^{-sN}`$ for every $`y\in V_0`$ with $`l_1(y)=1`$ and $`l_2(y)\le1+s/2`$. Exchanging the two functionals gives the same bound, after decreasing $`s`$, for every $`y\in V_0`$ with $`l_2(y)=1`$ and $`l_1(y)\le1+s/2`$. Every point of $`\partial K`$ close to $`v`$ is of one of these two kinds.

Let $`f\in\mathcal A(K)`$ be the limit of $`h_n+h_{n+1}`$. Since $`\partial K=-\partial K`$, the even and odd parts converge separately, so $`h_n`$ and $`h_{n+1}`$ are bounded on $`\partial K`$ uniformly in $`n`$. By the bound just proved both tend to zero on a fixed neighbourhood of $`v`$, and $`f=0`$ there. $`\square`$

The neighbourhood in Theorem 2 cannot be replaced by the union of the adjacent facets. In the plane the example of Section 1 has reentrant vertices $`(1,\pm1)`$. Both are ends of the edge $`F`$, and the middle of $`F`$ is outside $`Z(K)`$.
