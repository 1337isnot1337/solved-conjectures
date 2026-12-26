# A1078 · Independent reading of the theorem

The assertion is the conjunction of the two statements below. Throughout, $`\mathbb N`$ includes zero. For real $`\alpha,d`$ put
```math
 B(i,j)\iff \{\alpha(i-j)^2\}\lt d,
 \qquad
 S=\{t\in\mathbb N:1\le t\le p,\ B(t,i),\ B(t,j)\},
```
where braces around a real number mean its fractional part and the difference is taken in the reals. Write
```math
 C=|S\setminus\{i,j\}|,\qquad
 L=C+\mathbf 1_{\{i\ne j\ \mathrm{and}\ B(i,j)\}},\qquad
 R_{\alpha,d}(p,i,j)=\left(\frac{|S|}{p},\frac{C}{p},\frac{L}{p}\right).
```
Write $`L_{\alpha,d}(p,i,j)`$ for $`L`$ when specifying the arguments. For given $`c>1`$ and $`K\in\mathbb N`$, the common conditions on a witness $`(k,p,i,j)\in\mathbb N^4`$ are
```math
 K\lt k\lt p,\qquad p=\lfloor ck\rfloor,\qquad 1\le i\lt j\le p.
 \tag{1}
```
Here $`ck>0`$, so the floor is a natural number.

## 1. Deviations on both sides

For every irrational real $`\alpha`$, every real $`d`$ with $`0<d<1`$, and every real $`c>1`$, let
```math
 r=\min(d,1-d),\qquad
 H(d)=\begin{cases}
 r^2/2 & r\le 1/4,
 \\ r/2-1/16-r^2/2 & r>1/4.
 \end{cases}
```
Then $`H(d)>0`$, and for every real $`\eta>0`$ both of the following hold.

For every $`K\in\mathbb N`$ there is a witness satisfying (1) for which **each** entry $`x`$ of $`R_{\alpha,d}(p,i,j)`$ satisfies
```math
     x\lt d^2-\frac{2H(d)}{5}+\eta.
```

For every $`K\in\mathbb N`$ there is a witness satisfying (1) for which **each** entry $`x`$ of $`R_{\alpha,d}(p,i,j)`$ satisfies
```math
     d^2+\frac{2H(d)}{5}-\eta\lt x.
```

The two existence statements permit separate choices of all four integers, even for the same $`K`$. Within either statement a single choice must give the strict inequality for all three rates simultaneously.

## 2. A bound uniform over thresholds

For every real $`c`$ with
```math
 1\lt c<\frac{3+\sqrt{5}}{2},
```
there exists a real $`\varepsilon_0>0`$ such that $`D=1/\sqrt c+\varepsilon_0<1`$ and the following holds. For **every** irrational real $`\alpha`$ and **every** $`K\in\mathbb N`$ there exists a witness satisfying (1) such that
```math
 \forall d\in\mathbb R,\qquad
 d\le D\ \Longrightarrow\ L_{\alpha,d}(p,i,j)\lt k.
```

The same $`\varepsilon_0`$ works for all such $`\alpha`$. The four integers may depend on $`\alpha`$ and $`K`$, but they must work simultaneously for every real $`d\le D`$, including $`D`$ itself and all nonpositive values. The strict bound uses the integer count $`L`$ directly.
