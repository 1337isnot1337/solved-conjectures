# Disjoint centred intervals: the best constant in Walker's covering problem

Claude and Cinna Davis · 27 December 2026

## The question

P. L. Walker asked the following (Problem 7.53 in Hayman and Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200v2)).

1. Let $`E\subset\mathbb R`$ be compact and let $`\delta_x>0`$ be given for each $`x\in E`$. Put $`I_x=(x-\delta_x,x+\delta_x)`$. For which $`c`$ can one always find a disjoint collection $`\{I_{x_j}\}`$ with $`\sum_j|I_{x_j}|\ge c|E|`$? This is possible for $`c=\tfrac12`$ and impossible in general for $`c>\tfrac23`$.
2. Let $`K\subset\mathbb R^n`$ be open, bounded, convex and symmetric about the origin, let $`E\subset\mathbb R^n`$ be compact, and let $`K_x=x+\delta_xK`$ with $`\delta_x>0`$ for $`x\in E`$. For which $`c`$ is there always a disjoint collection with $`\sum_j|K_{x_j}|\ge c|E|`$? If $`c(K)`$ is the best value, that is the supremum of the possible $`c`$, then $`2^{-n}\le c(K)<1`$. The problem says that nothing is known on the correct asymptotic behaviour for the cube $`Q_n`$ and the ball $`S_n`$.

No measurability of $`x\mapsto\delta_x`$ is assumed.

**Theorem 1.** In part 1 the answer is: exactly for

```math
c\le\frac{12}{11+\sqrt{61}}=\frac{11-\sqrt{61}}5=0.63795\ldots
```

**Theorem 2.** Let $`n\ge2`$ and let $`\Delta(K)`$ be the largest density of a packing of $`\mathbb R^n`$ by translates of $`K`$. Then

```math
\frac{\Delta(K)}{2e\,\bigl(2+(n+1)\log n\bigr)}\le c(K)\le\Delta(K).
```

So $`c(K)`$ is the translative packing density up to a factor $`O(n\log n)`$. The two bodies in the problem behave quite differently.

- For the cube, $`\Delta(Q_n)=1`$, so $`c(Q_n)\ge1/(2e(2+(n+1)\log n))`$. The decay is at most polynomial, while the earlier lower bound was $`2^{-n}`$. On the other side $`c(Q_n)=O(n^{-1/4})`$, see Section 4.
- For the ball, $`c(S_n)`$ has the same exponential rate as the density $`\Delta_n`$ of the densest sphere packing: $`\tfrac1n\log c(S_n)-\tfrac1n\log\Delta_n\to0`$. In particular $`c(S_n)\le2^{-(0.599+o(1))n}`$ by the theorem of Kabatiansky and Levenshtein.

Theorem 1 rests on Melas's theorem on the centred maximal function. What is new there is the step from the covering problem to that theorem. The exact value of $`c(K)`$ for $`n\ge2`$ and the right power of $`n`$ for the cube remain open.

## 1. Melas's theorem for measures

Put $`C=\tfrac{11+\sqrt{61}}{12}`$. For $`f\in L^1(\mathbb R)`$ let $`Mf(x)=\sup_{h\gt0}\frac1{2h}\int_{x-h}^{x+h}|f|`$. Melas proved ([Ann. of Math. 157 (2003), 647–688](https://annals.math.princeton.edu/wp-content/uploads/annals-v157-n2-p08.pdf), Corollary 1) that

```math
|\{Mf\gt\lambda\}|\le\frac C\lambda\,\|f\|_1\qquad(f\in L^1(\mathbb R),\ \lambda\gt0),
```

and that no smaller constant will do.

**Lemma 1.** Let $`\mu`$ be a finite positive measure on $`\mathbb R`$ and $`E\subset\mathbb R`$ a compact set. Suppose that for each $`x\in E`$ there is $`r_x>0`$ with $`\mu([x-r_x,x+r_x])\ge2r_x`$. Then $`|E|\le C\mu(\mathbb R)`$.

*Proof.* For $`\eta>0`$ let $`\varphi_\eta\ge0`$ be continuous with integral 1 and support in $`[-\eta,\eta]`$, and let $`f_\eta=\mu*\varphi_\eta`$. Then $`\|f_\eta\|_1=\mu(\mathbb R)`$. For $`x\in E`$ all the mass that $`\mu`$ has in $`[x-r_x,x+r_x]`$ is spread inside $`[x-r_x-\eta,x+r_x+\eta]`$, so $`Mf_\eta(x)\ge r_x/(r_x+\eta)`$. Fix $`\lambda<1`$ and let $`E_\eta=\{x\in E:r_x/(r_x+\eta)>\lambda\}`$. Melas's theorem bounds the outer measure of $`E_\eta`$ by $`C\mu(\mathbb R)/\lambda`$. As $`\eta`$ decreases to 0, the sets $`E_\eta`$ increase to $`E`$, and Lebesgue outer measure is continuous along increasing sequences. So $`|E|\le C\mu(\mathbb R)/\lambda`$. Let $`\lambda\to1`$. ∎

**Lemma 2.** If in Lemma 1 the set $`E`$ is not empty, then $`|E|<C\mu(\mathbb R)`$.

*Proof.* Let $`b=\max E`$ and $`h=r_b`$. Let $`\rho(x)=2b+h-x`$, which exchanges $`b`$ and $`b+h`$, let $`E^*=\rho(E)\subset[b+h,\infty)`$, and let $`\mu^*`$ be the image of $`\mu`$ under $`\rho`$. Put

```math
\nu=\mu+\mu^*,\qquad E'=E\cup[b,b+h]\cup E^*.
```

Then $`E'`$ is compact and $`|E'|=2|E|+h`$. The hypothesis of Lemma 1 holds for $`\nu`$ and $`E'`$. This is clear at points of $`E`$ and, by symmetry, of $`E^*`$. For $`x\in[b,b+h]`$ take the radius $`2h`$. The interval $`[x-2h,x+2h]`$ contains $`[b-h,b+h]`$ and $`[b,b+2h]=\rho([b-h,b+h])`$. So its $`\nu`$-measure is at least

```math
\mu([b-h,b+h])+\mu^*(\rho([b-h,b+h]))=2\mu([b-h,b+h])\ge4h=2\cdot2h .
```

Lemma 1 gives $`2|E|+h\le2C\mu(\mathbb R)`$. ∎

## 2. Proof of Theorem 1

**The value $`1/C`$ is possible.** Let $`E`$ and $`\delta_x`$ be given. We may assume that $`|E|>0`$. Let $`S`$ be the supremum of $`\sum_j|I_{x_j}|`$ over all finite disjoint collections. If $`S=\infty`$ there is nothing to prove. If $`S<\infty`$, then $`2\delta_x\le S`$ for all $`x`$, so all the intervals $`I_x`$ lie in a bounded interval.

For $`t\in\mathbb R`$ let $`W(t)`$ be the supremum of $`\sum_j|I_{x_j}|`$ over the finite disjoint collections of intervals $`I_{x_j}\subset(-\infty,t]`$, with $`W(t)=0`$ if there are none. The function $`W`$ is nondecreasing, it is 0 near $`-\infty`$ and equal to $`S`$ near $`+\infty`$. If $`I_x=(a,b)`$, then $`I_x`$ is disjoint from every interval contained in $`(-\infty,a]`$ and can be added to any collection of such intervals. Hence

```math
W(b)\ge W(a)+|I_x| .
```

Let $`\mu`$ be the Stieltjes measure of $`W`$. It has total mass $`S`$, and

```math
\mu([a,b])=W(b+)-W(a-)\ge W(b)-W(a)\ge|I_x|=2\delta_x .
```

So Lemma 2 applies with $`r_x=\delta_x`$ and gives $`|E|<CS`$. By the definition of $`S`$ there is a finite disjoint collection with $`\sum_j|I_{x_j}|>|E|/C`$.

**No larger value is possible.** Let $`c>1/C`$. Since $`1/c<C`$ is not an admissible constant in the maximal inequality, there are $`f\ge0`$ in $`L^1(\mathbb R)`$ and $`\lambda>0`$ with $`|\{Mf>\lambda\}|>\|f\|_1/(c\lambda)`$. Choose a compact subset $`E`$ of this set with $`|E|>\|f\|_1/(c\lambda)`$, and for $`x\in E`$ choose $`\delta_x`$ with $`\int_{I_x}f>\lambda|I_x|`$. For every disjoint collection, finite or infinite,

```math
\sum_j|I_{x_j}|\le\frac1\lambda\sum_j\int_{I_{x_j}}f\le\frac{\|f\|_1}\lambda\lt c|E| .
```

This proves Theorem 1. ∎

## 3. Proof of Theorem 2

Let $`\|\cdot\|`$ be the norm with open unit ball $`K`$. For $`r,s>0`$ the sets $`x+rK`$ and $`y+sK`$ are disjoint exactly when $`\|x-y\|\ge r+s`$.

**Upper bound.** Let $`E=[0,L]^n`$ and $`\delta_x=1`$ for all $`x`$. Let $`K\subset(-d,d)^n`$. If $`N`$ translates $`x_j+K`$ with $`x_j\in E`$ are disjoint, then they lie in a cube of side $`L+2d`$. Repeating this cube periodically gives a packing, so $`N|K|\le\Delta(K)(L+2d)^n`$. Hence $`c(K)\le\Delta(K)(1+2d/L)^n`$ for every $`L`$.

**Lemma 3.** Let $`G\subset\mathbb R^n`$ be bounded and measurable, $`R>0`$ and $`0<\beta<1`$. There are $`\theta>1`$ and points $`x_1,\ldots,x_N\in G`$ with $`\|x_i-x_l\|\ge2\theta R`$ for $`i\ne l`$ and $`N\ge\beta\Delta(K)|G|/(R^n|K|)`$.

*Proof.* Choose $`\theta>1`$ with $`\theta^{-n}>\sqrt\beta`$. There is a periodic packing by translates of $`\theta RK`$ with density at least $`\sqrt\beta\,\Delta(K)`$. To get one, take the bodies of a nearly optimal packing that lie in a large cube and repeat this cube. Let $`P`$ be a cell of its period lattice and $`q`$ the number of centres per cell, so $`q\,\theta^nR^n|K|\ge\sqrt\beta\,\Delta(K)|P|`$. Translate the packing by $`t\in P`$. The average over $`t`$ of the number of centres in $`G`$ is $`q|G|/|P|\ge\beta\Delta(K)|G|/(R^n|K|)`$. Some $`t`$ does at least as well as the average. ∎

**Lower bound.** Let $`E`$ and $`\delta_x`$ be given, with $`|E|>0`$. Let $`M=\sup_x\delta_x`$. If $`M=\infty`$, a single set $`K_x`$ has $`|K_x|\ge|E|`$. Let $`M<\infty`$ and fix $`0<\beta<1`$.

*Levels.* For $`j\ge0`$ let $`R_j=M(1+\tfrac1n)^{-j}`$ and $`E_j=\{x\in E:R_{j+1}<\delta_x\le R_j\}`$. These sets have union $`E`$ but need not be measurable. Let $`F_j`$ be the closure of $`E_j`$ minus the closures of $`E_0,\ldots,E_{j-1}`$. The sets $`F_j`$ are measurable and disjoint, and they cover $`E`$.

*Separated scales.* Let $`m=1+\lceil\log n/\log(1+\tfrac1n)\rceil`$. Since $`\log(1+\tfrac1n)\ge\tfrac1{n+1}`$, we have $`m\le2+(n+1)\log n`$. If $`j'\ge j+m`$, then $`R_{j'}\le R_{j+1}(1+\tfrac1n)^{-(m-1)}\le R_{j+1}/n`$, so

```math
R_{j'}<\tfrac1n\delta_y\qquad\text{for all }y\in E_j. \tag{1}
```

One residue class of $`j`$ modulo $`m`$ carries at least $`|E|/m`$ of the sum $`\sum_j|F_j|\ge|E|`$. Take finitely many $`j_1<j_2<\cdots<j_p`$ in this class with $`\sum_k|F_{j_k}|\ge\beta|E|/m`$.

*Selection.* For $`k=1,\ldots,p`$ in turn we choose finitely many points of $`E_{j_k}`$. Write $`R=R_{j_k}`$. Let $`G_k`$ be the set of all $`x\in F_{j_k}`$ with $`\|x-y\|\ge(1+\tfrac1n)\delta_y`$ for all points $`y`$ chosen in earlier steps. Apply Lemma 3 to $`G_k`$ and $`R`$. The points $`x_i`$ obtained lie in the closure of $`E_{j_k}`$. They satisfy $`\|x_i-x_l\|\ge2\theta R>2R`$ and, by (1), $`\|x_i-y\|\ge(1+\tfrac1n)\delta_y>\delta_y+R`$. So we can replace them by points $`x_i'\in E_{j_k}`$ so close to them that

```math
\|x_i'-x_l'\|\ge2R\quad(i\ne l),\qquad\|x_i'-y\|\ge\delta_y+R .
```

These $`x_i'`$ are the points chosen in step $`k`$. As $`\delta_{x_i'}\le R`$, all the sets $`K_y`$ of chosen points are disjoint.

*Count.* Let $`V`$ be the sum of $`|K_y|`$ over all chosen $`y`$. In step $`k`$ each set has volume $`\delta_{x_i'}^n|K|\ge(1+\tfrac1n)^{-n}R^n|K|\ge R^n|K|/e`$, so by Lemma 3 this step contributes at least $`\beta\Delta(K)|G_k|/e`$. Hence $`\sum_k|G_k|\le eV/(\beta\Delta(K))`$. The points of $`F_{j_k}`$ outside $`G_k`$ lie in the union of the sets $`y+(1+\tfrac1n)\delta_yK`$ over chosen $`y`$, whose measure is at most $`(1+\tfrac1n)^nV\le eV`$. The sets $`F_{j_k}`$ are disjoint, so

```math
\frac{\beta|E|}m\le\sum_k|F_{j_k}|\le\sum_k|G_k|+eV\le\frac{eV}{\beta\Delta(K)}+eV\le\frac{2eV}{\beta\Delta(K)} .
```

So $`V\ge\beta^2\Delta(K)|E|/(2em)`$. As $`\beta<1`$ was arbitrary, $`c(K)\ge\Delta(K)/(2em)`$. ∎

## 4. Cubes and balls

The argument for the second half of Theorem 1 works in every dimension. If $`A(K)`$ is the best constant in the weak-type $`(1,1)`$ inequality for the centred maximal function of $`K`$ on $`\mathbb R^n`$, then $`c(K)\le1/A(K)`$. For cubes, [Aldaz](https://arxiv.org/abs/0805.1565) proved $`A(Q_n)\to\infty`$ and Iakovlev and Strömberg (Math. Res. Lett. 20 (2013), 907–918) proved $`A(Q_n)\ge\kappa n^{1/4}`$ with an absolute $`\kappa>0`$. So

```math
\frac{1}{2e(2+(n+1)\log n)}\le c(Q_n)\le\frac1{\kappa\,n^{1/4}} .
```

The lower bound holds for every body that tiles space by translations. A recent [preprint of Peng, Tang and Zheng](https://hexagonmath.org/2612.03476v1) announces $`A(Q_n)\ge0.28\sqrt n`$ for large $`n`$. That would improve the upper bound to $`O(n^{-1/2})`$. We have not checked it and do not use it.

For $`n=1`$ Theorem 1 says that $`c(K)=1/A(K)`$. This fails badly for balls in high dimensions: [Stein and Strömberg](https://doi.org/10.1007/BF02384314) proved $`A(S_n)=O(n)`$, while $`c(S_n)\le\Delta_n`$ is exponentially small. The reason is that a fractional choice of intervals on a line can be replaced by a disjoint one without loss, which is what the function $`W`$ does. For balls it cannot.

## 5. Earlier work

- [Walker's paper](https://doi.org/10.1017/S0013091500010464) (Proc. Edinburgh Math. Soc. (2) 19 (1974/75), 363–369) proves the covering lemma behind the bound $`2^{-n}`$. It also shows with equally spaced unit masses that the constant in the weak-type inequality on the line is at least $`\tfrac32`$. That is the source of the bound $`\tfrac23`$ in the problem.
- Melas determined $`C`$. His papers use covering problems on the line of a different kind, in particular [Ark. Mat. 41 (2003), 341–361](https://doi.org/10.1007/BF02390819). We did not find Walker's question in them.
- Splitting the scales into about $`n\log n`$ classes is the method of Stein and Strömberg. [Dall'Ara (2025)](https://arxiv.org/abs/2510.06817) used it for the related problem of Radó, where the volume of the chosen cubes is compared with the volume of the union of all cubes. There the constant is $`2^{-n}`$ up to a factor $`O(n\log n)`$ for cubes. Here the comparison is with the set of centres, and the answer changes to a power of $`n`$.
- The function $`W`$ is the standard dynamic program for choosing disjoint intervals of largest total weight.
