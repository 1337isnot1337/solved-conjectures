# A logarithmic saving for seven or more summands

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1364>

For $`k\ge7`$, let $`h_k^*(n)`$ be the least integer $m$ such that every subset of $`[1,2n]`$ of size at least $`n+m`$ contains all pairwise sums of some $k$ distinct positive integers, with all $`\binom k2`$ sums different. The summands need not belong to the set.

**Theorem.** For fixed $`k\ge7`$ put $`d=2^{k-7}`$. Then
```math
 h_k^*(n)\ll_k n^{1-1/(8d)}(\log n)^{-1/(400d)}. \tag{1}
```
This applies in particular when repeated sums are allowed, when summands may be arbitrary integers, or both. At seven the upper bound is $`O(n^{7/8}(\log n)^{-1/400})`$ in all four versions.

[Bennet Luis Koch, Theorem 3](https://doi.org/10.5281/zenodo.24543678) obtained the power in (1) for unrestricted integer summands. His [December paper, Theorems 1 and 2](https://doi.org/10.5281/zenodo.25128830) improves the constants and treats positive summands and distinct sums. The logarithmic factor in (1) saves an unbounded factor for every fixed $k$. Even at seven summands the gap to the lower exponent $`2/3`$ remains.

Call the pairwise averages of distinct roots their labels. Let $`F_r^*(n)`$ be the maximum size of a subset of $`[1,n]`$ in which no $r$ distinct integer roots have all their labels present and pairwise different. Write $`F_r^{+,*}(n)`$ for the version with positive roots. We prove the bound in (1) for these two quantities at $`r=k-2`$ and use Koch's comparison.

The main step is a count of seven vertices of a cube in the five-root problem. We only need a lower bound when the set has few repeated differences. This condition lets us replace its normalized indicator by a nonnegative function of small second moment. We use counting measure for Fourier coefficients and probability measure for physical variables.

## Packing and normalization

We first treat $`F_5^*(n)`$. Suppose to the contrary that for arbitrarily large $n$ there is an avoiding set $`B\subseteq[1,n]`$ with
```math
 m=|B|\ge n^{7/8}/K,\qquad N=4n,\qquad K=(\log N)^{1/400}.
```
Work on $`G=\mathbb Z/N\mathbb Z`$. Write $`D=N/m`$, $`f=D1_B`$ and set
```math
 \begin{aligned}
 R(a)&=\mathbb E_x f(x)f(x+a),
 \\ P(a,b)&=\mathbb E_x f(x)f(x+a)f(x+b),
 \\ W(a,b)&=\mathbb E_x f(x)f(x+a)f(x+b)f(x+a+b).
 \end{aligned}
```
Thus $`\mathbb E f=1`$, $`D\ll K N^{1/8}`$, $`R(0)=D`$. Any contributing $a,b$ in $P$ have unique integer representatives in $`(-n,n)`$. The square condition then agrees with the integer condition since $`N=4n`$.

We record the bounds
```math
 R(a)\ll K^2\quad (a\ne0),\qquad
 \|W\|_2\ll K^4,\qquad
 \mathbb E_{a,b}W(a,b)P(a,b)\ll K^7 N^{-1/8}. \tag{2}
```
Here are the details. Write $`p=NP/D^3`$ and $`g=NW/D^4`$ for the unnormalized counts. We adapt the [translated triple inequality](https://github.com/1337isnot1337/solved-conjectures/blob/deecbeee71aba4596a96efa1968b6450fbeeb152/research/erdos-866-pairwise-sums/triples.md) to distinct labels.

For a finite set $V$ of increments write $`L_V=\{v+w:v,w\in V,\ v\ne w\}`$. If all unordered pairs of different elements have different sums, the same holds after adjoining any
```math
 h\notin \mathcal E(V):=V\cup (L_V-V),\qquad
 L_V-V=\{l-v:l\in L_V,\ v\in V\}.
```
Indeed the new sums $`h+v`$ are distinct and avoid the old ones.

For distinct $`0,a,b`$ put $`V=\{0,a,b\}`$. We claim $`pg\ll n`$. Assume $`g>0`$ and use integer representatives. Group the ordered pairs of a square base $u$ and a triple base $x$ by $`h=x-u`$. Thus $`u,u+a,u+b,u+a+b`$ and $`x,x+a,x+b`$ belong to $B$. Discarding $`h\in\mathcal E(V)`$ costs $`O(n)`$ pairs. For a remaining difference fix one such $u$ and put $`V'=V\cup\{h\}`$. For any triple base $y$ with $`y+h\in B`$ we must have $`t=y-u\in\mathcal E(V')`$. Otherwise the roots
```math
 u+2v\qquad(v\in V'\cup\{t\})
```
are distinct with different labels. Those labels are $`u+a,u+b,u+a+b`$, the triples based at $x,y$, and $`y+h`$, all in $B$. Each first coordinate in this difference class is such a $y$, so there are only $`O(1)`$ pairs per class and fewer than $`2n`$ classes.

In particular $`g\le\sqrt{pg}\ll\sqrt n`$ away from the three exceptional lines. For a fixed nonzero $a$, summing $g$ over $b$ gives the square of the number of pairs at difference $a$. The exceptions cost at most $`2n`$, so that number is $`O(n^{3/4})`$. This gives the first bound in (2). Off the lines $`W\ll K^4`$. Everywhere $`W\le D^3`$. The exceptional contribution to $`\mathbb E W^2`$ is $`O(D^6/N)`$, proving the second bound. Finally $`\sum_{a,b}pg\ll N^3`$ including the exceptions since $`pg\le n^2`$ everywhere. Multiplication by $`D^7/N^4`$ gives the last bound.

## Controlling small Fourier coefficients

Write $`A_\xi=\widehat f(\xi)=\mathbb E_x f(x)\overline{\chi_\xi(x)}`$, where $`\chi_\xi(x)=\exp(2\pi i\xi x/N)`$. Put $`\sigma_\xi=|A_\xi|^2`$. Fourier inversion gives $`R=\sum_\xi\sigma_\xi\chi_\xi`$. From (2) and the value at zero,
```math
 \|R\|_4\ll K^2,\qquad
 \|\sigma\|_{\ell^2}=\|R\|_2\ll K^2,\qquad
 \|A\|_{\ell^4}\ll K,\qquad \sum_\xi \sigma_\xi=D. \tag{3}
```

Define $`u(t)=\sum_{|A_\xi|\le t}|A_\xi|^4`$. We first show that
```math
 u(t)\ll K^3t^{1/4}+K^2u(t^{3/2})^{1/4} \qquad (0\lt t\lt 1). \tag{4}
```
Let $`b_\xi=\sigma_\xi 1_{|A_\xi|\le t}`$, $`C_\lambda=\sum_\xi b_\xi b_{\xi-\lambda}`$, and $`H=\sum_\xi b_\xi A_\xi\chi_\xi`$. Since $b$ is even and $`0\le b\le\sigma`$, the entries of $C$ are bounded by the Fourier coefficients of $`R^2`$. Hence
```math
 \|C\|_{\ell^2}\le\|R\|_4^2\ll K^4 .
```
By positivity of $f$, Cauchy–Schwarz and expansion,
```math
 u(t)^2=|\mathbb E f\overline H|^2\le\mathbb E f|H|^2
 \le\sum_{\xi,\eta}(b_\xi b_\eta)^{3/2}|A_{\xi-\eta}|.
```
Take $`T=t^{3/2}`$. For $`|A_{\xi-\eta}|>T`$ bound $`(b_\xi b_\eta)^{1/2}\le t^2`$ and $`|A_{\xi-\eta}|\le \sigma_{\xi-\eta}/T`$. This part is at most $`(t^2/T)\sum C_\lambda\sigma_\lambda\ll t^{1/2}K^6`$. For the other pairs Cauchy–Schwarz gives at most
```math
 \left(\sum_{\xi,\eta} b_\xi^2 b_\eta^2\right)^{1/2}
 \left(\sum_{|A_\lambda|\le T} C_\lambda\sigma_\lambda\right)^{1/2}
 \ll u(t) K^2 u(T)^{1/4}.
```
If the first part accounts for at least half of the upper bound for $`u(t)^2`$, take its square root. Otherwise divide the second bound by $`u(t)`$ when positive. This proves (4).

Set $`L=\log N`$, $`h=\lfloor L^{1/4}\rfloor`$, $`t_0=N^{-1/(16h)}`$, $`t_j=t_0^{(3/2)^j}`$. Let $J$ be least with $`(3/2)^J\ge4h`$. We have $`u(t_J)\le Dt_J^2\ll K N^{-3/8}`$. Iterating (4) yields
```math
 u(t_0)\ll K^4\left(\sum_{j=0}^{J-1} t_j^{1/4^{j+1}}+
 (K N^{-3/8})^{1/4^J}\right)
 \ll K^5(J+1)\exp(-cL/4^J)
```
for an absolute $`c>0`$. In the iteration use $`(x+y)^{1/4}\le x^{1/4}+y^{1/4}`$ and $`\sum_{j\ge0}4^{-j}=4/3`$. The slowest decay in the sum occurs at $`j=J-1`$. Since $`4^J\ll h^{7/2}`$ by $`(3/2)^{7/2}>4`$, this is smaller than any fixed negative power of $L$.

## Intermediate coefficients

Let $`\theta=h^{-1/2}`$, $`S=\{\xi:t_0\lt |A_\xi|\le\theta\}`$, and $`U=\sum_{\xi\in S}\sigma_\xi\chi_\xi`$. This is real and has nonnegative Fourier coefficients dominated by those of $R$. Therefore
```math
 \mathbb E U^{2h}\le \mathbb E R U^{2h-1}
 \ll K^2\,\mathbb E |U|^{2h-1}+D U(0)^{2h-1}/N .
```
The first inequality follows by expanding the Fourier coefficients of $`U^{2h-1}`$. By (3),
$`U(0)\le t_0^{-2}\sum\sigma_\xi^2\ll K^4 N^{1/(8h)}`$.
Thus the last term tends to zero, since $`h\log K=o(L)`$. Hölder gives $`\|U\|_{2h}\ll K^2`$.

Write $`v=\sum_{\xi\in S}\sigma_\xi^2`$. If $`v>2h\theta^4`$, count just the terms in the moment expansion in which the first $h$ frequencies are distinct members of $S$ and the last $h$ are their negatives in any order. This gives
```math
 \mathbb E U^{2h}\ge h!\prod_{j=0}^{h-1}(v-j\theta^4)\ge h!(v/2)^h.
```
At each choice the used frequencies remove weight at most $`j\theta^4`$. As $`h!\ge(h/e)^h`$, we obtain $`v\ll K^4/h`$ in both cases. Combining with the estimate for $`u(t_0)`$ gives
```math
 \sum_{|A_\xi|\le\theta}|A_\xi|^4\ll K^4/h. \tag{5}
```

## A nonnegative approximation

We smooth on a Bohr set as in [Prendiville, *Solving equations in dense Sidon sets*, Lemma 2.3](https://arxiv.org/pdf/2005.03484#page=8). Here we need the fourth-power error in (5) to transfer the cube count.

Let $`\Lambda=\{\xi:|A_\xi|>\theta\}`$. Its size is $`O(K^4h^2)`$. Put
```math
 Z=\{z\in G:|\chi_\xi(z)-1|\le 1/h\text{ for all }\xi\in\Lambda\},
 \qquad f_0(x)=\mathbb E_{z\in Z} f(x+z).
```
Partition each unit circle into $`\lceil 8h\rceil`$ equal arcs and take the largest simultaneous class of the points $`(\chi_\xi(x))_{\xi\in\Lambda}`$. Subtracting one member of the class from all members gives
$`|Z|\ge N\lceil 8h\rceil^{-|\Lambda|}=N^{1-o(1)}`$.
The function $`f_0`$ is nonnegative of mean one. Let $`A_0=\widehat f_0`$. We have
```math
 \|A_0\|_{\ell^2}^2=\|f_0\|_2^2=\mathbb E_{z,z'\in Z}R(z-z')
 \ll K^2+D/|Z|\ll K^2.
```
Clearly $`|A_0|\le|A|`$. On $`\Lambda`$ we have $`|A_0-A|\le |A|/h`$, so (3) and (5) imply
```math
 \Delta:=\|A-A_0\|_{\ell^4}\ll K h^{-1/4}. \tag{6}
```

## Transfer of the count

Let $`P_0,W_0`$ denote the counts using $`f_0`$. We show
```math
 \left|\mathbb E WP-\mathbb E W_0P_0\right|\ll K^7 h^{-1/8}. \tag{7}
```
All Fourier transforms of the counts are now on $`G^2`$. First,
```math
 \widehat P(\xi,\eta)=A_\xi A_\eta A_{-\xi-\eta}.
```
By telescoping the three factors, Parseval and $`|A_0|\le |A|`$,
```math
 \|P-P_0\|_2
 \le 3\left(\sum_\xi |A_\xi-A_{0,\xi}|^2
 \sum_\eta \sigma_\eta \sigma_{-\xi-\eta}\right)^{1/2}
 \le 3\Delta\|R\|_4.
```
Indeed the inner sum is the Fourier coefficient of $`R^2`$ at $`-\xi`$. Thus $`|\mathbb E W(P-P_0)|\ll K^6\Delta`$ by (2).

Second, by Fourier expansion,
```math
 \widehat W(\xi,\eta)=
 \sum_\lambda A_{\lambda-\xi-\eta} A_{\xi-\lambda} A_{\eta-\lambda} A_\lambda .
```
Telescoping and Hölder give $`\|\widehat W-\widehat W_0\|_{\ell^\infty}\ll K^3\Delta`$. We also have $`\|W_0\|_2\le\|f_0\|_2^4`$. Indeed its squared norm is the average product over the eight vertices of a cube $`x+\{0,a\}+\{0,b\}+\{0,c\}`$. Split the vertices into $`x,x+a,x+b,x+c`$ and their four opposites. Both lists are uniform on $`G^4`$ since one can start at either end of the cube, and Cauchy–Schwarz gives the bound. Together with (2), Parseval and interpolation this shows
```math
 \|\widehat W-\widehat W_0\|_{\ell^4}
 \ll (K^3\Delta)^{1/2} K^2.
```
Young's convolution inequality on the dual group gives $`\|\widehat P_0\|_{\ell^{4/3}}\le \|A_0\|_{\ell^2}^3`$. Apply it to the convolution of two copies of $`|A_0|^{4/3}`$ in $`\ell^{3/2}`$ and pair with a third copy reflected. Hence $`|\mathbb E(W-W_0)P_0|\ll K^{13/2}\Delta^{1/2}`$. This and (6) prove (7).

Finally let $`M=2\|f_0\|_2^2`$ and $`f_1=\min(f_0,M)`$. Then $`\mathbb E f_1\ge 1/2`$ since $`\mathbb E f_0 1_{f_0>M}\le \|f_0\|_2^2/M`$. For the corresponding counts $`W_1,P_1`$ we have $`W_1\le M P_1`$ and $`\mathbb E W_1=\sum_\xi|\widehat f_1(\xi)|^4\ge 2^{-4}`$. Thus
```math
 \mathbb E W_0P_0\ge M^{-1}\mathbb E W_1^2\ge 2^{-8}/M\gg K^{-2}.
```
This contradicts (2) and (7), since $`K^9 h^{-1/8}\to0`$. This proves (1) at five integer roots.

## Extension to more roots

Let $`r=k-2`$ and let $`A\subseteq[1,n]`$ avoid $r$ integer roots with distinct labels in $A$. Using the exclusion rule from [Koch, Section 2.1](https://doi.org/10.5281/zenodo.25128830), choose $`r-5`$ positive shifts successively, each time replacing the current set $X$ by $`X\cap(X-w)`$ for the chosen shift $w$. Keep all subset sums of the shifts distinct by excluding positive differences of earlier subset sums. At most $`4^r`$ shifts are excluded. When $`|X|\ge 4\cdot4^r+2`$, count unordered pairs and discard the excluded differences to retain at least $`|X|^2/(4n)`$ points. If the procedure stops early after $j$ steps then $`|A|\ll_r n^{1-1/2^j}`$, which suffices. Otherwise let $F$ be the chosen shifts and $B$ the final set. We have
```math
 |B|\ge |A|^d/(4n)^{d-1},\qquad
 x+\sum_{w\in I} w\in A\quad (x\in B,\ I\subseteq F).
```

For this $B$ the proof of (2) changes only in the number of exceptions. Start with $`V_0=F\cup\{0\}`$. Its proper pair sums are distinct by the subset sum condition. Allow all $`a\notin\mathcal E(V_0)`$ and $`b\notin\mathcal E(V_0\cup\{a\})`$, and use the same packing argument with $`V=V_0\cup\{a,b\}`$. If $`h\notin\mathcal E(V)`$ and $`t\notin\mathcal E(V\cup\{h\})`$ as there, the $r$ roots $`u+2v`$ for $`v\in V\cup\{h,t\}`$ have distinct labels. The labels involving the added shifts lie in $A$ because $`u,u+a,u+b,x,y\in B`$ and we may add a singleton or a two-element subset sum from $F$. This gives the required contradiction.

Thus $`pg\ll_r n`$ except on $`O_r(1)`$ entire rows and at $`O_r(1)`$ entries per remaining row. In (2) we allow $`O_r(1)`$ exceptional differences with $`R(a)\le D`$ in place of just zero. This costs $`O_r(D^4/N)`$ in the fourth moment of $R$, $`O_r(D U(0)^{2h-1}/N)`$ in the intermediate coefficient estimate, and $`O_r(D/|Z|)`$ in smoothing. All are negligible. The resulting bound on $B$ proves
```math
 F_r^*(n)\ll_r n^{1-1/(8d)}(\log n)^{-1/(400d)} .
```

For positive roots, split the label set into intervals $`[2^j,2^{j+1}-1]`$. On any one interval a root reconstructed as the sum of two labels minus a third is positive. Translate the interval to $`[1,2^j]`$, apply the integer estimate, then translate roots back by the same amount. Summing preserves the bound, since intervals with $`2^j\le\sqrt n`$ together have $`O(\sqrt n)`$ points and on the others $`\log(2^j)\asymp\log n`$. Thus the estimate holds for $`F_r^{+,*}(n)`$ too.

## Passing from labels to sums

We give the argument of [Koch, Section 2.2, (4)](https://doi.org/10.5281/zenodo.25128830) to make the conventions explicit. Suppose $`A\subseteq[1,2n]`$ has no required $k$ summands. Put $`E=\{e:2e\in A\}`$ and let $q$ count the missing odds. Then $`|A|-n=|E|-q`$. Put $`w=2(rq+\binom r2+1)`$. Remove $`[1,w]`$ from $E$ and, if a least remaining point $u$ exists, also remove $`[u,u+w-1]`$.

The remaining set cannot contain the distinct labels of positive roots $`b_1\lt\cdots\lt b_r`$. Otherwise all these roots have the same parity and $`b_{r-1}\ge (b_1+b_{r-1})/2\ge u+w`$. Adjoin $`u-z,u+z`$ for $`1\le z\le w`$ of the parity making both new roots opposite in parity to the old. They are positive, their sum $`2u`$ is new, and all mixed sums are odd and in range since $`b_r+u+w\le b_r+b_{r-1}\le2n`$. Missing odds exclude at most $`rq`$ choices of $z$. Coinciding mixed sums require $`2z=b_i-b_j`$ and exclude at most $`\binom r2`$ choices. One of the $`w/2`$ choices works, a contradiction.

The entire $E$ avoids the distinct labels of $k$ positive roots. Translating each removed interval to the left and using the positive-root estimate just proved at $k$ bounds the number discarded by $`2 F_k^{+,*}(w)=o_k(w)`$ as $`w\to\infty`$. Hence $`|A|-n\le F_r^{+,*}(n)+O_k(1)`$, proving (1).
