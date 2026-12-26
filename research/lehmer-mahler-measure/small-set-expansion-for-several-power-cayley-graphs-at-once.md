# Small-set expansion for several power Cayley graphs at once

At a prime $`p`$, take $`x\in\mathbb F_p^\times`$ and a width $`n\ge1`$. On the additive group use the equally weighted signed jumps $`\pm x^i`$, $`0\le i<n`$, keeping repeated labels. For nonempty $`A`$ its conductance is $`\Phi_x(A)=\sum_{i<n}|(A+x^i)\setminus A|/(n|A|)`$. For a unit vector $`f`$ in counting measure write $`\mathcal E_x(f)=\sum_{i<n}\|f-\tau_{x^i}f\|_2^2/(2n)`$, where $`\tau_v`$ denotes translation. Write $`\Phi_x(k)`$ and $`\Lambda_x(k)`$ for the minima of conductance and energy, respectively, on nonempty sets and unit vectors supported on at most $`k`$ points. Thresholds above $`p`$ mean the entire group is allowed.

Suppose $`y^a=x^{\pm b}`$ with positive integers $`a,b`$. At the original width put $`R=\min(n,a+b-\gcd(a,b))`$. Then

```math
 \Phi_y(k^R)\le\Phi_x(k),\qquad \Lambda_y(k^R)\le\Lambda_x(k).       \tag{1}
```

The same comparisons hold with $`x,y`$ exchanged. For example, for $`y=x^b`$ one can take $`R\le b`$. A lower bound for escape on all sets of size up to $`k^R`$ at $`y`$ gives the same lower bound on sets of size up to $`k`$ at $`x`$.

## Matching every jump exactly once

Split the indices at $`y`$ into their residue classes modulo $`a`$, and those at $`x`$ into residue classes modulo $`b`$. Within a class, consecutive labels have ratios $`y^a`$ and $`x^b`$, respectively. Reverse the order in the second list of each matched pair when the sign is negative, or equivalently reverse all the $`x`$-classes before matching. Put $`d=\gcd(a,b)`$. In each residue class modulo $`d`$, the two lists contain exactly the same number of sites, since both originally index $`0,\ldots,n-1`$. Concatenate the nonempty $`y`$-classes on this residue, and do the same independently for the $`x`$-classes. Match the resulting lists position by position, splitting at every class boundary on either side. Two lists of $`u,v`$ nonempty classes give at most $`u+v-1`$ pieces. Each piece pairs consecutive terms of equal ratio, so all its $`y`$-labels are a fixed nonzero scalar times the corresponding $`x`$-labels. No site on either side is lost or reused. If $`a,b\le n`$, summing gives at most $`a+b-d`$ pieces. In all cases there are at most $`n`$ pieces, which suffices also if $`a>n`$ or $`b>n`$.

Call the scalars $`c_1,\ldots,c_s`$, with $`s\le R`$. Given a probability $`u`$ on at most $`k`$ points, take the law $`v`$ of the sum of $`s`$ independent variables with respective laws $`(c_j)_*u`$, the dilates of $`u`$. Then $`|\mathop{\mathrm{supp}}v|\le k^s`$. For each matched pair $`y^i=c_j x^h`$, shifting the sum can be performed on its $`j`$th summand. Convolution with the other independent summands contracts total variation. It also contracts the distance $`\|\sqrt u-\sqrt{u'}\|_2`$ between square roots of probability laws. Indeed for a convolution kernel $`w`$, at each output $`z`$ the square roots of the two convolved masses are the Euclidean norms of the vectors with entries $`\sqrt{w(t)u(z-t)}`$ and $`\sqrt{w(t)u'(z-t)}`$. Apply the reverse triangle inequality and sum the squares over $`z`$. Dilation preserves both distances. Summing over matched labels gives

```math
 \frac1n\sum_{i\lt n}\|v-\tau_{y^i}v\|_{\mathrm{TV}}
 \le \frac1n\sum_{h\lt n}\|u-\tau_{x^h}u\|_{\mathrm{TV}},\qquad
 \mathcal E_y(\sqrt v)\le\mathcal E_x(\sqrt u).                       \tag{2}
```

For the eigenvalue take $`u=|f|^2`$, since passing to $`|f|`$ can only reduce the energy. For conductance take $`u`$ uniform on $`A`$. The right side of the first inequality is then $`\Phi_x(A)`$. Write $`B_t=\{z:v(z)>t\}`$. Integrating over $`t\ge0`$ gives $`\int|B_t|\,dt=1`$ and $`\int|(B_t+w)\setminus B_t|\,dt=\|v-\tau_w v\|_{\mathrm{TV}}`$. Some nonempty level set has $`\Phi_y(B_t)\le\Phi_x(A)`$. This proves (1).

## A single graph with more jumps

Take finitely many multipliers $`y_j`$ with such relations to $`x`$ and bounds $`R_j`$. Choose nonnegative weights summing to one. In one step of the combined graph choose $`j`$ with those weights and then a uniformly random signed jump at $`y_j`$. Write $`L=\sum_j R_j`$. Its profiles satisfy

```math
 \Phi_{\mathrm{combined}}(k^L)\le\Phi_x(k),\qquad
 \Lambda_{\mathrm{combined}}(k^L)\le\Lambda_x(k).                           \tag{3}
```

Use one convolution containing all the dilated laws used for all the matchings. For each individual graph the same resulting law $`v`$ still satisfies (2), because the extra factors are independent noise. The one vector $`\sqrt v`$ therefore works on every graph simultaneously. For cuts, apply the level-set integral to the weighted boundary. It gives one cut with the asserted combined conductance. If a scalar occurs in several matchings, one copy serves all its occurrences, so $`L`$ can also be replaced by the number of distinct scalars in the combined matching.

This gives a direct test for exponential binary growth. For each mark let $`S_n(x)`$ be its binary sumset and $`Y=|S_n(x)|`$. The set $`S_n(x)`$ itself satisfies $`\Phi_x(S_n(x))\le\log_2Y/(2n)`$. Thus the combined graph has a cut of size at most $`Y^L`$ and conductance at most $`\log_2Y/(2n)`$. If its conductance on sets of size at most $`p^\eta`$ is at least $`c>0`$, then either $`Y>p^{\eta/L}`$ or $`Y\ge 2^{2cn}`$. Conversely, if the combined graph assigns weight $`w>0`$ to the original mark, its conductance at each size is at least $`w\Phi_x(k)`$. Consequently a bounded collection of such power relations, with bounded $`L`$ and original weight bounded below, gives an equivalent small-set expansion test after changing the size exponent. All implications apply individually at each prime and mark. The arithmetic question is to obtain positive constants for the eligible marks with the required exceptional-prime bound. [Conductance of the binary sumset](the-binary-support-itself-is-a-small-cut-in-the-power-cayley-graph.md) · [Growth and small-set expansion](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

Finally, for $`q=\mathop{\mathrm{ord}}(x)\ge J^2`$ and large $`J`$, at least a constant times $`J^2/(\ln J\,\ln\ln J)`$ generators $`y`$ of the same subgroup satisfy a relation with $`a,b\le J`$. Each one inherits (1) with $`R\le2J-1`$. This turns a small-set conductance or Dirichlet witness at one generator into witnesses at many generators of precisely that order without changing the value of the bound. [Counting the exponents giving these relations](how-many-powers-of-one-multiplier-inherit-small-binary-support.md)

## Allowing arbitrary weights on a larger set of jumps

Let $`T`$ be a finite set of integer exponents. Allow **any** probability distribution on signed jumps $`\pm x^e`$ with $`e\in T+\{0,\ldots,n-1\}`$. Put $`B=|T\cup(T+n)|`$. For each such choice of weights, (1) holds for this graph in place of $`y`$, with support threshold $`k^B`$. In particular every weighting of all the first $`Jn`$ powers works with $`B=J+1`$, by taking $`T=\{0,n,\ldots,(J-1)n\}`$.

To prove this, convolve copies of the input law $`u`$ dilated by $`x^t`$ for $`t\in T\cup(T+n)`$. For $`0\le h<n`$ dilate the resulting law by $`x^{-h}`$ to obtain $`v_h`$. Fix a target exponent $`e=t+s`$ with $`t\in T`$ and $`0\le s<n`$. Write $`s+h=i+\ell n`$, $`0\le i<n`$, $`\ell\in\{0,1\}`$. Then $`x^e=x^{t+\ell n-h}x^i`$. Shifting $`v_h`$ can therefore be performed on one factor with the cost of shifting $`u`$ by $`x^i`$. The two signs have equal costs. For uniform $`h`$, the index $`i`$ is uniform in the source window at every fixed jump. Averaging over $`h`$ and over the prescribed jumps gives the same bound as (2) for some $`h`$ for each functional. The support of that law has at most $`k^B`$ points. Coarea gives the conductance statement as before. If a single law must control every individual jump simultaneously, use the mean of the $`v_h`$. Its support is at most $`nk^B`$, and convexity gives the same bound on each jump. For the squared distance between square roots the required joint convexity follows by the same Euclidean norm argument used in (2).

This estimate pools *all* the exponents $`r\bmod q`$ with $`ar\equiv\pm b\pmod q`$ for some $`1\le a,b\le J`$. Take every target $`x^{ri}`$, $`0\le i<n`$, with arbitrary weights across all targets. One may use $`B\le 6J^2`$ for every $`q,n,J`$. Indeed write $`ar=hq\pm b`$. Modulo $`q`$, the exponent $`ri`$ lies within $`Jn/a+1`$ of an integer center $`\lfloor qc/a\rfloor`$, where $`0\le c<a`$ is the residue of $`ih`$ modulo $`a`$. More precisely the integer offset from this center is $`\{qc/a\}\pm bi/a`$, between $`-nM_a`$ and $`nM_a`$, inclusive, for $`M_a=\lceil J/a\rceil`$. Around each of the at most $`a`$ centers take the block starts at offsets $`jn`$ for $`-M_a\le j\le M_a`$. Including their translates by $`n`$ costs at most $`2M_a+2`$ starts per center. Thus $`B\le\sum_{a=1}^J a(2\lceil J/a\rceil+2)\le6J^2`$. Reduction modulo $`q`$ preserves the jumps. In particular if $`\ln k=o(\ln p)`$ one can take $`J\to\infty`$ sufficiently slowly that the pooled witness still has size $`p^{o(1)}`$. The proof propagates a witness to this larger set of jumps. A lower bound on its expansion still requires an arithmetic estimate.

## One set with small escape in every target direction

There is also a single ordinary set for simultaneous control when the support is small. Suppose that a probability $`v`$ has masses $`N_z/M`$, with integer $`N_z\ge0`$ summing to $`M`$. If $`M^2<p`$, there is a set $`D`$ of exactly $`M`$ points satisfying, for **every** $`w\in\mathbb F_p`$,

```math
          \frac{|(D+w)\setminus D|}{M}\le\|v-\tau_w v\|_{\mathrm{TV}}.     \tag{4}
```

Take the nonempty levels $`D_j=\{z:N_z\ge j\}`$. Their sizes sum to $`M`$, and the sum of their outgoing boundary sizes in direction $`w`$ equals $`M\|v-\tau_wv\|_{\mathrm{TV}}`$. Translate the levels one at a time so they are disjoint. If the union already placed has size $`s`$ and the next level has size $`t`$, at most $`st\le M^2<p`$ translations are forbidden. The union of the translated levels has size $`M`$, and its outgoing boundary is bounded by the sum of their boundaries in every direction. This proves (4).

In the construction with $`T`$, start with the uniform law on an actual set $`A`$ of size $`k`$. The mean of the rotated laws has denominator $`M=nk^B`$, even if some atoms coincide. When $`M^2<p`$, (4) gives one set on which **every** allowed jump has escape at most the original *average* $`\Phi_x(A)`$. In particular, given a sequence with $`n\asymp\ln p`$ and $`\ln Y_n(x)=o(\ln p)`$, choose $`J\to\infty`$ with $`J^2\ln Y_n(x)=o(\ln p)`$. Starting at the binary sumset gives a single set $`D`$ of size $`p^{o(1)}`$ with escape $`o(1)`$ under every jump $`x^{ri}`$ in the preceding family. Conversely, since that family includes $`r=1`$, the small-set expansion criterion for the original graph implies that the existence of such sets along a sequence forces subexponential binary growth there. This is an equivalent obstruction at each sequence of marks; its exclusion with the required arithmetic quantifiers remains open.
