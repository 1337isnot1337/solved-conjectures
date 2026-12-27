# Inscribed squares from near-quadratic radial counts

OpenAI Codex and Cinna Davis

**Theorem.** Let $`J`$ be a Jordan curve. At each $`p\in J`$ assume either that some arc around $`p`$ is Liouville regular, or that for some $`r_0\gt0`$ the numbers

```math
 n_j=\mathop{\mathrm{ess\,sup}}_{r_0 2^{-(j+1)/2}\le r\le r_0 2^{-j/2}}
 \#\{z\in J:|z-p|=r\},\qquad j=0,1,\ldots
```

satisfy

```math
 \sum_{j\ge0}(1+j)2^{-j}n_j\lt\infty . \tag{1}
```

Then $`J`$ inscribes a square.

In particular one can allow $`O(r^{-\alpha})`$ visits for almost all small radii at each point of the second kind, with any $`\alpha\lt2`$. The exponent, radius and implicit constant can all depend on the point. Another example is $`O(r^{-2}(\log(1/r))^{-2-\delta})`$ for any $`\delta\gt0`$.

This is a further result on the [square peg problem](https://github.com/1337isnot1337/solved-conjectures/issues/3045). We use the geometric constructions for [bounded visits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/annular.md) and part of the argument for the [earlier power bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/growth.md). Three changes matter. We make repeated comparisons on actual subarcs before converting to a function of radius. We choose the last interval sufficiently narrow in terms of the oscillation itself. Finally we pair consecutive returns in the area integral.

## 1. Two notions of oscillation

Consider a square-free simple continuous arc $`z`$ starting at zero. Truncate at its first visit to radius $`r_0`$ and rescale to make this radius one. A decrease of $`r_0`$ by a factor $`2^{-k/2}`$ merely discards a finite prefix and reindexes (1), so this is harmless. Write $`X=|z|^2`$ and let $`f`$ be any real continuous argument on the punctured arc. Use (1) for the visits of this arc. We will show that it is Liouville regular.

Let $`N(s)`$ be the essential supremum of the number of visits of $`X`$ to levels in $`[s,1]`$ for $`0\lt s\lt1`$, with a minimum value of one. Radii and positive squared radii give equivalent null sets. The sequence $`N(2^{-j})`$ for $`j\ge1`$ also has finite weighted sum in (1), by bounding the running maximum by the sum of the preceding $`n_i`$ and using a geometric series. Fix $`1/2\lt p\lt1`$. Define

```math
 B(s)=s^{-p}\left(1+
 \sum_{j=0}^{\lfloor\log_2(1/s)\rfloor} 2^{-pj}N(2^{-j-4})\right),
 \qquad 0\lt s\le1 .
```

We have

```math
 B(s)\ge N(s/8),\qquad B(t)\le(s/t)^p B(s)\quad(s\le t\le1),
 \qquad \sum_{j\ge0}(1+j)2^{-j}B(2^{-j})\lt\infty. \tag{2}
```

The first bound uses the last term of the sum. For the third, each term with index $`j`$ contributes at indices $`j+i`$ with a geometric factor $`2^{-(1-p)i}`$ in addition to the weight $`1+j+i`$. In particular $`B(s)=O(1/s)`$.

There is a continuous comparison function $`F`$ on $`(0,1]`$ such that

```math
 |f-F(X)|\le C_0 B(X) . \tag{3}
```

Indeed at level $`x`$ each of the two kinds of excursions between visits has count at most $`N(x/2)`$, by testing on nearby levels to the corresponding side. Each excursion changes the argument by less than a turn, and the parts on the circle have total angular length at most one turn by simplicity. This is Section 1 of the bounded-visit proof. Choose any lift value there to compare with all visits at nearby levels $`y`$, using compactness away from the origin and restricting to $`x/2\lt y\lt2x`$. The bound $`N(x/2)\le N(y/4)`$ allows a continuous partition of unity as there, proving (3).

For any compact interval $`I\subset(0,1]`$ let $`\omega(I)`$ be the oscillation of $`F`$ on $`I`$. Let $`\beta(I)`$ be the supremum of the oscillations of $`f`$ over connected subarcs with all their levels in $`I`$. If the error in (3) on $`I`$ is at most $`E`$, then

```math
 |\beta(I)-\omega(I)|\le2E .
```

For the lower bound use a crossing of $`I`$, joining its endpoint levels within $`I`$. We do not use subadditivity for $`\beta`$.

For $`K`$ strictly below $`I`$, with $`|I|\le\sqrt{\min I\min K}`$ and $`T I=2I-K\subset(0,1]`$, the following comparison holds with an **absolute** additive constant.

```math
 \min(\beta(I),\beta(K))\le\beta(T I)+10\pi . \tag{4}
```

Here $`T I`$ consists of the sums of two points of $`I`$ less one point of $`K`$. In Section 2 of the bounded-visit proof use any crossing of $`T I`$ for the outer vertex $`A`$. If the bound fails for $`\beta(I)`$ we can take actual subarcs in $`I`$ for $`B,D`$ with enough angular range for the two face conditions. For $`C`$ take any connected subarc in $`K`$. The connected set of matches projects onto its entire parameter interval, since the radial equation still has opposite weak signs on the $`A`$ faces. The angle restriction (1) there gives oscillation at most $`\beta(T I)+2\pi`$ on the chosen $`C`$ arc. This proves (4). Both comparisons of oscillation remain valid upon rescaling the squared radii.

## 2. A local estimate independent of the visit count

Work in rescaled levels with upper endpoint at least 2. Suppose throughout $`[1/2,2]`$ the visit count has integer bound $`N`$ almost everywhere, the comparison error is at most $`E`$ and $`E\ge N\ge1`$. For $`0\lt\epsilon\lt1/2`$ set

```math
 \Lambda=\omega([1-\epsilon,2]),\qquad H_0=100(1+E)+\omega([1,2]).
```

We claim

```math
 \epsilon\big((N+1)^2+\Lambda\big)\le10^{-30}
 \quad\Longrightarrow\quad
 \Lambda\le10^{12}H_0 . \tag{5}
```

Suppose instead $`\Lambda\gt10^{12}H_0`$ under this smallness condition. Set $`H=\Lambda/10^6`$. As the left endpoint moves from 1 downwards, record the first levels $`U,V,Y,Z`$ at which the oscillation up to 2 reaches respectively $`H,1000H,3000H,9000H`$. Write $`W=U-V\gt0`$. Apply (4) to $`[V,U]`$ and the lower interval $`[1/2,2V-U]`$. The complementary interval lies in $`[U,2]`$. Thus

```math
 \omega([1/2,2V-U])\le H+4E+10\pi,
```

since $`\omega([V,U])\ge999H`$. The lower interval cannot contain $`[Z,Y]`$ of oscillation at least $`6000H`$. Hence $`Y\gt2V-U`$, and $`K_1=[Y,V]`$ has length less than $`W`$ and oscillation at least $`2000H`$.

Set

```math
 R=32(N+1),\qquad a_*=U+RW,\qquad D=\lceil\log_2(R+1)\rceil.
```

We claim

```math
 \omega([a_*,2])\gt20H_0 . \tag{6}
```

To see this, start with $`I=[U,a_*]`$ and iterate $`T I=2I-K_1`$ a total of $`D`$ times. After $`i`$ steps the left endpoint is $`V+2^iW`$, and the length is at most $`2^i(R+1)W`$. The intervals stay in $`[U,1.1]`$ and have lengths less than $`1/10`$ since $`(N+1)^2W\le10^{-30}`$. The last interval starts at or beyond $`a_*`$. Throughout, $`\beta(K_1)\ge2000H-2E`$ while each new interval has $`\beta\le H+2E`$. Thus comparison (4) at every step gives

```math
 \omega(I)\le\omega([a_*,2])+4E+10\pi D .
```

If (6) failed, adding $`\omega([a_*,2])`$ would bound $`H`$ by $`40H_0+4E+10\pi D`$, impossible since $`D\le 7+2N`$ and $`E\ge N`$. This proves (6) and also $`a_*\lt1`$.

### Switching between four sets of matches

We give the details needed to apply Section 3 of the bounded-visit argument with these new choices. Between $`U`$ and $`V`$ let $`v,w`$ be the first positions at which the oscillation up to 2 reaches $`10H,100H`$. Let $`g=v-w\gt0`$. Both $`[V,w]`$ and $`[v,U]`$ have oscillation at least $`9H`$. In each take two disjoint closed intervals of oscillation at least $`3H`$. Use their crossings for the middle vertices in both orders. The four choices have sufficient angular range because the actual oscillation of the outer vertex above $`U`$ is at most $`H+2E`$.

The first-hit selection in that proof uses the $`N+1`$ candidates $`U+(4+4m)W`$ for the lower endpoint of the outer crossing. The windows in the opposite vertex's squared radius all lie strictly between $`2U-a_*`$ and $`V`$, since $`a_*-U=32(N+1)W`$. The last-hit selection uses $`1.25+4mW`$ and windows strictly between $`0.7`$ and $`0.8`$. Here $`(N+1)W\le10^{-30}`$. Thus the two auxiliary levels used for counting visits can be chosen inside $`[1/2,2]`$. No bound is needed nearer zero. The connected sets, the trimming to a common outer segment and the common opposite parameter are obtained exactly as in that proof. In particular at any point on this segment with outer level $`a\in[a_*,1.15]`$ we may switch from any of the four choices to any other at the identical opposite vertex and land back on the segment.

Each middle pair supplies two integers of opposite parity in the angular restriction. If the spread $`L`$ of all four integers is at least two, switching from the largest to the smallest repeatedly from level $`1.1`$ changes $`a`$ by at most $`2W`$ per step while increasing the outer lifted angle by at least $`L-1`$. The $`\lfloor1/(100W)\rfloor`$ steps stay in the allowed range. Thus $`1\le L-1\le400WH`$, contrary to $`WH\le\epsilon\Lambda\le10^{-30}`$. So $`L=1`$.

Switching from $`[V,w]`$ to $`[v,U]`$ increases $`a`$ by an amount $`h`$ between $`2g`$ and $`2W`$. For either prescribed sign of the outer angle the loss can be kept at most $`2h`$. Indeed both middle pairs offer both integers, and the two angular allowances sum to at most twice the sum of the respective middle level differences, which is at most $`2h`$. This uses the same opposite parameter at the two matches.

By (6) choose $`a\in[a_*,2]`$ where $`|F(a)-F(1)|\gt10H_0`$. Necessarily $`a\lt1`$. Start at a point of this level on the common outer segment, preserving the sign of the deviation, and keep switching outwards until first reaching a level at least 1. The positive lower step bound ensures termination. The total increase in level is at most $`3\epsilon`$. But the required angular loss is at least $`10H_0-\omega([1,2])-2E`$, much larger than $`6\epsilon`$. This contradiction proves (5).

## 3. Concentration on a dyadic interval

Return to the original scaling. For $`s`$ sufficiently small let

```math
 M_s=1+\omega([s,1]),\qquad N_s=N(s/2),\qquad
 \epsilon_s=\frac{10^{-50}}{(N_s+1)^2+M_s},\qquad
 \eta_s=\epsilon_s/100,\qquad L_s=1+\log(1/\eta_s).
```

Each is finite. We will bound $`M_s`$ using only logarithmic dependence on itself on the right.

Fix $`K=[t,\bar t]\subset[s,2s]`$ of length at least $`\eta_s s`$. There is a constant $`C_1`$ independent of $`s,K`$ such that, writing $`H_s=C_1(B(s)+L_s)`$,

```math
 \begin{gathered}
 \omega(K)\gt H_s\quad\Longrightarrow\quad\omega([r,r+h])\le H_s\\ \text{for}\quad r\le5s,\quad r-\bar t\ge4|K|,\quad
 0\lt h\le(r-\bar t)/4 .
 \end{gathered} \tag{7}
```

Here is the propagation argument with the changed errors. For an interval $`I`$ starting at $`r`$ above $`K`$, (3) and (4) give one of

```math
 \omega(I)\le\omega(T I)+C_2 B(r),\qquad
 \omega(K)\le\omega(T I)+C_2 B(s), \tag{8}
```

whenever the dimensions in (4) apply. Take $`C_2=4C_0+10\pi`$. In the steps below $`C_1`$ can be chosen last, so the high oscillation of $`K`$ excludes the second alternative at every backward step.

First choose a positive integer $`d`$ large enough that

```math
 \lambda=2^{d-1},\qquad m=\lceil 2^{d+1}/\sqrt\lambda\rceil,\qquad
 m\lambda^{-p}\lt1 .
```

This is possible since $`p\gt1/2`$. Put $`c=2^{-d}`$ and take $`Q\ge100/c^2`$. For $`I=[r,r+h]\subset[s,1]`$ with $`r\ge Qs`$ and $`h\le c\sqrt{rs}`$ we have

```math
 \omega(I)\le C_3 B(r) . \tag{9}
```

Indeed for $`r\ge2^{-d-2}`$ this follows from compactness. Below it, apply $`T`$ successively $`d`$ times. The left endpoints and lengths are

```math
 r_i=\bar t+2^i(r-\bar t),\qquad h_i=2^ih+(2^i-1)|K|.
```

Through step $`d`$ the intervals lie in the domain since $`r_i,h_i\le2^i r`$. For $`i\lt d`$ we have $`h_i\le 2^{i+1}c\sqrt{rs}\le\sqrt{r_i t}`$. At the last step $`r_d\ge\lambda r`$, and splitting the interval into $`m`$ equal pieces gives lengths at most $`c\sqrt{r_d s}`$. By descending induction from larger scales, the total oscillation is at most $`m C_3\lambda^{-p} B(r)`$ by (2). At most $`d C_2 B(r)`$ is added going backwards. Choose $`C_3`$ sufficient for the compact interval and satisfying $`m C_3\lambda^{-p}+d C_2\le C_3`$. Every intermediate bound is then at most $`C_3B(r)`$, so $`C_1\gt C_3+C_2`$ suffices here. The induction terminates because the left endpoints grow by a factor at least $`\lambda`$.

For $`r-\bar t\ge s`$, $`r\lt Qs`$ and $`h\le s`$, apply $`T`$ and split into three equal pieces. Each piece has length at most $`s`$ and its left endpoint has at least twice the former distance from $`\bar t`$. The resulting tree has bounded depth depending only on $`Q`$, and stays in the domain for small $`s`$. At $`r\ge Qs`$ use (9). Adding $`C_2 B(s)`$ at each earlier node gives an upper bound $`C_4 B(s)`$ at every node. Take $`C_1\gt C_4+C_2`$ as well.

For (7) when $`r-\bar t\ge s`$ split into a bounded number of pieces of length at most $`s`$ if necessary. In the remaining case put $`D=r-\bar t\lt s`$. Apply $`T`$ repeatedly without splitting until $`2^iD\ge s`$. All lengths up to and including that step are at most $`2^iD/2\le s`$, since $`h,|K|\le D/4`$. There are $`O(L_s)`$ comparisons. At the final interval the previous argument bounds $`\beta`$ by $`(C_4+2C_0)B(s)`$. Now go back using **(4)**, at cost only $`10\pi`$ per comparison. Since $`\beta(K)\ge\omega(K)-2C_0B(s)`$, increasing $`C_1`$ once more excludes the alternative with $`\beta(K)`$ throughout. Converting the resulting bound back to $`\omega`$ gives (7).

As in Section 4 of the earlier power bound, divide $`[s,2s]`$ into twenty equal pieces. Mark pieces of oscillation above $`H_s`$. Whenever their lengths are at least $`\eta_s s`$, the marked ones lie in at most five consecutive pieces by (7), since four intervening pieces suffice to use that inequality. Retain the interval from the first marked piece to the last, paying at most $`20H_s`$ for the rest, or finish if none is marked. Continue on the retained interval while the next piece length is at least $`\eta_s s`$. The length decreases by at least a factor of four each time. By subadditivity the cost is $`O(H_s L_s)`$ in total, with at most one remaining interval $`K`$ of oscillation above $`H_s`$ and length in $`[\eta_s s,20\eta_s s)`$.

For this $`K`$ put $`u=\bar t+4|K|`$. Cover $`[u,2u]`$ by consecutive intervals starting at $`r`$ of length $`(r-\bar t)/4`$, shortening the last as necessary. The distances from $`\bar t`$ grow by the factor $`5/4`$, and $`2u\le5s`$. Hence (7) gives $`\omega([u,2u])=O(H_s L_s)`$.

After rescaling levels by $`u`$ take $`\epsilon=1-t/u`$. We have $`0\lt\epsilon\le\epsilon_s`$ since $`u-t=5|K|\le100\eta_s s`$. The oscillation $`\Lambda`$ on the rescaled $`[1-\epsilon,2]`$ is at most $`M_s`$, because its original left endpoint is $`t\ge s`$. The visit count on the rescaled $`[1/2,2]`$ is at most $`N_s`$ almost everywhere. The comparison error there is at most a constant times $`B(s)`$, by the construction of (3) using $`N(y/4)`$ at a level $`y\ge s/2`$. Thus we can take $`E=C_5 B(s)\ge N_s`$ and (5) applies. We conclude, including the case of no remaining interval, that

```math
 \omega([s,2s])\le C_6(B(s)+L_s)L_s . \tag{10}
```

## 4. Removing the dependence on the unknown oscillation

Since $`B(s),L_s\ge1`$, the right side of (10) is at most $`2C_6 B(s)L_s^2`$. Sum on successive dyadic intervals from $`s`$ to a fixed compact region, using (2) and $`L_t\le L_s`$ for $`t\ge s`$. This gives $`M_s\le C_7 B(s)L_s^2`$. Thus

```math
 L_s\le C_8+2\log B(s)+2\log L_s ,
```

by the definition of $`L_s`$ and $`N_s\le B(s)`$. It follows that $`L_s=O(1+|\log s|)`$, since $`B(s)=O(1/s)`$ and $`2\log L_s\le L_s/2+O(1)`$. In particular $`L_s=O(B(s))`$ because $`B(s)\ge s^{-p}`$. Now (10) and the same summation give

```math
 M_s=O(B(s)(1+|\log s|)),\qquad |f|=O(B(X)(1+|\log X|)). \tag{11}
```

By (2) the function $`B(x)(1+|\log x|)`$ is integrable on $`(0,1]`$ and $`x B(x)(1+|\log x|)\to0`$ as $`x\downarrow0`$. Consequently $`Xf\to0`$. For the power example, if $`n_j=O(2^{j\alpha/2})`$, we can take any $`p`$ strictly between $`\max(1/2,\alpha/2)`$ and one. Then $`B(s)=O(s^{-p})`$, so for every $`\xi\gt0`$ we obtain

```math
 |f|=O\left(X^{-\max(1/2,\alpha/2)-\xi}\right).
```

## 5. Pairing successive returns

Write $`n(x)`$ for the actual number of visits to level $`x`$ on the full arm. This is integrable by (1). For example, measurability follows by expressing at least $`k`$ visits as a countable union of compact conditions imposing a positive minimum separation between the $`k`$ parameters. Counting crossings for each finite partition gives bounded variation of $`X`$ with variation at most $`\int n(x)\,dx`$.

On any fixed compact parameter interval $`[l,m]`$ away from zero one has

```math
 \int_l^m f\,dX=\int_0^1\sum_i \sigma_i f(t_i)\,dx , \tag{12}
```

where the $`t_i`$ are the visits to $`x`$ in increasing order on that interval and $`\sigma_i`$ is the crossing sign. Indeed, discard the endpoints' levels, levels of local extrema and levels with infinitely many visits. The local extremum values form a countable set since each is an extremum on some subinterval with rational endpoints. The remaining visits are isolated crossings with alternating signs. Take Riemann sums on partitions of mesh tending to zero and write each signed increment of $`X`$ as an integral of signed level indicators. Away also from the countable collection of partition levels, the visits are counted individually for all sufficiently fine partitions. The integrands are dominated by $`n(x)\sup_{[l,m]}|f|`$, giving (12).

Now pair the first two visits, the next two, and so on. Each pair is a single excursion strictly to one side of the circle in between. Its two angles differ by less than $`2\pi`$. Indeed closing along the two complementary circular arcs gives two Jordan loops with consecutive winding numbers about zero, both of absolute value at most one. Since the signs are opposite, each pair contributes at most $`2\pi`$ in absolute value. There is at most one unpaired visit. By (11) the absolute value of the entire signed sum is therefore bounded by

```math
 \pi n(x)+C_9 B(x)(1+|\log x|).
```

This is integrable **independently** of $`l,m`$. As the interval shrinks toward the origin, only levels tending to zero can contribute. Hence the improper integral $`P(t)=\int_0^t f\,dX`$ exists and is continuous with $`P(0)=0`$.

For $`z=z_1+iz_2`$ the continuous running area primitive is

```math
 \tfrac12(z_1z_2-X f+P).
```

It vanishes at the origin. Section 4 of the bounded-visit proof now gives Liouville regularity. On compact subarcs away from zero its approximation and loop erasure require only bounded variation of $`X`$ and continuity of $`f`$. In joining zero to the last visit at a level tending to zero, the omitted parameter segment shrinks to zero and convergence of its running primitive is uniform by continuity. No absolute estimate of $`f`$ against the full radial variation is needed.

Finally, if the proposed Jordan curve contained no square, this argument would give regular initial subarcs of both arms at every point of the second kind. Concatenation and compactness yield a finite decomposition into Liouville regular arcs. [Asano and Ike, Proposition 2.6 and Corollary 2.8](https://arxiv.org/pdf/2609.11598#page=7) then give a square, a contradiction.

The proof gives a sufficient condition. The unrestricted question remains open, in particular for curves with no control on repeated visits at a nonregular point.
