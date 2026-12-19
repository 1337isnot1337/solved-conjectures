# Two possible quadratics for the chromatic triangle threshold

**Partial theorem for [Erdős 1011](https://www.erdosproblems.com/1011).** Write $`M_r(n)`$ for the maximum number of edges of a triangle-free graph on $`n`$ vertices of chromatic number at least $`r`$. The forcing threshold is one higher. Put $`T(m)=\lfloor m^2/4\rfloor`$, $`k=r-2\ge1`$, let $`h=h(k)`$ be the minimum order of a triangle-free graph requiring $`k`$ colors, and put $`d=h+1`$.

There are effectively computable integer corrections $`D_d`$ and, when $`g(r)=h`$, $`D_h`$ such that

```math
 M_r(n)=\max\{T(n-h)+D_h,\ T(n-d)+D_d\}
 \quad(n\ge N),\qquad
 N=4\binom{d+k+1}{k}+8(d+1)^2.
```

Omit the first term when $`g(r)=d`$. Here $`g(r)`$ is the minimum possible size of a vertex deletion leaving a bipartite graph. The maximum reduces to a **single** shifted quadratic for

```math
 n\ge \max\left\{N,\ h+2\bigl(d^2+J(J+h)\bigr)\right\},
 \qquad J=\binom hk .
```

The two thresholds are bounded by $`\exp(r\log r+O(r\log\log r))`$ and $`\exp(2r\log r+O(r\log\log r))`$, respectively. Indeed $`h=\Theta(k^2\log k)`$ by [Tyomkyn and Uzzell, Remark 4.14, (16)](https://arxiv.org/pdf/1409.8665#page=17), and $`\binom ak\le(ea/k)^k`$. The [previous support count](PROOF.md#4-an-effective-constant-in-simonovitss-formula) used up to $`2^{g(r)}`$ vertices per side even before accounting for the size of the correction. These bounds concern the order from which the formulas apply. They do not bound the time to find the coefficients by the same expressions.

The proof below also gives the seven-color formula for $`n\ge197783`$ in place of $`23+2^{24}`$, without determining the additive constant. The [order-23 check](DELETIONS.md) cuts this to $`12675`$ with an additional census input.

## 1. Records with expansion on independent sets

Use the [finite description](PROOF.md#2-the-finite-formula). Start from a triangle-free graph $`F`$ on a deletion set $`S`$ of size $`s`$. Each of two independent parts $`P,Q`$ consists of distinct labels, each an independent subset of $`S`$, with the empty label included on both sides. Join a vertex to its label and join opposite vertices exactly when their labels are disjoint. Require chromatic number at least $`r`$. Impose also the following inequalities for each independent $`I\subseteq S`$.

```math
 |N_P(I)|\ge |I|,\qquad |N_Q(I)|\ge |I|.
```

Here the neighborhood in a part comprises the vertices whose labels meet $`I`$. Define the correction

```math
 c=e(F)+e(S,P)+e(S,Q)-\#\{\text{missing pairs between }P\text{ and }Q\}.
```

Use $`e(U,V)`$ for the number of edges between disjoint sets. At every order with room for these two parts in balanced sizes, adding copies of the empty labels realizes $`T(n-s)+c`$.

Let $`D_h`$ be the maximum correction at $`s=h`$, absent if there are no records. At $`s=d`$ take the larger of the maximum available correction and $`9e(H)-2h^2+2h`$ for a fixed triangle-free $`k`$-chromatic graph $`H`$ of order $`h`$. Call this $`D_d`$. The extra alternative is the [double Mycielski construction](PROOF.md#1-a-one-vertex-interval-for-the-linear-coefficient). It works for $`n\ge 5d`$, since it starts with parts of sizes $`h+1`$ and $`2h+1`$. In particular $`D_d\ge-2h^2`$.

For a smallest bipartizing deletion the neighborhood inequalities hold by swapping $`I`$ for its neighbors in a deficient part. Completing all allowed cross edges, merging twins of nonempty labels, and supplying empty labels preserves the chromatic lower bound. For use in the upper bound, start with an edge maximizer and minimize the size of the deletion and then the number of edges between the deletion and the two parts. By the [twin argument](PROOF.md#proof-of-the-formula) the nonempty labels are then already distinct on each side. Compressing or supplying empty labels changes neither the inequalities nor the correction. Thus a maximizer with minimum deletion $`s\in\{h,d\}`$ has at most $`T(n-s)+D_s`$ edges. At $`s=h`$ the neighborhood inequalities hold for every graph under consideration, since no smaller deletion is possible. Consequently $`D_h`$ exists exactly when $`g(r)=h`$.

## 2. The number of necessary labels

Among the records attaining maximum correction at a fixed $`s`$, choose one minimizing the total number of vertices. Let $`\alpha=\alpha(F)`$ and put $`U=s^2-(s-\alpha)^2`$. For every nonnegative integer $`t`$, each part has size at most

```math
 1+s+\binom{s+k+t}{k}+\frac{U-c}{t+1}. \tag{1}
```

To prove this for $`P`$, take for $`P_0`$ the endpoints in $`P`$ of a maximum matching from $`S`$ into $`P`$. Thus $`|P_0|\le s`$. By Hall's theorem and the [alternating path argument](PROOF.md#3-sharp-vertex-stability), every independent subset of $`S`$ can be matched into $`P_0`$. In particular deleting any one vertex outside $`P_0`$ leaves both neighborhood inequalities valid.

For a vertex $`p\in P`$ of label $`A_p`$, define its loss by

```math
 \ell_p=|N_Q(A_p)|-|A_p|\ge0.
```

The pairs missing between $`P_0`$ and $`Q`$ number at least $`e(S,Q)`$, by matching each label of $`Q`$ separately into $`P_0`$. Hence

```math
 c+\sum_{p\in P\setminus P_0}\ell_p
 \le e(F)+e(S,P_0)\le(s-\alpha)\alpha+s\alpha=U.
```

The last inequality uses the complement of a maximum independent set as a vertex cover and the fact that degrees in $`F`$ are at most $`\alpha`$. This proves $`c\le U`$ and bounds the number of losses above $`t`$ outside $`P_0`$.

Every nonempty $`p\notin P_0`$ is essential for the chromatic requirement. Deleting it increases the correction by $`\ell_p`$ and reduces the order. So the graph without $`p`$ admits a proper coloring with $`r-1`$ colors. Its neighbors must use all these colors, or we could extend. The empty vertex of $`Q`$ is a neighbor common to all of $`P`$. Keep this vertex as the representative of its color and choose a set $`R_p`$ of representatives of the other $`k=r-2`$ colors in the neighborhood of $`p`$. Define

```math
 B_p=(S\setminus A_p)\cup N_Q(A_p).
```

Then $`|B_p|=s+\ell_p`$, and $`R_p`$ is disjoint from $`B_p`$. For each other vertex $`p'`$ of $`P`$, some representative in $`R_p`$ must lie in $`B_{p'}`$. Indeed $`p'`$ cannot have the color of the common neighbor, and cannot see the representative of its own color.

This is the setting of the [Bollobás set pairs inequality](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i3p8/pdf/#page=1). In a uniformly random order of $`S\cup Q`$ the event that all of $`R_p`$ precedes all of $`B_p`$ has probability $`1/\binom{k+s+\ell_p}{k}`$. Events for different vertices are disjoint, since a point of $`R_p\cap B_{p'}`$ and one of $`R_{p'}\cap B_p`$ would have to precede each other. There are at most $`\binom{s+k+t}{k}`$ such vertices with loss at most $`t`$. Adding the empty label, $`P_0`$, and the vertices of larger loss proves (1).

## 3. Why two quadratics suffice

For $`n\ge N`$ a graph with minimum deletion at least $`d+1`$ has at most $`T(n-d-1)+(d+1)^2`$ edges by [vertex stability](PROOF.md#3-sharp-vertex-stability). This is strictly less than $`T(n-d)-2h^2`$, since $`\lfloor(n-d)/2\rfloor\gt(d+1)^2+2h^2`$. Deletions smaller than $`h`$ are impossible. Section 1 gives the desired upper bound.

The lower bound needs room for a record only if its term competes with the double Mycielski example. Thus for the winning term we may assume

```math
 c=D_s\ge -2h^2-\lfloor(n-h)/2\rfloor .
```

Indeed $`T(n-h)-T(n-d)=\lfloor(n-h)/2\rfloor`$. If the winning term comes from the extra example it already fits. Otherwise set $`t=1`$ in (1). Either part has size at most

```math
 1+d+\binom{d+k+1}{k}+\frac{d^2+2h^2}{2}+\frac n4
 \le \frac{n-d-1}{2},
```

where the last inequality follows from $`n\ge N`$. Thus both parts fit in a balanced split of $`n-s`$. This proves the first formula even if the correction at $`h`$ is very negative.

## 4. Where the last transition can occur

Assume $`D_h`$ exists. By the [rainbow criterion](SEVEN.md#a-criterion-at-arbitrary-chromatic-number) some triangle-free $`k`$-chromatic $`H`$ of order $`h`$ has an independent set of $`k`$ different colors in every proper $`k`$-coloring. Include all independent $`k`$-sets on both sides, plus the empty labels. Also include every open neighborhood of $`H`$ on the left, ignoring repetitions.

For completeness, suppose $`k+1`$ colors suffice. The right empty vertex uses a color absent on the left. Replace this color on each vertex $`x`$ of $`H`$ having it by the color of the left vertex labeled with its open neighborhood. These replacements are proper and give a $`k`$-coloring on $`H`$. Take a rainbow independent $`k`$-set $`I`$. If none of its vertices changed, the left vertex labeled $`I`$ was forced to have the absent color. If any changed, in the original coloring the right vertex labeled $`I`$ sees the absent color and all unchanged colors on $`I`$. It also sees all replacement colors on the left, because the neighborhood of each changed $`x\in I`$ misses $`I`$. Both cases are impossible.

Only pairs of nonempty labels can be missing. Thus $`D_h\ge-J(J+h)`$. Since $`D_d\le d^2`$ by (1) and $`9e(H)-2h^2+2h\le h^2/4+2h\le d^2`$ by Mantel's theorem, the first term wins, allowing a tie, once $`\lfloor(n-h)/2\rfloor\ge d^2+J(J+h)`$. If $`D_h`$ does not exist the second term always wins.

## 5. Seven colors

The [order-22 census argument](SEVEN.md) gives $`g(7)=23`$ and the [43-vertex base](SMALL-LIFT.md) gives $`D_{23}\ge-191`$. Its deletion is minimum, so the neighborhood inequalities hold. In every record of deletion size 23, removing a maximum independent subset of $`F`$ from the whole graph leaves chromatic number at least six. The remaining deletion has size $`23-\alpha`$, so $`23-\alpha\ge g(6)=12`$. Hence $`U\le385`$ and $`D_{23}\le385`$. With $`t=0`$, (1) gives at most

```math
 1+23+\binom{28}{5}+385+191=98880
```

vertices per part. Thus from order $`23+2\cdot98880=197783`$ the optimum fits, and minimum deletions of at least 24 lose by the comparison in Section 3. This gives $`M_7(n)=T(n-23)+D_{23}`$ in that range. The exact correction and first valid order are still open here.

## Credit and scope

This continuation uses the [earlier six-color and general work](README.md) and the [seven-color handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1344#issuecomment-7644436668). The handoff suggested set pairs for zero loss. The proof uses a matched subset to preserve the neighborhood inequalities, saves a representative via the common neighbor, and charges all larger losses against the competing correction. The [source audit](PRIOR.md) records the earlier exact-algorithm observation. This is a written partial result by Cinna Davis and GPT-6.3 Astra on 12 December 2026, without independent review or Lean verification.
