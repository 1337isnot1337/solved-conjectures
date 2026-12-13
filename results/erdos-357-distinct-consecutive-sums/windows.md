# Counting centers in short windows

This is the geometric part of the [infinite construction](all-scales.md). We prove the three estimates in Section 3 there, using its notation. At the current scale $`s=R^b`$ write $`W=W_s=10^3R d_s`$. All positions through this block are available, and all positions in a pair or triple are distinct. A *window* requires a specified signed expression in their centers to be within $`W`$ of a specified integer. In pair estimates allow coefficients $`\pm1,\pm2`$. In triple estimates allow $`\pm1`$.

The available blocks have geometrically increasing lengths, so at most $`2r`$ positions occur through a block of length $`r`$. Throughout,

```math
d_r=r^{1+o(1)},\qquad W=s^{1+o(1)},\qquad
W/d_r=O(s/r)\quad(s^{2/3}\le r\le s).
```

Powers with $`o(1)`$ in the exponent absorb fixed constants and logarithms. The constants in the last estimate and in the final linear bounds are independent of the multiplier $`A\ge1`$. The threshold on the starting block may depend on $`A`$.

## 1. Deterministic bounds and a probability rule

By the [spacing check](all-scales.md), in a block of length $`r`$ gaps have order $`r d_r`$, and second differences internal to the block have order $`d_r`$. In the whole ordered set, the gap ending at the $`j`$th position is at least a constant times $`j^2/\log(2j)`$, since the block containing that position has length at least $`j/2`$. Thus across any $`u`$ successive steps the increase is $`\gg u^3/\log(2s)`$. In particular an interval of length $`O(W)`$ contains at most $`s^{1/3+o(1)}`$ centers. Beyond the blocks of length less than $`s^{2/3}`$, second differences are at least $`s^{2/3-o(1)}`$, including at transitions.

For a position $`v`$ in a block of length $`r`$ put $`P=\lceil\sqrt r\rceil`$, and choose the nearest integer to $`v/P`$, with $`v`$ the index within the block. The weight of its $`U`$ variable before rounding, in units of $`d_r`$, is at least $`9P^2/16`$. Positions more than $`4P`$ apart share no active variables. In a window where contributions from the same block have the same sign, or opposite contributions are more than $`4P`$ away from this position, the absolute slope in this variable before rounding is at least $`9P^2 d_r/16`$. Conditioning on all other variables, the probability of the window is therefore

```math
O(W/(r d_r)).
```

This follows by enlarging the window by the sum of all the rounding errors, which is $`O(W)`$, and measuring the length of an interval for one uniform random variable.

**Ordered lists.** We use deterministic candidate sets, sometimes after conditioning on variables from other blocks. In an ordered list of candidates, require at each step one indicated variable absent from all preceding candidates, with conditional probability bound $`p_e`$ for the current window $`e`$ when the other variables are fixed. The indication can be made deterministically from the positions and the preceding indices. A sufficient condition is that the indicated position be more than $`4P`$ from previously used positions in the same block. Call a candidate with no eligible position blocked.

Integrate the indicated variable for the last candidate first. Its absence from preceding events gives a factor at most $`p_e`$. Continuing backwards bounds the expected number of successful ordered lists of length $`h=\lceil100\log s\rceil`$ by $`M^h`$ if $`\sum_e p_e\le M`$. If at each step at most $`B`$ successful candidates are blocked, more than $`B+2M`$ successes give at least $`(2M)^h`$ lists. Markov's inequality bounds the probability by $`2^{-h}`$. When the blocking bound is asserted only on another good event, this argument bounds the probability of the **intersection** of that event with excess successes. It does not require the expectation conditional on the good event.

All the estimates below can be imposed simultaneously. There are at most $`O(s^4)`$ relevant integer window locations, as the centers are $`O(s^2d_s)`$. For a fixed $`s`$ all sign choices, positions of interval endpoints, block choices, roles and cutoffs used below together require fewer than $`s^{20}`$ tests for sufficiently large $`s`$. Thus even after a union bound the error from these applications is $`O(s^{-10})`$.

## 2. Two positions

Let $`r`$ be the largest of the two block lengths and $`x`$ a position in that block. If $`r\le s^{0.53}`$, specifying one position leaves at most $`s^{1/3+o(1)}`$ possibilities for the other. If $`s^{0.53}\lt r\lt s^{2/3}`$, specifying the other position determines $`x`$ up to $`O(1)`$ choices by the gap bound. These cases together contribute at most $`s^{0.87}`$ for large $`s`$.

For $`r\ge s^{2/3}`$ first consider opposite signs in the same block at distance $`1\le u\le4P`$. With coefficients of the same magnitude this is a fixed-length difference. Its value increases by $`\gg u d_r`$ per step of the start, after taking the appropriate sign. With coefficients of different magnitudes the step has constant sign and size $`\gg r d_r`$ since the two gaps differ by $`O(u d_r)`$. Thus these pairs contribute

```math
O\left(\sqrt r+(s/r)\log r\right).
```

For the other pairs condition on blocks earlier than $`r`$. Within block $`r`$ first replace each perturbed center by its nominal value, using $`G`$ in place of the rounded $`F`$. Each changes by $`O(r d_r)`$, so for each second position there are $`O(1)`$ candidate positions $`x`$ by nominal spacing. Require $`x`$ to supply the fresh variable. The sum of probability bounds is $`O(r W/(r d_r))=O(s/r)`$. In an ordered list the blocked $`x`$ lie in $`O(h)`$ intervals of length $`O(\sqrt r)`$. For each such $`x`$ the second position has at most $`s^{1/3+o(1)}`$ possibilities. Hence the blocked count is at most $`s^{5/6+o(1)}`$. Summing the ordered-list bounds over the geometric scales gives estimate 1, at most $`s^{0.90}`$ pairs.

## 3. Two restricted positions in a triple

Let $`x`$ be in block $`s`$ and $`y`$ in a block of length at least $`s^{2/3}`$. Restrict each to any interval of $`O(\sqrt s)`$ positions within its block. The remaining position $`z`$ is arbitrary. We claim that the number of triples in any window is at most

```math
s^{23/24+o(1)}. \tag{1}
```

First let $`z`$ belong to a block of length below $`s^{2/3}`$, so its mark is at most $`s^{2+o(1)}`$. For fixed $`y`$ this permits $`s^{o(1)}`$ choices of $`x`$, each allowing at most $`s^{1/3+o(1)}`$ values of $`z`$. This contributes at most $`s^{5/6+o(1)}`$.

Otherwise fix $`y`$ and order the solutions by $`x`$. The positions $`x`$ and $`z`$ have gaps greater than $`2W`$, so one increases strictly while the other is strictly monotone, in the direction determined by the signs. The span of the $`x`$ indices is $`O(\sqrt s)`$. The span of the $`z`$ indices is at most $`s^{5/6+o(1)}`$, since their marks vary by at most $`s^{5/2+o(1)}`$ and we have the cubic lower bound on the increase over a given number of steps.

Except for the final solution for each $`y`$ and at most $`s^{23/24+o(1)}`$ exceptions summed over $`y`$, consecutive solutions have positive step magnitudes $`p\le s^{1/24}`$ in $`x`$ and $`q\le s^{1/3+1/24}`$ in $`z`$. This follows by summing the steps. For a nonexceptional solution,

```math
\left|(Y_{x+p}-Y_x)-\lvert Y_{z\pm q}-Y_z\rvert\right|\le2W .
```

Here positions in a step use the global ordering, with the sign fixed by the direction of motion. For given $`x,p,q`$, the gap over $`q`$ positions increases by at least $`q s^{2/3-o(1)}`$ per unit shift of its start. Both endpoints are in the range of large blocks. There are therefore at most $`O(1+s^{1/3+o(1)}/q)`$ possible $`z`$, and $`y`$ is then uniquely determined if it exists. Summing gives at most

```math
s^{1/2+1/24}\left(s^{1/3+1/24}+s^{1/3+o(1)}\right)
\cdot O(1)=s^{11/12+o(1)}
```

nonexceptional solutions. This proves (1).

## 4. One restricted position in a triple

Now only $`x`$, in block $`s`$, is confined to a given interval of length at most $`20\lceil\sqrt s\rceil`$. As in estimate 2, both other positions are in strictly earlier blocks. Let $`r`$ be the largest block length for the other positions $`y,z`$, with $`y`$ in that block. If $`r\lt s^{2/3}`$, the two marks are bounded by $`s^{2+o(1)}`$. Thus there are $`s^{o(1)}`$ choices of $`x`$, and estimate 1 gives at most $`s^{0.90}`$ pairs per choice. The following argument covers $`s^{2/3}\le r\lt s`$.

Condition on the variables outside block $`r`$. The position $`x`$ has now been evaluated. Unless $`y,z`$ are in the same block with opposite signs and at distance at most $`4P`$, where $`P=\lceil\sqrt r\rceil`$, we can use $`y`$ for the fresh variable. For each $`x,z`$ only $`O(1)`$ nominal $`y`$ are candidates as in Section 2. The sum of the probability bounds is

```math
O(\sqrt s\, r)\cdot O(W/(r d_r))=O(s^{3/2}/r)=O(s^{5/6}).
```

Blocked successes have $`y`$ in $`O(h)`$ intervals of length $`O(\sqrt r)`$, so (1) bounds them by $`s^{23/24+o(1)}`$.

### A close difference in an earlier block

If $`y,z`$ in block $`r\lt s`$ have opposite signs and separation $`u\le4P`$, the perturbations in their difference can almost cancel. Order the two so that $`y`$ comes first and use the variable pair at the grid point nearest $`y/P`$. Write $`v`$ for the signed distance of $`y/P`$ from that point and $`w=v+u/P`$. The two coefficients in the difference, in units of $`P^2 d_r`$ before flooring, are, up to sign,

```math
\phi(v)-\phi(w),\qquad v\phi(v)-w\phi(w).
```

Subtracting $`w`$ times the first from the second gives $`(v-w)\phi(v)`$. Since $`|w|\le 9/2`$ and $`\phi(v)\ge9/16`$, one coefficient has magnitude $`\gg u/P`$. Thus the window probability for fixed positions is $`O(W/(uP d_r))`$. Use the larger coefficient for the fresh variable.

For fixed $`x,u`$ there are $`O(P)`$ candidate starts. Indeed the perturbation of a difference of length $`u`$ is $`O(uP d_r)`$ by the derivative bound and flooring, and $`W/d_r=O(s/r)=O(P)`$. The nominal difference increases by $`200u d_r`$ per step. The sum of the probability estimates is at most

```math
O\left(\sqrt s\,(s/r)\log r\right)=s^{5/6+o(1)}
```

or smaller. When $`y`$ is blocked, it is in $`O(h)`$ intervals of length $`O(P)`$. For each such interval and fixed $`u`$, the values of the difference vary by $`O(uP d_r)=O(s d_s)`$. This allows only $`O(1)`$ values of $`x`$. For each $`x,u`$ there are $`O(1+W/(u d_r))`$ successful starts. Hence the total blocked count here is $`O(h(\sqrt r+(s/r)\log r))`$.

Together the ordered-list estimates and the deterministic bounds give estimate 2, since the number of scales is logarithmic.

## 5. A position anywhere in the last block

For estimate 3 at least one position $`x`$ lies in the last block of length $`s`$. The other two can be anywhere through this block. Within that last block, positions of opposite sign are separated by more than $`4\lceil\sqrt s\rceil`$. All positions there are eligible to supply a fresh variable. Condition on all earlier blocks and use the nominal values for positions in the last block. For each choice of the other two positions, the window leaves $`O(1)`$ candidates for $`x`$. If a specified other position is restricted to the first $`T`$ positions, the candidate count is $`O(sT)`$ instead of $`O(s^2)`$. Each probability bound is $`O(1/s)`$.

In the ordered-list argument, blocked successes with two or more positions in the last block have two positions in $`O(h)`$ short ranges. Bound (1) therefore gives $`s^{23/24+o(1)}`$ such triples. When only one position is in the last block, estimate 2 applies on each of the $`O(h)`$ short ranges of blocked positions. The combined blocked count is at most $`s^{0.99}`$ for large $`s`$. As in Section 1 the moment argument bounds the probability of excess successes together with the earlier estimates holding. The unrestricted bound is $`O(s)`$, and the restricted one is $`O(T+s^{0.99})`$. This completes the proof of the window estimates.
