# Reflection pairs in Erdős #195

[Erdős #195](https://www.erdosproblems.com/195) · [Working issue #810](https://github.com/1337isnot1337/solved-conjectures/issues/810)

## A merge of mirror half-orders can be replaced by adjacent pairs

Let $`\rho(n)=-1-n`$. Fix a one-sided order $`L`$ of the nonnegative
integers and the mirror order $`\rho(L)`$ of the negative integers.
These two half-orders admit a one-sided merge avoiding every monotone
four-term progression if and only if the merge listing each reflection
pair consecutively in order $`L`$ does so. Either ordering within each
pair works. This shows that interleaving identical half-orders in a
different way cannot repair a failure of an adjacent-pair listing.

For a directed four-term arithmetic progression crossing signs, its two
within-sign subwords must already be increasing in their respective
half-orders before a merge can make it monotone. If both are increasing,
write $`u`$ for the last term before the sign change and $`v`$ for the
first term after it. Avoiding this progression requires $`v\prec u`$ in
the merge. The reflected progression requires
$`\rho(v)\prec\rho(u)`$ as well.

Associate each value with the nonnegative member of its reflection pair,
and let $`x,y`$ be these representatives for $`u,v`$. If $`x=y`$ the two
requirements are opposite comparisons. If $`x\prec_L y`$, the half-orders
give $`u\prec\rho(v)`$ and $`\rho(u)\prec v`$, producing the cycle

```math
v\prec u\prec \rho(v)\prec \rho(u)\prec v.
```

Therefore any feasible merge must have $`y\prec_L x`$ for every such
constraint. The adjacent-pair merge then satisfies all the constraints,
regardless of pair orientation. The existence of a same-sign monotone
progression is determined by the half-orders alone. This proves the
equivalence. The resulting restricted problem is the one expressed
using folded tuples by
[Roma-Shem, Sections 9–11](https://github.com/Roma-Shem/erdos-195-partial-results/blob/main/notes/t2_analysis.md).

The same conclusion follows if the two half-orders agree after reflection
on all representatives beyond a fixed cutoff. Choose an odd positive
integer $`m`$ with $`r=(m-1)/2`$ beyond that cutoff and restrict the avoiding
merge to $`r+m\mathbb Z`$. This class is invariant under $`\rho`$ because
$`-1-r=r-m`$. The reflected half-orders agree on its nonnegative
representatives $`r+m\mathbb N_0`$. The affine normalization
$`n\mapsto(n-r)/m`$ preserves progressions, the sign split and the mirror
map. The result just proved applies to the normalized order.

## The sharp factor in the signed parity-weight order

[Lopez's explicit odd-step construction](https://github.com/Alex-lop/erdos-195-odd-difference)
uses a ratio of 4 between two parity weights. Within that construction,
the optimal ratio is 3. Odd-step avoidance is already known,
and [the valuation-bands construction](https://github.com/Alex-lop/erdos-195-valuation-bands)
handles every prescribed finite set of valuations using other orders.

Set $`T(0)=0`$. Set $`T(n)=\lvert n\rvert`$ for positive odd or negative even $`n`$, and $`T(n)=3\lvert n\rvert`$ for all other $`n\ne0`$. Ordering by increasing $`T`$ with arbitrary tie-breaking gives a permutation, since all values with key at most $`B`$ lie in the finite interval $`[-B,B]`$. This permutation contains no monotone four-term arithmetic progression with odd common difference.

For the proof call the weight-$`1`$ parity preferred on each sign. The preferences are opposite on the two signs. The argument below works for either such choice, so reflection reduces the proof to progressions with positive difference occurring in increasing index order. It suffices to find a decrease in the keys, since any counterexample must have weakly increasing keys.

- For a nonnegative progression $`a,b,c,d`$, at least one of $`b,c`$ or $`c,d`$ runs from weight $`3`$ to weight $`1`$. The second magnitude in each such pair is at most twice the first, so its key decreases strictly. For an all-negative progression the magnitudes strictly decrease between the first and third terms, which have the same weight. If zero is an interior or final term, its key strictly decreases from its predecessor.
- If the progression has exactly one negative term and no zero, write its first two terms as $`-v,u`$ with $`u,v>0`$. The last two are $`2u+v,3u+2v`$. If the third term has weight $`3`$, the fourth has weight $`1`$, and their keys decrease strictly. Otherwise the first two terms have weight $`3`$. Weak increase of the first three keys would require $`3v\le3u\le 2u+v`$, hence $`u=v`$. This makes the common difference even. For exactly three negative terms, the first and third have the same weight and strictly decreasing magnitudes.
- If it has two negative and two positive terms, write it as $`(-(2x+y),-x,y,x+2y)`$ for $`x,y>0`$. If the first term has weight $`3`$, the second has weight $`1`$, so those keys decrease strictly. Otherwise the second and third have weight $`3`$ and the fourth has weight $`1`$. Weak increase of the last three keys requires $`3x\le3y\le x+2y`$, hence $`x=y`$, again making the difference even.

The factor 3 is sharp within this weighted family. For any multiplier
$`1\le C\lt 3`$, choose a sufficiently large positive even integer $`u`$.
The progression

```math
(1-u,u,3u-1,5u-2)
```

has odd difference $`2u-1`$. Its keys are
$`(C(u-1),Cu,3u-1,C(5u-2))`$, strictly increasing as soon as
$`(3-C)u>1`$.
