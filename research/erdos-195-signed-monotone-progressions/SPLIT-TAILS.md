# Binary residue orders on the two rays

[Erdős problem 195](https://www.erdosproblems.com/195) asks about a permutation of all signed integers indexed by the natural numbers. The auxiliary orders below give a finite test for a proposed prefix. They also impose a restriction on the support of every prefix that passes the test. The existence of an increasing chain of passing prefixes that enumerates the integers remains open. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/810)

Choose an integer cut $`t`$. Write $`L`$ for the integers below $`t`$ and $`R`$ for the integers at least $`t`$. Order each ray by its binary residue tree, comparing at the least significant bit where two integers differ. At every node choose the preferred child in $`R`$, and prefer the opposite child in $`L`$. Concatenate the rays in either order. For an integer prefix $`P`$ of distinct entries, put $`P`$ first and keep this auxiliary order on the unlisted entries.

**Lemma.** The auxiliary order by itself has no monotone four-term arithmetic progression.

Along a progression of nonzero step $`h`$, put $`p=2^{v_2(h)}`$. All four terms agree modulo $`p`$ and alternate children modulo $`2p`$. Three consecutive terms in the same ray cannot occur in their progression order. If two terms lie in each ray, the first and third have the same child, so the comparisons of the first pair and the last pair use opposite preferences at the same node. This prevents both pairs from occurring in progression order. Both signs of $`h`$ are covered.

## Finite prefix criterion

For fixed $`t`$ and a fixed order of the rays, run the following test. With empty prefix the lemma applies immediately. Otherwise put $`M=\max_{x\in P}|x-t|`$. For each $`a\in P`$ and each nonzero integer $`h`$ of magnitude at most $`2M+1`$, inspect the four terms starting at $`a`$ with step $`h`$.

1. Discard the progression if the listed terms fail to form an initial segment of the four terms in the required prefix order. The remaining terms form its tail.
2. A tail of zero or one term rules out the prefix. Discard a progression whose tail moves backwards between the rays, or whose three tail terms lie in a single ray.
3. A surviving two-term tail in two distinct rays rules out the prefix. Every other surviving tail has exactly one adjacent pair $`x,y`$ in the same ray. Require $`y`$ to precede $`x`$ in that ray. This fixes the preferred child at one node. Two opposite requirements at the same node rule out the prefix.

**Proposition.** A preference assignment that avoids all monotone four-term progressions after the prefix exists exactly when the test has no obstruction.

A forbidden progression touching the prefix starts at a listed value. If $`|h|>2M+1`$, the three later terms are unlisted and lie in the same ray, where they cannot occur in progression order. A progression with no listed value is excluded by the lemma. For all the other progressions, steps 1 and 2 account for comparisons already determined by the prefix, by the ray order, or by the three-term obstruction. The remaining comparisons give exactly the requirements in step 3. Satisfy them and choose all unused bits arbitrarily. This proves sufficiency and necessity.

For example, the prefix $`(0,1,-2)`$ passes with cut zero and the left ray first. In the right ray prefer odd at the root and multiples of four in the even child. A single binary order on the entire tail cannot work for this prefix. The ordered pair $`(0,1)`$ requires $`3`$ before $`2`$, while $`(1,-2)`$ requires $`-8`$ before $`-5`$. These require opposite root preferences in a single tree.

## A support obstruction independent of prefix order

Let $`a`$ be in the left ray and $`b`$ in the right ray, both listed. Suppose that neither of the pairs obtained by extending $`(a,b)`$ and $`(b,a)`$ by two more terms touches the prefix. At the first differing bit of $`a,b`$, the right ray must prefer the child of $`b`$. Indeed, if $`a`$ was listed first, the right ray must put $`3b-2a`$ before $`2b-a`$. If $`b`$ was listed first, the left ray must put $`3a-2b`$ before $`2a-b`$. Its required preference for the child of $`a`$ again gives the stated right-ray preference.

In particular no prefix with support exactly the interval $`[-m,m]`$, for $`m\ge2`$, passes the test at cut zero, in either ray order. Use the two pairs $`(-m,m-1)`$ and $`(-m+1,m)`$. Each spans both rays, has odd difference and has all four exterior extrapolates outside the interval. They impose opposite preferences at the root. Noncontiguous supports or a different tail family are necessary for this particular exhaustion by intervals.

[Executable criterion and finite checks](check_split_tail.py) · [Obstructions for single binary orders](README.md) · [Earlier reflection argument](REFLECTION.md) · [Kohlmeyer and Kruer on the nonnegative domain](https://hexagonmath.org/2611.00785v1)
