# Extending an allocation one group of goods at a time

The [crossing proof](README.md) also supplies existence criteria when a good is expensive everywhere. Here all values are nonnegative and additive, and the **whole** valuation matrix has rank at most two.

## Keeping earlier goods assigned

Suppose all goods of a set $H$ are allocated in an EFX allocation on $H$. Introduce new goods $T$. Assume every agent values each good in $H$ at least as much as each good in $T$. Assume also that the nonzero columns in $T$ lie on at most two rays. Then there is a complete EFX allocation of the combined goods weakly improving all old utilities. The owners of the old goods may change.

To prove this, freeze zero rows as before. Among partial EFX allocations weakly improving all initial utilities, require in addition that every good in $H$ remain allocated. Maximize the sum of utilities and then the number of goods assigned. Envy cycles still give improvements within this family.

For a missing good $g$ in $T$, choose the two extreme sources and minimal envied sets as in the main proof. Every resulting discard is disjoint from $H$. Indeed, its value at a champion is strictly below that of $g$ because the old source bundle was unenvied. Even one good from $H$ would prevent this strict inequality. Thus the single-path shifts remain available, since the only goods released by such a shift are the discard itself. The source shortcut is unchanged.

Consequently the two extreme discards have opposite crossings against $g$. Both consist entirely of goods in $T$, so the two-ray determinant argument rules this out. This step does not use the two-path exchange, which might release old goods.

By induction, complete EFX exists for any number of groups in a common weak order of value, provided each group has at most two column rays. The rays can vary between groups. The first group can instead be any collection with a complete EFX allocation, for example one satisfying the lower-boundary condition. The induction preserves utilities going forward from a completed prefix. It does not start from an arbitrary allocation that has already distributed some goods in later groups.

## Three types with arbitrary inventories

Consider the intersection of the two settings in [Davidiuk et al., Open Question 1](https://arxiv.org/pdf/2601.03438#page=26). Take any numbers of copies of the columns $A,B,C$, where $A,B$ are arbitrary nonnegative columns and $C=pA+qB$ with $p,q>0$.

* If $C$ weakly dominates both primitive columns entry by entry, distribute the copies of $C$ as evenly as possible, then apply the preceding result with $A,B$ in the second group. This includes all $p,q\ge 1$.
* Another sufficient condition is

```math
\frac{p}{\lfloor p\rfloor+1}
+\frac{q}{\lfloor q\rfloor+1}\le 1.
```

For the second assertion suppose first that the two primitive columns are positive. Divide every row by its entry of $A$. The three types now have values $1,t,p+qt$, where the parameter $t$ ranges from the smallest to the largest ratio of entries of $B$ to those of $A$. This is an affine line after rescaling the interval. Equal ratios give rank one.

The primitive columns are extreme. Neither of the two opposite discards for $C$ can contain $C$ itself. A decreasing crossing requires counts $r,s$ of $A,B$ with $r>p$ and $s\lt q$. An increasing crossing requires counts $u,v$ with $u\lt p$ and $v>q$. The signs use positivity of the parameter at both roots. Their roots satisfy

```math
\frac{r-p}{q-s}\ge\frac{\lfloor p\rfloor+1-p}{q},
\qquad
\frac{p-u}{v-q}\le\frac{p}{\lfloor q\rfloor+1-q}.
```

The numerical condition makes the lower bound on the left at least the upper bound on the right. Thus the main theorem gives Pareto-preserving completion, including at equality. For zero entries, approximate $A,B$ by strictly positive columns and use the same formula for $C$. Some complete allocation recurs along a subsequence. The finitely many weak EFX inequalities pass to the limit. This last step proves existence only, since a given partial EFX allocation need not survive the perturbation.

These criteria leave open, for example, profiles with $p=q=3/4$ in which both primitive types can exceed the compound type at different agents. They do not imply Pareto optimality.
