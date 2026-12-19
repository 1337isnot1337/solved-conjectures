# From vector spaces and the nonnegative integers to translatable semigroups

Let $`T`$ be an infinite cancellative abelian semigroup such that $`T\setminus(x+T)`$ is finite for every $`x\in T`$. Following [Bienvenu, Girard and Lê, Sections 1.3–1.4](https://ems.press/content/serial-article-files/37164?nt=1#page=9), let $`S_T(h)`$ be the least bound on the order after all but finitely many singleton deletions, valid for every basis of order at most $`h`$. Order means the least positive length at which the sumset is cofinite in $`T`$, allowing repetitions, and is infinite if no such length exists.

**Theorem.** For every $`h\ge2`$,

```math
2h-2\ \le\ S_T(h)\ \le\ 2h-1.
```

For every infinite abelian group $`G`$ the upper value is attained, so $`S_G(h)=2h-1`$. For all $`T`$ one also has $`S_T(2)=3`$ and $`S_T(3)=5`$. In particular $`S_T(h)/h\to2`$ uniformly over all translatable semigroups.

The upper bound is the [earlier project theorem on translatable semigroups](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/extension.md) with its [array argument](https://github.com/1337isnot1337/solved-conjectures/blob/b87b25bc55efbef72c2d3485f59e09266ef9b7e4/research/grekos-exact-order/upper.md). Its hypothesis that $`hA`$ is cofinite holds for any basis of order at most $`h`$ by translation. The published upper bound $`2h`$ of [Bienvenu, Girard and Lê, Theorem 9](https://arxiv.org/pdf/2002.03919v3#page=6) already suffices for the limit. We prove the lower bounds.

## Groups

Suppose first that every positive integral dilate $`d\cdot G=\{dg:g\in G\}`$ has the cardinality of $`G`$. The [symmetric construction](proof.md) gives a basis of order at most $`h`$ attaining $`2h-1`$ after every singleton deletion. This implies the lower bound.

Otherwise some dilate has infinite index since a finite-index subgroup of an infinite group has full cardinality. There must be a prime $`p`$ with $`G/(p\cdot G)`$ infinite. Indeed, factor $`d`$ into primes with multiplicities and take the chain of dilates given by successive partial products. The factor at a step multiplying by $`p`$ is a quotient of $`G/(p\cdot G)`$, by multiplication by the preceding product.

Thus $`G`$ maps onto $`V=\bigoplus_{i\ge1}\mathbb F_p`$ with infinite kernel. In a basis of the infinite vector space $`G/(p\cdot G)`$ choose two disjoint countably infinite sequences. Send the first to the standard basis of $`V`$ and the second, along with every other basis element, to zero. Compose with the quotient map.

Take the set in the [prime-field theorem](sharp.md). Lift every unmarked element to its entire fiber and every mark to a single representative. Each vector has a representation by $`h`$ terms with an unmarked term, which allows arbitrary adjustment in the kernel. Hence the lifted set $`A`$ satisfies $`hA=G`$. Removing the representative of any mark $`b_i`$ loses the whole infinite fiber above $`b_i+y`$ at length $`2h-2`$. Cofiniteness at a shorter length would persist by translation. There are infinitely many such deletions, proving the exact formula.

## Semigroups which are not groups

By [Bienvenu, Girard and Lê, Propositions 32 and 33](https://arxiv.org/pdf/2002.03919v3#page=26), such a $`T`$ differs by a finite set in its group of differences from $`C\oplus x\mathbb N_0`$, with $`C`$ a finite subgroup and $`x`$ of infinite order. We use a one-sided basis with the following two properties for some $`k`$.

1. Every sufficiently large integer is a sum of $`h`$ terms with at least one unmarked term.
2. Deleting any one of infinitely many marks leaves infinitely many omissions at length $`k-1`$.

Choose an integer $`a`$ so large that every fiber $`C+(a+n)x`$, $`n\ge0`$, lies in $`T`$. For each unmarked index $`n`$ of the one-sided basis take this whole fiber, and for each mark take just one representative. The unmarked summand permits any $`C`$ coordinate, so the $`h`$-fold sumset contains $`C+(ha+n)x`$ for every sufficiently large $`n`$. After any marked deletion the projection onto the progression index loses infinitely many indices at length $`k-1`$, just as in the one-sided basis after a fixed translation. Thus $`S_T(h)\ge k`$.

### A bound at every order from three onwards

For $`h\ge3`$ use the [one-sided theorem from issue 1597](https://github.com/1337isnot1337/solved-conjectures/tree/5ab5faeeb25c85b70f0e3bec98460e4b4659fbe9/research/grekos-order-growth) with all prescribed orders equal to $`k=2h-2`$.

We check the unmarked term in [that construction](https://github.com/1337isnot1337/solved-conjectures/blob/5ab5faeeb25c85b70f0e3bec98460e4b4659fbe9/research/grekos-order-growth/construction.md). Initially every term is unmarked. At a mark introduction the [transition argument](https://github.com/1337isnot1337/solved-conjectures/blob/5ab5faeeb25c85b70f0e3bec98460e4b4659fbe9/research/grekos-order-growth/blocks.md#coverage-across-the-change-of-period) uses ordinary terms above the transition and keeps the old choices below it. Each omission operation preserves the old representations below its threshold. For larger targets, with no deletions, its covering row uses $`h`$ ordinary terms or $`h-1`$ ordinary terms and the selected mark. These choices persist for a given target once the cutoff passes it, since all terms are nonnegative and later marks exceed the cutoff.

### The two smallest nontrivial orders

For $`h=2`$ take the union of the sets of nonnegative integers supported in even and in odd base-four digit positions, numbering from zero. Mark the even-position integers with units digit two. Splitting the digits gives coverage with an unmarked term. For each mark $`b`$ and each odd-position number $`u`$ with digit two at position one, the only unordered representation of $`b+u`$ is the indicated one. Two odd-position numbers have units digit zero, and two even-position numbers have digit at most one at position one. In a mixed representation the digit split is forced. This gives $`k=3`$.

For $`h=3`$ take the [order-three construction in issue 1575](https://github.com/1337isnot1337/solved-conjectures/blob/d0dfefb7253aaadc83c12321c6e687b322dec1f2/research/grekos-typical-order/lower.md) giving $`k=5`$. We describe the small extra choice that ensures an unmarked term, using that proof's notation locally. With current marks $`C`$ and tail in class $`d`$ modulo $`m`$, keep

```math
2d\notin C+C\pmod m.
```

This holds initially. On adding a mark choose its class different from $`d`$ and from $`2d-x`$ for each old mark $`x`$. The odd modulus exceeds $`8(|C|+2)`$. The [change of modulus](https://github.com/1337isnot1337/solved-conjectures/blob/d0dfefb7253aaadc83c12321c6e687b322dec1f2/research/grekos-typical-order/pairs.md#changing-the-modulus) allows the auxiliary prime to be arbitrarily large. For the new tail class $`c`$ also exclude the finitely many midpoints of pairs of marks modulo that prime. This persists for any lift to the prime power. The numbers of residues discarded from the tails in the selection argument are unchanged.

Initially all terms are unmarked. On adding a mark, new coverage uses a tail pair or a pair of sum in class $`2d`$, which cannot consist of two marks. The change of modulus retains earlier representations on its successive initial intervals and supplies pairs from unmarked tails beyond them. In [restoring coverage at a gap](https://github.com/1337isnot1337/solved-conjectures/blob/d0dfefb7253aaadc83c12321c6e687b322dec1f2/research/grekos-typical-order/gap.md#restoring-coverage), the same observation applies to every repair using a pair of sum in class $`2c`$, including the case of mates giving $`g=p+b+y`$ where $`b+y\equiv2c`$. The other repairs use new auxiliary labels, all unmarked. No later mark can affect the finalized initial segment. Thus the two properties hold with $`k=5`$, as required.
