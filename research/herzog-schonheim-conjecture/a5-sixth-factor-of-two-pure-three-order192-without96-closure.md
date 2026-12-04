# The order-192 pure-three Hall case without 96 is excluded

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. The order-192 Hall reduction at quotient 2-part 64 cannot have 96 absent.

Use the [mandatory 192 without 96 and the two associated ray debits](a5-sixth-factor-of-two-pure-three-order192-exclude-rays36-and96.md), the [81 and 108 anchors](a5-sixth-factor-of-two-pure-three-order192-without96-more-anchors.md), and [144](a5-sixth-factor-of-two-pure-three-force144-without96.md). The [first and second arm locks](a5-sixth-factor-of-two-pure-three-order192-without96-lock-72.md) remove the index-72 times-five ray and constrain projected index 24 and 6; the [third arm argument](a5-sixth-factor-of-two-pure-three-order192-without96-finer-arms.md) removes the index-81 times-five ray and strengthens projected index 3.

In the Hall quotient, after 48 there is either a four-point coset (whose subgroup is cyclic of order four or Klein four) or two order-two cosets in different top fibers. The universal 192 removes a single projected point. In the first shape translate its point to the identity in the four-point group. In the second, either copy can be pinned by interchanging the two top $`U`$ points and simultaneously interchanging the two exterior top points. This preserves the four-point square and all of the local envelope conditions. The checker uses actual coset masks on the one or two exterior subgroups, and normal odd relative-three arms inside each exterior projected point. Only necessary conditions are imposed on correlations between these exterior masks and the rest.

The [exact closure driver](check_pure_three_order192_without96_closure.js) retains the whole reciprocal tail beyond 1600. It uses the [synchronized lower index-nine action](a5-sixth-factor-of-two-pure-three-synchronized-index-nine-action.md) on $`U`$. Every bridge that meets just one exterior projected point has its right subgroup projecting trivially in the Hall quotient over that top point, hence contained in the odd group $`O`$ inside $`T`$. Its image in the nonnormal degree-three action cannot contain an involution and cannot be the cyclic order-three subgroup (whose coset would intersect the universal row 9). Its lower mask is therefore a singleton. Normal degree-three actions already use singletons.

The checks exhaust:

| Exterior before 192 | Normal | Nonnormal |
|---|---:|---:|
| One four-point cyclic group | 626 | 14,078 |
| One four-point Klein group | 728 | 20,502 |
| Two order-two groups | 602 | 13,614 |

Thus only the order-192 pure-three case **with 96** remains at this scale. The full conjecture is not resolved.
