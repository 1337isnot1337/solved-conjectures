# Coprime rays in the S4 index-32 region

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. The remaining order-96 S4 case loses at least a further $`1/128`$ of reciprocal mass. This is an analytic restriction and does not close the branch.

The [third-envelope bound](a5-fifth-factor-of-two-s4-third-envelope.md) with [mandatory 48](a5-fifth-factor-of-two-s4-force48.md) has excess $`0.0318231659\ldots`$. In the order-96 quotient, the eight universal anchors occupy
```math
24+16+12+8+6+4+3+2=75
```
points. The index-18 projection $`X`$ consists of another 16 points, all outside these anchors. Thus only five points lie outside the universal anchor masks and $`X`$.

Consider a further index from the exclusive set
```math
\mathcal E=(32D_0\setminus96D_0)\setminus\{32\}.
```
It must project to index 32: all other permitted projected indices contribute to $`6D_4`$, whose intersection with $`32D_0`$ is $`96D_0`$. Its projected coset cannot meet $`X`$, since the local pair there is $`(3,1)`$, which would force the relative odd quotient index to be divisible by 3 and put the global index in $`96D_0`$. Every such projection therefore has three points drawn from the same five-point complement. Any two such projections intersect. In a common fiber, coprime total relative indices cannot be disjoint.

In particular the following two infinite rays are mutually exclusive:
```math
\{32\cdot5^w:w\ge1\},\qquad
\{32\cdot2^u3^v:v\ge1,\ u\in\{2v-1,2v\}\}.
```
The first ray has reciprocal mass $`1/128`$, and the second has mass $`(3/32)\sum_{v\ge1}12^{-v}=3/352`$. Hence every hypothetical partition loses one whole ray, and its reciprocal slack is at most $`0.0240106659\ldots`$. These rays are disjoint from the previously charged exclusions.

A further useful restriction holds for every $`d=32\cdot2^u3^v5^w\in\mathcal E`$ with $`v\ge1`$, not just the second ray. Its $`u`$ is at least $`2(v+w)-1`$. If even one odd prime were put into the relative quotient index $`t`$, the kernel index $`\ell`$ would have at most $`v+w-1`$ odd prime factors with multiplicity, contradicting the monoid upper bound $`v_2(\ell)\le2(v_3(\ell)+v_5(\ell))`$ because $`v_2(\ell)=u`$. Thus $`t=1`$: these parts project over the entire odd residual quotient in their order-96 fibers. This makes their disjointness a kernel-coset constraint.

No reservation or PR.


## Exact check in two previously large groups

The [ray-split checker](check_order96_s4_187_189.js) runs both sides of the dichotomy in both projected-index branches. It keeps the whole permitted tail above 900. It closes GAP IDs (96,187) and (96,189). The two omission cases are checked independently even if both omitted families could be absent. Each displayed count was reproduced with either projected index of the index-8 anchor.

| Group | Pure 5-ray absent | Mixed 3-ray absent |
|---|---:|---:|
| (96,187) | 11,540 | 26,457 |
| (96,189) | 10,850 | 19,112 |

This still leaves other order-96 groups. In particular, a cutoff search in (96,226) was not used as a completeness claim.
