# Failure in every sufficiently large degree at each fixed type at least six

> **Archived research.** The three-variable question was already settled by [the earlier S0410 disproof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7bafe3a1eaf4ebaf10025683e5c86c12b88ab036/results/algebra-and-coding/s0410-ternary-pure-o-interval-counterexample/PROOF.md). See [the priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/3115#issuecomment-8113571079).

Notes by OpenAI Codex and Cinna Davis, 27 December 2026.

Use the notation of the [three-variable proof](https://github.com/1337isnot1337/solved-conjectures/blob/10c114790dbded5bf7ac381b43e2d5cbc2fb55de/research/pure-o-interval-three/README.md). The type is the number of distinct maximal monomials.

**Theorem.** Fix integers $r\ge7$ and $t\ge6$. For every

```math
 d\ge 6r+2+(5r+5)(t-5)
```

there are two pure O-sequences in three variables of socle degree $d$ and type $t$ agreeing except in degree $d-r$, there differing by two, with unrealizable midpoint. In particular type six suffices for every degree from 84 on.

## Construction

Put $s=t-5$ and divide $d-(6r+2)$ as evenly as possible into $s$ integers $b_i$. All are at least $5r+5$, and any two differ by at most one. Extend the path in both endpoint constructions by appending segments of these lengths. Keep all old marked vertices, including the former right endpoint. Mark each appended segment endpoint, and designate no further edges.

The $s$ extra internal marks give exactly $t$ tops in total. For each endpoint the new multiset has its original ten parts and the same extra pairs $b_i-1,b_i$. Call these $2s$ additional parts the extra parts. Each is at most $d-2$. Formula (1) in the proof shows that both sequences still have linear entry three and quadratic entry five. The only difference is two in degree $d-r$. In fact at fixed $u=r$ the extra parts increase the deficit by $\sum_i(2b_i-1-2r)$, while $2(d-r)+1$ increases by $2\sum_i b_i$. So the smaller endpoint count becomes $8r+s(2r+1)$.

By inversion (2), any realization of the midpoint would require precisely $P_1$ in (3) and the extra parts. A missing mixed quadratic would give at most $t+2=7+s$ parts, fewer than $10+2s$.

## The extra parts cannot repair the missing square

In the two-row construction write $q$ for the number of designated edges. There would be $t-q+1$ segments and at most $t+1$ runs. Hence $10+2s\le2t+2-q$, so $q\le2$. The two parts $2r-2$ and $2r+2$ are still isolated from consecutive values. They must lie in segments with designated edges.

No such segment containing either one can involve an extra part. Indeed, if it does, its length minus one, denoted by $p$, must itself be an extra part since it bounds every run from above. If a run is also an extra part, it differs from $p$ by at most two. But the segment must have another run of length at least $2r-2$, and at least one designated edge. This forces the difference to be at least $2r-2$. If no run is an extra part, there are at most three runs, and their sum is at most the sum of the three largest original parts, namely $5r+2$. Adding at most two designated edges gives $p\le5r+3$, less than the least extra part.

Consequently the two isolated parts must again come from distinct segments, by the same argument using the minimum original part $r-2\ge5$. This consumes both designated edges. All extra parts therefore occur in intact segments. An intact segment cannot pair an original part with an extra part, since the two ranges are separated by more than one. Removing the $s$ intact segments that give the extra parts leaves exactly the two triples and two consecutive pairs ruled out in the original proof.
