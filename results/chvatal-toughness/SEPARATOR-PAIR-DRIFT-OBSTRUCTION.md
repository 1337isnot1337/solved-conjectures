# A fixed-quotient lift obstruction with exact pair signatures

Scope: abstract balanced complete clique-boundary model. This is a counterexample to **unconditional lifting of each connected quotient assignment** with internal degree drift, not a counterexample to connected assignment existence, contraction existence-equivalence, or Chvátal's toughness conjecture. Written self-audit, no independent review or priority claim.

For every integer $t\ge2$ and $2\le m\le2t-2$, make labels $x,z$ and $m+1$ leaves $v_1,\dots,v_m,r$. Put $t$ physical exact-pair slots on every pair from a hub in $`\{x,z\}`$ to a leaf. The $m+1$ leaves and $x$ have demand $t$, while $z$ has demand $mt$. There are $q=m+3\le2t+1$ labels. The supply equals demand: both are $2(m+1)t$.

All proper families satisfy reserve. A family of $k$ leaves and no hubs sees $2kt$ slots and demands $kt$. A family with only $x$ among hubs and $k$ leaves sees $(m+1+k)t$ and demands $(1+k)t$. For only $z$ the same neighborhood is compared to demand $(m+k)t$. A family with both hubs sees all slots; if proper it omits at least one demand-$`t`$ leaf. These cover every nonempty proper family.

Take $`A=[q]\setminus\{r\}`$. Both sides are tight: the singleton $r$ has $2t$ visible slots, and $A$ sees all slots with demand smaller than their count by $t$. Internal slots are exact pairs and each of the $2t$ crossing slots has a unique eligible label inside $A$. The internal graph has $t$ edge-disjoint spanning trees (in fact each layer contains a copy of $K_{2,m}$), so this example meets the packing conditions of the positive result except for internal visibility balance.

## A connected quotient that cannot lift

Among the $t$ physical $x$–$`r`$ slots, split one between the contracted label and $r$, and give both seats of the other $t-1$ to the contracted label. Among the $t$ physical $z$–$`r`$ slots similarly split one, but give both seats of the other $t-1$ to $r$. Keep every wholly internal slot within the contracted label. This meets the demands and is connected through its two split slots.

A fixed-exterior lift would assign $2t-1$ exterior incidences to $x$ and one to $z$. Default each internal slot to its exact pair. Turning an internal slot into a loop transfers one incidence from its old other endpoint to the loop label. The required internal-transfer supply at $x$ is $mt-1$ and demand at $z$ the same; every intermediate $v_i$ has net transfer zero. Consequently each two-bundle branch $x,v_i,z$ carries the same net transfer on both its bundles, an integer at most $t$, and these $m$ integers sum to $mt-1$. At least $m-1$ branches must carry exactly $t$, and any such branch has **every** slot in both bundles converted to a loop (from $x$ into $v_i$ and from $v_i$ into $z$). Its intermediate vertex has no nonloop exterior edge and is disconnected. Since $m\ge2$, no connected lift preserves this quotient choice.

## The original model is feasible

Put $j=m+1$ for the number of leaves. If $j$ is even, give each leaf one nonloop edge to each hub. If $j$ is odd, give one special leaf two nonloop edges to $z$ and all other leaves one to each hub. This support is connected. A neutral leaf, using one slot at each hub, has $t-1$ unused slots at each hub. Give it $t-1$ loops, leaving any desired $0,\dots,t-1$ of its former $x$ slots as loops at $x$ and the remainder of its surplus at $z$. The special leaf, if present, has $t$ unused slots at $x$ and $t-2$ at $z$, so it can leave exactly one as an $x$ loop while using $t-1$ loops at the leaf. In the even case the number of $x$ loops required is $t-j/2$, in the odd case $t-(j-1)/2$; the latter is at least one since $m\le2t-2$. The neutral leaves provide enough choices to attain these numbers (the required number is at most $t-1$). All leaf demands and the $x$ demand are then met, and balance gives the $z$ demand. Thus the no-lift conclusion is about exterior endpoint choices only.

This extends the earlier all-lifts obstruction in a different direction: all signatures here are pairs and both contracted sides are tight, so the issue is genuine visibility-degree drift, not a broad-slot artifact. It persists for unbounded $t$ inside the relevant $q\le2t+1$ regime.

## Exact threshold on every connected quotient choice in the family

The obstruction has an exact queue-side description. For any connected quotient assignment in this family, let $c_x$ be its number of A incidences at physical $x$–$`r`$ slots. The internal net supply that must be transferred from $x$ to $z$ is $(m-2)t+c_x$. A connected lift is possible **if and only if**
```math
c_x\le 2t-m.
```
Necessity: each branch must have net transfer at most $t-1$, since equality to $t$ isolates its intermediate leaf. Sum the $m$ bounds. Sufficiency: the transfer supply is nonnegative and at most $m(t-1)$ under the inequality, so distribute it as integer values in $0,\dots,t-1$ over the branches. On each branch transfer that many copies in each bundle from $x$ through its leaf to $z$. Each bundle retains at least one nonloop exact-pair edge, so the whole interior is connected and the existing quotient cross slots connect $r$. No exterior choice changes.

In particular when $m>t$, even splitting every crossing slot fails (it gives $c_x=t$), although a differently biased quotient choice lifts. This is a quota on the exterior assignment, not merely a parity obstruction. For $m=2t-2$ the exact upper bound is two, independently of how large $t$ is.
