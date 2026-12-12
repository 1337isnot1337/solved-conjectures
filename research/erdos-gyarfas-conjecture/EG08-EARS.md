# Disjoint cycles with many available exits

Working argument for [Erdős #64, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658397717), 12 December 2026, eg08. This is a sufficient condition. The unrestricted conjecture remains open here. No independent review, formal verification or priority claim.

The [question of Erdős and Gyárfás](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366#page=10) asks for a simple cycle of length $`2^k`$ with $`k\ge2`$ in every nonempty finite simple graph of minimum degree at least three. We call such a length dyadic. The constructions below do not assume regularity, particular connectivity, or that the given cycles span the graph.

## Statement

Fix $`0\lt\varepsilon\le1/12`$. There are constants $`K`$ and $`q_0`$ depending only on $`\varepsilon`$ with the following property.

Take a finite nonempty family of pairwise vertex-disjoint cycles in a simple graph. Write $`q(C)`$ for the length of a member $`C`$, and suppose $`q_0\le q(C)\le H`$ for all members. Join distinct members by a collection of **links**, simple paths of positive length with pairwise disjoint interiors outside all the cycles. Each link between $`C`$ and $`C'`$ has length at most $`\varepsilon\min(q(C),q(C'))/4`$. Sharing link endpoints is allowed. The mass of a subfamily is the sum of its cycle lengths.

For every $`C`$, delete from consideration the links to any set of other members of mass at most $`KH\log(2H)`$. Require that the remaining links have endpoints on at least $`(1/3+\varepsilon)q(C)`$ different vertices of $`C`$. Then the graph contains a simple cycle of dyadic length.

Here and below the logarithm is natural. For comparable lengths in $`[L,2L]`$, it suffices to withstand deletion of links to $`O_\varepsilon(\log L)`$ other members. The hypothesis allows a proportion of missing vertices approaching two thirds. The number $`1/3`$ for the occupied proportion cannot be lowered in this setting, as shown at the end.

### Relation to other arguments

The use of the two arcs independently has many precedents, including [Gebendorfer's first-return construction](https://zenodo.org/records/21444606), [Jiang on pentagons](https://zenodo.org/records/24088400), [Nostos on large girth](https://zenodo.org/records/24635956), and [the Proof Foundry on detours](https://az9713.github.io/proof-foundry/#erdos-gyarfas-deep). For the order condition in simultaneous replacements, see [derekszen's discussion](https://github.com/derekszen/erdos-64/blob/main/research/knowledge/live-paths.md).

In particular, [EvanDashRust's large rings](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/LargeRingSchedule.md) and [reflected construction](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ReflectedRingPackets.md) already use a maximal path, two returns, a parity test and interval extension. For comparable large cycles their first alternative permits order $`L/\log^2 L`$ links per pair and at most $`L/10000`$ missing vertices per cycle. It allows longer links than our statement for small $`\varepsilon`$. We address a different range of missing vertices by choosing arc differences adaptively to damp a Fourier integral. We group visits by length and replace the parity test by a construction with up to three additional cycles that forces a reference length divisible by four. This deals with even cycles where all available exits lie on the same alternating class.

## The choice of an exit

Give each cycle a fixed orientation. Write $`q`$ for its length at the current visit. From the entrance vertex, the site with forward distance $`u`$, $`1\le u\le q-1`$, offers arc lengths $`u`$ and $`q-u`$. Its signed difference is $`d=q-2u`$. Write $`s=\min(u,q-u)`$.

Fix any forbidden family of the permitted mass for this visit. Let $`A`$ be the forward distances to remaining link endpoints, omitting distance zero. For $`q`$ sufficiently large its size is at least $`(1/3+\varepsilon)q-1`$. All the following choices work after any such deletion.

At an ordinary visit we can choose
```math
s\le (1/3-\varepsilon/4)q.
```
Indeed at most $`(1/3+\varepsilon/2)q+1`$ sites fail this test. If the link length charged here is $`a`$, the longer choice minus twice the shorter, including the link in each length, is
```math
(q-s+a)-2(s+a)=q-3s-a\ge \varepsilon q/2.
```

The other visits will supply an interval of lengths. Group cycle lengths into bands $`[b,2b)`$ with $`b`$ a power of two, and put $`h=2b`$ in one band. Within that band use two lists, one with unit two and one with unit four. A list entry $`x`$ of unit $`r`$ represents two choices whose physical lengths differ by $`r\lvert x\rvert`$. The following rules make integer entries with $`\lvert x\rvert\le h`$ on disjoint sets of visits.

* For odd $`q`$, pair the visits in order. The first visit of a pair holds its signed difference $`d_0`$ for the second, which makes an entry $`x=(d\pm d_0)/2`$ of unit two. Both signs are available by switching arcs on the two cycles in the same or opposite directions.
* For even $`q`$ one option is $`x=d/2`$ of unit two.
* Alternatively, for even $`q`$, use unit four. A multiple of four gives $`x=d/4`$ immediately. Pair differences congruent to two modulo four in order within this option. Hold the first $`d_1`$ and make the entry $`x=(d+d_1)/4`$ on the second.

**Fourier estimate.** Put $`\delta=1/1000`$ and $`\eta=(\varepsilon/8)(1-\cos(\pi\delta))`$. At an odd visit use the first option with $`u`$ uniform on $`A`$ and a fair independent sign on completion of a pair. At an even visit use unit two with $`u`$ uniform on $`A`$ if each parity occurs at least $`\varepsilon q/2`$ times. Otherwise use unit four and take $`u`$ uniform on the more frequent parity in $`A`$, which has at least $`(1/3+\varepsilon/2)q-1`$ positions. In this last case the residue of $`d`$ modulo four is fixed. Thus the decision to hold a difference or complete an entry, and which list is affected, are fixed before sampling $`u`$.

Whenever an entry is completed, for every real $`1/(2h)\le t\le1/2`$ we have
```math
\mathbb E\,\lvert \cos(\pi t x)\rvert \le 1-\eta .
```
Call a choice close if the distance of $`tx`$ to an integer is less than $`\delta`$. For unit two and either fixed sign we have $`x=c-u`$ with integer $`c`$. For unit four write $`u=u_0+2v`$ with fixed $`u_0\in\{0,1\}`$, so $`x=c-v`$ with integral $`c`$ and $`v`$ in an interval of at most $`q/2`$ integers. Use $`u`$ or $`v`$, respectively, as position.

If no two close positions differ by one or two, at most $`q/3+1`$ positions are close. Otherwise $`t`$ or $`2t`$ is within $`2\delta`$ of an integer, so for some $`r\in\{0,1/2\}`$ we have $`D=\lvert t-r\rvert\le2\delta`$.

If $`D\ge1/(16h)`$, treat each parity of the position separately. Modulo one, the values on the full parity class form a progression of step $`\pm2D`$ whose lift has span at most $`qD`$. At most $`qD+2`$ integer neighborhoods of radius $`\delta`$ meet it, each containing at most $`\delta/D+1`$ terms. Thus the number of close positions is at most
```math
2(qD+2)(\delta/D+1)
\le 134\delta q+4 \lt q/3
```
for large $`q`$, using $`h\le2q`$. These bounds concern the full set of positions, so apply to $`A`$ as well.

If $`D\lt1/(16h)`$, necessarily $`r=1/2`$. Every odd $`x`$ then has $`tx`$ at distance at least $`1/2-1/16`$ from an integer. In unit two at an even cycle at least $`\varepsilon q/2`$ choices give odd $`x`$. In unit four at most $`q/4+1`$ positions can have even $`x`$, leaving at least $`q/12-2`$ odd ones. At an odd pair the two signs differ by the odd integer $`d_0`$, so exactly one sign gives odd $`x`$ at each $`u`$. In all cases at least a fraction $`\varepsilon/8`$ of the choices are not close, proving the estimate.

## Making one interval in logarithmically many visits

Take
```math
p=\left\lceil (4/\eta)\log(2H)\right\rceil,
\qquad
D_0=\left\lceil128/\varepsilon\right\rceil.
```
In each band take every $`D_0`$-th visit as special, counting independently in that band. Form consecutive groups of $`4p`$ special visits in that band. At the start of each group reset its two lists and both held differences. At the end discard any remaining unpaired differences. There are at most two unpaired visits, so at least $`2p-1`$ entries in total and one list has $`p\le m\le4p`$ entries.

For each list separately choose each new entry to multiply
```math
I=\int_{1/(2h)}^{1/2}
\prod_{j\text{ already in the list}}\lvert\cos(\pi t x_j)\rvert\,dt
```
by a factor at most $`1-\eta`$. Averaging the Fourier estimate guarantees this, even when the preceding visits determine the new cycle and entrance adversarially. Call a visit admissible if it goes to a different site and follows a list rule, meeting the integral bound whenever an entry is completed. This definition allows either rule at an even special visit, regardless of $`A`$. The sampling procedure serves only to prove existence after any allowed deletion. An ordinary visit is admissible if it goes to a different site and meets the bound on $`s`$.

In a completed group fix a list of at least $`p`$ entries. It satisfies $`I\le (2H)^{-4}`$. Write $`a_j=\lvert x_j\rvert`$ and $`S=\sum_j a_j`$. The subset sums of the list of $`a_j`$ contain **every integer** $`z`$ satisfying $`\lvert z-S/2\rvert\le h/2`$. Indeed for independent fair bits $`B_j`$ Fourier inversion gives
```math
\Pr\left(\sum_j B_j a_j=z\right)
=2\int_0^{1/2}
\cos\big(2\pi t(z-S/2)\big)
\prod_j\cos(\pi t a_j)\,dt .
```
This follows by integrating the characteristic function times $`e^{-2\pi i t z}`$ over an interval of length one centered at zero. Up to $`1/(2h)`$ all the cosines are nonnegative. Up to $`1/(8h\sqrt{4p})`$ the first cosine is at least $`1/2`$ and the product is at least $`1-\pi^2/128`$ by $`\cos y\ge 1-y^2/2`$ and $`m\le4p`$. The integral over this short range is at least $`1/(32h\sqrt{4p})`$, which exceeds the absolute tail bound $`(2H)^{-4}`$ for large $`H`$, since $`h\le2H`$. This proves positivity. In physical lengths this gives a progression of at least $`h`$ consecutive terms of step $`r`$ with $`r\in\{2,4\}`$, using only the visits represented in the chosen list. Its span is at least $`r(h-1)`$.

## Closing a path with length divisible by four

Put
```math
W=10000pD_0H/\varepsilon .
```
Choose $`K`$ so large that $`KH\log(2H)\ge 768(2W+3H)+520H`$ for all $`H\ge2`$. In each cycle delete one fixed edge for reference purposes, and number its sites consecutively along the resulting spanning path. Reference distances are absolute differences of these numbers. Restore all edges for the actual switches.

Take a path of distinct cycles $`A_0,\ldots,A_n`$, joined by links, using admissible visits at all interior cycles. Start the visit counts at $`A_1`$. For $`n\ge1`$ put $`E=A_n`$ and call the last path link its feeder. For an earlier interior cycle $`A_i`$ with $`1\le i\le n-2`$, let $`a_i,b_i`$ be the entrance and departure sites. Let $`L_i,P_i`$ be the lengths along the path from the departure on $`A_0`$ to $`a_i,b_i`$, respectively, using reference distances. A hit at $`i`$ is any link of length $`\ell`$ joining a site of $`E`$ to a site $`c_i`$ of $`A_i`$. Its color consists of these four residues modulo four.

* $`x=\ell+\mathop{\mathrm{dist}}(c_i,b_i)-P_i`$ and $`y=\ell+\mathop{\mathrm{dist}}(a_i,c_i)+L_i`$, using reference distances.
* The number $`t`$ of its site on $`E`$, and $`z`$, the feeder length plus the reference distance on $`E`$ from the feeder to that site.

We always have $`x+y`$ even, since $`P_i-L_i=\mathop{\mathrm{dist}}(a_i,b_i)`$ and a path is bipartite. The length of the segment going from $`E`$ by a hit to $`i`$, then forward along the chain to $`j\gt i`$ and out by another hit to its terminal cycle, is $`x_i+y_j`$ modulo four. This formula also holds when the two terminal cycles differ as long as they extend the same chain and the hits are before its last cycle. A reference passage between sites with equal $`t`$ contributes zero modulo four, including when the sites coincide.

Call the last cycle rich if there are four hits of one color at increasing indices such that each consecutive pair has mass at least $`W`$ strictly between its indices. No requirement is made on earlier last cycles. Choose a longest admissible path whose last cycle is not rich. This class includes paths of one link, which exist by the exit assumption.

The mass of the cycles hit from this last cycle, now called $`P`$, is at most $`768(2W+3H)`$ apart from the first cycle and the immediate predecessor. Indeed, in each color take a maximal set of pairwise separated indices as above. There are at most three per color. Each selected index and all indices not separated from it have mass at most $`2W+3H`$ together. This bounds all the hits, even those that do not give admissible turns on $`P`$.

We can therefore choose $`513`$ different fresh cycles extending the path by an admissible visit at $`P`$. At each choice forbid all earlier neighbors of $`P`$ and the fresh cycles chosen so far. Their mass is within the allowed deletion bound. Each extension has a rich last cycle by maximality. Fix four witnessing hits in each. Among the extensions pick three whose witnesses have common $`x,y,z`$ and whose feeder departure sites on $`P`$ have the same number modulo four. This uses at most $`4^4`$ colors. The value $`t`$ need only be constant within each witness. All the hit indices lie strictly before $`P`$.

Order these three cycles $`E,F,G`$ by the index of their second hit, breaking ties arbitrarily. Write $`E_j,F_j,G_j`$ for the indices of the respective $`j`$-th hits. We construct a circuit with reference length zero modulo four.

1. If $`x+y=0`$ modulo four, use the segment from $`F_1`$ through $`F_4`$ and its two hits from $`F`$.
2. Otherwise $`x+y=2`$ modulo four. If $`z`$ is odd, use the segment from $`E_1`$ through $`G_4`$ and the two hits. Join $`E`$ and $`G`$ through their feeders and $`P`$. This adds $`2z`$ modulo four by the common departure residue.
3. Suppose $`x+y=2`$ modulo four and $`z`$ is even. If $`F_3\lt G_4`$, use the two disjoint segments
```math
[E_1,F_2],\qquad [F_3,G_4] .
```
Join them by the indicated hits and a passage across $`F`$, and close through $`G,P,E`$ as in the previous case. This gives $`2(x+y)+2z=0`$ modulo four. If $`F_3\ge G_4`$, the indices satisfy $`F_1\lt G_2\lt G_4\lt F_4`$. Use the segments $`[F_1,G_2]`$ and $`[G_4,F_4]`$ and join them using the hits and passages across $`F,G`$. This gives $`2(x+y)=0`$ modulo four.

These are simple cycles. Each listed segment has distinct cycles and the two segments, when used, are disjoint. The additional cycles occur once each. Use the zero passage at coincident feet, with no option to traverse the whole cycle. Link interiors are disjoint and none of the links is repeated. The same simplicity holds for all choices of arcs. The first segment in each construction has mass at least $`W`$ strictly inside it because of the ordering by second hits and the separation within each witness. On at most two portions, the strict interiors of the segments, all prescribed visits are available. At most eight visits are unrestricted, namely the segment ends and up to four additional cycles.

## Obtaining a dyadic length

Write $`T\ge W`$ for the mass of the circuit. Relative to the shorter choice at each visit the available increments are $`\{0,e\}`$, where $`e`$ is the nonnegative arc difference or zero at coincident feet. The total length can be made zero modulo four by the reference construction.

Reserve at most three visits so that **after any assignment on all the other visits**, some choice on the reserved ones still gives length zero modulo four. To see this, start with the singleton zero in the group of residues and process the increment sets in any order. Reserve a visit exactly when adding its set strictly increases the attainable set, so there are at most three reservations. Each skipped $`e`$ stabilizes the current set by translation, and therefore stabilizes all subsequent sets obtained by adding other sets. The final set of increments from the reserved visits alone is thus the full set, even after translating by any sum of skipped increments.

Call a band frequent if at least $`40pD_0`$ prescribed visits lie in it. The mass of all nonfrequent bands in those portions is at most $`160pD_0H`$, since the sum over bands of their upper bounds is at most $`4H`$. There is therefore a largest frequent band. Write $`h`$ for its upper bound. One of the two portions has at least $`20pD_0`$ visits in this band, consecutive in its band list. This gives at least $`20p`$ special visits including at least four complete groups. Choose a complete group avoiding the reserved visits. Use its winning list for a progression of step $`r`$ and span at least $`r(h-1)`$.

Start at the lower endpoint of that progression. Take the shorter choices at all other visits except the reserved ones. Use those to obtain length divisible by four, and keep them fixed. Since $`r`$ divides four the entire progression now consists of multiples of $`r`$. Outside the chosen list and the reserved visits keep fixed all unrestricted visits and all visits to larger bands. The free increments are each at most $`h`$. Partition them into groups of at most $`r`$ whose sums are divisible by $`r`$, leaving fewer than $`r`$ increments to freeze low. Indeed among any $`r`$ increments two of the $`r+1`$ prefix sums agree modulo $`r`$, giving a nonempty group to remove. Use each group all low or all high. Each sum is at most $`rh`$, so the translate by this sum extends the progression without a gap in multiples of $`r`$.

Let $`L_0,U_0`$ be the resulting endpoints. Charge one incident link to each visit, following a consistent traversal. Every ordinary visit still allowed its two extremes contributes at least $`\varepsilon q/2`$ to $`U_0-2L_0`$, including when grouped. For the other positions use $`-3q`$ since even at the lower endpoint the length charged, including the link, is at most $`(1+\varepsilon/4)q`$. This bound adds over the support of the progression even though its switches are correlated.

The exceptional mass $`B`$ satisfies
```math
B\le 160pD_0H+2T/D_0+8H+14H \le \varepsilon T/16 .
```
The first term covers larger bands. In a band with $`v`$ prescribed visits there are at most $`v/D_0+2`$ special visits across the two portions. This gives the next two terms, including the winning list. The last covers eight unrestricted visits, three reserved visits and up to three leftover increments. The final inequality follows from the definitions of $`D_0,W`$. Consequently
```math
U_0-2L_0\ge \varepsilon(T-B)/2-3B\gt0.
```
All lengths obtained are even simple cycle lengths, hence at least four. The least power of two at least $`L_0`$ is divisible by $`r`$ and lies in the progression. This proves the statement.

## Consequences and limits

**An average condition.** Fix $`\varepsilon`$ as above and use the same $`K`$. Keep the size and length assumptions and suppose no two links share an endpoint. Let $`M`$ denote total mass. Assume that the number of links between every two given cycles $`C,C'`$ is at most
```math
\frac{\varepsilon q(C)q(C')}{KH\log(2H)} .
```
Then at least $`(2/3+4\varepsilon)M`$ occupied vertices suffice for a dyadic cycle. Repeatedly remove a cycle with fewer than $`(1/3+2\varepsilon)q(C)`$ links to other remaining cycles. If all were removed, charging each link at the first removal of an endpoint would count fewer than $`(1/3+2\varepsilon)M`$ links, a contradiction. Within the remaining family the displayed bound allows loss of at most $`\varepsilon q(C)`$ links to the forbidden mass. The theorem applies.

**Allowing arbitrarily different sizes.** Fix $`R\ge1`$ and $`0\lt\gamma\lt1/3`$. In a graph with no dyadic cycle take any disjoint cycles with minimum length $`L`$ tending to infinity. Join pairs of length ratio at most $`R`$ by links with distinct endpoints and lengths at most $`(\gamma/32)\min(q(C),q(C'))`$, using the same disjointness assumptions. If for each pair the link count is at most
```math
c\,\frac{\min(q(C),q(C'))}{\log(2\min(q(C),q(C')))}
```
for sufficiently small $`c=c(R,\gamma)>0`$, fewer than $`(2/3+\gamma)M`$ sites are occupied for all sufficiently large $`L`$, irrespective of the longest cycle.

Indeed put $`\varepsilon=\gamma/8`$. Partition the logarithms of the lengths into intervals of width $`A`$ with a common uniform random shift modulo $`A`$, where $`A`$ is fixed with $`(\log R)/A\lt\gamma/2`$. Each link crosses a boundary with probability at most this ratio. For some shift fewer than $`\gamma M/2`$ occupied sites are lost by deleting crossing links. In a given interval take $`H`$ to be the largest length present, so its ratio to any length is at most $`e^A`$. The pair bound implies the preceding average condition's multiplicity bound for $`c\le \varepsilon e^{-A}/(2K)`$ and large $`L`$, since $`\log(2H)\le 2\log(2\min(q(C),q(C')))`$. If the original occupied fraction were at least $`2/3+\gamma`$, one interval would have retained fraction at least $`2/3+4\varepsilon`$, which is impossible.

**Sharpness of the local fraction for paths.** Take an odd integer $`t`$ tending to infinity and $`t+1`$ disjoint cycles each of length $`3t`$. On each mark every third site. Bijections from the $`t`$ marks of each cycle to the other cycles give one link of length three between each pair, using private internal vertices. Every simple cycle has length divisible by three, because every arc between marked sites does. Yet after deleting links to any set of mass at most $`KH\log(2H)`$ with $`H=3t`$, the occupied fraction on each cycle is at least $`1/3-O_K(\log(t)/t)`$. This shows why the threshold cannot be decreased to a smaller fixed fraction. Degree-two vertices occur in this example.

Minimum degree three by itself has not supplied the family of cycles and link distribution in the theorem. Small cycles, many links between highly unequal sizes, and concentration of links on a few pairs remain possible. In particular the [short-cycle packing result of Nostos](https://zenodo.org/records/24635956) alone gives none of the necessary lower bounds on lengths or on the number of usable exits per cycle.

## Source and overlap notes, 2026-12-12 UTC

Bounded search, 19:23–20:12. This is a research checkpoint on a sufficient condition. No priority inference follows from failure to find an identical argument.

* The original question is item 3, printed p. 174 in the [1995 source](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0). See also [Erdős, 1997](https://doi.org/10.1016/S0012-365X(96)00173-2), [the problem and bibliography](https://www.erdosproblems.com/64), and [Ducoffe and Dumitru v1](https://arxiv.org/abs/2609.28594v1), especially Lemma 2.1 and Theorems 2.3 and 2.5. Global minimality and minimality among cubic graphs are distinct. No step here assumes reduction to a cubic graph. I checked the references and [Semantic Scholar citations for the 1997 paper](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/S0012-365X%2896%2900173-2/citations?fields=title,externalIds,publicationDate,abstract&limit=1000) and [for the preprint](https://api.semanticscholar.org/graph/v1/paper/arXiv:2609.28594/citations?fields=title,externalIds,publicationDate,abstract&limit=1000). Forward searches in OpenAlex for W2123293563 and W7214319329 hit HTTP 429.
* Checked this project on [main](https://github.com/1337isnot1337/solved-conjectures/tree/4480a4d4a64d9e7940429b6200fd5cc80c02d958/results/erdos-gyarfas-abelian-covers), [research](https://github.com/1337isnot1337/solved-conjectures/tree/97afd33af80f13984abd3732eac23aa792a60528/research/erdos-gyarfas-conjecture), the [tracking discussion](https://github.com/1337isnot1337/solved-conjectures/issues/296), and the shared open and closed issue and PR inventories. The abelian covers, mixed seams, equal-half cuts and [exterior matching work](https://github.com/1337isnot1337/solved-conjectures/pull/1800) do not supply the present exit criterion.
* GitHub searches included [readmes and forks](https://github.com/search?q=%22Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%22+in%3Areadme+fork%3Atrue&type=repositories), code, issues, PRs, commits, branches, discussions, individual accounts and project histories. Terms included Erdos 64, Erdős-Gyárfás, power-of-two cycles, odd ears, detour, Fourier, ring, adjusters, girth and cycle lengths. In addition to the precedents above, compare [Prixkuri, structural results](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/structural-results.en.md), [the same project's results](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md), [derekszen's ear test](https://github.com/derekszen/erdos-64/blob/main/research/proof-attempts/2026-09-29-compatible-ears.md) and [rosharma719's index](https://github.com/rosharma719/erdos64/pull/6). Packing many bounded switches does not by itself place enough of them on one simple cycle. [Lyngsie and Merker](https://arxiv.org/abs/1904.05076v2) use necklaces for residues under connectivity and size hypotheses. [Chu, Kashima, Maezawa and Park](https://arxiv.org/abs/2611.22346) study even residues. Divisibility alone leaves the size of the odd part uncontrolled.
* Queried [DataCite](https://api.datacite.org/dois?query=%22Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%22&page%5Bsize%5D=100), [Zenodo](https://zenodo.org/api/records?q=%22power-of-two%20cycles%22&size=25), [OpenAIRE](https://api.openaire.eu/search/publications?keywords=Erd%C5%91s%20Gy%C3%A1rf%C3%A1s&format=json&size=50), Crossref and arXiv, including alternate spellings, disjoint cycles, first return, ear decomposition, chain, minimum degree, arithmetic progressions and divisibility by four. Used version records, PDF texts and available supplementary files. The [Wu and Peng record](https://doi.org/10.5281/zenodo.25121782) of 12 December treats longest ears and small circumferences. [Schubr's second edition](https://doi.org/10.5281/zenodo.24794725) treats two-layer permutations. The present criterion does not settle two densely linked cycles.
* Queried [Hexagon Math](https://hexagonmath.org/api/v1/works?q=cycle%20lengths&per_page=100) by author and by object, including dyadic cycle, adjusters, ear decomposition, sparse graphs and minimum degree three. Checked the [machine-generated MathLab v1 record](https://hexagonmath.org/api/v1/works/2612.01080) and PDF, dated 10 December, against [Zenodo v2](https://doi.org/10.5281/zenodo.25118064), dated 12 December, sponsored by Chengyi Fang, concept record [25058928](https://doi.org/10.5281/zenodo.25058928). V2 adds cubic bipartite enumeration. Its two-terminal ring analysis also concerns different hypotheses.
* Checked the [venue list](../../docs/prior-art-venues.md), using shared search results as well as direct queries. This included Mathlib, formal-conjectures, the Omega tracker, Principia's statement and solution trees, Lee Marshall's releases and results, personal repositories, [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/134885), archived projects and the problem forum. Coverage of indexing delays, unindexed repositories, social posts, unavailable files and subsequent edits is incomplete. GitHub rate limits affected some searches.
* The [Guillem Duran Ballester deposit](https://doi.org/10.5281/zenodo.22019344) is headed as a proof. The [author's later text](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/to_formalize/erdos_64_proof.tex) states that exclusion of remaining outcomes is open. I did not find a formal retraction of the deposited version. In [Forrest Anderson's package C](https://doi.org/10.5281/zenodo.18106719), the overlap selection and passage from valuation to a pure power on a simple cycle lack justification. [Record 18008627](https://doi.org/10.5281/zenodo.18008627) had no inspectable proof in my retrieval. For other claims and their status see the [batch's claim audit](https://github.com/1337isnot1337/solved-conjectures/pull/1968).
