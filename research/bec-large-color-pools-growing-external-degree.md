# BEC packing with large red color pools and growing blue external degree

**Status.** Proved restricted exact-threshold result, author-audited in this Dot. No independent review or Lean verification. Not a resolution of the Bollobás–Eldridge–Catlin conjecture; no priority claim. See [issue #156](https://github.com/1337isnot1337/solved-conjectures/issues/156).

## Statement

Fix a real constant $C>1$. For sufficiently large integers $s$, let $s+2\le L\le Cs$ and let $R,B$ have order $Ls$. Suppose $\Delta(R)\le s$ and $R$ has a proper coloring in which every nonempty color class has at least $32s^2/\log s$ vertices. Suppose $B$ admits a partition into $L$ clusters of size $s$ where each vertex has at most $s^{2/3}/32$ neighbors outside its cluster. Then $R$ and $B$ pack. No divisibility of the red color sizes, and no restriction on blue interiors, interface shapes, or quotient degree, is needed.

If instead every nonempty red color class has at least $\gamma s^2$ vertices for a fixed $\gamma>0$, the permitted external degree increases to $s\log\log s/(200\log s)$. All logarithms are natural; degree bounds may be rounded down. When $L=s+2$ and both actual maxima are $s$, this is exactly $(\Delta(R)+1)(\Delta(B)+1)=Ls+1$.

## Proof

Write $N_R(u)$ for the red neighborhood of $u$, and $d$ for the maximum blue external degree. Put $m=\min_i |C_i|$, where $C_0,\ldots,C_{k-1}$ are the nonempty red color classes. The main step is to refine these pools, allowing mixed groups, into $L$ independent $s$-sets such that every red vertex has at most $t$ neighbors in each group. Take $t=2\lceil s^{1/3}\rceil$ in the first regime and $t=2\lceil6\log s/\log\log s\rceil$ in the second.

We will use one tail bound repeatedly. For a uniform subset $H$ of size $h\le s$ of a pool of size $M$, and an integer $q\ge1$, a union bound over the $q$-subsets of $N_R(u)$ gives
\[
\Pr[|N_R(u)\cap H|\ge q]\le \binom{s}{q}(s/M)^q\le (es^2/(qM))^q.
\]
If $h<q$ the event is empty. The first inequality uses the sampling-without-replacement inclusion probability $(h)_q/(M)_q\le(h/M)^q$.

Use color $C_0$ as a reserve. For each $i\ne0$, write $|C_i|\equiv r_i\bmod s$, with $0\le r_i<s$. If $r_i>0$, take a uniform $r_i$-subset $X$ of $C_i$. Write $A$ for the unused portion of $C_0$. At every step
\[
|A|\ge |C_0|-ks\ge m/2,
\]
since $k\le Ls/m$ and $ks=O(s\log s)=o(m)$ in both regimes. For each $a\in A$ at most $s$ vertices of $C_i$ are its red neighbors. The chance that $X$ avoids them is at least $(1-s/(m-s))^s\ge \exp(-4s^2/m)$ for all sufficiently large $s$: each successive draw conditioned on earlier avoidance removes at most one available nonneighbor and leaves a pool of size at least $m-s$; then use $\log(1-x)\ge-2x$ for $0\le x\le1/2$. The expected size of the safe set $A_X=A\setminus N_R(X)$ is at least $\mu=(m/2)\exp(-4s^2/m)$, where $N_R(X)$ is the union of the red neighborhoods of $X$.

Put $q=t/2$. Call $X$ bad if it has at least $q$ neighbors of some red vertex. The tail bound and $Ls\le Cs^2$ give $\Pr[X\text{ bad}]\le Cs^2(es^2/(qm))^q$. This tends to zero in both regimes: in the first, the base is $O((\log s)/s^{1/3})$; in the second its logarithm is at most $-(1-o(1))\log\log s$ and $q\ge6\log s/\log\log s$, giving $s^{-4+o(1)}$ after multiplying by $Cs^2$. For the latter regime only $o(1)$ is needed. In particular $\Pr[X\text{ bad}]\cdot |A|=o(\mu)$: the first regime has $\mu\ge16s^{15/8}/\log s$, and the second has $\mu\ge(\gamma/2)e^{-4/\gamma}s^2$. Consequently there is a nonbad $X$ with $|A_X|\ge\mu/2$, by bounding the contribution of all bad choices to the expectation by $|A|\Pr[X\text{ bad}]$.

Choose an $(s-r_i)$-subset $Y$ of this particular safe set. There is such a $Y$ also nonbad: in the first regime $|A_X|\ge s^{7/4}$ for all sufficiently large $s$, so the tail-bound base for $Y$ is $O(s^{-1/12})$; in the second $|A_X|=\Omega_\gamma(s^2)$ and the same estimate as for $X$ applies. The union bound over $Ls$ vertices is less than one. Now $X\cup Y$ is independent, has size $s$ and meets every red neighborhood in at most $2(q-1)\le t$ vertices. Set this group aside and remove $Y$ from the reserve. Skip colors with $r_i=0$.

All remaining pools have size divisible by $s$: this holds by construction off the reserve, and for the reserve follows by subtracting the other remaining pool sizes and the completed groups from $Ls$. Each remaining pool has size at least $m/2$, since a nonreserve loses fewer than $s$ vertices and the reserve loses at most $ks$. Split each into uniform blocks of size $s$ by a random ordering. Every labeled block has separately the uniform-subset distribution, so the same tail bound with $M\ge m/2$ shows that the probability any block has at least $q$ neighbors of some red vertex is at most $C^2s^3(es^2/(q(m/2)))^q=o(1)$. This uses only marginal distributions, not independence of blocks. Hence an independent partition with the claimed uniform neighborhood cap exists.

Assign its $L$ groups arbitrarily to the $L$ blue clusters and choose independent uniform bijections within them. Only cross-cluster red edges can conflict. Specify a canonical bad event by a red edge $uv$ and a blue edge $ab$ on the corresponding pair of clusters with matches $u\mapsto a,v\mapsto b$. Every event has probability $s^{-2}$. Join events if they share a red vertex or a blue slot. This is a lopsided dependency graph: from permutations conditioned on the two assignments of an event, independently swap each assigned image with a uniform slot in its own cluster. The output is the unconditional product distribution (each target permutation has exactly one possible slot choice and original permutation in each affected cluster). Every newly realized mapping uses one of the event's red vertices or blue slots. Therefore avoiding any set of nonneighbor events before release implies avoiding them after release. Bayes' rule gives the required upper bound on the event probability conditioned on their avoidance, whenever defined. This is the canonical-injection argument of [Lu and Székely](https://doi.org/10.37236/981).

For a fixed red vertex $u$ in group $I$, the number of bad events using $u$ is at most $\sum_{J\ne I} t\,e_B(I,J)\le tds$, where $e_B(I,J)$ is the number of blue edges across the associated clusters. For a fixed blue slot $a$, each of its at most $d$ external incident edges can be paired with at most $st$ red edges, so there are at most $dst$ events using $a$. A bad event thus has at most $4dst-1$ neighbors (subtracting itself), if any events exist. The symmetric lopsided local lemma applies when $4edt/s<1$. In the first regime this quantity has limsup at most $8e/32$; in the second it has limsup at most $48e/200$. Both are less than one. If there are no bad events, any cluster bijections work. Avoiding all events is precisely a packing.

## Audit and attribution

- The original proper coloring need not be balanced or supplied as part of the packing. The size hypothesis guarantees a reserve after promotions, and global divisibility supplies its exact final size.
- The safe pool is chosen *after* the first random subset is fixed. Its conditional existence comes from the truncated expectation, not from an independence assumption about bad samples and safe-set sizes.
- The final slot counts use total incident blue edges at a cluster or slot, not a quotient-degree bound. Bounds on actual graph maximum degree and on external blue degree are distinct.
- The exact product with both maxima $s$ is $(s+1)^2=(s+2)s+1$, with no asymptotic slack. The theorem is not a result for all red graphs or all blue external degrees.
- Primary-source scope check, 2026-12-12: [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) give exact sufficiently-large-order packing when an actual graph maximum degree is fixed; Kim–Liu additionally gives the general asymptotic bound with fixed relative slack. Neither stated theorem implies the regime above with both maxima growing at the exact product. [Csaba](https://doi.org/10.1017/S0963548307008395) treats bipartite graphs of bounded actual degree. Kim–Liu record Kun's announced exact large-order result without an available manuscript; this bounded check does not certify priority. The permutation local lemma is standard; the work here is the restricted packing construction, in particular random remainder transfer through a common color reserve.
