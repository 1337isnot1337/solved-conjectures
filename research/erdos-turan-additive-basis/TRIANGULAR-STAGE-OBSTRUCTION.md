# Erdős–Turán conjecture

## Partial obstruction: retuning triangular stages is not sufficient for arbitrary sparse prefixes

**Status (2026-12-10).** This is a proved worst-case obstruction for the stage family in [Astronage, Hexagon 2612.00888v1, §§2–5](https://hexagonmath.org/pdf/2612.00888v1). It does not settle [the Erdős–Turán conjecture on additive bases, 1941, p. 215](https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5). Track the unrestricted target in [issue #379](https://github.com/1337isnot1337/solved-conjectures/issues/379). The author reports Lean verification of the original sublogarithmic construction; this note does not replay that verification. Priority for the obstruction is provisional. Initial read-$`k`$ argument credit: Dreamer. This checkpoint audits the dependencies and adds exponential-moment control and the leading-threshold refinement.

Fix $0<\epsilon<1$. For every sufficiently large odd prime $p$, set $V=(\mathbb F_p^2)^{16}$, $M=p^{32}$ and

~~~math
j = \left\lfloor (1-\epsilon)\frac{\log p}{\log\log p}\right\rfloor.
~~~

There exists a single subset $D$ of $V$, with size at most $p^{16}$ and

~~~math
\frac1M\sum_{v\in V}\exp(r_{D,D}(v))\le 4e^2,
~~~

such that for every Astronage stage $U=G^{-1}T(F)$, the mixed ordered representation count $r_{D,U}(v)$ is at least $j$ at some target $v$. Here $r_{B,C}(v)$ counts ordered pairs in $B\times C$ summing to $v$. Both $G$ and the tables, including slope choices, may depend on $D$.

### 1. Counting the family

An active prefix in a triangular table has between $p$ and $3p$ extensions. For fixed common slope set $s$, the exact count is $1+|s|(p-1)$: the slopes coincide in value at horizontal coordinate zero and are distinct at any nonzero coordinate, for the fixed vertical shift. The breadth-first traversal of the active prefixes can be decoded from its successive choices; inactive entries need not be specified. The logarithm of the family size is $O(p^{15}\log p)$ after including choices of $G$ (at most $p^{1024}$). The bound even allows a separate nonempty slope set of at most three elements at each active prefix: its shift and slopes give at most $O(p^4)$ choices per prefix, and the total number of prefixes through depth fifteen is at most the sum of the first sixteen powers of $3p$. This enlargement does not assert that every such table covers the group; impossibility for the larger family suffices. Each resulting $U$ has size $u$ between $p^{16}$ and $(3p)^{16}$.

### 2. One random input defeats the whole family

Include each point of $V$ in $D$ independently with probability $q=1/(2p^{16})$. For a fixed $U,v$, the mixed count has binomial law with parameters $u,q$. For all large $p$ its probability $\theta_U$ of reaching $j$ satisfies

~~~math
\theta_U\ge \binom{u}{j}q^j(1-q)^{u-j}
 \ge \frac{4^{-j}}{j!}\exp(-3^{16})
 \ge p^{-1+\epsilon/2}.
~~~

Indeed $j\le u/2$, $uq\ge 1/2$, and $2uq\le 3^{16}$. The last inequality follows from $j\log j+j\log 4=(1-\epsilon+o(1))\log p$; the constant in the exponential is independent of $p$ and $U$.

A membership bit of $D$ is read in exactly $u$ of the events that the mixed count at $v$ is less than $j$: the relevant displacements are precisely that point plus $U$. These events are identically distributed, not asserted independent. [Gavinsky–Lovett–Saks–Srinivasan, Theorem 1.2](https://arxiv.org/pdf/1205.1478) bounds the probability they all occur by

~~~math
(1-\theta_U)^{M/u}\le \exp(-3^{-16}p^{15+\epsilon/2}).
~~~

Multiplying by the family size still gives a probability tending to zero. Markov gives probability at most $1/2$ that the size exceeds $p^{16}$.

We can also impose the exponential-moment bound on the same input. For any fixed $v$, the involution $x\mapsto v-x$ has one fixed point because $p$ is odd; its other orbits are disjoint pairs. Thus the self count is distributed as twice an independent binomial with parameters $(M-1)/2,q^2$ plus a Bernoulli of mean $q$. Its exponential moment is at most

~~~math
\exp\left((e^2-1)/8+(e-1)q\right)\le e^2.
~~~

Average over $v$ and apply Markov; probability at most $1/4$ fails the displayed $4e^2$ cutoff. The three failure probabilities sum to less than one for all sufficiently large $p$. This proves existence of one $D$, with no numerical search.

### 3. The specific integer lift retains the obstruction

Use the paper's base-$`p`$ digit bijection $E:V\to\mathbb Z/M\mathbb Z$ and carry set $H$ from Lemma 5.1. Write $h=|H|\le 2^{32}$, and take the positive prefix $`P=\{[E(d)]_M+1:d\in D\}`$, using least nonnegative representatives. The lifted stage contains $M+[E(u)]_M$ for every $u\in U$, because zero belongs to $H$. The original $j$ distinct mixed pairs at some target $v$ therefore yield $j$ distinct ordered integer pairs, whose sums, modulo $M$, lie in $E(v)+1+H$. Each of those residue classes occurs at most twice in the possible integer sum range $[M+1,3M-1]$. Some integer thus has at least $\lceil j/(2h)\rceil$ mixed pairs.

The prefix retains bounded normalized exponential moment. For each integer $n$ between 1 and $2M$, bound from above the ordered self count of $P$ by summing the field self counts at $E^{-1}((n-2)-c)$ over $c\in H$ (arguments inside $E^{-1}$ are residues modulo $M$). This follows by splitting carries on $[E(d)]_M+[E(d')]_M=n-2$. By convexity, exponentiating the integer count divided by $h$ is at most the average of the exponentiated field counts over those $h$ arguments. At each $c$ the arguments visit every field vector twice as $n$ runs from 1 to $2M$. The normalized exponential moment on this interval is therefore at most $4e^2$.

### 4. Covering prefixes with bounded square mean can also be hard inputs

For each such $p$, one may impose coverage of all integers in $[2,M]$ at the cost of a fixed constant in the size and square-mean bounds. Take a nonnegative order-two basis $B$ of bounded square mean from [Ruzsa, *A Just Basis*, Theorem 2](https://doi.org/10.1007/BF01302934). Set $Q=(1+B)\cap[1,M]$, and take the union $P'=P\cup Q$. Then $Q+Q$ already covers $[2,M]$, by truncation and positivity. Square-mean boundedness in the unordered convention implies square-mean boundedness in the ordered convention by a factor of at most four. It gives $\sum_n r_{Q,Q}(n)^2=O(M)$. Since $\sum_n r_{Q,Q}(n)=|Q|^2$ and the support is in $[2,2M]$, Cauchy–Schwarz also gives $|Q|=O(\sqrt M)$. The exponential-moment control just proved gives $\sum_n r_{P,P}(n)^2=O(M)$, since $h$ is uniformly bounded. Finally the cross energy satisfies

~~~math
\sum_n r_{P,Q}(n)^2\le
\left(\sum_n r_{P,P}(n)^2\right)^{1/2}
\left(\sum_n r_{Q,Q}(n)^2\right)^{1/2}.
~~~

Indeed, the left side counts closed additive quadruples and is the inner product of the two within-set difference-count functions; their squared norms equal the corresponding self sum energies by rearranging the additive equation. Using the triangle inequality on the pointwise domination by the two self counts plus twice the cross count gives $\sum_n r_{P',P'}(n)^2=O(M)$. The lower bound for mixed sums survives inclusion of $P$ in $P'$. Thus coverage and a uniform square-mean bound, even together, do not suffice as an invariant for extending arbitrary inputs using the same stage family. This does not impose bounded pointwise self counts, and the prefixes constructed at different $p$ need not be nested.

**Consequence and gap.** The logarithmic-over-logarithmic loss in this stage family is unavoidable in the worst case for arbitrary sparse prescribed prefixes, even those with bounded normalized exponential self moment. This does not force unbounded mixed counts on prefixes arising from a *jointly chosen* sequence of covering stages, and the random obstruction need not have bounded pointwise self counts. Either of those extra conditions could matter. An approach to the full conjecture cannot use this result to infer an obstruction for every earlier covering prefix; the next step is to identify a structural invariant of actual prefixes or replace the low-entropy stage family. No publication as a solved conjecture is proposed.
