# Describing sparse projective pairs at bounded deficit

**Research candidate for [#1531](https://github.com/1337isnot1337/solved-conjectures/issues/1531).** This sharpens the [sparse-pair input](sparse-pairs.md) to the Ramsey argument. The statement concerns the geometry of two hidden sets. The rest of the Ramsey argument also incurs losses.

## 1. Statement

Let $2\le j\le d$ where $d$ is fixed. Write $q$ for a prime, $\sigma=\log q$. In opposite projective point systems of $\mathrm{PG}(j,q)$ use the incidence relation $a\perp b$. A decoder knows $U,V$ and the parameters. An encoder also knows nonempty $S\subseteq U,T\subseteq V$. Put $s=|S|,t=|T|$, $x=\log(|U|/s),y=\log(|V|/t)$. All logarithms in estimates are natural.

**Claim.** There are constants $c>0,C<\infty$ depending only on $d$. For all sufficiently large $q$, all $b\ge0,\ h\ge1$, and all these inputs satisfying

```math
 st\ge q^{j+1}e^{-b},\qquad
 e(S,T)\le cst/q,
 \tag{1}
```

a message of at most $Cq(b+1)(x+y+h)$ bits gives caps $U'\subseteq U,V'\subseteq V$ with

```math
 |U'|\le Cq^{j+1}/t,\quad |V'|\le Cq^{j+1}/s,\quad
 |S\cap U'|\ge .99s,\quad |T\cap V'|\ge .99t .
 \tag{2}
```

The scheme can use public random tables independent of the input with failure probability at most $Ce^{-cq}$. For any specified point $a$, let $r=q|T\cap a^\perp|/t$. The probability that a produced test for the first cap rejects $a$, measured before intersecting with $U$, is at most $Cr$, and at most $e^{-h}$ when $r\le c$. The same holds in the other orientation. This bounds a joint event, without conditioning on the later success of the scheme.

For instance at bounded $b$ and $h=1$ the cost is $O(q(x+y+1))$. We use a succession of estimates of the two sides. Each estimate supplies a mask of hyperplanes to use in the next estimate. We can retain a fixed fraction of the hidden support at every step because we rebuild from the original domains. The row lengths decrease in a summable series.

### Sources and organization

We use the variance identity, the validation and projection method, the removal of a center's own cell, the rich-line theorem and the empty exceptional set from Sections 2–4 of [OpenAI, Sharp Logarithmic Exponents for Fixed Off-Diagonal Ramsey Numbers](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf) (OAI). We change the estimator and the treatment of dependence in the pencils. A pilot row followed by alternating masks allows the moment order to be fixed, even for a bounded deficit. We give the details of the new estimates in [the pencil calculation](pencil.md) and [the iteration](pilot.md).

## 2. Reduction of parameters and validation

It suffices to prove (2) with the indicated probability estimates along arbitrary sequences with

```math
 \tau=\frac{q e(S,T)}{st}=o(1),\qquad
 P\longrightarrow\infty,\qquad b+1=o(P),\qquad P=o(\sigma),
 \tag{3}
```

at cost $O_d(qP(x+y+h))$ with absolute constants for fixed $d$. We include the short argument for uniform constants below.

For clarity put $Q_i=\sum_{r=0}^i q^r$ and $D=q^{j-1}$. For weights $w_H$ on the hyperplanes let $Z=\sum w_H$. Their sums through points $z$ have mean $p_j Z$, $p_j=Q_{j-1}/Q_j=(1-1/Q_j)/q$, and total squared deviation at most $D\sum w_H^2$. This follows by counting the hyperplanes through one and through two distinct points. Applying this to one side of the pair and summing on the other gives $st\le C_d q^{j+1}$ for $\tau=o(1)$.

First find a description of a set $W$ in one domain, say $U$, of size at most $se^{O_d(P)}$ with $|X|=|S\cap W|\ge c_d s$, at cost $O_d(qP(x+y+P))$. If $x+y<P$, take $W=U$ directly. So in obtaining the final bound the cost of this preliminary step is $O_d(qP(x+y+h))$.

Use the [two fresh validations](sparse-pairs.md#two-sided-caps-and-pointwise-errors) with lengths rounded up from $C_1 q(y+h)$ and $C_1 q(x+h)$ respectively. We recall the estimates to fix the uniformity. The first ideal row consists of uniform independent draws from $X$. Keep points of $V$ with fewer hits than one fifth of the row length divided by $q$. Variance leaves at most $O(q^{j+1}/|X|)$ points with ideal hit probability below $1/(2q)$. A binomial tail leaves expected size at most $|V|e^{-c_1 C_1(y+h)}$ among the others. By the product upper bound and Markov, the size requirement holds with probability at least $.95$ for suitable constants. The expected hidden fraction lost is $O_d(\tau)$, so both requirements for this side hold together with probability at least $.9$.

Propose rows in $W$ by public randomness until the first wholly in $X$ satisfying these requirements. For length $m_1$ the trial success probability is at least $.9e^{-O_d(m_1 P)}$. Its law on being produced is the ideal law conditioned on success. Markov on the hits of any given point gives the stated linear estimate, and if its normalized incidence into the original support is sufficiently small, the ideal hit probability is below $1/(20q)$. The binomial tail, even multiplied by two, is at most $e^{-h}$. Repeat from the second cap, using its intersection with $T$, a fraction at least $.99$ of $T$ at log density cost at most $b+O_d(1)$. The same bounds hold conditional on each history at which the second validation starts. Taking tables with log lengths large constant multiples of the row lengths times $P$ suffices. These arguments also work from the two original domains with total cost $O_d(q[(x+1)(y+h)+(y+1)(x+h)])$ using a fresh row from each.

To see the reduction, if the claim fails take parameters and domains for which no scheme works uniformly for the eligible sets with $c=1/m,C=m$ and $q\ge m$ as $m\to\infty$. The direct two-domain validation and $x,y=O_d(\sigma)$ rule out any subsequence with $(b+1)/\sigma$ bounded below. Otherwise use (3) with

```math
 P=(b+1)\min\left\{\sqrt m,\sqrt{\sigma/(b+1)}\right\}.
```

The constants in cost, sizes and probability bounds under (3) then contradict the choice of instances. The scheme is common to all hidden sets at the prescribed parameters. Sizes and decisions requiring $O_d(\sigma)$ bits can be sent as part of the description.

## 3. Reduction to near balance

Orient with $s\le t$. Fix $\epsilon=10^{-7}$. For $j\ge4$, and for $j=3$ with $s<q^{2-\epsilon}$, apply [OAI Proposition 3.4](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/02-geometry.tex#L207-L319) with a bounded number of projections. Here and below the induction returns both validated caps, so reorientation in a quotient is allowed.

In detail, let $A$ be the intersection of $U$ with earlier lifts. Project from a center $z$ and cut the dual system to $z^\perp$. For a uniform center the expected count of colliding pairs from any set of size $a$ is $O(a^2/q^{j-1})$. We have $s/q^{j-1}\le q^{-\epsilon}$ for large $q$ and $t/q\to\infty$. By Markov and variance choose $z$ transmitting $O(\sigma)$ bits with all the following properties.

* The projection has $(1-o(1))s$ points. The dual cut has $(1+o(1))t/q$ points of $T$ and $O(|V|/q)$ of $V$.
* Its incidence count is at most $C\tau st/q^2$, since incidences survive the cut with probability $p_j$ before collapsing images. The number of colliding pairs from $A$ is $O(|A|^2/q^{j-1})$.

The deficit and domain gaps increase by $O(1)$ and the normalized incidence by at most a constant factor. Use the validated first cap of the quotient of size at most $m_0=Cq^{j+1}/t\le Cse^b$, with the required capture error taken smaller than the reciprocal of ten times the number of calls. This adjustment only changes constants in validation. The first lift has size at most $qm_0$. Every lift loses at most the prescribed error fraction of $S$ plus $o(s)$ points. By Cauchy–Schwarz on the fiber sizes, intersecting $A$ with the lift leaves size at most

```math
 m_0+C|A|\sqrt{m_0/q^{j-1}}\le m_0+|A|q^{-\epsilon/3}.
```

Taking $\lceil 6/\epsilon\rceil$ calls suffices. Each uses the original hidden sets and fresh tables after selecting the center. This gives the preliminary description in Section 2.

In the remaining three-dimensional case either side $A$ of size $n$ having at least $.02n$ points in a plane $\Pi$ gives a reduction as well. Keep the half or more of the other side of size $m$ with incidence fraction $O(\tau/q)$ into $A\cap\Pi$. These restrict to lines of $\Pi$ with at most $q$ lifts apiece. By variance there are at most $Cq^3/n$ distinct such lines. Discard those with fewer than $c_2q e^{-b}$ retained lifts. For small $c_2$ this loses at most $m/4$ lifts. The surviving distinct lines number at least $m/(4q)$ and their domain of restrictions with at least the specified number of lifts in the original opposite domain has size at most $e^b/(c_2q)$ times that domain size. The planar pair thus has deficit $b+O(1)$, total gaps at most $x+y+b+O(1)$, and normalized incidence $O(\tau)$. Send the plane and integer threshold. The validated planar cap on $A\cap\Pi$ has size $O(q^4/m)$ and covers a fixed fraction of $A$, sufficient.

In dimension two when $s\le100qP$ send $S$ by its index at cost $O(\sigma+s(x+1))$. The case $100qP<s<q^{3/2-\epsilon}$ is covered by [a single final row](pilot.md#5-the-unbalanced-plane). In what remains $j=2,3$ and each size lies between $q^{(j+1)/2-2\epsilon}$ and $q^{(j+1)/2+2\epsilon}$ for large $q$, by the product upper bound. The [alternating construction](pilot.md) gives the preliminary description there. This completes the induction, subject to the two calculations linked above.
