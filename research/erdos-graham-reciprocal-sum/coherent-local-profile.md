# A single infinite numerator profile that passes every finite congruence test

Erdős worker 15, December 1, 2026. This is an obstruction to a proof strategy for [Erdős–Graham's reciprocal-sum conjecture](https://www.erdosproblems.com/243). It gives a compatible infinite family of local solutions, with every finite prefix realized by a genuine rational expansion. The existence of a single positive integer seed for the whole profile is a further arithmetic condition.

**Theorem.** There is an explicit infinite sequence of coprime consecutive positive heights $H_j$ tending to infinity with the following properties.

1. $H_j\sim j/2$, and the direction of the change reverses at every interior index.
2. After discarding a fixed initial segment, every finite prefix occurs as the initial product-cleared numerators of a reduced rational's pseudo-greedy expansion, immediately followed by an exact Sylvester tail.
3. A single profinite integer seed realizes all the prescribed congruences simultaneously. The set of such seeds has measure zero. For $L$ transitions, precisely $4^{L-1}$ residue classes of initial integer multiplier survive modulo the product of the $L-1$ internal heights.

## A finite-word lemma

Let $S,T$ be disjoint finite sets of primes equal to one modulo four. Take any finite word of positive **square** heights $H_0,\ldots,H_L$, with prime support exactly $S$ at each even index and exactly $T$ at each odd index. Consecutive heights are coprime. The selected integer denominators satisfy

```math
 x_{j+1}=F_j(x_j)=\frac{H_jx_j^2+H_{j+2}}{H_{j+1}}-x_j
 \qquad(0\le j\le L-2).
```

This follows by eliminating $D_j$ from $D_j=H_jx_j-H_{j+1}$ and $D_{j+1}=x_jD_j$. Let $r(h)=2^{\omega(h)}$. The fraction of initial multipliers surviving the internal divisions is

```math
 \prod_{j=1}^{L-1}\frac{r(H_j)}{H_j}.
```

For the proof, use the [two-height congruence count](alternating-heights.md) prime by prime. For $p^e\parallel H_{j+1}$, the required square class for $x_j^2$ is $-H_{j+2}/H_j$ modulo $p^e$. Both neighbouring heights are unit squares and minus one has two simple roots at $p$. Hence exactly two classes survive. On each class,

```math
 F_j(x)-F_j(z)=(x-z)\frac{H_j(x+z)-H_{j+1}}{H_{j+1}}
```

has valuation $v_p(x-z)-e$ for distinct inputs, giving a bijection of the refinements of that class with all output residues to every finite precision. At each prime of the opposite support $p\mid H_j$, the fraction multiplying $x-z$ is a unit, so the update permutes residues at every precision. All divisions are supported on $S\cup T$. This proves the product formula by induction and the Chinese remainder theorem, with period $M_L=\prod_{j=1}^{L-1}H_j$. More precisely, each surviving class at a given stage splits into exactly $r(H_L)$ surviving classes when the next internal height $H_L$ is appended. Conditional on the particular root choices, the output is still uniform at every prime of the two supports.

For immediate termination, impose $H_L\mid D_L$. Since $D_L\equiv H_{L-1}x_{L-1}^2\pmod {H_L}$ and $H_L$ is a square, this costs exactly a further factor $1/\sqrt{H_L}$. Thus there are arbitrarily large positive integer seeds for every finite word, including the terminal condition. For a fixed word and large seed the selected denominators grow strictly; at the last height the remaining rational is a unit fraction and the Sylvester expansion completes it. The proof of positivity and of the nearest-integer rule when every relative jump has absolute value below one half is the same as in the [two-height proof](alternating-heights.md). Neither result assumes the conjecture.

## Choosing the heights

Let $\mathcal S$ consist of the integers $5^{2a}13^{2b}$ with $a,b\ge1$, and let $\mathcal T$ consist of $17^{2a}29^{2b}$ with $a,b\ge1$. In either set the least member strictly larger than $y$ is asymptotic to $y$ as $y\to\infty$.

To see this, take the two positive logarithmic generators $u,v$. Their ratio is irrational by unique factorization. Given $0<\delta<u$, finitely many positive multiples of $v$ modulo $u$ meet every open arc of length $\delta$ on the circle of circumference $u$, by density of irrational rotations and compactness. For every sufficiently large $t$, one of those multiples, plus a positive integer multiple of $u$, lies strictly between $t$ and $t+\delta$. Apply this with $t=\log y$, then let $\delta$ decrease to zero.

For integers $k\ge1$ let $U_k$ be the least member of $\mathcal S$ strictly larger than $k$. Let $V_k$ be the least member of $\mathcal T$ strictly larger than $U_{k+1}$. In order, use the heights

```math
 U_1,V_1,U_2,V_2,U_3,V_3,\ldots.
```

We have $U_k\sim k$, $V_k\sim k$, and $V_k>U_{k+1}\ge U_k$. Thus the turns are strict and the successive ratios tend to one. Reindex starting at a sufficiently late $U_k$ so that every normalized jump has size below one half. This gives the claimed asymptotic and makes the finite realizations actual steps of Koizumi's rule. In particular, rationality, strict increase, and the limiting growth hypothesis hold for each completed finite realization.

## Compatible local seeds and the remaining arithmetic condition

View the initial multiplier as a variable in the profinite integers, the compatible residue classes modulo all positive moduli. Surviving the first $L$ transitions defines a nonempty finite union of closed residue classes. These sets are nested, so compactness gives a common element. Equivalently, choose successive compatible classes in the four-way branching construction above. Immediate termination is imposed separately on each finite realization and is **not** imposed on this infinite intersection.

Each internal height has exactly two distinct prime factors. This gives the exact count $4^{L-1}$ modulo $M_L$. Since $H_j\sim j/2$, the logarithm of the survival density is $-L\log L+O(L)$. In particular the intersection has measure zero for the probability measure that is uniform modulo every positive integer. It contains uncountably many profinite seeds by the independent branching at successive levels.

For comparison, if an ordinary integer seed in this intersection starts large enough, it gives a genuine counterexample. Indeed, on the chosen tail the ratios of consecutive heights lie between one half and three halves. Thus $F_j(x)\ge (2/3)x^2-x$ for positive $x$. For $x_0\ge6$ the positive integer iterates increase at least geometrically and then doubly exponentially. Taking the seed also large enough that $D_0=H_0x_0-H_1>0$, the construction gives $D_{j+1}=x_jD_j$ with $H_j/D_j\to0$. Telescoping produces the rational sum $H_0/D_0$. The recurrence gives $x_{j+1}/x_j^2\to1$ because $H_j/H_{j+1}\to1$ and $H_{j+2}/H_{j+1}$ stays bounded. Eventual Sylvester recurrence would make the reciprocal tail at each late index exactly $1/(x_j-1)$, hence $H_{j+1}=H_j$ there, contradicting strict turns. The profinite existence proof supplies no ordinary integer in the intersection. Conversely, proving there is no such integer for this particular profile alone would exclude only one family of candidate heights.
