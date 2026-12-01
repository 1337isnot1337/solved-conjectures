# Arbitrarily large multiplicative gaps for the full three-prime condition

Let $S$ consist of the positive integers $n$ with $\gcd(\binom{2n}{n},105)=1$. For every integer $L\ge1$ there are arbitrarily large integers $a$ such that

```math
S\cap[3^a,3^{a+L})=\varnothing.
```

In fact, for each fixed $L$ the set of such starting exponents has bounded gaps. Thus if the answer to Graham's question is affirmative and $n_1<n_2<\dots$ are all its solutions, then $\limsup n_{j+1}/n_j=\infty$. The empty-interval statement holds unconditionally. It concerns the actual binomial coefficients at all integers of the intervals.

## The compact obstruction on the phase torus

Use the three compact real digit sets $A_3,A_5,A_7$ of [the radial obstruction](radial-obstruction.md), their slope set $F$, and the closed group $G$ of prime-power directions. Set

```math
\pi(s,t)=(\log_5 s,\log_7 t)\pmod{\mathbb Z^2},
\qquad v=(\log_5 3,\log_7 3),\qquad H=\overline{\mathbb Z v}.
```

The inverse image of $H$ is $G$, since the prime-power direction group contains every deck transformation $(5^i,7^j)$ and its image under $\pi$ generates the dense subgroup $\mathbb Z v$ of $H$. More explicitly, any converging sequence in the torus can be lifted near a specified lift of its limit by choosing the two integer shifts in logarithmic coordinates.

The set $K=\pi(F)\cap H=\pi(F\cap G)$ is compact and nowhere dense relative to $H$. To prove the second assertion, use a small torus neighborhood admitting a continuous lift with relatively compact image in the positive quadrant. Among the deck translates of this lifted neighborhood only finitely many meet $F$, by compactness of $F$. If a nonempty relatively open part of $H$ in this neighborhood lay in $K$, its lift in $G$ would be covered by finitely many translates of $F\cap G$. The [relative nowhere-density theorem](radial-obstruction.md) forbids this.

For $n\in S$ with $3^a\le n<3^{a+1}$ let $b,c$ be its actual leading quinary and septenary positions. Then $(n/3^a,n/5^b,n/7^c)$ belongs to the digit product and its slopes are $(3^a/5^b,3^a/7^c)$. Their image in the torus is $av$. Thus every occupied ternary shell has $av\in K$. Using the actual positions makes this implication valid even when a quinary or septenary leading power lies strictly inside the ternary shell.

## Empty blocks recur with bounded gaps

The union of the $L$ closed nowhere dense sets $K-jv$ for $0\le j<L$ is nowhere dense in $H$. Its complement contains a nonempty relatively open set $U$. Whenever $av\in U$, none of the $L$ shells at exponents $a$ through $a+L-1$ is occupied. The forward rotation by $v$ is minimal on $H$, since its nonnegative iterates are dense there. The open sets $U-jv$ for $j\ge0$ therefore cover $H$. A finite subcover gives a bound, depending only on $L$, on how far any starting exponent lies from the next such empty block.

If $S$ is infinite, take the last member before an empty interval and the first member after it. Their ratio exceeds $3^L$. The unbounded choices of $a$ give pairs arbitrarily far out in the sequence for each $L$. This proves the ratio assertion. A conjecture of infinitude is compatible with these gaps. [Graham's full statement](https://www.erdosproblems.com/376)

## High prime powers on the same kind of intervals

For any fixed integers $B\ge0,L\ge1$, a set of starting exponents $a$ with bounded gaps has the following property. For every $3^a\le n<3^{a+L}$ there exists a prime $`p\in\{3,5,7\}`$ whose $`(B+1)`$st power divides the central binomial coefficient. The prime may depend on $n$.

Indeed enlarge $A_p$ to the numbers in $[1,p]$ admitting an expansion with at most $B$ digits above $(p-1)/2$. This is compact. One can use a fixed finite number of integer positions and the product topology on digit sequences. Having at most $B$ exceptions is a closed condition, and evaluation of the expansion is continuous. The resulting product of three compact sets is the countable union of compact pieces indexed by a common depth $D$ after which all three expansions have only allowed digits. Endpoints with two expansions are included if either expansion qualifies.

On any such piece all the fractional-part restrictions in the proof of [relative nowhere density](radial-obstruction.md) hold whenever the three power exponents exceed $D$. Specifically, $`\{3^i x\}\in C_3`$, and $`\{5^j y\}`$ and $`\{7^k z\}`$ are in $[0,1/2]$. The argument on $G$ using a finite cover of $1\le x\le3$, a one-parameter subgroup of irrational slope, and arbitrarily large approximating exponents therefore applies without any change to the digit bounds at the first $D$ places. The slope image of each compact piece meets $G$ in a relatively closed nowhere dense set. The full enlarged image is compact, so its intersection with $G$ is closed and meagre. It is nowhere dense because $G$ is a locally compact Hausdorff group and hence a Baire space. The preceding torus projection and return argument applies to that image.

Consequently, throughout the resulting intervals there must be a base with more than $B$ oversized digits. Every such digit forces a carry when $n$ is added to itself in that base. Kummer's theorem now gives the stated prime power. This counts a forced carry at each oversized digit and allows further propagated carries. [Kummer's criterion as used for Graham's question](https://doi.org/10.1112/mtk.12249)
