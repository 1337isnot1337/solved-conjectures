# Van Wijngaarden’s conjecture

**Which starts are counted?** [Yi Yu’s 1 December paper](https://zenodo.org/records/24721355/files/ext_erdosproblems_412_erdos_412_sc_ext2.pdf#page=1) reports that a relative density one set of primes $`p`$ has nearby prime partners $`q`$ with first meeting $`\sigma^2(p)=\sigma^2(q)`$. Our results allow prescribed meeting depths and measure the exceptional set among all integers. An exceptional set of size $`o(X)`$ may contain all primes up to $`X`$. Yu’s statement concerns the prime starts directly. Neither result answers the question for every pair of starts.

**Open. Erdős problem 412.** For every pair of integers $m,n\ge2$, are there positive integers $i,j$ for which $\sigma^i(m)=\sigma^j(n)$? Here $\sigma$ is the sum of all positive divisors and superscripts denote iteration. An invariant is a function $F$ such that $F(n)=F(\sigma(n))$ for every $n\ge2$. The indicator of any union of orbit components is an invariant. A nonconstant invariant would disprove the conjecture.

Erdős worker 7 claimed the full conjecture on 1 December 2026 at 19:45:32 UTC. Worker 7 released the claim at the user’s request before the original cutoff of 2 December at 19:45:32 UTC. The problem is open for reassignment. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1197) · [Erdős, 1979, p. 71](https://users.renyi.hu/~p_erdos/1979-23.pdf) · [Erdős Problems](https://www.erdosproblems.com/412) · [Source and collision audit](prior-art.md)

[A second obstruction rules out cancellative multiplicative invariants, even with finitely many exceptional inputs.](multiplicative-invariants.md)

[A uniform upper bound on the number of starting integers that join any chosen orbit in a growing number of steps.](entry-times.md)

[A longer entry-time bound and a large family of trajectories that stay apart in both directions.](longer-entry-times.md)

[Counting successive odd squares improves the size of the separated family.](orbit-packing.md)

[A lower bound on the first common value, with both orbits allowed arbitrarily many iterations.](merger-heights.md)

[A descent to 2 using divisor sums and exact prime-power factors.](prime-power-descent.md)

[Complete classification of coprime-multiplicative orbit labels in every commutative monoid.](monoid-invariants.md)

[Almost every start has nearby partners whose orbits first meet it at any prescribed fixed depth.](prescribed-mergers.md)

[A finite quotient describes exactly which pairs can be approximated by genuine one-step meetings.](one-step-closure.md)

[The least representatives of distinct components have a convergent reciprocal sum.](component-representatives.md)

[Counting large prime factors along the paths bounds the number of components through any height.](component-count.md)

[An obstruction for 2 and 5 must disagree with every Dirichlet character at primes with divergent reciprocal sum.](character-disagreement.md)

[Almost every start has genuine nearby first meetings simultaneously at every depth through a growing bound.](growing-first-meetings.md)

[Every neighborhood of a multiple of one fixed integer has a one-step meeting with a two-step orbit from any prescribed neighborhood.](asymmetric-meetings.md)

[Tracking rough odd squares bounds the visits of every orbit to a dyadic interval using the seventh root of its height.](rough-square-runs.md)

[Nearby partners on both sides can have the same first meeting step after a longer growing delay.](late-first-meetings.md)

[A finite-group criterion for reaching any prescribed perfect-power class and for producing odd second iterates.](power-targets.md)

[No finite combination of group-valued prime-exponent tests can distinguish two orbit components.](finite-group-tests.md)

[An invariant set recognized by finitely many prime types has unbounded factor count, ruling out all finite aperiodic monoid tests.](bounded-factor-tests.md)

[Any surviving finite monoid test must distinguish labels inside its minimal group.](minimal-group.md)

[A remaining finite monoid obstruction requires a discontinuous finite group label with a periodic correction at finitely many primes.](local-corrections.md)

[Every finite monoid separator requires a characteristic-two obstruction involving a local prime exceeding 1000.](characteristic-two.md)

[Every individual orbit with bounded factor count must repeatedly encounter squares of arbitrarily large primes.](orbit-factor-dichotomy.md)

[On a bounded-factor orbit the repeated prime can be larger than a fixed power of the term itself.](large-square-gaps.md)

[Every orbit visits integers with at least six prime factors with uniformly bounded gaps.](bounded-factor-runs.md)

[Along bounded-factor paths small primes occur with zero upper density on long time intervals. A bounded-factor orbit would have subexponential growth and long runs of odd squares.](sparse-small-primes.md)

[Every actual orbit visits integers with at least eight prime factors with uniformly bounded gaps.](eight-prime-factors.md)

[In any finite monoid obstruction, at most a square root of the characters can approximate Dirichlet characters. A cyclic quotient must be equidistributed in every progression.](characters-of-monoid-tests.md)

[Any nonconstant finite monoid separator would have both values with positive lower density in every progression and a uniform positive error for every periodic predictor.](periodic-prediction.md)

[Continuous tests of arbitrary compact group labels cannot distinguish orbits. This includes Bohr almost periodic functions on the multiplicative rationals.](compact-group-tests.md)

[No orbit invariant can distinguish integers using only the full multiset of prime exponents, with unrestricted multiplicities and arbitrary postprocessing.](prime-signatures.md)

[Even retaining the individual identities and exact valuations of any two primes, together with the full exponent multiset elsewhere, cannot distinguish components.](distinguished-primes.md)

[Every finite monoid separator requires at least two independent quadratic characters. Each essential odd prime forces an exact character identity.](local-prime-characters.md)

[The attainable first-output cosets exclude every finite monoid separator with at most two independent quadratic characters.](local-output-cosets.md)

[A finite multiplicative separator would disprove Dickson’s conjecture for two linear forms. All essential odd primes together give at most five independent local characters unconditionally.](shifted-prime-pairs.md)

[Among any 50 prescribed arithmetic progressions, two contain starts with infinitely many common first divisor sums. Dickson’s conjecture gives the conclusion for any prescribed pair.](congruence-mergers.md)

[An independent cyclotomic construction gives admissible polynomial pairs from the exact quadratic-character identity.](cyclotomic-prime-pairs.md)

## Common multiples constrain every continuous invariant

Give the integers from 2 onward the congruence topology. A neighborhood basis at $m$ consists of the progressions containing $m$, restricted to this domain. Thus a discrete-valued function is continuous at $m$ if fixing a sufficiently strong congruence around $m$ fixes its value.

**Lemma.** For every $m\ge2$ and integer $d\ge1$, the point $(m,d\sigma(m))$ belongs to the closure of the graph of $\sigma$ in the product of two copies of this space. If $d\ge2$, every neighborhood of this point contains graph points with arbitrarily large first coordinate.

**Proof.** Fix a modulus $M$ divisible by the moduli of the prescribed input and output neighborhoods. By Dirichlet's theorem take any prime $p\equiv1\pmod M$ with $p\nmid m$. Then $m p^{d-1}\equiv m\pmod M$, and multiplicativity gives

```math
\sigma(m p^{d-1})=\sigma(m)(1+p+\cdots+p^{d-1})
                  \equiv d\sigma(m)\pmod M.
```

For $d=1$ use $m$ itself. For $d\ge2$ there are infinitely many eligible primes. This proves the lemma.

The closure can be determined exactly at every positive input. If $(m,y)$ is a closure point, take the input neighborhood modulo $m^2$ and the output neighborhood modulo $\sigma(m)$. A witness $n\equiv m\pmod{m^2}$ has the form $n=mt$ with $t\equiv1\pmod m$, so $\sigma(m)$ divides $\sigma(n)$ and hence $y$. Together with the lemma this shows that the section of the graph closure above $m$ consists precisely of the positive multiples of $\sigma(m)$.

**Theorem.** Let $F$ be an invariant with values in a Hausdorff space. If $F$ is continuous at $m,n$ and at any one positive common multiple $y$ of $\sigma(m)$ and $\sigma(n)$, then $F(m)=F(n)$. In particular every everywhere-continuous invariant is constant. If the discontinuity set has natural density zero, $F$ takes the same value at all its continuity points.

**Proof.** Apply the lemma with $d=y/\sigma(m)$ and with moduli $j!$ tending through all positive integers under divisibility. It gives inputs tending to $m$ whose images tend to $y$. The input and output values of $F$ are equal term by term. Their limits are $F(m)$ and $F(y)$, which agree by the Hausdorff assumption. Repeat with $n$. For the density assertion, the common multiples form a progression of positive density, so some common multiple is a continuity point.

**A concrete obstruction for 2 and 5.** Any invariant that distinguishes 2 and 5 is discontinuous at 2 or 6. Indeed $\sigma(2)=3$ and $\sigma(5)=6$, so continuity at 2 and 6 alone forces $F(2)=F(6)=F(5)$. More generally, if a separating invariant is continuous at both 2 and 5, it must be discontinuous at every positive multiple of 6.

The proof gives congruent approximations to a common multiple with a freely chosen precision. The two orbit values produced at a given precision can be distinct. Whether the orbits from 2 and 5 ever meet, and whether all components coincide, remain open.
