# A finite Sidon basis with one deletion of order five

This is a model for [the order-three question](README.md). It enforces pair uniqueness, the strongest version of the restriction on repeated sums. In a finite group, order means the least number of summands needed to cover **every** group element. Repetitions are allowed.

**Theorem.** For every sufficiently large prime $`p\equiv1\pmod 3`$, the additive group $`G=\mathbb F_p^2`$ has a Sidon set $`A`$ of size $`(p+1)/2`$ with the following properties.

* The order of $`A`$ is three.
* Deleting zero raises the order to five. The four-term sumset misses exactly zero.
* Deleting **any** nonzero member raises the order to four. The three-term sumset then misses exactly three points.

The distinction in the last two bullets matters. Only one deletion has the required order-five effect. A single finite model also does not give the infinitely many omissions over the integers required in [issue 1713](https://github.com/1337isnot1337/solved-conjectures/issues/1713).

## An oriented hyperbola

Write $`P(t)=(t,t^{-1})`$ and $`C=\{P(t):t\in\mathbb F_p^\times\}`$. Any nonzero sum of two points on $`C`$ has a unique unordered representation. Indeed, for $`P(t)+P(u)=(s,r)\ne0`$, both coordinates are nonzero and $`t+u=s`$, $`tu=s/r`$. In particular, four points of $`C`$ summing to zero can be paired into opposites. This follows by equating one pair sum with the negative of the other. This is the symmetric Sidon property, in the terminology of [Forey, Fresán and Kowalski](https://arxiv.org/pdf/2301.12878#page=1).

Fix a primitive cube root $`\omega`$ in the field. The three points with parameters $`t,\omega t,\omega^2t`$ sum to zero, and their negatives form another such triple. On each orbit of the six roots of unity choose one of these two triples, independently with equal probabilities. Let $`U`$ consist of the chosen points and set $`A=U\cup\{0\}`$.

Then $`C`$ is the disjoint union of $`U`$ and $`-U`$. No four points of $`U`$ sum to zero. It follows that $`3U`$ misses all of $`-U`$. In fact it misses all of $`C`$, since adjoining the negative of any point of $`C`$ to such a triple would force an opposite pair within the triple. Also, each point of $`-U`$ is a sum of two points of $`U`$. No point of $`U`$ is such a sum, since its only pair on $`C`$ consists of the negatives of its two orbit mates. Thus $`A`$ is Sidon, including pairs involving zero.

## Covering the complement

We prove that some orientation represents **every** $`g\in G\setminus C`$ by at least two disjoint triples in $`U`$. Zero is already covered by the chosen triples. Fix $`g=(a,b)\ne0`$ off $`C`$, so $`ab\ne1`$.

For a first parameter $`t\ne0`$, the remaining two parameters must have sum $`a-t`$ and product $`(a-t)/(b-t^{-1})`$. Discard $`t=a`$ and $`bt=1`$. The remaining parameters are automatically nonzero. The number of ordered choices for them is

```math
1+\chi(f(t)),\qquad
f(t)=(a-t)(bt-1)\big((a-t)(bt-1)-4t\big),
```

where $`\chi`$ is the quadratic character with $`\chi(0)=0`$. Indeed the discriminant of the quadratic becomes $`f(t)`$ on multiplication by $`(bt-1)^2`$.

The polynomial has degree at most four and a simple root. Take $`a`$ if $`a\ne0`$ and $`1/b`$ otherwise. At this root the factor $`(a-t)(bt-1)-4t`$ is nonzero, and $`ab\ne1`$ prevents a coincidence of the two linear zeros. Hence the [multiplicative Weil bound, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35) gives $`|\sum_t\chi(f(t))|\le3\sqrt p`$. Discarding at most three parameters costs at most six. There are at least $`p-3\sqrt p-6`$ ordered triples.

Remove triples in which two parameters belong to the same orbit of size six. For any choice of two positions write their parameters as $`t,\lambda t`$, with $`\lambda^6=1`$. The value $`\lambda=-1`$ would put $`g`$ on $`C`$. Otherwise the remaining point being on $`C`$ requires

```math
(a-(1+\lambda)t)(bt-1-\lambda^{-1})=t.
```

This is a nonzero polynomial equation of degree at most two. Its quadratic coefficient is nonzero when $`b\ne0`$ and its constant coefficient is nonzero otherwise. We lose at most $`3\cdot5\cdot2=30`$ ordered triples.

After division by six, we have unordered triples in three distinct orbits. For this fixed $`g`$ each orbit occurs in at most six of them, since prescribing one point leaves a nonzero pair sum with at most one unordered representation. Greedily choose triples disjoint even in their orbits, losing at most eighteen candidates per choice. We can make at least

```math
m=\left\lfloor\frac{p-3\sqrt p-36}{108}\right\rfloor
```

choices. Their survival events are independent, each with probability $`1/8`$. The probability that any nonzero off-curve target retains fewer than two of its first $`m`$ triples is bounded by

```math
p^2\left((7/8)^m+\frac m8(7/8)^{m-1}\right),
```

which tends to zero. Fix a successful orientation.

## Exact deletion orders

We now have $`3U=G\setminus C`$, with at least two disjoint triples at each target in that complement. This still covers the complement after any single deletion. The set $`3A`$ also covers the curve by the singletons and pairs described earlier. The set $`2A`$ is too small to cover $`G`$.

For $`g\ne0`$, at most two $`u\in U`$ have $`g-u\in C`$, by uniqueness of the pair summing to $`g`$. Thus $`4U`$ covers every nonzero target, even after one deletion from $`U`$. It misses zero, so $`5U=G`$ by translating $`4U`$ by two different elements of $`U`$.

Finally, after deleting $`P(t)\in U`$ from $`A`$, the surviving zero covers zero at order four. At order three a point on $`C`$ must use at least one zero. The only lost targets are therefore

```math
P(t),\quad -P(\omega t),\quad -P(\omega^2t).
```

The first loses its singleton, and the other two lose their unique pairs. This proves all the assertions.

## Check and scope

The [finite check](check_hyperbola.py) uses one fixed orientation at $`p=1033`$. It enumerates pair sums and uses bit sets to count, up to four, the possible first summands of each three-term sum from $`U`$. Four choices guarantee at least two different unordered triples. They are disjoint because the pair sum left after removing a common point would be unique. This check found 133,903 sums from unordered pairs in the 517-element basis and exactly 1,066,057 targets with four or more first summands, all off the curve. Run `python3 check_hyperbola.py` from this directory.

The example checks a single prime. The proof for all sufficiently large primes is the counting and probability argument above. Neither result solves the simultaneous integer deletion question. This work has had author checks only, without independent review or Lean verification.
