# Exact density of locally admissible quartic scales

Partial work for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). The previous [local classification](dot1-quartic-local-tests.md) gives the prime-by-prime conditions for a fixed scale B at adjacent widths Bm,Bn for f(x)=x⁴+2x. Here we count the locally admissible scale residues exactly and show that **every odd coprime width ratio has infinitely many scales passing every prime**, even with B coprime to mn. The quartic conjecture and the full polynomial existence question remain open.

## Local count at primes dividing a reduced width

For p≥5 let K_p be the number of b in F_p for which y³+b²y+4 has a root. Let a_p be the Frobenius trace of the elliptic curve E: v²=−u³−108. Then

```math
K_p=(2p-1+a_p)/3.
```

In particular if p≡2 modulo 3 the cube map is a permutation, the trace is zero, and K_p=(2p−1)/3. The general error from (2p−1)/3 is at most 2√p/3 by Hasse.

**Proof.** Let N count all affine (b,y) solving the cubic. Its discriminant is −4(b⁶+108); write χ for the quadratic character and S for the sum over b of χ(−b⁶−108). For a nonzero discriminant, Frobenius acts on the three roots with parity given by its action on their Vandermonde product. A nonsquare discriminant thus gives exactly one root; a square discriminant gives either three or none. A zero discriminant gives two distinct roots: triple roots are impossible because p≥5 and the constant coefficient is nonzero. If D_- and D_0 count nonsquare and zero discriminants, respectively, then 3K_p=N+2D_-+D_0=N+p−S.

Every solution has y nonzero. Put w=1/y and v=b/y, obtaining v²=−4w³−1 with w nonzero. Write a₀ for the trace of this elliptic curve. Removing its point at infinity and its 1+χ(−1) points with w=0 gives N=p−1−χ(−1)−a₀.

For S, first put t=b² and count its 1+χ(t) preimages. The constant-weight contribution is −a_p. In the contribution weighted by χ(t), the summand for t≠0 equals χ(−1−108/t³), because the argument before simplification contains a factor t⁴. On replacing t by 1/t and then scaling by 3, the contribution is −a₀−χ(−1): the substituted curve v²=−108w³−1 is isomorphic to v²=−4w³−1 via w↦3w. Therefore S=−a_p−a₀−χ(−1); substitution gives the claimed count.

## Density and its implication

Fix coprime odd m>n. Write a=v₂(m−n), and set η₃=1 if the local classification permits B divisible by 3, otherwise η₃=2/3. From the local classification and the Chinese remainder theorem, the positive scales which pass every prime have exact natural density

```math
2^{-\max(0,3-a)}\,\eta_3\,
\prod_{p\mid mn,\ p\ge5}(2p-1+a_p)/(3p).
```

For p dividing just one width, replacing b by B times the other width permutes residues, so precisely K_p are allowed. No other primes impose a condition. The Hasse bound gives K_p≥2 for every p≥5. In particular there is at least one allowed nonzero residue. If desired, choose B≡0 modulo 4, a nonzero class modulo 3 and one allowed nonzero class modulo each p≥5 dividing mn. This produces a whole progression of locally admissible B coprime to mn. Thus no odd reduced ratio can be ruled out for *all* scales by any finite congruence test on the midpoint equation. For each such scale there are also ordered positive real midpoint solutions for all sufficiently large X, from the strictly increasing polynomial in Y and Y/X tending to (m/n)^(1/3)>1.

An [exact check](dot1-quartic-local-density-check.js) verified the formula at every prime from 5 through 1499 by independent root and point counts (237 primes). This is a local result; it does not assert an integer collision.
