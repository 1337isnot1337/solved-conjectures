# Hausdorff dimension of the exceptional bases

**Research theorem, pending independent review.** The set of real $C>1$ for which the integers expressible as a prime plus $\lfloor C^k\rfloor$ have lower asymptotic density zero has Hausdorff dimension zero.

Ding proves the exceptional set has Lebesgue measure zero, with a quantitative density estimate for almost every base. The assertion here only concerns the qualitative zero-density exception. A set of dimension zero can contain a prescribed base. The all-bases conjecture remains open. [Ding, Theorem 1.1](https://arxiv.org/pdf/2503.22700v5) · [Original question](https://www.erdosproblems.com/244)

### Encoding a base from a cheap congruence cover

Fix a compact interval $[A,B]$ with $1<A<B$ and a cost exponent $s>0$. The [inverse-cover lemma](inverse-cover.md) shows that each exceptional base has arbitrarily large cutoffs $K$ at which the first $K$ floor powers, apart from at most $\epsilon K$ indices, lie in a dictionary of residue classes $r\bmod d$. All moduli are at most $D=\lfloor K^{1/4}\rfloor$ and the sum of $d^{-s}$ over the dictionary is at most $\epsilon$. This holds for each fixed $\epsilon>0$. The proof below counts bases at a fixed cutoff, allowing all such dictionaries and all possible missed indices.

Take $\epsilon$ sufficiently small in terms of $B,s$. Since $d^{-s}\le\epsilon$ for each entry, all moduli in the dictionary are large. For a class of modulus $d$ use a jump of length

```math
L(d)=\left\lfloor\frac{\log d}{2\log B}\right\rfloor
\ \ge\ \frac{\log d}{3\log B}.
```

Let $L_{\max}$ be the maximum of 1 and the same floored expression with $D$ in place of $d$. It is $O_B(\log K)$.

If the starting index $j$ of a jump satisfies $j\ge L(d)$ and $u_j=m$, the possibilities for the final floor come from raising numbers in $[m,m+1)$ to the power $1+L(d)/j$. The interval of possible real values has length at most

```math
(1+L(d)/j)(B^j+1)^{L(d)/j}\le4B^{L(d)}\le4\sqrt d .
```

For sufficiently large $d$ the possible integer parts have span less than $d$. Therefore specifying the dictionary entry determines at most one final floor for that jump. For an unrestricted jump of length one the same derivative bound gives at most $M=\lceil4B\rceil+2$ choices, whose ranks can be recorded.

**Choosing the jumps.** Start at the terminal index $K$ and move backwards while the current index is greater than $2L_{\max}$. If its floor is in a dictionary class, choose such a class and move back by its jump length. Otherwise mark a free step with the rank of the current floor among the one-step continuations of its predecessor, and move back by one. At every jump the predecessor satisfies the derivative estimate just proved. There are at most $\epsilon K$ free steps since they end at distinct missed indices. No choice of a modulus needs to be made at the predecessor. The encoder chooses it at the endpoint, and the decoder will receive it before making the corresponding forward jump.

The starting index after this backward walk is at most $2L_{\max}$. Record it and its floor, and reverse the order of the jump symbols. Given the dictionary and the starting data, one can now read the symbols forward, recovering both the index and floor after every jump. In particular each message determines at most one terminal floor $u_K$.

**Cost of the message.** There are at most $\sum_{d\le D}d=O(K^{1/2})$ possible dictionary entries. A bit vector of this length records even an arbitrary dictionary. The starting data cost $O_B(\log K)$ bits. Both costs are $o(K)$ uniformly. Given the dictionary, assign each entry a binary prefix codeword of length $1+\lceil s\log_2 d\rceil$, and each of the $M$ possible free-step symbols a codeword of length $\lceil\log_2(2M)\rceil$. These lengths satisfy Kraft's inequality: the dictionary contributes at most $\epsilon/2$ to the Kraft sum and the free symbols contribute at most one half. Fix one code deterministically from these lengths and the ordered labels.

In natural-log units each dictionary symbol costs at most $s\log d+2\log2\le2s\log d$ when $\epsilon\le1/4$. Its jump therefore pays at most $6s\log B$ per exponent crossed. A free step costs at most $\log(4M)$. Since the jumps are disjoint and cover a total length of at most $K$, the number of distinct terminal integers is at most

```math
\exp\left(K[6s\log B+\epsilon\log(4M)+o(1)]\right).
```

This counts every message of at most the stated length. Padding and rounding change the logarithm of the count by $O(1)$.

### Passing to dimension

For a given terminal integer $m$, bases in $[A,B]$ with $\lfloor C^K\rfloor=m$ occupy an interval of diameter at most $1/(KA^{K-1})$. The sum of the $h$-th powers of these interval diameters over all sufficiently large $K$ converges whenever

```math
h\log A>6s\log B+\epsilon\log(4M).
```

Hence the Hausdorff dimension of the exceptional set in $[A,B]$ is at most the right side divided by $\log A$. First send $\epsilon$ to zero at fixed $s$. Then send $s$ to zero. Countably many compact intervals cover $C>1$, giving the assertion.

The small price of the dictionary uses the uniform short-divisor cutoff in the inverse lemma. A cover by moduli as large as the shifts themselves would give no such argument. The proof makes no assertion about equidistribution of the floor sequence for a particular base.

[Exact decoder check](check_decoder.py) reconstructs every recorded floor in 36 round trips using rational endpoints and integer roots, including free steps, forced steps, mixed jump lengths and the open upper endpoint. Run it with Python 3. It exercises the finite decoder used in the argument.
