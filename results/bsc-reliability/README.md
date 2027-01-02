# Decoding and error detection below the critical rate

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the upper halves of the three theorems and the detection identity without assumptions. The lower halves are not formalized.

**Written partial theorem · [ProofAtlas 189](https://www.proofatlas.ai/open-problems/#problem-binary-symmetric-channel-low-rate-reliability) · [Issue 2461](https://github.com/1337isnot1337/solved-conjectures/issues/2461)**

[Proof](PROOF.md) · [Sources and audit](AUDIT.md) · [Finite checks](check.py)

The problem asks how fast the smallest possible average probability of decoding error decreases for a binary symmetric channel without feedback. The channel flips each bit independently with probability $p$. The number of equally likely messages grows at rate $R$ bits per channel use.

A union bound adds the chances of losing to individual competitors. Many competitors could cause the same error. The main result controls this overlap. If even the worst message has error exponent above the critical-rate exponent by a fixed positive margin, average error is within constant factors of

```math
\frac{1}{|C|\sqrt n}\sum_{x\ne x'\in C}
\left(2\sqrt{p(1-p)}\right)^{d(x,x')}.
```

Here the sum runs over ordered pairs in a length-$`n`$ code, and $d$ counts differing bits. The proof conditions on a tie between two words and measures what happens when a third word is drawn from the same distance shell.

**Consequence for optimal codes.** At every positive rate up to the critical rate and every $`0\lt p\lt 1/2`$, minimizing the pair sum per word gives exactly the optimal decoding exponent. This holds separately for the upper and lower limits. Strictly below critical, the two optimized error estimates above agree within constant factors at the same blocklength and message count. Equivalently, the two exponents can be read from pure error detection at a different crossover probability, with an explicit additive correction.

**Size of the error.** Put $`z=2\sqrt{p(1-p)}`$. [Theorem 3](PROOF.md#6-sharp-order-on-a-subcritical-interval) shows that from rate $`h(1/2-\sqrt z/(1+z))`$ up to but excluding critical, the optimal probability of decoding error has order

```math
\frac{2^{-n(1-\log_2(1+z)-R)}}{\sqrt n}.
```

The power of $n$ comes from combining the comparison with a separate bound on the pair sum. A random walk on the cube, stopped twice, gives that bound. The rate interval depends on the crossover probability and can be empty.

**What remains open.** The minimum pair sum still has no general evaluation at low rates. [Section 7](PROOF.md#7-conditional-consequence-for-the-known-linear-interval) gives a conditional interval of exact values using a separate unverified result. The full reliability function remains open. This unranked entry has a written author audit and an [internal review](https://github.com/1337isnot1337/solved-conjectures/pull/2476#issuecomment-7718491114) by a second Codex worker. No Lean verification or external refereeing.
