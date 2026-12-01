# Exact greedy restart across a gap

This argument applies to every finite-seed Stanley sequence and uses no digit assumption. Suppose $`M<b`$ are consecutive selected terms, with $`b`$ beyond the greatest omitted integer. Set $`g=b-M`$ and $`\lambda=2M-b`$. Inside the first $`g`$ positions beginning at $`b`$, the sequence is a translate of another greedy sequence with a finite set of forced exclusions. When $`\lambda`$ is small, only the beginning of $`S`$ and the few terms immediately below $`M`$ determine that sequence.

More precisely, form

```math
F=\{\lambda-x-2(M-y): x,y\in S,\ 0\le x\lt y\le M\}\cap[0,g).
```

We use integer intervals here. Start $`T`$ at zero. Scan the positive integers, rejecting a member of $`F`$ and otherwise applying the usual greedy three-free rule. Then

```math
(S-b)\cap[0,g)=T\cap[0,g),\qquad H(T)\subseteq F\subseteq[0,\lambda].
```

If $`\lambda<0`$, take the last interval to be empty. Zero is never in $`F`$ since $`b`$ is selected. In computing $`F`$ it suffices to take $`x\le\lambda`$ and $`M-y\le\lambda/2`$. Thus the two endpoint windows needed for the formula can be much shorter than the gap. The sequence $`T`$ is itself a finite-seed Stanley sequence: choose its prefix up to any selected integer beyond all forced exclusions as the seed. The scan has infinitely many selected terms since any finite set of terms covers only finitely many integers.

**Proof.** A cover of $`b+r`$ with $`0\le r<g`$ cannot use one term at most $`M`$ and another at least $`b`$, since its reflection would be at least $`2b-M=b+g`$. Covers with both witnesses at most $`M`$ give precisely the forced set in the formula. Covers with both witnesses at least $`b`$ give precisely the ordinary ordered covers among earlier translated terms. All missing targets exceed the original omitted set. Scanning the interval in order proves equality and the claimed omission bound. ∎

**A restriction on Type 2.** For any fixed $`L`$, only finitely many restart sequences can occur at jumps $`b\ge2M-L`$, since $`F\subseteq[1,L]`$. If all restart sequences occurring infinitely often there have counting growth bounded below by a positive constant times $`X^{\log_3 2}`$, then infinitely many such jumps rule out Type 2. Indeed $`g\ge M-L`$ and the new interval ends by $`2b-M\le3M+2`$, since the elementary bound is $`b\le2M+1`$. The restarted interval supplies at least a constant times $`M^{\log_3 2}`$ selected terms at those endpoints, more than the $`O(\sqrt{M\log M})`$ allowed by Type 2.

In particular every finite-seed Type 2 sequence has only finitely many jumps $`b\ge2M-2`$. For these jumps $`F\subseteq\{1,2\}`$. If one is allowed, the restart is $`C=S(0)`$ because two is already covered. If only one is forbidden, the restart is $`S(0,2)`$. If both one and two are forbidden, it is $`S(0,3)`$. All three have the required lower count by [Odlyzko and Stanley’s Theorem 1](https://math.mit.edu/~rstan/papers/od.pdf). This conclusion is conditional on the Type 2 growth law and does not assume that any particular seed realizes it.

**Two-term seeds.** For $`S=S(0,n)`$ with $`n\ge2`$, let $`o`$ be the largest positive odd integer below the first positive odd term of $`S`$. That first odd term is $`n`$ when $`n`$ is odd and $`n+1`$ when $`n`$ is even, since $`n+1`$ is the first greedy extension. If $`n=2`$ this gives $`o=1`$. For all sufficiently large consecutive terms as above,

```math
b\le 2M-o .
```

Otherwise $`2M-o`$ lies inside the gap and has a cover using only earlier terms $`x,y\le M`$. This would give $`o=x+2(M-y)`$ with $`x`$ a positive odd selected integer at most $`o`$, contrary to its definition. The same proof applies to any seed whose first positive odd term is at least three. These bounds control nearly maximal jumps. They do not estimate the typical gaps of $`S(0,4)`$.
