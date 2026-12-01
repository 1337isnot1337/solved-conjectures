# Arbitrarily many prime factors with one congruence left

Fix an integer $`k`$ having an odd prime divisor. Call a positive odd squarefree integer $`m`$ admissible if there is a reduced residue class $`r`$ modulo $`L=\mathrm{ord}_m(2^m)`$ such that
```math
2^{mt}\equiv k\pmod m\qquad(t\equiv r\pmod L).
```
We use $`m>1`$. The class, if it exists, is unique since $`L`$ is the order of the base. Dirichlet's theorem then gives infinitely many prime cofactors $`t`$ for this partial congruence.

**Extension theorem.** For each such $`k`$, every sufficiently large admissible $`m`$ has infinitely many odd prime extensions $`p`$ for which $`mp`$ is again squarefree and admissible. There exist admissible starting primes as large as desired. In particular there are infinite divisibility chains of admissible squarefree integers with the number of prime factors increasing by one at each step.

It follows that for each positive integer $`h`$ there are squarefree integers $`n`$ with $`h+1`$ distinct prime factors, all as large as desired, for which every prime factor except possibly one divides $`2^n-k`$. The same construction can avoid any prescribed finite set of primes. This supplies growing consistent systems of congruences for the full problem. The last cofactor is an actual prime in the construction.

**Proof of extension.** Fix $`m`$ as in the claim and put $`B=2^m`$, taking $`m`$ large enough that $`B>k`$. Let $`N`$ be the odd part of $`B-k`$. Then $`N`$ is coprime to $`2k`$. By the [common-order estimate](common-orders.md), the order of $`k`$ modulo $`N`$ divided by $`m`$ tends to infinity. As $`B\equiv k\pmod N`$, for all large $`m`$ we have
```math
D=\mathrm{ord}_N(B)>2m\ge 2L.
```

There is a reduced class modulo $`H=\mathrm{lcm}(D,L)`$ above $`r`$ modulo $`L`$ which is not $`1`$ modulo $`D`$. In fact, reduction of units from $`H`$ onto $`L`$ is onto. Every fibre has size $`\varphi(H)/\varphi(L)`$. The ratio is greater than one since $`H>2L`$ (for multiples of $`L`$, equality of totients allows only $`L`$ itself and twice an odd $`L`$). At most one class modulo $`H`$ can have both prescribed residues $`r`$ and $`1`$.

Let $`S`$ contain any finite set of primes to avoid as well as every prime dividing $`2kmLN`$. By Dirichlet choose a prime $`q_0`$ in the class found above, larger than every prime of $`S`$ and large enough that $`B^{q_0}>k`$. Since $`D`$ does not divide $`q_0-1`$, $`N`$ does not divide $`B^{q_0}-k`$. For each $`s\in S`$ put $`e_s=v_s(B^{q_0}-k)`$ and $`J=\prod_{s\in S}s^{e_s}`$. At some prime of $`N`$ the exponent in $`J`$ is strictly less than that in $`B-k`$. Thus $`J\ne B-k`$.

Now vary the test prime $`q`$. Keep $`q\equiv q_0\pmod L`$ and freeze all these valuations. For odd $`s\in S`$, it suffices to impose $`q\equiv q_0\pmod{s^{e_s}(s-1)}`$, by Euler modulo $`s^{e_s+1}`$. At $`2`$ the valuation of $`B^q-k`$ equals that of $`k`$ for all sufficiently large $`q`$. The combined progression is reduced, since all prime divisors of its modulus lie below $`q_0`$ (the primes of $`L`$ were included in $`S`$). Dirichlet supplies infinitely many $`q`$. For all sufficiently large such $`q`$, one has $`q\nmid B-k-J`$. If all prime factors of $`B^q-k`$ outside $`S`$ were $`1`$ modulo $`q`$, its factorization would give $`B^q-k\equiv J\pmod q`$. Fermat gives $`B^q-k\equiv B-k\pmod q`$, a contradiction. Select a prime $`p`$ outside $`S`$ dividing $`B^q-k`$ with $`q\nmid p-1`$.

Let $`d=\mathrm{ord}_p(B)`$. A new prime cofactor $`t`$ must satisfy
```math
t\equiv p^{-1}r\pmod L,\qquad t\equiv q\pmod d .
```
The inverse exists since $`p`$ is outside $`S`$. The classes agree modulo $`\gcd(L,d)`$ since $`p\equiv1\pmod d`$ and $`q\equiv r\pmod L`$. Both are units since $`q\nmid p-1`$. Their CRT class modulo $`\mathrm{lcm}(L,d)`$ is therefore reduced. For any positive $`t`$ in the class, the old modulus $`m`$ divides $`2^{mpt}-k`$ by admissibility. Modulo $`p`$, Fermat and the second congruence give $`2^{mpt}\equiv B^t\equiv B^q\equiv k`$. The order of $`2^{mp}`$ modulo $`mp`$ is exactly $`\mathrm{lcm}(L,d)`$, as $`p`$ is coprime to $`mL`$ and $`d`$ divides $`p-1`$. This proves admissibility of $`mp`$. Since the initial avoidance set is arbitrary, infinitely many different $`p`$ work.

For the starting primes use the unconditional Schinzel–Wójcik theorem on the equal orders of $`2`$ and $`k`$ modulo infinitely many primes. In a cyclic group, equal orders give the same subgroup and a unit discrete logarithm. For such a prime $`m`$ the base $`2^m`$ reduces to $`2`$ modulo $`m`$, proving admissibility. Iteration and Dirichlet for the final cofactor prove the stated consequences. The method of freezing valuations at finitely many primes and factoring at varying prime exponents draws on the Schinzel–Wójcik argument as presented by [Paul Pollack, Introduction and proof of Theorem 1.2](https://www.pollack-math.net/SchinzelWojcik.pdf). The large-order input supplies an auxiliary class compatible with the whole accumulated modulus $`L`$ at every extension.

**Exact remaining condition.** For $`n=mt`$ with $`t`$ a prime outside $`m`$ in the admissible class, Fermat says $`2^{mt}\equiv2^m\pmod t`$. Thus the last prime works exactly when it divides $`2^m-k`$. The proof constructs a prime from $`B^q-k`$ and then a prime in a CRT progression. It does not force the latter prime to divide $`2^{mp}-k`$. An infinite chain of cores, by itself, need never close.

[Exact small examples](check_prime_cores.py) replay the CRT step and test the exponent congruences for six successive prime factors at each of three residues. No computation is needed for the existence proof.
