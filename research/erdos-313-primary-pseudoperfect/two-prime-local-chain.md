# The local obstruction to indefinite two-prime terminal replacement

An infinite chain that replaces a terminal prime by two larger primes at every step requires the product of the initially retained primes to be divisible by **both 2 and 3**. If this divisibility holds, every finite modulus allows a chain of arbitrary length from that starting port, with distinct increasing primes for the candidates and the exact integer update for the prefix. The assertions allow the gaps to vary without bound.

Write $D$ for the retained product, $c=A(D)$ for its deficit numerator, and $r$ for the old terminal prime. Let $p$ be the newly retained prime and $s$ the next terminal prime, both greater than $r$. The two terminal relations and the intermediate update are

```math
 cr=D+1,\qquad D'=Dp,\qquad c'=cp-D,\qquad c's=D'+1.
```

For genuine replacements these are integer equalities. They follow directly from Wang's port composition formula. We use congruences even at primes absent from the support. [Wang, §§5–6](https://arxiv.org/pdf/2605.21518) · [Inverse replacement equation](inverse-terminal.md)

## Necessity at 2 and 3

If $D$ and all three candidate primes are odd, the first relation requires even $c$. Then $c'$ is odd, whereas $D'+1$ is even, contradicting the last relation. The prime 2 can never enter the retained prefix through a new prime greater than a terminal prime. Even if the terminal prime initially equals 2, at most the first step can escape the parity argument.

Suppose $3\nmid D$ and all candidate primes exceed 3. Work in $\mathbb F_3$ and write its units as $1,-1$. If $D=-1$ then $c=0$, hence $c'=1$. The next terminal residue is $s=1-p$, so $p=-1$ is forced. The resulting state has $D'=1$ and $s=-1$.

At a state $D=1,r=-1$ one has $c=1$, and neither choice of $p$ works. If $p=1$ then $c'=0$ but $D'+1=-1$ is nonzero. If $p=-1$ then $c'=1$ but $D'+1=0$, forcing the new terminal prime to be zero modulo 3. Finally, at a state $D=1,r=1$ one has $c=-1$. Choosing $p=1$ leads directly to the dead state $(D',s)=(1,-1)$, and choosing $p=-1$ leads to $D'=-1$. Thus at most two steps are possible without 3 in the prefix when all candidates exceed 3.

If an infinite chain existed, 2 would already divide the initial retained prefix by the parity argument. Its terminal prime could not equal 2. If it initially equaled 3, every replacement prime would exceed 3, so 3 could never enter the prefix and the preceding argument would apply after the first step. The same conclusion holds when the initial terminal prime exceeds 3. This proves the necessity of $6\mid D$.

## Sufficiency for every finite congruence test

Fix a genuine starting port with $6\mid D$, or any integer starting triple with $6\mid D$, $c>0$, and $cr=D+1$. Fix a positive integer $M$. At each step we keep $D'=Dp$ and $c'=cp-D$ as exact integer definitions, and require the terminal equation modulo $M$. We can choose $r<p<s$, all new primes larger than any previously chosen prime, and $c'>0$.

For each prime $\ell\mid M$ with $\ell\mid D$, the residue of $c$ is a unit initially and stays a unit at retained factors. Choosing any unit $p$ makes both $c'=cp-D$ and $Dp+1$ units at $\ell$. For $\ell\nmid D$ we have $\ell\ge5$. Among the nonzero residues for $p$ there is at most one making $cp-D=0$, and at most one making $Dp+1=0$. At least one unit class survives. Chinese remaindering and Dirichlet's theorem give an arbitrarily large prime $p$ satisfying all those conditions. In particular take $p>D/c$. Now take a still larger prime $s$ in the reduced class $(Dp+1)(cp-D)^{-1}\pmod M$. This enforces the terminal congruence, makes the next prefix positive and permits iteration. The coprimality at retained prime factors also follows directly from the integer update when $p$ is chosen fresh. No division by a nonunit modulo a prime power is required.

The same construction lets the modulus vary by stage. Given moduli $M_i$ in advance, when choosing the new terminal prime at stage $i$, enforce its equation modulo $`\mathop{\mathrm{lcm}}(M_i,M_{i+1})`$ and use that same modulus to choose the retained prime. Then both the old and new terminal equations hold modulo $M_i$ at every stage $i$, starting from an exact triple. This supplies one infinite sequence of primes passing those scheduled tests. It does not force the residual to equal one as an ordinary integer.

There is also an exact infinite positive real chain from every genuine starting triple with $r\ge3$. At each step choose $p=r+1$ and set $s=(Dp+1)/(cp-D)$. Here $c'=c+1$ and $s=(cr^2+(c-1)r)/(c+1)\ge r^2/2>r+1$. The real chain and the prime congruence chains address different requirements. The existence of unbounded exact prime replacements from any genuine prefix with $6\mid D$ remains open, as does the full problem. [Original infinitude question](https://www.erdosproblems.com/313)

## Periodic gap schedules with a nonsquare gap

For a fixed periodic word of positive gaps containing a nonsquare integer $d$, the number of initial deficit numerators $c_0\le Y$ compatible with indefinite repetition is $O_{\rm word}(Y^{3/4}(\log(2Y))^2)$. This allows any initial terminal prime. The restriction comes from the newly retained prime $p=r+d$: the inverse identity gives $p^2=d+h(1+cd)$, so the updated numerator $1+cd$ can never be zero modulo an odd prime $\ell$ at which $d$ is a quadratic nonresidue. [Inverse identity](inverse-terminal.md)

Observe the numerator just after the selected letter on each period. Its period update is $x\mapsto Mx+C$, with $M>1$ the product of the gap letters and $C$ a fixed positive integer, by composing $c\mapsto1+dc$. Exclude the finitely many primes dividing $2dM(M-1)C$. At every other nonsplit prime the update is a permutation and the orbit containing zero has length $`\mathop{\mathrm{ord}}_\ell(M)`$: multiplying $x$ by $M-1$ and adding $C$ conjugates the update to multiplication by $M$, and sends zero to a unit. Every value on that orbit is forbidden at the selected phase. The initial partial period maps $c_0$ bijectively modulo $\ell$, hence the same number of residues is forbidden for $c_0$.

Put $Q=\lfloor\sqrt Y\rfloor$. There are $\gg_d Q/\log Q$ nonsplit primes in $[Q/2,Q]$ by the prime number theorem in fixed arithmetic progressions for the nontrivial quadratic character of $d$. Apart from $O_M(Q/(\log Q)^3)$ primes there, the multiplicative order of $M$ exceeds $\lfloor\sqrt Q/\log Q\rfloor$. Indeed the primes of smaller or equal order divide the product of $M^j-1$ for $1\le j\le\sqrt Q/\log Q$, whose logarithm is $O_M(Q/(\log Q)^2)$. Montgomery's large sieve for omitted classes bounds the count of initial values by $(Y+Q^2)/L$. Retaining just prime terms in its denominator gives $`L\ge\sum \mathop{\mathrm{ord}}_\ell(M)/(\ell-\mathop{\mathrm{ord}}_\ell(M))\gg_M \sqrt Q/(\log Q)^2`$ over the indicated nonsplit primes of large order, with the density constant also depending on $d$. This proves the bound and leaves individual exceptional initial values possible. [Large sieve in omitted-classes form](https://ecroot.math.gatech.edu/gallagher.pdf#page=1)
