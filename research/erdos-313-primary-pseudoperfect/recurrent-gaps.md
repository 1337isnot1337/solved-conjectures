# A recurrence obstruction to indefinite two-prime replacement

Start from a genuine terminal prefix with residual numerator $c_0=1$ and a prime $p_0=R_0+1$. At step $n$, replace $p_n$ by two larger distinct primes $q_n=p_n+d_n$ and $p_{n+1}>q_n$. Keep $q_n$ permanently in the prefix. All previous primes of the prefix remain present. Wang's equations require

```math
R_{n+1}=R_nq_n,\qquad c_{n+1}=c_nq_n-R_n=1+d_n c_n,
\qquad c_np_n=R_n+1.
```

The middle equality uses the terminal relation. Equivalently, the residual equation for $R_n$ following the replacement is $c_n q_np_{n+1}-R_n(q_n+p_{n+1})=1$. Thus the recurrences and terminal relations are necessary at every step.

**Theorem.** There is no infinite such chain whose positive integer gap sequence uses a finite alphabet and is recurrent, meaning that every finite initial word occurs at arbitrarily late positions. This includes periodic sequences. The claim allows the gaps to be selected adaptively, and requires only recurrence of the resulting word. It does not require the terminal primes to obey a fixed formula.

**Proof.** Suppose there is an infinite chain. The increasing terminal primes become arbitrarily large. Choose a prime $l=q_j$ added to the prefix that exceeds every gap in the finite alphabet. For all $n>j$ it divides $R_n$, so $c_np_n\equiv1\pmod l$. In particular $c_n$ can never again vanish modulo $l$.

Each gap letter $d$ acts on the finite field by the permutation $f_d(x)=1+dx$. Let $P_n=f_{d_{n-1}}\circ\cdots\circ f_{d_0}$, with $P_0$ the identity. We show that $P_n$ is the identity at arbitrarily late return positions. Define $E$ as the set of permutations $g$ with the following property: for every $L$ and $B$ there is $n>B$ such that the gap word starting at $n$ agrees in its first $L$ letters with the initial word and $P_n=g$. Recurrence and finiteness of the permutation group imply $E$ is nonempty by the pigeonhole principle.

If $g,h$ belong to $E$, first choose $m$ giving an $L$-letter return with $P_m=g$. Choose $n>B$ giving an $(m+L)$-letter return with $P_n=h$. Starting at $n$, the next $m$ letters act exactly like the first $m$ letters, and the word starting at $n+m$ has the required $L$-letter match. Hence $P_{n+m}=g\circ h$. This proves that $E$ is closed under composition. It contains the identity because some positive power of any of its members is the identity in the finite group.

At arbitrarily late such positions $n$ we therefore have $c_n\equiv c_0=1\pmod l$. Since $d_{n-1}$ is a unit modulo $l$, the update forces $c_{n-1}\equiv0\pmod l$. Taking $n>j+2$ contradicts the terminal relation at $n-1$. This proof also works for an unbounded recurrent gap word whenever some permanent prefix prime divides none of its gap letters, by passing to the recurrent word of residue classes modulo that prime.

For a periodic word of period $m$ with every gap a unit modulo $l$, one period acts by an affine permutation $x\mapsto ax+b$. If $a=1$ it has order 1 or $l$, and otherwise its order divides $l-1$ by translating its fixed point to zero. Some positive multiple of $m$ of size at most $ml$ thus returns the entire residue state. Further such returns repeat at that spacing. Once $l$ is in the prefix, an attempted continuation through a later return with its predecessor also in the prefix fails.

**Constant gap.** When $d_n=d\ge2$ we have $c_n=1+d+\cdots+d^n$. The very first added prime $l=p_0+d$ exceeds $d$, so Fermat's theorem gives $l\mid c_{l-2}$ since $d-1$ is a unit modulo $l$. Meanwhile $l\mid R_{l-2}$ for $l\ge5$. This produces an explicit finite obstruction. For instance the two-prime split $13\mapsto(17,41)$ at the terminal equation with $R_0=12,c_0=1$ works once, but cannot iterate indefinitely with gap four. This numerical example concerns a terminal equation outside the class of genuine primary pseudoperfect prefixes; the theorem itself applies to genuine prefixes.

**Remaining scope.** The proof uses the initial state 1, the retention of a new prime in the prefix, and the two-prime update. It leaves nonrecurrent bounded schedules, unbounded schedules without a surviving unit prime, replacements of higher width, and primitive constructions open. In particular it does not decide the infinitude of all primary pseudoperfect numbers. [Full target and earlier work](README.md) · [Terminal equations in Wang, §§6 and 19](https://arxiv.org/abs/2605.21518)
