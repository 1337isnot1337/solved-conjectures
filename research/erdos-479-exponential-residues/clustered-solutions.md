# Arbitrarily many genuine solutions in a bounded interval, with the residue varying

Let $`A(k)`$ be the positive solutions to $`2^n\equiv k\pmod n`$. For every positive integer $`h`$ and real $`T>0`$, there are constants $`c/3>\max(1,T)`$ and $`H>0`$ such that for infinitely many positive odd integers $`k`$,
```math
\#\bigl(A(k)\cap[ck/3-H,ck/3]\bigr)\ge h .
```
Here $`c`$ can be any power of five greater than $`3\max(1,T)`$. In particular, all the displayed solutions exceed $`Tk`$ for sufficiently large $`k`$. Their ordinary least nonnegative remainders are exactly $`k`$. The width $`H`$ depends on the requested multiplicity and slope and is independent of $`k`$. For negative $`k`$, infinitely many have at least $`h`$ solutions in $`[c|k|/3,c|k|/3+H]`$ as well. In either sign the number of such residues of absolute value at most $`X`$ is at least a constant times $`X/(\log X)^R`$ for all sufficiently large $`X`$, for some fixed $`R=R(h)`$.

**Prime input.** We use the unconditional fixed-forms consequence of [Maynard’s dense clusters theorem, Thm. 3.1](https://compositio.nl/Content/prize2018_maynard.pdf). Given $`h`$, take $`R`$ sufficiently large. For any fixed admissible collection of $`R`$ nonproportional integral linear forms with positive leading coefficients, at least $`h`$ forms are prime at once for $`\gg X/(\log X)^R`$ integers in $`[X,2X]`$. The constant may depend on the forms. To specialize the source, use all integers and all primes, $`B=1`$ and any fixed distribution exponent strictly below $`1/2`$. Bombieri–Vinogradov applies to the finitely many fixed slopes, and the prime number theorem in each fixed reduced progression gives a normalized mean bounded below by an absolute constant. Translate the parameter once if needed to make all constant coefficients positive.

**Construction for positive residues.** Write $`c=5^s`$ with $`s\ge1`$. Take $`R`$ distinct nonnegative even exponents $`a_i`$. Set $`m_i=c3^{a_i}`$, $`j_i=3^{a_i+1}`$, and take an integer $`A>1+\max_i a_i`$. Let $`u`$ be the reduction of $`2^c`$ modulo $`c`$. Its order is four. Indeed $`4c`$ is a multiple of $`\varphi(c)`$, and its reduction modulo five already has order four. Since $`3^{a_i}\equiv1\pmod4`$, one has $`2^{m_i}\equiv u\pmod c`$ for every $`i`$.

Take $`k`$ in the following fixed arithmetic progression by CRT:
```math
k\equiv 1\pmod4,\qquad k\equiv u^3\pmod c,\qquad
k\equiv-1\pmod{3^A}.
```
For every prime $`\ell\le R`$ outside $`2,3,5`$, impose $`k\equiv0\pmod\ell`$ as well. Consider the linear forms in the progression parameter given by
```math
q_i=(k-2^{m_i})/j_i .
```
These are integral and are units at three. For odd $`m_i`$, lifting the exponent gives $`v_3(2^{m_i}+1)=1+v_3(m_i)=a_i+1`$. Also $`q_i\equiv3\pmod4`$, since $`j_i\equiv3\pmod4`$. They are units at five since $`u^3\not\equiv u\pmod5`$. At all the other primes put into the progression, their numerators reduce to a nonzero power of two with a minus sign. Hence none of these primes obstructs any form. At every prime outside the progression modulus, each form excludes exactly one residue of the parameter, and the prime exceeds $`R`$. This proves admissibility. The forms are pairwise nonproportional since their distinct roots in the variable $`k`$ are $`2^{m_i}`$.

Maynard's theorem now supplies the required simultaneous prime values. For each such prime put $`n_i=m_iq_i`$, taking $`k`$ large so $`q_i>5`$. Modulo $`q_i`$, Fermat gives $`2^{n_i}\equiv2^{m_i}\equiv k`$. Modulo $`c`$, the residue is $`u^{q_i}=u^3`$. Modulo $`3^{a_i}`$ it is $`-1`$ since $`2^{m_i}\equiv-1`$ and $`q_i`$ is odd. These coprime conditions give $`n_i\in A(k)`$. Finally
```math
n_i=\frac c3(k-2^{m_i}).
```
The offsets are fixed and distinct. Set $`H=(c/3)\max_i 2^{m_i}`$. The linear change from the progression parameter to $`k`$ preserves the stated counting lower bound after changing its constant.

For negative residues, take $`k`$ tending to minus infinity with the same conditions, except $`k\equiv3\pmod4`$. Put $`q_i=(2^{m_i}-k)/j_i`$ and use an increasing progression parameter for $`|k|`$. Again $`q_i\equiv3\pmod4`$ and all local checks hold. Now $`n_i=(c/3)(|k|+2^{m_i})`$, giving the other interval.

**Finite arithmetic check.** With $`c=5`$ and exponents zero and two, $`k=1000000000185353`$ gives prime cofactors $`333333333395107`$ and $`35733912151723`$. The two resulting moduli are $`1666666666975535`$ and $`1608026046827535`$. GNU factor verified primality and direct modular exponentiation gave remainder $`k`$ at both. The infinitude statement uses the prime-cluster theorem.

**Remaining quantifier.** The construction gives unbounded multiplicity of actual solutions among residues outside the known families. The arithmetic progression and its prime hits allow $`k`$ to vary. It does not establish infinitely many solutions at any single outstanding fixed residue.
