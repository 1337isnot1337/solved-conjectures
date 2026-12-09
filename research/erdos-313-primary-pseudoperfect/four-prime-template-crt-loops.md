# Switching templates can evade any prescribed odd good-prime sieve

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This describes a limitation of the [finite-field cycle test](four-prime-template-sweeping-primes.md), not a prime-producing iteration.

## Local loop lemma

Let M be any positive odd integer and let t be any residue modulo M, including a nonunit. There exist residue classes d,h,c, all units modulo M, such that the nested width-four formulas are defined modulo M, every candidate is a unit, and the output W is t modulo M.

To see this, choose a unit a such that a−t and a^(-1)−t are also units, and set b=a^(-1). At each prime ell|M only two nonzero choices for a are forbidden (t and t^(-1) if t is nonzero), so an allowed choice exists for ell≥5. At ell=3 a nonzero t equals its inverse, so again one of the two unit choices remains. At a prime dividing t any unit a works. Arbitrary lifts followed by the Chinese remainder theorem give a modulo M. Choose the candidate residues

    (p,q,r,s)=(a,−a,b,−b).

The nested deficits are

    d=a−t,   h=−a²,   c=a²(t−b).

All are units by construction, and a direct check gives cs=tpqr+1 since a²b²=1. Thus these are indeed the nested formulas modulo M. The product of the four candidates is a²b²=1, so W=t. This is a fixed point in the residue ring, including when M contains arbitrary powers of the chosen odd primes.

The residue classes of d,h,c can be represented by positive pairwise coprime integers with h≡1 (mod 4) and d≡c≡1 (mod 4): choose representatives in succession, using the Chinese remainder theorem to avoid the prime divisors of the preceding representatives. No prime dividing 4M can obstruct that avoidance. Hence even imposing these necessary parity and coprimality restrictions on the gaps cannot let a prescribed finite set of odd good-prime tests rule out every template. This assertion does not guarantee a single integer specialization of the chosen formulas, let alone actual prime values, and does not impose integrality at the primes dividing the gaps. A fixed template also need not evade an unbounded supply of good-prime tests.

The formulas were checked directly at each residue for the 24 odd primes through 97, 1,058 checks; including the separate even residue at prime 2 gives 1,059 checks. The theorem here is for odd moduli.

## Explicit cycle using two genuine prime-valued templates

Let B=(5,569,25) and C=(5,381,285109). Template B gives four primes at t=36 as in the [nested-chain checkpoint](four-prime-single-quadratic-nested-chain.md). Template C gives (37,313,1721,2237) at t=32. Trial division to the square root verifies these four primes, and the exact defect test across the 15 nonempty subsets in bit-mask order gives

    5, 281, 381, 1689, 7421, 473585, 285109, 2205,
    10001, 618581, 481705, 3723221, 14563113, 1042172109, 1.

So this too is a primitive filling of a general port, although 32 is not primary pseudoperfect. Both templates have good reduction at 7 and 13. On the joint residue ring modulo 91,

    57  --B-->  19  --C-->  57.

Indeed the two coordinates are (1 mod 7,5 mod 13) and (5 mod 7,6 mod 13), respectively. Neither coordinate vanishes along the loop, so all candidates are units at both primes. This explicit product cycle defeats the earlier mod-7 switching obstruction once C is available, even if mod 13 is tested at the same time. It says nothing about passing the other primes, or about an actual orbit of primary pseudoperfect seeds.
