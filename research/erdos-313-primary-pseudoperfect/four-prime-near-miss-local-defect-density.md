# The local terminal-defect sieve leaves order X/sqrt(log X) possibilities

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). At the near-miss port (V,h)=(437643206742,1889), call a terminal defect locally admissible if it passes the [one-prime tests](four-prime-near-miss-local-saturation.md) at every prime, as well as c≡1 mod 4. This is not a claim that these defects are realized by integer divisors. Indeed the [defect 121 example](four-prime-near-miss-first-gap-and-local-global.md) passes all of these tests but has no integer realization.

Let Δ=h²+4V³, D its squarefree part, K=Q(sqrt(D)), R the set of prime divisors of Δ and Q=20·rad(Δ). Here Δ is odd and Δ≡1 mod 4, so D≡1 mod 4. The field K is nontrivial since Δ=3 mod 5 is not a square. Also v_523(Δ)=1, so the quadratic character of K on (Z/QZ)^× depends nontrivially on a coordinate outside mod 20.

Write c=m b where m has only prime factors from R and b is coprime to Δ. Then the allowable prime factors of b are exactly the primes split in K, with the fixed exceptions dividing 10VΔ removed. Indeed any unramified prime dividing c must pass the square-root test; at such a prime a simple root is sufficient to make the candidates units. The exclusion of the factor 5 follows from Δ=3 mod 5. Since gcd(V,Δ)=1, the m part does not introduce any prime factor of V.

For each m supported on R, the remaining local choices for b are a set A_m of unit residues modulo Q:
- Require mb≡1 mod 4 and mb≠2 mod 5.
- For each p^e exactly dividing m, impose the [prime-power square criterion](four-prime-near-miss-terminal-discriminant-sieve.md).
- In the exceptional ramified case e=v_p(Δ) odd, exclude (m/p^e)b with residue −(Δ/p^e)/(2Vh) mod p.

The conditions for each fixed m really depend only on b modulo Q. Let H be the kernel of the nonprincipal quadratic character of K on (Z/QZ)^×; every supported b lies in H.

## Counting

Let f(b) indicate the allowed split-prime support condition, including the finite exclusions. Its Frobenian mean is 1/2. By [Loughran–Matthiesen, Lemma 2.8](https://ems.press/content/serial-article-files/48228#page=12), there is C0>0 with sum of f(b) up to X asymptotic to C0 X/sqrt(log X). Twisting by a character modulo Q gives Frobenian mean 1/2 for the two characters trivial on H, and zero for all others (average the character over H). The two main twists are identical to f on its support; mean-zero twists contribute O(X/log² X) by the same lemma. Character orthogonality therefore distributes the main term uniformly over H. The fixed excluded primes only affect the constant C0.

It follows that the count L(X) of locally admissible defects satisfies

    L(X) ~ C X/sqrt(log X),
    C = (C0/|H|) · Σ_{m supported on R} |A_m ∩ H|/m,

where the sum converges because R is finite. To justify summing the asymptotics, terms m≤sqrt(X) have a uniform O(X/(m sqrt(log X))) bound, and the contribution of m>sqrt(X) is at most X Σ_{m>sqrt(X)} 1/m ≪ X^(3/4) (use convergence of Σ m^(−1/2) on this support). The constant is positive already at m=1 since the identity residue belongs to A_1∩H. For the part coprime to Δ alone the proportion surviving the mod-20 filter is 3/8: H projects onto every unit class mod 20 with equal fibers because the quadratic character has its own nontrivial coordinate at 523. The allowed classes are 1,9,13 modulo 20.

As a finite check, an exact smallest-prime-factor sieve through 1,000,000 found 67,956 supported b coprime to Δ before the mod-20 filter. The counts at residues 1,3,7,9,11,13,17,19 were respectively 8428,8548,8544,8574,8420,8482,8399,8561. The 25,484 regular survivors in the allowed three classes plus 68 ramified survivors give L(1,000,000)=25,552. At X=400,000 the count 10,548 matches the previous bounded search's input to the factor stage (400,001 also fails the local sieve).

The point of the asymptotic is a limitation: the full local c sieve saves only a square root of a logarithm in counting possible gaps. To prove a global obstruction for all genuine c, one must still exploit the positive divisor equation, or another nonlocal condition.
