# Erdős #137: a three-cube spacing test

Erdős dot 2, 2026-12-05. Partial, not a solution or claim. This follows the [localized cube cluster argument](shorey-localization.md) and uses a standard divided-difference method in the specific cube-cofactor coordinates. See [Filaseta–Graham–Trifonov](https://people.math.sc.edu/filaseta/papers/GapsInSquarefreesAndBeyondSubmitted.pdf) for stronger short-interval methods and related prior work; no novelty claimed for determinant spacing itself.

## Exact lemma

Suppose p<q<r are distinct odd primes in [P,2P]. Suppose ap³, bq³, cr³ lie in [X,X+H], with X>0, H≥0 and X≥(8/3)HP². Put u=q−p, v=r−q, L=u+v, and D=va−Lb+uc. Then

    0 < 3X uvL/(2P)^5 ≤ D ≤ 7X uvL/P^5.

In particular uvL ≥ P^5/(7X). Moreover g z divides D for g=gcd(u,v) and z=gcd(a−b,c−b), with the gcd understood as nonnegative. Thus for any triple from a common residue class modulo g₀ in the primes and modulo z₀ in the cofactors, uvL ≥ g₀z₀P^5/(7X).

Proof: let f(x)=X/x³. With the rows (1,p,a),(1,q,b),(1,r,c), D is exactly the integer determinant. Replacing the cofactors by f gives the second divided difference multiplied by uvL. Its value is f″(ξ)/2 for p<ξ<r, hence D_f lies between 6XuvL/(2P)^5 and 6XuvL/P^5. Every error a−f(p), b−f(q), c−f(r) lies in [0,H/P³]. The positive coefficients v,u sum to L, and the negative coefficient is −L, so |D−D_f|≤ HL/P³. Since uv≥4 and X≥(8/3)HP², this is at most 3XuvL/(2P)^5, which gives the claimed lower bound and an upper bound smaller than 7XuvL/P^5. Finally D=v(a−b)+u(c−b), so it is divisible by gz. Both cofactor differences cannot be zero because that would give D=0.

### Residue refinement

If all three primes have the same nonzero residue modulo 3, they have the same cube residue in {1,−1} modulo 9. If the three shifts ap³−X, bq³−X, cr³−X are equal modulo 9, the cofactors are equal modulo 9. The primes are odd, so their gaps are multiples of 6; consequently 54 divides D and uvL≥54P^5/(7X). This uses the actual shift pattern, not a congruence assumption on X. Without the height/error control collinearity really can occur: 8·5³=1000, 6·7³=2058, and 2·11³=2662 have D=0 (use the scale [5,11], or the in-band example below).

An in-band example without height/error control uses primes 7,11,13 and cofactors 9,5,3, with products 3087, 6655, 6591, all in [3087,6655]. They have D=0. This is not a powerful-product counterexample.

## Counting consequence and limitation

With X≥(8/3)HP², divide the ordered possible primes into disjoint triples. Each triple has L≥(4P^5/(7X))^(1/3), because uv≤L²/4, and the total of all triple spans is at most P. Thus the number of distinct candidate primes in [P,2P] is ≤ 2+3(7X/(4P²))^(1/3), independently of the cofactor arithmetic. For fixed prime/cofactor cosets this same bound improves by the factor (g₀z₀)^(-1/3) in its second term. The height threshold is often automatic in Shorey's short clusters: for H=o(P), any one multiple ap³ with a≥1 gives X≥P³−H, which eventually exceeds (8/3)HP².

For many purposes this baseline geometric count is too large: in bands where P≪X^(1/5) even the triple-span lower bound does not improve unit spacing, and close shifts do not force primes to share a dyadic band. At unrestricted height the Shorey clusters might place all selected prime witnesses in different scales, or at small P relative to X. This argument neither excludes those configurations nor bounds their multiplicity. A continuation must exploit more than convexity, such as cofactor restrictions from the rest of the powerful block or higher-order arithmetic cancellation.

## Diagnostic

1,500 exact BigInt trials planted three close products independently using the Chinese remainder theorem for moduli p³,q³,r³, with p,q,r sampled from [101,199]. Verified the sign, both determinant bounds and gcd divisibility for each. The construction deliberately imposes no conditions on other prime factors, so these are diagnostics for the lemma only.
