# Three- and five-prime replacement: jointly prime, local and real approximations

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313). This is not an infinite chain of exact solutions. It shows why simultaneously imposing earlier-prime congruences, correct reciprocity classes and a small real error is insufficient even along the same ordered stream of primes.

## Three-prime replacement when 3 is missing

A terminal port consists of a squarefree retained product D, its positive reciprocal-deficit numerator c, and a terminal prime r satisfying cr=D+1. Suppose 3 does not divide D and r and the three new primes all exceed 3. Modulo 3, write b for the number of new primes of residue −1. Their product is the sign with exponent b, and the sum of their inverses is b modulo 3. The replacement equation is therefore

```math
 (-1)^b(c-Db)\equiv1\pmod3,\qquad c\equiv (D+1)r\pmod3.
```

If D is −1 modulo 3, then c is zero modulo 3 and none of b=0,1,2,3 works. If D is 1 modulo 3 and r is 1, only b=3 works; if r is −1, only b=0 works. Thus every step without 3 keeps the retained product 1 modulo 3 and flips the terminal residue, forcing all three new primes into the opposite class. This does not kill the chain. The derivative in the last prime is a unit modulo 3 in both allowed cases: when all new residues equal c and D is 1, the derivative is c−2c, which is nonzero. Consequently these states lift to every fixed 3-power; the next retained product and terminal residue have the prescribed signs. This differs from the earlier [two-prime obstruction](two-prime-local-chain.md).

For whole-number extensions by three primes with 3 absent and all new primes above 3, the same equation with c=1 gives all residues 1 if D≡1 modulo 3. If D≡−1, the only possibilities modulo 3 are all 1 or exactly one −1. The all-1 branch fails modulo 9: the polynomial B−DS−1 has all three partial derivatives zero modulo 3 at (1,1,1), so its residue modulo 9 on this branch is the constant −3D, which is nonzero. Hence the first extension from D≡−1 switches the product to 1 modulo 3, and every subsequent extension must append only primes 7 modulo 12, by [the three-prime reciprocity restriction](three-prime-reciprocity.md).

## A single approximate chain meeting three constraints simultaneously

Fix any odd width w at least three, including Wang's width five. Fix real numbers with 32/37 less than β, β less than θ, and θ less than one, and set α=2−θ. There is an increasing stream of retained primes (starting with 2 and 3), grouped in blocks of w−1, and a transient prime at each late block boundary. In the following D_i is the retained product before step i, c_i its positive deficit numerator, x_i=D_i/c_i the reciprocal deficit threshold, and r_i the transient terminal prime at this boundary.

* At each step the w new primes, comprising the next retained block and next terminal, all exceed r_i and are all 3 modulo 4. The entire retained stream has reciprocal sum one. Its only finite primary pseudoperfect subsets are the initial products 2 and 6.
* There is a fixed L such that the transient product D_i r_i satisfies its primary pseudoperfect congruence at every prime of D_{i-L} for all sufficiently late i. It also satisfies the same integer defect congruence modulo every fixed external modulus from some point on.
* The log-scale growth obeys log x_{i+1}=α log x_i+O(1). The transient terminal is just above the real boundary: r_i−x_i is between x_i to the power β and twice that value. Hence the real reciprocal error before adding the final product reciprocal is of order x_i to the power β−2. Despite this, its integer defect tends to infinity, not to one.

### Proof

Use the uniform prime interval consequence of [Thorner–Zaman, Theorem 1.1](https://arxiv.org/pdf/2108.10878#page=2) recorded and justified in [bounded-lag.md](bounded-lag.md#uniform-availability-of-the-next-prime): for either exponent θ or β, every reduced class modulo Q contains a prime in the interval from z+z to that power through z+twice z to that power, for z sufficiently large and Q at most a small fixed power of z. Let δ be a positive exponent that works for both. This uses the version allowing an exceptional zero, so the chosen moduli need no zero-free condition.

Initialize from 6 and append a sufficiently large prime u that is 3 modulo 4. Then append primes 3 modulo 4 and 1 modulo u, in order above a threshold as large as desired, stopping just before the first one that would exceed the remaining reciprocal budget. This occurs by divergence in a reduced arithmetic progression. Equality cannot occur: if a fresh prime q were exactly the reciprocal deficit threshold of a prefix P, then P=A(P)q would force q to divide P. The first rejected prime lies below x_0 and above the retained primes; take it as the initial transient prime. By choosing the threshold large enough, x_0 is as large as needed. Throughout initialization after u is inserted, the numerator is −6 modulo u, since every further prime is 1 modulo u and P is a multiple of u. This excludes numerator one there. In this entire construction D is 2 modulo 4 and c is 1 modulo 4: these hold for 6 and are preserved by appending a prime 3 modulo 4 under the update c maps to cp−D.

At step i, choose the largest previous block index j with D_j at most x_i to the power δ/2, or use the empty product. Let Q_i be the least common multiple of that D_j, 12, and the integers up to the integer part of log log x_i. The last part costs a subpower of x_i by the factorial bound. Thus Q_i is at most x_i to the power δ for large x_i.

Choose reduced classes for all w primes modulo Q_i solving the port equation with D_i and c_i and with all primes 3 modulo 4. For odd test primes dividing D_i, the equation modulo prime powers requires just that the product be the inverse of c_i, which is a unit. This applies in particular at 3. At 2, choose the first w−1 classes with the prescribed sign and solve for the last; its coefficient is odd, and the solution is 3 modulo 4 because w is odd. At other primes, for w at least five use the [signed rational witnesses](three-prime-reciprocity.md#arbitrary-widths-every-parity-admissible-pattern-passes-finite-tests). At width three and an odd prime not dividing D_i there are at least four unit classes. Choose p to be any unit, and exclude at most two unit values of q so that both the coefficient c_i p q−D_i(p+q) and the numerator D_i p q+1 for solving in the terminal prime are units. These choices lift by solving the linear equation for the terminal at each prime power. Chinese remaindering gives the w classes. This step does not require r_i itself to satisfy the exact terminal equation.

Now choose the first retained prime p from its class just above x_i, with p−x_i between x_i to the power θ and twice that quantity. This exceeds r_i at every late step because θ is larger than β. After adjoining p the threshold is

```math
 y=\frac{x_i p}{p-x_i}\asymp x_i^\alpha.
```

Put m=w−2. Take distinct increasing constants λ_1 through λ_m slightly above m+1/2. They can be chosen so that the number L_0 given by

```math
 L_0=\frac{1}{1-\sum_{j=1}^m 1/\lambda_j}
```

is finite positive and is greater than the largest λ_j. Indeed, when all equal m+1/2 the value of L_0 is 2m+1. Choose the m remaining retained primes just above λ_j y in their prescribed classes using exponent θ. They are distinct and their order is determined by their separate fixed leading constants. The new threshold is x_{i+1}=(L_0+o(1))y. Choose the new terminal r_{i+1} in its class just above x_{i+1}, now using exponent β. All interval centers after choosing p are larger than x_i, so the same Q_i is allowed by the uniform prime theorem; all thresholds can be made to increase from the start by the initialization. The new terminal is larger than the final retained prime of its block. It will be replaced rather than retained at the next step.

By the exact choice of classes, c_{i+1}r_{i+1}−D_{i+1} is 1 modulo Q_i. Write t_i=log x_i. The m primes after p have logs αt_i+O(1) and log p=t_i+o(1). Then

```math
 t_{i+1}=\alpha t_i+O(1),\qquad
 \log D_{i+1}-\log D_i=(1+m\alpha)t_i+O(1).
```

Summing gives log D_i equal to (1+mα)t_i/(α−1)+O(i)+a fixed constant. Since t_i grows geometrically, a fixed L can be chosen so that D_{i+1-L} is always within x_i to the power δ/2 for large i. This proves the bounded-lag congruence and, by the external part of Q_i, the growing modulus property.

The final reciprocal deficit after a block is 1/x_i, tending to zero. In every block the numerator immediately after p is c_i(p−x_i), which is larger than one. After adjoining the first h of the remaining m retained primes, this is multiplied by their product and by the remaining fraction of reciprocal budget at y. The remaining fraction is bounded below by a positive constant by the choice of the λ_j. Thus all late retained prefixes also have deficit numerator greater than one. A finite exact subset of the limiting retained stream must be a prefix: the reciprocals of all omitted primes sum to the inverse of its product, so every omitted prime exceeds that product. Together with initialization this proves the stated exclusion of new exact subsets.

Finally the difference 1/x_i−1/r_i is of order x_i to the power β−2. Its integer numerator over D_i r_i equals D_i(r_i/x_i−1), of order D_i times x_i to the power β−1. The logarithmic growth calculation above makes that quantity tend to infinity.

**Checks and scope.** The mod-3 transition was exhaustively checked on four terminal states and all eight new unit triples in each state. The width-three rule for finding unit linear coefficients was checked on 1,011 residue cases at test primes up to 19; the choices of real scale were checked at all odd widths from 3 through 21. The proof uses neither test as a premise. The initial transient port is synthetic, not an exact primary pseudoperfect seed, and the later transient products do not solve the equation. The remaining gap is not prime ordering or simultaneous coarse congruences and real approximation. It is exact closure at the newest primes, or a different construction altogether. In particular the window for the last prime is smaller than the first new prime: its scale exponent in x_i is αβ, and αβ is strictly less than (2−θ)θ, which is less than one. The argument cannot separately invoke a prime in that interval in a class modulo that first new prime. [Wang's conditional width-five program](https://arxiv.org/html/2605.21518v1#S19)
