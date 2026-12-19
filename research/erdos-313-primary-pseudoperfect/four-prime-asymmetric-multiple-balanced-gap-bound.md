# Simultaneous finite bounds for balanced excess and gap primes

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This extends the [multiple balanced prime bound](four-prime-multiple-balanced-core-scan.js) to a mixed collection of primes, allowing primes in the first gap d. It does not prove finiteness as the squarefree core varies.

For every nonsimple prime of the excess M, allow any of the following: a balanced split in one denominator outside d; a balanced split in one denominator in d; or the all-denominator shape in d. In all three shapes the endpoint valuations are equal indexwise. Thus write C_i=w_i c_i, E_i=w_i e_i with c_i,e_i carrying just the simple prime factors of M. Let S be the product of these simple primes. Fix an oriented allocation of S. All c_i-e_i are nonzero, because a centered quadratic is excluded at an even seed. All pair determinants Delta_ij=c_i e_j-c_j e_i are nonzero: equality of two ratios forces the third to be an inverse square, hence 1 in its reduced squarefree form, again centered.

## Bound on the whole gap, not just a single prime

Put G=product_i |c_i-e_i|. Then
```
d divides G².
```
Indeed, at a prime l with e=v_l(d)>0, if it has no repeated contribution to M every w_i is a unit, and l^e divides each stripped difference (a simple excess prime cannot divide d). If it has a one-denominator balanced split, the bad index is untouched in both endpoints, so again at that index l^e divides the stripped difference. If it occurs in all three denominators, the [root-distance argument](four-prime-asymmetric-gap-all-bad-no-close-roots.md) gives min_i v_l(w_i)<e/2: it is zero if any endpoint reduction is a unit, and otherwise the first root equation gives 4min_i v_l(w_i)<=2b<2e. Thus some stripped difference has valuation greater than e/2. In each case l^e divides G², proving the simultaneous bound.

## Bound on the balanced split powers in d

Use x_i=dK_i/w_i in the same two derivative moments. At a balanced gap prime l split on good indices i,j with common share r, one has v_l(x_i)=v_l(x_j)=e-r because K_i,K_j are units (A_i,A_j are units, d is not). The third x_k is integral at l. If r>e, multiplying by l^(r-e) and reducing the two moments shows that both unit unknowns on the good indices lie in the kernel of the two-column coefficient matrix modulo l^(r-e). Its adjugate gives
```
l^(r-e) divides Delta_ij .
```
For r<=e there is no additional condition needed. Thus r<=e+v_l(Delta_ij) for every such prime. Outside d the same argument gives r<=v_l(Delta_ij), as before. Other nonsimple prime weights do not affect the argument, since they are units at the particular l. For a prime in all three denominators the known r_i<e gives A=sum r_i<3e for its excess exponent, and its maximum denominator exponent a=A+e-2b is less than 4e.

Together these give a finite exact search for every fixed S, with no bound on the number of repeated primes in the allowed shapes: first enumerate d|G², and then allocate its primes and the divisor products of the three Delta_ij using the bounds above. Reconstruct endpoints and denominators, and apply the exact leading and residual tests. This does not treat complementary or crossing shifts, or concentrated outside-gap primes. No numerical experiment or global template construction is claimed in this note.
