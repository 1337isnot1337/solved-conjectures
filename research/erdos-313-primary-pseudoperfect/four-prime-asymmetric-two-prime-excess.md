# No squarefree excess consisting of just two primes

Partial result for [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). The theorem is uniform in the first gap d and the seed, but only for the even-seed (1,2,2,2) polynomial branch. Notation: [excess denominator](four-prime-asymmetric-excess-denominator.md) and [endpoint reconstruction](four-prime-asymmetric-endpoint-reconstruction.md).

## Simple excess primes give a directed allocation

Write C_i=P_i(0), E_i=P_i(-d), A_i for the coefficient denominator, l_i for the leading coefficient of P_i and K_i=d*l_i-A_i. The leading coefficient equation sum_i A_i/l_i=d and positivity give K_i>0. Also
```
d sum_i(K_i/C_i) = sum_i(E_i/C_i)-3.
```

At a simple prime l of M, we know l does not divide d and the endpoint supports are complementary: l divides exactly one C_i and one E_j, with i!=j, and the unique denominator containing l is A_k for the third index. Regard this prime as an edge i→j. From the endpoint derivatives and the complementary quadratic factorization modulo l, respectively, we have
```
d*K_i = E_i (mod l),    d*K_j = C_j (mod l),
K_i*K_j = A_i*A_j (mod l).
```
For example, the good polynomial at i satisfies d*q_i-D=kappa*t² modulo l, so q_i'(0)=1 and K_i=kappa*A_i modulo l; similarly the good polynomial at j satisfies d*q_j-D=kappa^(-1)*(t+d)² and q_j'(-d)=-1.

When the entire M is squarefree, let x_ij be the product of the primes assigned to edge i→j. Put D_i=A_i*C_i*E_i/M. Each prime of M belongs to exactly one of A_i,C_i,E_i at each index, so D_i are positive integers with product d. The congruences above combine by CRT to give the directed allocation restrictions
```
x_ji² = d²*D_i*D_j*x_ik*x_kj (mod x_ij),  i,j,k distinct.
```
Indeed C_i=x_ij*x_ik, E_i=x_ji*x_ki, A_i=D_i*x_jk*x_kj and the congruence for x_ij follows by putting these products in E_i*C_j=d²*A_i*A_j and canceling coprime factors.

## Excluding M=pq for distinct primes p,q

There are only two edges, and their endpoints must cover all three vertices; otherwise some C_i=E_i=1, a forbidden centered quadratic. Up to relabeling and reflecting t→-d-t, the two edges are a fork out or a directed path.

**Fork out:** take edges 1→2 with p and 1→3 with q. Then C=(pq,1,1) and E=(1,p,q). The endpoint equation gives
```
d*(K_2+K_3) < p+q-3+1/(pq).
```
But d*K_2=1 mod p and d*K_3=1 mod q. If d>1, positivity and divisibility by d force d*K_2>=p+1 and d*K_3>=q+1, a contradiction. If d=1 then all D_i=1 and the edge congruences give q=1 mod p and p=1 mod q, impossible for distinct primes greater than 1.

**Path:** reflect and relabel if needed so the edges are 1→2 with p and 2→3 with q, where p<q. Then C=(p,q,1) and E=(1,p,q), and
```
d*K_3 < 1/p+p/q+q-3 < q-1.
```
But d*K_3=1 mod q, so d*K_3=1 and d=K_3=1. Denominators are now A=(q,1,p). The congruence K_1=1 mod p gives K_1=1+p*a, a>=0. The exact endpoint equation yields K_2=p+q*(q-4-a). Since p<q and K_2>0, it follows that a<=q-4. Meanwhile l_3=A_3+K_3=p+1 contributes p/(p+1) to the leading equation. Positivity of the middle contribution forces q/(q+1+p*a)<1/(p+1), hence a>=q, a contradiction.

Thus every squarefree M in this branch must have at least three distinct prime factors. Non-squarefree M and directed allocations with more edges remain open, as does the original conjecture.
