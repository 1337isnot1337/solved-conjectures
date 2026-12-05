# A discriminant sieve before factoring three-prime terminal defects

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This extends the [divisor inversion at the near-miss port](four-prime-near-miss-three-prime-divisor-inversion.md), (V,h)=(437643206742,1889), from c≤4,001 to c≤40,001. It does not bound all possible terminal defects.

For a three-prime finish with ordered first prime a, set j=ha−V and c equal to the defect after the second prime. Besides the earlier condition j | V²+h c, one needs c | V²a²+h a−V. Since gcd(c,2V)=1 at this even port, completing the square gives

    (2V²a+h)² ≡ Δ (mod c),    Δ=h²+4V³.

In particular Δ must be a square modulo every prime-power factor of c. This condition can be tested **before** factoring V²+h c, and does not require either of the last two primes. It is exact as a condition on the existence of an a residue modulo c, but compatibility of that residue with the actual divisor j still requires the earlier congruences.

For an odd prime power p^e, let v=v_p(Δ). If v≥e, the square test is automatic (zero modulo p^e). Otherwise v must be even, and the unit Δ/p^v must be a square modulo p; that unit condition lifts to every higher power by the nonzero derivative of squaring at a unit root. This proves necessity and sufficiency of the stated prime-power test, with CRT for c. In the computation, factor only the small integer c at this stage.

## Exact outcome

Among 5,582 choices c≤40,001 with c≡1 mod 4 and gcd(c,V)=1, 1,529 pass the prime-power discriminant sieve. Factoring V²+h c for those yields 27,098 divisors. Eight pairs (c,j) meet j≤2V and j≡−V mod h. The table gives the remainder of V²a²+j modulo c:

| c | j | Remainder |
| ---: | ---: | ---: |
| 1 | 84689 | 0 |
| 8821 | 483434453 | 8443 |
| 12533 | 194251 | 2921 |
| 12917 | 5351 | 1541 |
| 17293 | 1573 | 477 |
| 19489 | 16685 | 3859 |
| 34277 | 96023 | 5215 |
| 37993 | 946073 | 1207 |

Only the old c=1 case survives, and its first candidate a=231679879 is composite. Thus the larger box contains no three-prime finish. The larger factorizations used trial division, Brent's factor search and recursive Pocklington certificates (7,790 certified primes including dependencies); all factor products were verified exactly. To replay with the [previous exact certificate code](four-prime-near-miss-three-prime-divisor-inversion.md), use range(1,40002,4), insert the following after the gcd test, and expect counts [1529,27098,8] and the same single final hit:

~~~python
Delta=h*h+4*V**3
def square_supported(c):
    for p,e in factors(c):
        v,u=0,Delta
        while u%p==0:
            v+=1
            u//=p
        if v<e and (v%2 or pow(u%p,(p-1)//2,p)!=1):
            return False
    return True
# Inside the c loop, after gcd(c,V)==1:
if not square_supported(c):
    continue
~~~

The remaining bottleneck is not computing the necessary character filter but exhausting c on its natural scale, which can be far larger than this search bound.
