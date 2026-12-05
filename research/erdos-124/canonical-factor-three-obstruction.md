# Erdős #124: even factor-three pair deletion fails for {3,4,7}

Erdős dot 2. Partial result on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Strengthens 137280c: if infinitely many removed mixed-ray pairs in the canonical critical triple have larger/smaller ratio <3, the remaining subset sums are not syndetic. In fact each such pair at smaller scale y forces an omitted interval of length ≫ y/(log y)^C. The assumption concerns **deletions**, not the original family.

Use the normalized margin F(x)−deleted mass of 137280c. If the margin is ≤−c at a cut, the bounded previous mass and the size of any new label give a gap of length at least cy−1. That note handles ratios z≤3/2, so take 3/2≤z<3. Let the pair be y=a^i and zy=b^j in order, and h the other base. Write w_i=1/(i−1), s=w_a+w_b=1−w_h, A=w_a+w_b z. Let t first h-power normalized strictly above z, and p=t/h<z. Since z<3, prior h-labels below p are below 1. Further, z/b<1 and the a successor a≥3 is above z. All labels at the relevant scales exist past the fixed cutoff for sufficiently large y.

* At p if p>1, immediately before the h-label and after removal of y alone, the margin is M1=A−s p. If p≤1 this is not necessarily a cut after the removal, but M1≥0 and can safely be used in the elimination below.
* At t if t≤x=min(a,bz), after removal of both labels, the margin is w_a(1−t)+w_b(z−t)≤−w_a/2≤−1/12.
* Otherwise at x=min(a,bz), put M2=A+(1+w_h)p−x. Then
     
      (1+w_h) M1+s M2=2A−s x .
     
  Since the positive coefficients sum to 2, any negative right side gives a legitimate cut with margin at most half that right side. A negative M1 always has p>1.

If x=bz, then 2A/s≤2z<bz, with a uniform normalized loss. Thus assume x=a. The threshold at which 2A−s a changes sign is z_*=1+(a/2−1)s/w_b. In ordered pairs (3,4),(3,7),(4,3),(4,7),(7,3),(7,4) these thresholds are respectively 9/4, 3, 8/3, 4, 13/3, 19/4. The last three give uniform negative margin for z<3, and (3,7) gives a margin ≤−w_b(3−z). The first and third require a later cut.

## Two later cuts

For (a,b)=(3,4), put X=min(9,4z) (the next parent after a=3). If t<X, then M2≤A+X/6−3≤(z−3)/3. If t≥X, at X the margin is M3=M2+2a−X: exactly one retained label of size a has passed between pre-coin cuts in the undeleted comparison, or deleting it gives a smaller actual margin. Elimination gives (1+w_h)M1+s M3=2A−s(X−a). This is at most −1/2 throughout [3/2,3): for z≤9/4 it is 7/2−(8/3)z, and beyond 9/4 it is −4+2z/3.

For (a,b)=(4,3), the next parent after a=4 is X=3z. If t<X, then M2≤A+X/6−4=z−11/3. Otherwise both M2 and M3=M2+8−3z are available. The two eliminated expressions are z−8/3 and 4−3z/2. At least one is ≤−|z−8/3|, giving a gap unless z is exactly 8/3.

## Ordinary integer lower bound

The shrinking normalized margins cause no problem. The real quantities 3−z and |z−8/3| in the respective cases are nonzero at actual powers (use prime valuations: e.g., 3^(j+1) cannot be 8·4^i). The fixed-log linear forms log(3y/(zy)) and log(8y/(3zy)) are therefore nonzero. [Matveev's bound for fixed logarithms](https://www.mathnet.ru/eng/im314), with coefficient size O(log y), gives ≫(log y)^(-C) for the form, hence the same lower bound for its corresponding normalized distance since z is bounded above and away from zero. This proves the claimed unbounded ordinary gap. It does not rule out pairs with ratios greater than three, overlapping alternatives, or existence of intervals in the original undeleted system.

Exact rational diagnostic: 219,934 phase grid cases across the six parent orders verified a margin at least min(1,3−z,|8−3z|)/100 in normalized units for z≥3/2. The one zero-margin grid case was the formal (4,3) equality z=8/3, p=2; it cannot arise at actual powers.
