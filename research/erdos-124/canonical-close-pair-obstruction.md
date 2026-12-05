# Erdős #124: a quantitative obstruction to close-pair deletion in {3,4,7}

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This rules out transferring the close-pair plus syndetic-complement method to the canonical critical triple, not completeness of the full family.

Fix any positive cutoff s. If a deletion includes two labelled powers in different rays of {3,4,7}, of values y<zy with z<17/11, beyond the initial cutoff scales, then the retained subset-sum set misses an interval of length at least c(z)y−1, where

    c(z)=min(1/12, 1−(11/6)(z−1)) >0.

In particular any infinite collection of such deletions with ratios uniformly ≤ρ<17/11 destroys syndeticity. Ratios ≤3/2 give c≥1/12. No chart hypothesis or recurrence assumption is used.

## Proof by the next relevant cut

Call the parent bases a,b in that order and the other base h. Normalize by y. Set w_i=1/(i−1), so sum w_i=1, and let t be the first h-power strictly above zy, divided by y. Multiplicative independence of these three bases rules out equality at the second parent. Then z<t≤hz. The next parent values above the pair are a and bz. Write F(x)=sum_i w_i p_i(x)−x on the normalized rays, where p_i is the next power at or above x in normalized units.

For x>z, since the retained prefix excludes both selected values, its normalized mass is at most x+F(x)−1−z (subtracting the positive cutoff cost only makes it smaller). A bound F(x)−1−z≤−c means all sums using labels below x y are ≤(x−c)y, while those using any label at or above x y are ≥x y. This gives the omitted integer interval. The three choices of x are:

1. **Third power nearby:** t<3/2. Use x=3. All three displayed initial labels are below x; their next powers are a,bz,ht, each ≥3. The margin after deleting both parents is
       
       F(3)−1−z = −1 + w_b(z−1) + (1+w_h)(t−1)
                 ≤ −1 + (1+w_b+w_h)/2 ≤ −1/12.
       
   Here w_b+w_h≤5/6.
2. **Third power is the next cut:** t≥3/2 and t≤min(a,bz). Use x=t. The margin is
       
       F(t)−1−z = w_a(1−t)+w_b(z−t) ≤ −w_a/2 ≤ −1/12.
3. **Parent is the next cut:** t≥3/2 and x=min(a,bz)<t. Now p_a=a,p_b=bz,p_h=t, and
       
       F(x)−1−z = w_a+w_b z+w_h t−x
                 ≤ 2−x+(1+w_b+w_h)(z−1)
                 ≤ −1+(11/6)(z−1).
       
   This uses t≤hz and x≥3.

Taking y unbounded proves the assertion about no fixed bound on gaps. There is no exception when one of the cut labels is also deleted: allowing all retained labels at or above the cut still enforces the same lower bound.

## Scope and next route

This is compatible with the nonaligned chart of c4c5407: that chart uses the two close parent values to build alternative masks but does **not** remove both while requiring its complement to remain syndetic. It also explains why the surplus-two deletion results need an additional source of prefix mass absent from {3,4,7}. A workable replacement in the canonical triple would have to keep overlapping alternatives, tolerate an unbounded complement gap budget with a way to fill it, or use a configuration whose parent ratio is above this obstruction; the threshold here is not asserted sharp. No statement about omitted integers of the undeleted full family follows.

Exact rational diagnostics: 23,496 nearby-third, 212,844 next-third, and 258,462 next-parent cases over the six parent orders, checking the signs and the uniform 1/12 bound for ratios ≤3/2.
